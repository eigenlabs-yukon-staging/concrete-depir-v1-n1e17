#!/usr/bin/env python3
"""Block-Partitioned Binary Woodruff-Yekhanin D = 3 Two-Server PIR (Verbatim Storage, Zero Preprocessing).

Exact concrete costs under rules.md revision 6.4 for all integers K >= 6 and b >= 2:
  B = 2^b, m = K * B, n0 = C(K, 3) * B^3 = C(K, 3) * 2^{3b}, w = 32768 (4 KiB block).
  S_j = n0, R_j = B_j = ceil(n0 / w), U_j = n0, G_P,j = 0,
  G_A,j = 4 * n0 + 4 * C(K - 1, 2) * B^2 - m, C_q,j = C_a,j = m,
  G_Q = Q_unrank(K) + (4 * K - 9) * b + K * (B + 2^{floor(b/2)+1} + 2^{ceil(b/2)+1} - 6) + m,
  G_R = 3 * m - 1,
with perfect correctness (kc = "p") and perfect privacy (kp = "p").

Stdlib only (Python 3.12). Reads JSON from stdin:
  {"mode": "small_case_test"}
  {"mode": "size", "k": 17}
"""
from math import comb
import json
import random
import sys

W = 32768  # 4 KiB block in bits
ZERO = -1
ONE = -2
IV_CAP = 8
BLOCK_CAP = 4


# ----------------------------------------------------------------------------- circuit representation
class Circuit:
    """DAG of 2-input Boolean gates (and optional NOT gates), with constant folding and structural CSE."""

    def __init__(self):
        self.nodes = []  # ("in",), ("g", table, a, b), ("not", a)
        self.seen = {}

    def input(self):
        i = len(self.nodes)
        self.nodes.append(("in",))
        return i

    def NOT(self, a):
        if a == ZERO:
            return ONE
        if a == ONE:
            return ZERO
        if self.nodes[a][0] == "not":
            return self.nodes[a][1]
        key = ("not", a)
        if key not in self.seen:
            self.seen[key] = len(self.nodes)
            self.nodes.append(key)
        return self.seen[key]

    def gate(self, table, a, b):
        if a == ZERO:
            g0, g1 = table & 1, (table >> 1) & 1
            return (ONE if g0 else ZERO) if g0 == g1 else (b if g0 == 0 else self.NOT(b))
        if a == ONE:
            g0, g1 = (table >> 2) & 1, (table >> 3) & 1
            return (ONE if g0 else ZERO) if g0 == g1 else (b if g0 == 0 else self.NOT(b))
        if b == ZERO:
            g0, g1 = table & 1, (table >> 2) & 1
            return (ONE if g0 else ZERO) if g0 == g1 else (a if g0 == 0 else self.NOT(a))
        if b == ONE:
            g0, g1 = (table >> 1) & 1, (table >> 3) & 1
            return (ONE if g0 else ZERO) if g0 == g1 else (a if g0 == 0 else self.NOT(a))
        if a == b:
            g0, g1 = table & 1, (table >> 3) & 1
            return (ONE if g0 else ZERO) if g0 == g1 else (a if g0 == 0 else self.NOT(a))
        if a > b:
            a, b = b, a
            table = sum(((table >> (2 * y + x)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if table == 0:
            return ZERO
        if table == 15:
            return ONE
        if table == 0b1100:
            return a
        if table == 0b0011:
            return self.NOT(a)
        if table == 0b1010:
            return b
        if table == 0b0101:
            return self.NOT(b)
        key = ("g", table, a, b)
        if key not in self.seen:
            self.seen[key] = len(self.nodes)
            self.nodes.append(key)
        return self.seen[key]

    def AND(self, a, b):
        return self.gate(0b1000, a, b)

    def OR(self, a, b):
        return self.gate(0b1110, a, b)

    def XOR(self, a, b):
        return self.gate(0b0110, a, b)

    def size(self, outputs):
        """Count distinct gates reachable from outputs."""
        reach = set()
        stack = [u for u in outputs if u >= 0]
        while stack:
            u = stack.pop()
            if u in reach:
                continue
            reach.add(u)
            nd = self.nodes[u]
            if nd[0] == "g":
                if nd[2] >= 0:
                    stack.append(nd[2])
                if nd[3] >= 0:
                    stack.append(nd[3])
            elif nd[0] == "not":
                if nd[1] >= 0:
                    stack.append(nd[1])
        return sum(1 for u in reach if self.nodes[u][0] != "in")

    def evaluate(self, input_bits, outputs):
        vals = {ZERO: 0, ONE: 1}
        it = iter(input_bits)
        for i, nd in enumerate(self.nodes):
            if nd[0] == "in":
                vals[i] = next(it)
            elif nd[0] == "not":
                vals[i] = 1 - vals[nd[1]]
            else:
                vals[i] = (nd[1] >> (2 * vals[nd[2]] + vals[nd[3]])) & 1
        return [vals[u] for u in outputs]


# ----------------------------------------------------------------------------- helpers for build_unrank3
def _max_masked_on_interval(a, b, skipped_mask):
    """Exact max_{x in [a, b]} (x & ~skipped_mask)."""
    if skipped_mask == 0 or a == b:
        return b & ~skipped_mask
    best = b & ~skipped_mask
    for k in range(b.bit_length() - 1, -1, -1):
        if (b >> k) & 1:
            cand = (b & ~((1 << (k + 1)) - 1)) | ((1 << k) - 1)
            if cand >= a:
                v = cand & ~skipped_mask
                if v > best:
                    best = v
    return best


def _check_multistep_r4b(p, t, j, const, cap_t):
    """True iff for every s in [const, cap_t) with carry c_j == 0, shifting y = s - const by +2^j
    preserves every downstream comparison [y_k >= C(p - k, t - k)] = 1 and every y_k < 2^j until
    bit j is dropped (rem_w <= j or state t = 0 is reached)."""
    low = const & ((1 << j) - 1)
    if low == 0:
        return False
    s_min = (const & ~((1 << j) - 1)) + (1 << j)
    if s_min + (1 << j) < cap_t:
        return False
    lo = s_min - const
    hi = min(cap_t - 1, s_min + low - 1) - const
    if hi >= (1 << j):
        return False
    pp, tt = p - 1, t - 1
    while tt >= 1 and pp >= 0:
        c_next = comb(pp, tt)
        if lo < c_next or hi >= (1 << j):
            return False
        if tt == 1:
            return True
        rc_next = comb(pp, tt - 1)
        rw_next = max(1, (rc_next - 1).bit_length()) if rc_next > 1 else 0
        if rw_next <= j:
            return True
        lo -= c_next
        hi -= c_next
        pp -= 1
        tt -= 1
    return False


def build_unrank3(c, s_wires, K, _trace_out=None, _branch_counts=None):
    """Uniform structural D = 3 subset unranking circuit for all K >= 6 (proof.md §4.3).
    Returns signed literals (E_lits, H2_lits, H3_lits, lgate) where on every valid s_H in [0, C(K, 3)):
      E_lits[p]  = [p in {h_1, h_2, h_3}],
      H2_lits[p] = [p == h_2],
      H3_lits[p] = [p == h_3].
    """
    D = 3
    ZERO_L, ONE_L = (ZERO, 0), (ZERO, 1)

    def _hit(name):
        if _branch_counts is not None:
            _branch_counts[name] = _branch_counts.get(name, 0) + 1

    def merge_iv_c(iv):
        if not iv:
            return []
        iv = sorted(iv)
        out = [list(iv[0])]
        for a, b in iv[1:]:
            if a <= out[-1][1] + 1:
                if b > out[-1][1]:
                    out[-1][1] = b
            else:
                out.append([a, b])
        res = [(a, b) for a, b in out]
        if len(res) > IV_CAP:
            _hit("iv_hull_collapse")
            return [(res[0][0], res[-1][1])]
        return res

    def mod_iv_c(iv, mod):
        out = []
        for a, b in iv:
            if b - a + 1 >= mod:
                return [(0, mod - 1)]
            ra, rb = a % mod, b % mod
            if ra <= rb:
                out.append((ra, rb))
            else:
                out.append((ra, mod - 1))
                out.append((0, rb))
        return merge_iv_c(out)

    def split_blocks_c(iv, width, fn):
        out = []
        step = 1 << width
        for a, b in iv:
            k, ke = a >> width, b >> width
            if ke - k > BLOCK_CAP:
                _hit("block_hull_collapse")
                out.append((k << width, ((ke + 1) << width) - 1))
                continue
            while k <= ke:
                off = k << width
                out.extend(fn(off, max(a - off, 0), min(b - off, step - 1)))
                k += 1
        return merge_iv_c(out)

    def lgate(table, a, b, allow_neg_out=True):
        wa, na = a
        wb, nb = b
        if na:
            table = sum(((table >> (2 * (1 - x) + y)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if nb:
            table = sum(((table >> (2 * x + (1 - y))) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if wa == ZERO and wb == ZERO:
            return ONE_L if (table & 1) else ZERO_L
        if wa == ZERO:
            g0, g1 = table & 1, (table >> 1) & 1
            return (ONE_L if g0 else ZERO_L) if g0 == g1 else ((wb, 0) if (g0, g1) == (0, 1) else (wb, 1))
        if wb == ZERO:
            g0, g1 = table & 1, (table >> 2) & 1
            return (ONE_L if g0 else ZERO_L) if g0 == g1 else ((wa, 0) if (g0, g1) == (0, 1) else (wa, 1))
        if wa == wb:
            g0, g1 = table & 1, (table >> 3) & 1
            return (ONE_L if g0 else ZERO_L) if g0 == g1 else ((wa, 0) if (g0, g1) == (0, 1) else (wa, 1))
        if wa > wb:
            wa, wb = wb, wa
            table = sum(((table >> (2 * y + x)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if table == 0:
            return ZERO_L
        if table == 15:
            return ONE_L
        if table == 0b1100:
            return (wa, 0)
        if table == 0b0011:
            return (wa, 1)
        if table == 0b1010:
            return (wb, 0)
        if table == 0b0101:
            return (wb, 1)
        if allow_neg_out and (table & 1):
            return (c.gate(table ^ 15, wa, wb), 1)
        return (c.gate(table, wa, wb), 0)

    T = {D: ONE_L}
    bus_iv = {D: [(0, comb(K, D) - 1)]}
    r4b_msb_only = {}
    pending_shifts = {D: frozenset()}
    r5b_fired = False
    s = [(w, 0) for w in s_wires]
    E_lits = [ZERO_L] * K
    H2_lits = [ZERO_L] * K
    H3_lits = [ZERO_L] * K

    for p in range(K - 1, -1, -1):
        max_cap = max(comb(p + 1, t) for t in T)
        w_s = max(1, (max_cap - 1).bit_length()) if max_cap > 1 else 0
        s = s[:w_s]
        bus_iv = (
            {t: mod_iv_c(iv, 1 << w_s) for t, iv in bus_iv.items() if t == 0 or t in T}
            if w_s > 0
            else {t: [(0, 0)] for t in bus_iv if t == 0 or t in T}
        )

        if _trace_out is not None:
            _trace_out.append((
                p, dict(T), list(s), {k: list(v) for k, v in bus_iv.items()},
                dict(r4b_msb_only), dict(pending_shifts), r5b_fired, w_s,
            ))

        incs, inc_unguarded, new_s_terms = {}, {}, []
        for t, Tt in T.items():
            if Tt == ZERO_L:
                continue
            const = comb(p, t)
            if const == 0:
                _hit("const_zero")
                incs[t] = Tt
                inc_unguarded[t] = False
                continue
            cap_t = comb(p + 1, t)
            if const >= cap_t:
                continue
            w_t = min(len(s), max(1, (cap_t - 1).bit_length()))
            rem_cap = comb(p, t - 1)
            rem_w = max(1, (rem_cap - 1).bit_length()) if rem_cap > 1 else 0
            neg = (1 << (w_t + 1)) - const

            only_msb_ge = (t in r4b_msb_only and r4b_msb_only[t] == (w_t - 1, const))
            if only_msb_ge:
                _hit("rule3_only_msb_ge")
            has_pend_t = bool(pending_shifts.get(t))
            carry, carries, skipped_mask = ZERO_L, [], 0
            for j in range(w_t):
                kb = (neg >> j) & 1
                carries.append((carry, kb))
                if only_msb_ge and j >= rem_w:
                    if j == w_t - 1:
                        carry = s[w_t - 1]
                    continue
                if not has_pend_t and kb == 1 and ((const >> j) & 1) == 0 and j >= rem_w:
                    hi_prefix = const & ~((1 << (j + 1)) - 1)
                    if (hi_prefix | (1 << j)) >= cap_t:
                        skipped_mask |= 1 << j
                        _hit("rule3_cap_prefix_skip")
                        continue
                _hit("carry_kb1" if kb else "carry_kb0")
                carry = lgate(0b1110, s[j], carry) if kb else lgate(0b1000, s[j], carry)

            can_omit = True
            mod_wt = 1 << w_t
            for t2, iv_raw in bus_iv.items():
                if t2 == t:
                    continue
                iv2 = mod_iv_c(iv_raw, mod_wt)
                if only_msb_ge:
                    if max((b_v for _, b_v in iv2), default=-1) < (1 << (w_t - 1)):
                        continue
                else:
                    if max((_max_masked_on_interval(a, b_v, skipped_mask) for a, b_v in iv2), default=-1) < const:
                        continue
                if t == 1 and t2 > 0:
                    const2 = comb(p, t2)
                    if const2 == 0 or (
                        const2 <= const and min(len(s), max(1, (comb(p + 1, t2) - 1).bit_length())) >= w_t
                    ):
                        _hit("rule5_t1_dom")
                        continue
                can_omit = False
                break
            _hit("rule5_unguarded" if can_omit else "rule5_guarded")
            inc = carry if can_omit else lgate(0b1000, Tt, carry)
            incs[t] = inc
            inc_unguarded[t] = can_omit
            if t == 1:
                _hit("rule1_skip_t1")
            else:
                _hit("rule2_trim_rem_w")
                new_s_terms.append((t, const, cap_t, inc, carries, w_t, rem_w))

        if not incs:
            continue
        if 2 in incs:
            H2_lits[p] = incs[2]
        if 3 in incs:
            H3_lits[p] = incs[3]
        inc_list = list(incs.values())
        inc_any = ZERO_L
        for inc in inc_list:
            inc_any = lgate(0b1110, inc_any, inc, allow_neg_out=True)
        E_lits[p] = inc_any

        r4_fold, r4b_applied = set(), {}
        for t, const, cap_t, inc, carries, w_t, rem_w in new_s_terms:
            pend_cur = pending_shifts.get(t, frozenset())
            for j in range(min(w_t, rem_w)):
                if any(not ((j1 >= rem_w and j < j1) or (j1 == j and carries[j][1] == 1)) for j1 in pend_cur):
                    _hit("rule4b_pend_skip")
                    continue
                if carries[j][0] != ZERO_L and _check_multistep_r4b(p, t, j, const, cap_t):
                    r4_fold.add((t, j))
                    rc1 = comb(p - 1, t - 2)
                    rw1 = max(1, (rc1 - 1).bit_length()) if rc1 > 1 else 0
                    kb_j = carries[j][1]
                    _hit(f"rule4b_{'1step' if (t - 1 == 1 or rw1 <= j) else 'multistep'}_kb{kb_j}")
                    if j == rem_w - 1:
                        s_min = (const & ~((1 << j) - 1)) + (1 << j)
                        r4b_applied[t] = (j, s_min - const)

        newT, new_bus_iv, new_msb, new_pend = {}, {}, {}, {}
        if 0 in bus_iv or 1 in incs:
            iv0 = list(bus_iv.get(0, []))
            if 1 in incs and 1 in bus_iv:
                w_1 = max(1, (comb(p + 1, 1) - 1).bit_length()) if comb(p + 1, 1) > 1 else 0
                iv0.extend(split_blocks_c(
                    bus_iv[1], w_1,
                    lambda off, lo, hi, pv=p: [(off + pv, off + pv)] if lo <= pv <= hi else [],
                ))
            if iv0:
                new_bus_iv[0] = merge_iv_c(iv0)
                new_pend[0] = frozenset()

        for t in (set(T) | {t - 1 for t in incs}) - {0}:
            stay = T.get(t, ZERO_L)
            is_final_m0 = (p == 1 and t == 1)
            inc_above = incs.get(t + 1, ZERO_L)
            skip_or_above = False
            if t in incs:
                if t == 1 and 0 not in bus_iv and p <= 4:
                    stay = (incs[1][0], 1 - incs[1][1])
                    r5b_fired = True
                    _hit("rule5b_stay1")
                    if not inc_unguarded.get(1, False):
                        skip_or_above = True
                        _hit("rule5b_skip_or_above")
                else:
                    if is_final_m0 and r5b_fired:
                        skip_or_above = True
                        _hit("rule5b_final_p1")
                    stay = lgate(0b0100, stay, incs[t], allow_neg_out=True)
            newT[t] = stay if skip_or_above else lgate(0b1110, stay, inc_above, allow_neg_out=True)

            if newT[t] != ZERO_L:
                iv_list, pend_t = [], set()
                has_true_stay = (t in bus_iv and comb(p, t) > 0)
                if has_true_stay:
                    const_s, cap_s = comb(p, t), comb(p + 1, t)
                    w_s_t = max(1, (cap_s - 1).bit_length()) if cap_s > 1 else 0
                    iv_list.extend(split_blocks_c(
                        bus_iv[t], w_s_t,
                        lambda off, lo, hi, cs=const_s: [(off + lo, off + min(hi, cs - 1))] if lo <= cs - 1 else [],
                    ))
                has_true_above = ((t + 1) in bus_iv and (t + 1) in incs)
                if has_true_above:
                    const_ab, cap_ab, rem_ab = comb(p, t + 1), comb(p + 1, t + 1), comb(p, t)
                    rem_w_ab = max(1, (rem_ab - 1).bit_length()) if rem_ab > 1 else 0
                    w_ab = max(1, (cap_ab - 1).bit_length()) if cap_ab > 1 else 0
                    shifts_in = {j for tt, j in r4_fold if tt == t + 1 and j < rem_w_ab}
                    shifts_in |= {j for j in pending_shifts.get(t + 1, ()) if j < rem_w_ab}
                    pend_t |= shifts_in
                    hi_cap = ((1 << w_ab) - 1) if pending_shifts.get(t + 1) else (cap_ab - 1)
                    step_r = 1 << rem_w_ab

                    def _shift_blk(off_r, rlo, rhi, cab=const_ab, sr=step_r, sh=shifts_in):
                        ylo, yhi = (rlo - cab) & (sr - 1), (rhi - cab) & (sr - 1)
                        if (rhi - rlo) >= sr or ylo > yhi:
                            return [(off_r, off_r + sr - 1)]
                        res_r = [(off_r + ylo, off_r + yhi)]
                        for sj in sh:
                            res_r.append((
                                off_r + min(sr - 1, ylo + (1 << sj)),
                                off_r + min(sr - 1, yhi + (1 << sj)),
                            ))
                        return res_r

                    def _sub_top(off, lo, hi, cab=const_ab, hcap=hi_cap, rw=rem_w_ab, sfn=_shift_blk):
                        slo, shi = max(lo, cab), min(hi, hcap)
                        if slo > shi:
                            return []
                        return [(off + a_r, off + b_r) for a_r, b_r in split_blocks_c([(slo, shi)], rw, sfn)]

                    iv_list.extend(split_blocks_c(bus_iv[t + 1], w_ab, _sub_top))
                new_bus_iv[t] = merge_iv_c(iv_list)
                new_pend[t] = frozenset(pend_t)
                if has_true_above and not has_true_stay and (t + 1) in r4b_applied and not pending_shifts.get(t + 1):
                    new_msb[t] = r4b_applied[t + 1]

        T = {t: v for t, v in newT.items() if v != ZERO_L}
        bus_iv, r4b_msb_only, pending_shifts = new_bus_iv, new_msb, new_pend
        if not T or p == 0:
            continue
        next_cap = max(comb(p, t) for t in T)
        next_w = max(1, (next_cap - 1).bit_length()) if next_cap > 1 else 0
        s = s[:next_w]
        for t, const, cap_t, inc, carries, w_t, rem_w in new_s_terms:
            ns = list(s)
            for j in range(min(next_w, w_t, rem_w)):
                cy, kb = carries[j]
                if (t, j) in r4_fold:
                    if kb == 0:
                        ns[j] = lgate(0b0110, ns[j], inc)
                    continue
                _hit("rule4_normal_kb1" if kb else "rule4_normal_kb0")
                flip = lgate(0b0100 if kb else 0b1000, inc, cy)
                ns[j] = lgate(0b0110, ns[j], flip)
            s = ns
    return E_lits, H2_lits, H3_lits, lgate


# ----------------------------------------------------------------------------- Query, Answer, Reconstruct circuits
_UNRANK_CACHE = {}


def Q_unrank(K):
    """Exact procedure-defined gate count of build_unrank3(K) reachable from (E, H2, H3)."""
    if K not in _UNRANK_CACHE:
        if K < 6:
            raise ValueError("requires K >= 6")
        c = Circuit()
        width = (comb(K, 3) - 1).bit_length()
        sw = [c.input() for _ in range(width)]
        E_lits, H2_lits, H3_lits, _ = build_unrank3(c, sw, K)
        # All wires referenced by (E_lits, H2_lits[1..K-3], H3_lits[2..K-2])
        roots = [u for u, _ in E_lits if u >= 0]
        roots += [u for u, _ in H2_lits[1:K - 2] if u >= 0]
        roots += [u for u, _ in H3_lits[2:K - 1] if u >= 0]
        g_cnt = c.size(roots)
        total_created = sum(1 for nd in c.nodes if nd[0] != "in")
        assert g_cnt == total_created, (K, g_cnt, total_created)
        _UNRANK_CACHE[K] = g_cnt
    return _UNRANK_CACHE[K]


def D_blk(b):
    """Exact gate count of the enabled 2-level 2^b-output block decoder (b >= 2)."""
    if b < 2:
        raise ValueError("requires b >= 2")
    b_hi = b // 2
    b_lo = b - b_hi
    return (1 << b) + (1 << (b_hi + 1)) + (1 << (b_lo + 1)) - 6


def Q_total(K, b):
    """Exact Query gate count G_Q for all K >= 6, b >= 2."""
    B = 1 << b
    m = K * B
    return Q_unrank(K) + (4 * K - 9) * b + K * D_blk(b) + m


def G_A_exact(K, b):
    """Exact Answer_j gate count for all K >= 6, b >= 2."""
    B = 1 << b
    m = K * B
    n0 = comb(K, 3) * (B ** 3)
    return 4 * n0 + 4 * comb(K - 1, 2) * (B ** 2) - m


def G_R_exact(K, b):
    """Exact Reconstruct gate count for all K >= 6, b >= 2."""
    m = K * (1 << b)
    return 3 * m - 1


def build_query(K, b):
    """Build exact Query circuit for (K, b) (K >= 6, b >= 2)."""
    B = 1 << b
    m = K * B
    n0 = comb(K, 3) * (B ** 3)
    l_idx = (n0 - 1).bit_length()
    c = Circuit()
    idx = [c.input() for _ in range(l_idx)]
    z = [c.input() for _ in range(m)]
    l1 = [(w, 0) for w in idx[0:b]]
    l2 = [(w, 0) for w in idx[b:2 * b]]
    l3 = [(w, 0) for w in idx[2 * b:3 * b]]
    s_H = idx[3 * b:]
    E_lits, H2_lits, H3_lits, lgate = build_unrank3(c, s_H, K)

    d12 = [lgate(0b0110, l1[j], l2[j]) for j in range(b)]
    d13 = [lgate(0b0110, l1[j], l3[j]) for j in range(b)]
    d23 = [lgate(0b0110, l2[j], l3[j]) for j in range(b)]

    b_hi = b // 2
    b_lo = b - b_hi

    def decode_block(E_lit, l_lits):
        hi_vec = [E_lit]
        for bit in reversed(l_lits[b_lo:]):
            nxt = []
            for u in hi_vec:
                nxt.append(lgate(0b1000, u, (bit[0], bit[1] ^ 1)))
                nxt.append(lgate(0b1000, u, bit))
            hi_vec = nxt
        if b_lo == 1:
            lo_vec = [(l_lits[0][0], l_lits[0][1] ^ 1), l_lits[0]]
        else:
            b_top, b_nxt = l_lits[b_lo - 1], l_lits[b_lo - 2]
            lo_vec = [
                lgate(0b1000, (b_top[0], b_top[1] ^ 1), (b_nxt[0], b_nxt[1] ^ 1)),
                lgate(0b1000, (b_top[0], b_top[1] ^ 1), b_nxt),
                lgate(0b1000, b_top, (b_nxt[0], b_nxt[1] ^ 1)),
                lgate(0b1000, b_top, b_nxt),
            ]
            for bit in reversed(l_lits[:b_lo - 2]):
                nxt = []
                for u in lo_vec:
                    nxt.append(lgate(0b1000, u, (bit[0], bit[1] ^ 1)))
                    nxt.append(lgate(0b1000, u, bit))
                lo_vec = nxt
        out = []
        for u in hi_vec:
            for v_lo in lo_vec:
                w_out, neg_out = lgate(0b1000, u, v_lo, allow_neg_out=False)
                assert neg_out == 0
                out.append(w_out)
        return out

    v_wires = []
    for p in range(K):
        if p == 0:
            lp = l1
        elif p == 1:
            lp = [lgate(0b0110, l1[j], lgate(0b1000, H2_lits[1], d12[j])) for j in range(b)]
        elif p == K - 2:
            lp = [lgate(0b0110, l2[j], lgate(0b1000, H3_lits[K - 2], d23[j])) for j in range(b)]
        elif p == K - 1:
            lp = l3
        else:
            lp = [
                lgate(
                    0b0110,
                    l1[j],
                    lgate(0b0110, lgate(0b1000, H2_lits[p], d12[j]), lgate(0b1000, H3_lits[p], d13[j])),
                )
                for j in range(b)
            ]
        v_wires.extend(decode_block(E_lits[p], lp))

    q2_wires = [c.XOR(z[k], v_wires[k]) for k in range(m)]
    return c, idx, z, v_wires, q2_wires


def build_answer(K, b):
    """Build exact shared-tensor-contraction Answer_j circuit for (K, b) (proof.md §4.2)."""
    B = 1 << b
    m = K * B
    n0 = comb(K, 3) * (B ** 3)
    c = Circuit()
    x_wires = [c.input() for _ in range(n0)]
    q_wires = [c.input() for _ in range(m)]

    def x_at(h1, h2, h3, l1, l2, l3):
        r = comb(h3, 3) + comb(h2, 2) + h1
        return x_wires[(r << (3 * b)) | (l3 << (2 * b)) | (l2 << b) | l1]

    def q_at(h, l):
        return q_wires[h * B + l]

    # Stage 1: T[(h1, l1), (h2, l2)] for 0 <= h1 < h2 <= K - 2
    T = {}
    for h1 in range(K - 2):
        for h2 in range(h1 + 1, K - 1):
            for l1 in range(B):
                for l2 in range(B):
                    acc = None
                    for h3 in range(h2 + 1, K):
                        for l3 in range(B):
                            prod = c.AND(x_at(h1, h2, h3, l1, l2, l3), q_at(h3, l3))
                            acc = prod if acc is None else c.XOR(acc, prod)
                    T[(h1, l1, h2, l2)] = acc

    # Stage 2: p[(h1, l1), (h2, l2)] and Delta_top[h3, l3]
    P = {}
    for h1 in range(K - 2):
        for h2 in range(h1 + 1, K - 1):
            for l1 in range(B):
                for l2 in range(B):
                    P[(h1, l1, h2, l2)] = c.AND(q_at(h1, l1), q_at(h2, l2))

    D_top = {}
    for h3 in range(2, K):
        for l3 in range(B):
            acc = None
            for h1 in range(h3 - 1):
                for h2 in range(h1 + 1, h3):
                    for l1 in range(B):
                        for l2 in range(B):
                            prod = c.AND(x_at(h1, h2, h3, l1, l2, l3), P[(h1, l1, h2, l2)])
                            acc = prod if acc is None else c.XOR(acc, prod)
            D_top[(h3, l3)] = acc

    # Stage 3: combine into Delta[h, l]
    out = []
    for h in range(K):
        for l in range(B):
            terms = []
            if h <= K - 3:
                for h2 in range(h + 1, K - 1):
                    for l2 in range(B):
                        terms.append(c.AND(q_at(h2, l2), T[(h, l, h2, l2)]))
            if 1 <= h <= K - 2:
                for h1 in range(h):
                    for l1 in range(B):
                        terms.append(c.AND(q_at(h1, l1), T[(h1, l1, h, l)]))
            if h >= 2:
                terms.append(D_top[(h, l)])
            acc = terms[0]
            for tw in terms[1:]:
                acc = c.XOR(acc, tw)
            out.append(acc)
    return c, x_wires, q_wires, out


def build_reconstruct(m):
    """Build exact Reconstruct circuit (3m - 1 gates, proof.md §4.4)."""
    c = Circuit()
    v = [c.input() for _ in range(m)]
    a1 = [c.input() for _ in range(m)]
    a2 = [c.input() for _ in range(m)]
    acc = None
    for k in range(m):
        d = c.XOR(a1[k], a2[k])
        t = c.AND(v[k], d)
        acc = t if acc is None else c.XOR(acc, t)
    return c, v, a1, a2, [acc]


# ----------------------------------------------------------------------------- bit-sliced verification (§8)
SMALL_K = (6, 7, 8, 9, 10, 11, 12, 13, 14, 15)

PARAMS = [
    (30, 6),    # 10^9
    (32, 7),    # 10^10
    (34, 8),    # 10^11
    (72, 8),    # 10^12
    (78, 9),    # 10^13
    (84, 10),   # 10^14
    (90, 11),   # 10^15
    (97, 12),   # 10^16
    (6591, 7),  # 10^17 (headline, global C optimum)
    (223, 13),  # 10^18
    (240, 14),  # 10^19
    (259, 15),  # 10^20
    (279, 16),  # 10^21
    (300, 17),  # 10^22
    (323, 18),  # 10^23
    (348, 19),  # 10^24
]


def _slice(table, a, b, mk):
    na, nb = (~a) & mk, (~b) & mk
    r = 0
    if table & 1:
        r |= na & nb
    if table & 2:
        r |= na & b
    if table & 4:
        r |= a & nb
    if table & 8:
        r |= a & b
    return r


def check_unrank3_invariant(K):
    """Exhaustively verify (I1)-(I3), unconditional stored msb_only, single-shift contract,
    and exact (E, H2, H3) outputs for all C(K, 3) ranks."""
    cap = comb(K, 3)
    width = (cap - 1).bit_length()
    c = Circuit()
    s_wires = [c.input() for _ in range(width)]
    snaps = []
    E_lits, H2_lits, H3_lits, _ = build_unrank3(c, s_wires, K, _trace_out=snaps)
    mk = (1 << cap) - 1
    val = {ZERO: 0, ONE: mk}
    for bi, w in enumerate(s_wires):
        val[w] = int("".join("1" if (rk >> bi) & 1 else "0" for rk in range(cap - 1, -1, -1)), 2)
    for idx_n, nd in enumerate(c.nodes):
        if nd[0] == "g":
            val[idx_n] = _slice(nd[1], val[nd[2]], val[nd[3]], mk)
        elif nd[0] == "not":
            val[idx_n] = (~val[nd[1]]) & mk

    # Exact (h1, h2, h3) per rank
    triples = [None] * cap
    for h3 in range(2, K):
        for h2 in range(1, h3):
            for h1 in range(0, h2):
                triples[comb(h3, 3) + comb(h2, 2) + h1] = (h1, h2, h3)

    # Check final E, H2, H3 columns
    for p in range(K):
        e_col = val[E_lits[p][0]] ^ (mk if E_lits[p][1] else 0)
        h2_col = val[H2_lits[p][0]] ^ (mk if H2_lits[p][1] else 0)
        h3_col = val[H3_lits[p][0]] ^ (mk if H3_lits[p][1] else 0)
        for rk in range(cap):
            h1, h2, h3 = triples[rk]
            assert ((e_col >> rk) & 1) == (1 if p in (h1, h2, h3) else 0), ("E", K, rk, p)
            assert ((h2_col >> rk) & 1) == (1 if p == h2 else 0), ("H2", K, rk, p)
            assert ((h3_col >> rk) & 1) == (1 if p == h3 else 0), ("H3", K, rk, p)

    # Check step-by-step invariants (I1)-(I3)
    cur_t = [3] * cap
    cur_r = list(range(cap))
    for p, T_snap, s_snap, iv_snap, msb_snap, pend_snap, r5b_snap, w_s in snaps:
        t_cols = {tf: (val[w] ^ (mk if ng else 0)) for tf, (w, ng) in T_snap.items()}
        s_cols = [(val[w] ^ (mk if ng else 0)) for w, ng in s_snap]
        for rk in range(cap):
            ts, rs = cur_t[rk], cur_r[rk]
            for tf, col in t_cols.items():
                got = (col >> rk) & 1
                if tf >= 2 or not r5b_snap:
                    assert got == (1 if ts == tf else 0), ("I1", K, rk, p, tf, ts, got)
                else:
                    if ts == 1:
                        assert got == 1, ("I1-r5b-1", K, rk, p)
                    elif ts == 0:
                        assert got == 0, ("I1-r5b-0", K, rk, p)
                    elif rs < p:
                        assert got == 1, ("I1-r5b-hi", K, rk, p, ts, rs)
            s_bus = sum(((s_cols[bi] >> rk) & 1) << bi for bi in range(w_s))
            assert ts in iv_snap and any(a <= s_bus <= bv for a, bv in iv_snap[ts]), ("I3", K, rk, p)
            if ts >= 1:
                w_ts = min(w_s, max(1, (comb(p + 1, ts) - 1).bit_length()))
                s_lo = s_bus & ((1 << w_ts) - 1)
                if s_lo != rs:
                    diff = s_lo - rs
                    assert diff > 0 and (diff & (diff - 1)) == 0, ("I2-pow2", K, rk, p)
                    j_sh = diff.bit_length() - 1
                    assert j_sh in pend_snap.get(ts, ()), ("I2-pend", K, rk, p)
                    assert rs >= comb(p, ts) and rs < diff, ("I2-contract", K, rk, p)
                if ts in msb_snap:
                    j_m, th_m = msb_snap[ts]
                    if j_m < w_s:
                        assert ((s_bus >> j_m) & 1) == (1 if rs >= th_m else 0), ("I2-msb", K, rk, p)
                c_pt = comb(p, ts)
                if rs >= c_pt:
                    cur_r[rk] = rs - c_pt
                    cur_t[rk] = ts - 1
    return cap * (3 * K + len(snaps))


def branch_coverage_report(small_ks=SMALL_K, target_params=PARAMS):
    per_branch_exh, per_branch_cases = {}, {}
    for K in small_ks:
        bc = {}
        c = Circuit()
        sw = [c.input() for _ in range((comb(K, 3) - 1).bit_length())]
        build_unrank3(c, sw, K, _branch_counts=bc)
        for name, cnt in bc.items():
            per_branch_exh[name] = per_branch_exh.get(name, 0) + cnt
            per_branch_cases.setdefault(name, []).append((K, cnt))
    per_branch_par = {}
    for K, _ in target_params:
        bc = {}
        c = Circuit()
        sw = [c.input() for _ in range((comb(K, 3) - 1).bit_length())]
        build_unrank3(c, sw, K, _branch_counts=bc)
        for name, cnt in bc.items():
            per_branch_par[name] = per_branch_par.get(name, 0) + cnt
    all_names = sorted(set(per_branch_exh) | set(per_branch_par))
    rows = []
    for name in all_names:
        exh = per_branch_exh.get(name, 0)
        par = per_branch_par.get(name, 0)
        assert not (par > 0 and exh == 0), f"Uncovered branch in PARAMS: {name}"
        rows.append({
            "branch": name,
            "exhaustive_firings": exh,
            "params_firings": par,
            "small_cases": per_branch_cases.get(name, []),
        })
    return rows


def small_case_test():
    checked = 0
    branch_coverage_report(SMALL_K, PARAMS)

    # 1. Exhaustive unrank3 invariant + (E, H2, H3) verification for K = 6..15
    for K in SMALL_K:
        checked += check_unrank3_invariant(K)

    # 2. Exhaustive Query functional + exact gate count + zero-NOT + zero-dead verification
    rng = random.Random(20261231)
    for K, b in [(6, 2), (7, 2), (8, 2), (6, 3)]:
        B = 1 << b
        m = K * B
        nH = comb(K, 3)
        n0 = nH * (B ** 3)
        cq, idx, z, v_w, q2_w = build_query(K, b)
        assert sum(1 for nd in cq.nodes if nd[0] == "not") == 0
        created = sum(1 for nd in cq.nodes if nd[0] != "in")
        assert created == cq.size(v_w + q2_w) == Q_total(K, b), (K, b, created, Q_total(K, b))

        triples = [None] * nH
        for h3 in range(2, K):
            for h2 in range(1, h3):
                for h1 in range(0, h2):
                    triples[comb(h3, 3) + comb(h2, 2) + h1] = (h1, h2, h3)

        # Bit-sliced evaluation over all n0 indices (or 4096 indices for (6,3))
        test_idx = list(range(n0)) if n0 <= 4096 else [
            (r << (3 * b)) | rng.randrange(B ** 3) for r in range(nH)
        ] + [rng.randrange(n0) for _ in range(4096 - nH)]
        N = len(test_idx)
        mk = (1 << N) - 1
        z_vals = [rng.getrandbits(m) for _ in range(N)]
        val = {ZERO: 0, ONE: mk}
        for j, w in enumerate(idx):
            val[w] = int("".join("1" if (iv >> j) & 1 else "0" for iv in reversed(test_idx)), 2)
        for j, w in enumerate(z):
            val[w] = int("".join("1" if (zv >> j) & 1 else "0" for zv in reversed(z_vals)), 2)
        for nid, nd in enumerate(cq.nodes):
            if nd[0] == "g":
                val[nid] = _slice(nd[1], val[nd[2]], val[nd[3]], mk)
        for k in range(m):
            want_v = 0
            for pos in range(N - 1, -1, -1):
                iv = test_idx[pos]
                l1v = iv & (B - 1)
                l2v = (iv >> b) & (B - 1)
                l3v = (iv >> (2 * b)) & (B - 1)
                h1, h2, h3 = triples[iv >> (3 * b)]
                bit = 1 if k in (h1 * B + l1v, h2 * B + l2v, h3 * B + l3v) else 0
                want_v = (want_v << 1) | bit
            assert val[v_w[k]] == want_v, ("Query-v", K, b, k)
            assert val[q2_w[k]] == (want_v ^ val[z[k]]), ("Query-q2", K, b, k)
            checked += 2 * N

    # 3. Full End-to-End Protocol (Query + Answer_1 + Answer_2 + Reconstruct) on (6, 2)
    K, b = 6, 2
    B = 1 << b
    m = K * B
    n0 = comb(K, 3) * (B ** 3)
    cq, idx, z, v_w, q2_w = build_query(K, b)
    ca, xw, qw, a_out = build_answer(K, b)
    cr, rv, ra1, ra2, r_out = build_reconstruct(m)
    assert ca.size(a_out) == sum(1 for nd in ca.nodes if nd[0] != "in") == G_A_exact(K, b)
    assert cr.size(r_out) == sum(1 for nd in cr.nodes if nd[0] != "in") == G_R_exact(K, b)
    for _ in range(256):
        x_int = rng.getrandbits(n0)
        i_val = rng.randrange(n0)
        z_int = rng.getrandbits(m)
        q_in = [((i_val >> j) & 1) for j in range(len(idx))] + [((z_int >> j) & 1) for j in range(m)]
        q_out = cq.evaluate(q_in, v_w + q2_w)
        v_bits, q2_bits = q_out[:m], q_out[m:]
        q1_bits = [((z_int >> j) & 1) for j in range(m)]
        x_bits = [((x_int >> j) & 1) for j in range(n0)]
        a1_bits = ca.evaluate(x_bits + q1_bits, a_out)
        a2_bits = ca.evaluate(x_bits + q2_bits, a_out)
        got = cr.evaluate(v_bits + a1_bits + a2_bits, r_out)[0]
        assert got == ((x_int >> i_val) & 1), ("E2E", K, b, i_val)
        checked += 1

    # 4. Deterministic functional check of build_unrank3(K) on headline K = 207 and representative PARAMS
    for K_par in (30, 97, 207, 348):
        cap = comb(K_par, 3)
        width = (cap - 1).bit_length()
        c = Circuit()
        sw = [c.input() for _ in range(width)]
        E_lits, H2_lits, H3_lits, _ = build_unrank3(c, sw, K_par)
        roots = [u for u, _ in E_lits if u >= 0] + [u for u, _ in H2_lits[1:K_par - 2] if u >= 0] + [
            u for u, _ in H3_lits[2:K_par - 1] if u >= 0
        ]
        assert c.size(roots) == Q_unrank(K_par)
        ranks = sorted(set(list(range(32)) + list(range(cap - 32, cap)) + [rng.randrange(cap) for _ in range(192)]))
        N = len(ranks)
        mk = (1 << N) - 1
        val = {ZERO: 0, ONE: mk}
        for bi, w in enumerate(sw):
            val[w] = int("".join("1" if (rk >> bi) & 1 else "0" for rk in reversed(ranks)), 2)
        for nid, nd in enumerate(c.nodes):
            if nd[0] == "g":
                val[nid] = _slice(nd[1], val[nd[2]], val[nd[3]], mk)
        for pos, rk in enumerate(ranks):
            lo, hi = 2, K_par - 1
            while lo < hi:
                mid = (lo + hi + 1) // 2
                if comb(mid, 3) <= rk:
                    lo = mid
                else:
                    hi = mid - 1
            h3 = lo
            rem = rk - comb(h3, 3)
            lo, hi = 1, h3 - 1
            while lo < hi:
                mid = (lo + hi + 1) // 2
                if comb(mid, 2) <= rem:
                    lo = mid
                else:
                    hi = mid - 1
            h2 = lo
            h1 = rem - comb(h2, 2)
            for p in range(K_par):
                ev = ((val[E_lits[p][0]] >> pos) & 1) ^ E_lits[p][1]
                h2v = ((val[H2_lits[p][0]] >> pos) & 1) ^ H2_lits[p][1]
                h3v = ((val[H3_lits[p][0]] >> pos) & 1) ^ H3_lits[p][1]
                assert ev == (1 if p in (h1, h2, h3) else 0), ("par-E", K_par, rk, p)
                assert h2v == (1 if p == h2 else 0), ("par-H2", K_par, rk, p)
                assert h3v == (1 if p == h3 else 0), ("par-H3", K_par, rk, p)
            checked += 3 * K_par

    return checked


# ----------------------------------------------------------------------------- the cost theorem (§0, §5)
def point(K, b, w=W):
    if K < 6 or b < 2:
        raise ValueError("requires K >= 6 and b >= 2")
    B = 1 << b
    m = K * B
    n0 = comb(K, 3) * (B ** 3)
    R = (n0 + w - 1) // w
    GA = G_A_exact(K, b)
    s_rec = dict(
        S=n0,
        R=R,
        B=R,
        U=n0,
        GA=GA,
        GP=0,
        Cq=m,
        Ca=m,
    )
    return dict(
        family="woodruff-yekhanin",
        variant="wy-d3-block-partitioned-verbatim-4KiB",
        params=dict(K=K, b=b),
        source_stated=True,
        n0=n0,
        servers=[s_rec, dict(s_rec)],
        GQ=Q_total(K, b),
        GR=G_R_exact(K, b),
        kc="perfect",
        kp="perfect",
    )


def native_points(grid_sizes=None, cap=None, w=W):
    return [point(K, b, w) for K, b in PARAMS]


def _yukon_entrypoint():
    raw = sys.stdin.read().strip()
    if not raw:
        for p in native_points():
            s1 = p["servers"][0]
            print(
                p["params"],
                f"n0={p['n0']:,}",
                f"W={W * s1['R'] + s1['GA']:,}",
                f"C={s1['Cq'] + s1['Ca']:,}",
                f"L={p['GQ'] + p['GR']:,}",
            )
        return
    req = json.loads(raw)
    mode = req.get("mode")
    if mode == "small_case_test":
        checked = small_case_test()
        rows = branch_coverage_report(SMALL_K, PARAMS)
        out = {
            "mode": "small_case_test",
            "passed": True,
            "checked": checked,
            "branches_covered": all(r["exhaustive_firings"] > 0 for r in rows if r["params_firings"] > 0),
            "branch_coverage": rows,
        }
        print(json.dumps(out))
    elif mode == "size":
        k = int(req["k"])
        pts = native_points()
        out = []
        for p in pts:
            s1, s2 = p["servers"][0], p["servers"][1]
            out.append({
                "id": f"K{p['params']['K']}b{p['params']['b']}",
                "n0": str(p["n0"]),
                "s1": [str(s1[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "s2": [str(s2[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "gq": str(p["GQ"]),
                "gr": str(p["GR"]),
                "kc": "p" if p["kc"] == "perfect" else str(p["kc"]),
                "kp": "p" if p["kp"] == "perfect" else str(p["kp"]),
            })
        print(json.dumps({"mode": "size", "k": k, "n": str(10 ** k), "pts": out}))
    else:
        raise SystemExit(f"unknown mode: {mode!r}")


if __name__ == "__main__":
    _yukon_entrypoint()
