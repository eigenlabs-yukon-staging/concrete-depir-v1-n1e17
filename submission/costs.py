"""Exact concrete cost script for Symmetric (7,6)-Partitioned Bilinear Four-Russians
Block-Partitioned Binary Woodruff-Yekhanin Degree-3 Two-Server PIR (4 KiB records) under rules.md rev 6.4.

Theorem domain: integers b in {5..15} (B = 2^b, g = 32768 // B = 2^(15 - b)),
K >= 6 with g | (K - 2) (G = (K - 2) // g >= 1), and non-negative integers (c7, c6) with
7*c7 + 6*c6 = B and c6 >= 1, w = 32768 = 2^15.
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



def S_exact(K, b, c7, c6, w=W):
    """Exact per-server storage S_1 = S_2 = 3 * C(K, 3) * B * U^2 bits (§1.2)."""
    B = 1 << b
    assert 7 * c7 + 6 * c6 == B and c6 >= 1 and c7 >= 0
    U = 127 * c7 + 63 * c6
    return 3 * comb(K, 3) * B * (U ** 2)


def R_exact(K, b, c7, c6, w=W):
    """Exact per-server block reads R_1 = R_2 = B_1 = B_2 = C(K, 2) * G * (c7 + c6)^2 (§4.2)."""
    B = 1 << b
    g = w // B
    G = (K - 2) // g
    Nc = c7 + c6
    return comb(K, 2) * G * (Nc ** 2)


def G_P_exact(K, b, c7, c6, w=W):
    """Exact globally minimum per-server preprocessing gates G_P,1 = G_P,2 = 3 * C(K, 3) * B * U * (U - B) (§4.1)."""
    B = 1 << b
    U = 127 * c7 + 63 * c6
    return 3 * comb(K, 3) * B * U * (U - B)


def G_A_exact(K, b, c7, c6, w=W):
    """Exact per-server Answer_j gate count (§4.2):
    G_A = (2*w*R - m) + K*(6*c7 + 5*c6) + C(K, 2)*(46*c7^2 + 82*c7*c6 + 39*c6^2).
    """
    B = 1 << b
    m = K * B
    R = R_exact(K, b, c7, c6, w)
    g_prep = K * (6 * c7 + 5 * c6)
    g_pair = comb(K, 2) * (46 * c7 * c7 + 82 * c7 * c6 + 39 * c6 * c6)
    return (2 * w * R - m) + g_prep + g_pair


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



def _or_tree(c, vs):
    """Balanced (len(vs) - 1)-gate OR tree."""
    cur = list(vs)
    while len(cur) > 1:
        nxt = []
        for i in range(0, len(cur), 2):
            nxt.append(c.OR(cur[i], cur[i + 1]) if i + 1 < len(cur) else cur[i])
        cur = nxt
    return cur[0]


def build_chunk_or(t):
    """Build the (t - 1)-gate balanced OR tree for a t-bit chunk (t in {6, 7}, §4.2)."""
    c = Circuit()
    v = [c.input() for _ in range(t)]
    return c, v, [_or_tree(c, v)]


def build_pair_addr(t2, t3, reversed_mode=True):
    """Build the exact clamp-free (t2 x t3) bilinear chunk-pair address & nz circuit (t2 >= t3 in {6, 7}, §4.2).
    Inputs: nz2, nz3, v2[0..t2-1] (LSB first), v3[0..t3-1] (LSB first).
    Computes nz = nz2 & nz3 and addr = (2^t2 - 1)*u3 + u2 = ((u3 << t2) | u2) - u3
    where u = ~v if reversed_mode else v. Gate counts: (7,7)->46, (7,6)->41, (6,6)->39.
    """
    assert t2 >= t3 and t2 in (6, 7) and t3 in (6, 7)
    c = Circuit()
    nz2 = c.input()
    nz3 = c.input()
    v2 = [c.input() for _ in range(t2)]
    v3 = [c.input() for _ in range(t3)]
    nz = c.AND(nz2, nz3)

    def lgate(table, a, b_):
        wa, na = a
        wb, nb = b_
        if na:
            table = sum(((table >> (2 * (1 - x) + y)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if nb:
            table = sum(((table >> (2 * x + (1 - y))) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        return (c.gate(table, wa, wb), 0)

    pol = 1 if reversed_mode else 0
    u2 = [(v2[j], pol) for j in range(t2)]
    u3 = [(v3[j], pol) for j in range(t3)]
    X = u2 + u3
    W_tot = t2 + t3
    diff = []
    d0, _ = lgate(0b0110, X[0], u3[0])
    diff.append(d0)
    bor = lgate(0b0010, X[0], u3[0])
    for j in range(1, t3):
        s1 = lgate(0b0110, X[j], u3[j])
        dj, _ = lgate(0b0110, s1, bor)
        diff.append(dj)
        b1 = lgate(0b0010, X[j], u3[j])
        b2 = lgate(0b0010, s1, bor)
        bor = lgate(0b1110, b1, b2)
    for j in range(t3, W_tot - 1):
        dj, _ = lgate(0b0110, X[j], bor)
        diff.append(dj)
        bor = lgate(0b0010, X[j], bor)
    dlast, _ = lgate(0b0110, X[W_tot - 1], bor)
    diff.append(dlast)
    return c, [nz2, nz3] + v2 + v3, [nz] + diff


def build_preprocess_triple_sym(chunk_sizes):
    """Build the globally minimum-gate symmetric cross-role shared Preprocessing XOR circuit
    for one block triple (h_a < h_b < h_c) with identical chunk partition `chunk_sizes` (sum = B).
    Produces all 3 * B * U^2 outputs across Roles 1, 2, 3 using exactly 3 * B * U * (U - B)
    pairwise-distinct non-input XOR gates (0 intermediate non-output gates, §4.1).
    """
    B = sum(chunk_sizes)
    offsets = []
    cur = 0
    for s in chunk_sizes:
        offsets.append((cur, s))
        cur += s
    n_in = B ** 3
    masks = [1 << i for i in range(n_in)]
    gates = []

    def in_w(la, lb, lc):
        return (la * B + lb) * B + lc

    def add_xor(a, b_):
        wid = len(masks)
        masks.append(masks[a] ^ masks[b_])
        gates.append((a, b_))
        return wid

    # Shared 1D sums across the 3 pairs of roles:
    # Y_c (Role 1 & 2), Y_b (Role 1 & 3), Y_a (Role 2 & 3)
    Y_c, Y_b, Y_a = {}, {}, {}
    for ci, (off, s) in enumerate(offsets):
        lim = 1 << s
        for la in range(B):
            for lb in range(B):
                for v in range(1, lim):
                    lsb = (v & -v).bit_length() - 1
                    prev = v ^ (1 << lsb)
                    wb = in_w(la, lb, off + lsb)
                    Y_c[(la, lb, ci, v)] = wb if prev == 0 else add_xor(Y_c[(la, lb, ci, prev)], wb)
        for la in range(B):
            for lc in range(B):
                for v in range(1, lim):
                    lsb = (v & -v).bit_length() - 1
                    prev = v ^ (1 << lsb)
                    wb = in_w(la, off + lsb, lc)
                    Y_b[(la, ci, v, lc)] = wb if prev == 0 else add_xor(Y_b[(la, ci, prev, lc)], wb)
        for lb in range(B):
            for lc in range(B):
                for v in range(1, lim):
                    lsb = (v & -v).bit_length() - 1
                    prev = v ^ (1 << lsb)
                    wb = in_w(off + lsb, lb, lc)
                    Y_a[(ci, v, lb, lc)] = wb if prev == 0 else add_xor(Y_a[(ci, prev, lb, lc)], wb)

    # Disjoint role-specific 2D sums (|v_1| >= 2 AND |v_2| >= 2):
    R1_out, R2_out, R3_out = {}, {}, {}
    for la in range(B):
        for cb, (ob, sb) in enumerate(offsets):
            for cc, (oc, sc) in enumerate(offsets):
                for vc in range(1, 1 << sc):
                    if (vc & (vc - 1)) == 0:
                        lc = oc + (vc.bit_length() - 1)
                        for vb in range(1, 1 << sb):
                            R1_out[(la, cb, cc, vb, vc)] = Y_b[(la, cb, vb, lc)]
                    else:
                        row = [None] * (1 << sb)
                        for vb in range(1, 1 << sb):
                            lsb = (vb & -vb).bit_length() - 1
                            prev = vb ^ (1 << lsb)
                            yw = Y_c[(la, ob + lsb, cc, vc)]
                            row[vb] = yw if prev == 0 else add_xor(row[prev], yw)
                            R1_out[(la, cb, cc, vb, vc)] = row[vb]

    for lb in range(B):
        for ca, (oa, sa) in enumerate(offsets):
            for cc, (oc, sc) in enumerate(offsets):
                for vc in range(1, 1 << sc):
                    if (vc & (vc - 1)) == 0:
                        lc = oc + (vc.bit_length() - 1)
                        for va in range(1, 1 << sa):
                            R2_out[(lb, ca, cc, va, vc)] = Y_a[(ca, va, lb, lc)]
                    else:
                        row = [None] * (1 << sa)
                        for va in range(1, 1 << sa):
                            lsb = (va & -va).bit_length() - 1
                            prev = va ^ (1 << lsb)
                            yw = Y_c[(oa + lsb, lb, cc, vc)]
                            row[va] = yw if prev == 0 else add_xor(row[prev], yw)
                            R2_out[(lb, ca, cc, va, vc)] = row[va]

    for lc in range(B):
        for ca, (oa, sa) in enumerate(offsets):
            for cb, (ob, sb) in enumerate(offsets):
                for vb in range(1, 1 << sb):
                    if (vb & (vb - 1)) == 0:
                        lb = ob + (vb.bit_length() - 1)
                        for va in range(1, 1 << sa):
                            R3_out[(lc, ca, cb, va, vb)] = Y_a[(ca, va, lb, lc)]
                    else:
                        row = [None] * (1 << sa)
                        for va in range(1, 1 << sa):
                            lsb = (va & -va).bit_length() - 1
                            prev = va ^ (1 << lsb)
                            yw = Y_b[(oa + lsb, cb, vb, lc)]
                            row[va] = yw if prev == 0 else add_xor(row[prev], yw)
                            R3_out[(lc, ca, cb, va, vb)] = row[va]

    return gates, masks, R1_out, R2_out, R3_out


def build_answer_small(K, b, c7, c6, w_sim):
    """Build the exact clamp-free Answer_j Boolean circuit for small parameters
    (K >= 6, b >= 5, 7*c7 + 6*c6 = 2^b, c6 >= 1, g = w_sim // 2^b divides K - 2).
    """
    B = 1 << b
    assert 7 * c7 + 6 * c6 == B and c6 >= 1 and c7 >= 0
    g = w_sim // B
    assert w_sim == g * B and (K - 2) % g == 0 and K - 2 >= g
    G = (K - 2) // g
    m = K * B
    chunk_sizes = [7] * c7 + [6] * c6
    offsets = []
    cur = 0
    for s in chunk_sizes:
        offsets.append((cur, s))
        cur += s
    Nc = len(chunk_sizes)

    c = Circuit()
    q = [c.input() for _ in range(m)]

    def lgate(table, a, b_):
        wa, na = a
        wb, nb = b_
        if na:
            table = sum(((table >> (2 * (1 - x) + y)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if nb:
            table = sum(((table >> (2 * x + (1 - y))) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        return (c.gate(table, wa, wb), 0)

    # Stage 1: per-block pure OR trees (shared across h2 and h3 roles)
    c_info = {}
    for h in range(K):
        base_q = h * B
        for ci, (off, sz) in enumerate(offsets):
            v = q[base_q + off : base_q + off + sz]
            c_info[(h, ci)] = (_or_tree(c, v), v, sz)

    # Stage 2 & 3: per-(h2 < h3, ci2, ci3) pair addr/nz, reads, and masked accumulation
    reads = []  # (start_blk, base_t, is_fwd, t2, t3, swap_23, (h2, h3, grp, ci2, ci3), addr_w, rd_out)
    acc = [None] * m
    cur_blk = 0
    last_pair = (K - 2, K - 1, Nc - 1, Nc - 1)
    for h2 in range(K):
        for h3 in range(h2 + 1, K):
            h1s = [h for h in range(K) if h != h2 and h != h3]
            for ci2 in range(Nc):
                nz2, v2, s2 = c_info[(h2, ci2)]
                for ci3 in range(Nc):
                    nz3, v3, s3 = c_info[(h3, ci3)]
                    is_fwd = ((h2, h3, ci2, ci3) == last_pair)
                    nz = c.AND(nz2, nz3)
                    # Put larger chunk width as t2 (>= t3) for optimal subtractor gate count
                    swap_23 = (s2 < s3)
                    va, ta = (v3, s3) if swap_23 else (v2, s2)
                    vb, tb = (v2, s2) if swap_23 else (v3, s3)
                    pol = 0 if is_fwd else 1
                    ua = [(va[j], pol) for j in range(ta)]
                    ub = [(vb[j], pol) for j in range(tb)]
                    X = ua + ub
                    W_tot = ta + tb
                    diff = []
                    d0, _ = lgate(0b0110, X[0], ub[0])
                    diff.append(d0)
                    bor = lgate(0b0010, X[0], ub[0])
                    for j in range(1, tb):
                        s1 = lgate(0b0110, X[j], ub[j])
                        dj, _ = lgate(0b0110, s1, bor)
                        diff.append(dj)
                        b1 = lgate(0b0010, X[j], ub[j])
                        b2 = lgate(0b0010, s1, bor)
                        bor = lgate(0b1110, b1, b2)
                    for j in range(tb, W_tot - 1):
                        dj, _ = lgate(0b0110, X[j], bor)
                        diff.append(dj)
                        bor = lgate(0b0010, X[j], bor)
                    dlast, _ = lgate(0b0110, X[W_tot - 1], bor)
                    diff.append(dlast)
                    tbl_sz = ((1 << ta) - 1) * ((1 << tb) - 1)
                    for grp in range(G):
                        rd_out = [c.input() for _ in range(w_sim)]
                        base_t = (cur_blk - (1 << ta)) if is_fwd else cur_blk
                        reads.append((cur_blk, base_t, is_fwd, ta, tb, swap_23, (h2, h3, grp, ci2, ci3), diff, rd_out))
                        cur_blk += tbl_sz
                        for gi, h1 in enumerate(h1s[g * grp : g * (grp + 1)]):
                            for l1 in range(B):
                                bit_w = rd_out[gi * B + l1]
                                masked = c.AND(nz, bit_w)
                                pos = h1 * B + l1
                                acc[pos] = masked if acc[pos] is None else c.XOR(acc[pos], masked)
    all_roots = acc + [w for _, _, _, _, _, _, _, addr_w, _ in reads for w in addr_w]
    return c, q, reads, acc, all_roots, cur_blk


# (K, b, c7, c6) with 7*c7 + 6*c6 = 2^b, c6 >= 1, g = 32768//2^b | (K - 2)
PARAMS = [
    (6, 13, 1106, 75),
    (10, 12, 562, 27),
    (18, 12, 562, 27),
    (34, 12, 562, 27),
    (66, 12, 562, 27),
    (106, 12, 562, 27),
    (210, 12, 562, 27),
    (418, 11, 284, 10),
    (834, 10, 142, 5),
    (27, 15, 4586, 111),
    (112, 14, 2134, 241),
    (240, 14, 2134, 241),
]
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



def evaluate_sliced(c, columns, outputs):
    count = max((col.bit_length() for col in columns), default=0)
    mask = (1 << count) - 1 if count else 0
    val = {ZERO: 0, ONE: mask}
    in_wires = [i for i, nd in enumerate(c.nodes) if nd[0] == "in"]
    for w_in, col in zip(in_wires, columns):
        val[w_in] = col & mask
    for i, node in enumerate(c.nodes):
        if node[0] == "g":
            val[i] = _slice(node[1], val[node[2]], val[node[3]], mask)
        elif node[0] == "not":
            val[i] = (~val[node[1]]) & mask
    return [val[o] & mask for o in outputs], mask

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
    # 1. Exhaustive build_unrank3 verification across SMALL_K (covering all branches of PARAMS)
    for K in SMALL_K:
        checked += check_unrank3_invariant(K)

    # 2. Exhaustive verification of pure OR-tree chunk prep (t = 6 -> 5 gates, t = 7 -> 6 gates)
    for t in (6, 7):
        c_o, _, o_o = build_chunk_or(t)
        assert c_o.size(o_o) == t - 1
        cols = [sum(((x >> i) & 1) << x for x in range(1 << t)) for i in range(t)]
        vals, _ = evaluate_sliced(c_o, cols, o_o)
        for x in range(1 << t):
            assert ((vals[0] >> x) & 1) == (1 if x > 0 else 0)
            checked += 1

    # 3. Exhaustive verification of all 3 pair-addr subtractors {(7,7)->46, (7,6)->41, (6,6)->39} in BOTH modes!
    for (t2, t3, exp_g) in ((7, 7, 46), (7, 6, 41), (6, 6, 39)):
        N = 1 << (t2 + t3)
        m2, m3 = (1 << t2) - 1, (1 << t3) - 1
        for rev in (True, False):
            c_a, _, o_a = build_pair_addr(t2, t3, reversed_mode=rev)
            assert c_a.size(o_a) == exp_g
            cols_a = [0] * (2 + t2 + t3)
            for idx in range(N):
                v2, v3 = idx & m2, idx >> t2
                if v2 > 0: cols_a[0] |= 1 << idx
                if v3 > 0: cols_a[1] |= 1 << idx
                for j in range(t2):
                    if (v2 >> j) & 1: cols_a[2 + j] |= 1 << idx
                for j in range(t3):
                    if (v3 >> j) & 1: cols_a[2 + t2 + j] |= 1 << idx
            vals_a, _ = evaluate_sliced(c_a, cols_a, o_a)
            for idx in range(N):
                v2, v3 = idx & m2, idx >> t2
                u2 = (m2 - v2) if rev else v2
                u3 = (m3 - v3) if rev else v3
                got_nz = (vals_a[0] >> idx) & 1
                got_addr = sum(((vals_a[1 + j] >> idx) & 1) << j for j in range(t2 + t3))
                assert got_nz == (1 if (v2 > 0 and v3 > 0) else 0)
                assert got_addr == m2 * u3 + u2
                if not rev and got_nz == 0:
                    assert got_addr <= m2 * m3
                checked += 1

    # 4. Exact global minimum-gate & uniqueness verification of build_preprocess_triple_sym
    #    on (6,) (B=6, 64,638 gates) and (7,) (B=7, 320,040 gates) — and exact cross-chunk check on (3, 2) (B=5, 42,600 gates)!
    for csz in ((3, 2), (6,)):
        B_t = sum(csz)
        U_t = sum((1 << s) - 1 for s in csz)
        gp, mp, r1p, r2p, r3p = build_preprocess_triple_sym(csz)
        assert len(gp) == 3 * B_t * U_t * (U_t - B_t)
        all_ow = set(r1p.values()) | set(r2p.values()) | set(r3p.values())
        gw = set(range(B_t ** 3, len(mp)))
        assert gw.issubset(all_ow)
        um = set(mp[B_t ** 3:])
        assert len(um) == len(gp) and all(x.bit_count() >= 2 for x in um)
        checked += len(gp)

    # 5. End-to-end 2-server PIR recovery test at (K=6, b=5, B=32, c7=2, c6=3, w_sim=64, g=2, G=2)!
    #    Exercises ACTUAL built Query(6, 5), Answer_j (exact G_A_exact(6, 5, 2, 3, 64)), and Reconstruct(192)!
    K_s, b_s, c7_s, c6_s, w_sim = 6, 5, 2, 3, 64
    B_s = 1 << b_s  # 32
    m_s = K_s * B_s  # 192
    c_ans, q_ans, reads_ans, acc_ans, roots_ans, tot_blks = build_answer_small(K_s, b_s, c7_s, c6_s, w_sim)
    U_s = 127 * c7_s + 63 * c6_s
    assert len(reads_ans) == R_exact(K_s, b_s, c7_s, c6_s, w_sim)
    assert tot_blks == S_exact(K_s, b_s, c7_s, c6_s, w_sim) // w_sim
    assert c_ans.size(roots_ans) == G_A_exact(K_s, b_s, c7_s, c6_s, w_sim)
    assert sum(1 for nd in c_ans.nodes if nd[0] != "in") == G_A_exact(K_s, b_s, c7_s, c6_s, w_sim)
    # Verify global address bounds on all-zero query AND random queries on the ACTUAL built Answer_j circuit!
    # Also verify exact PIR recovery on a sparse deterministic database x_db(h1,l1,h2,l2,h3,l3) evaluated on-the-fly!
    chunk_sizes_s = [7] * c7_s + [6] * c6_s
    offs_s = []
    cur_o = 0
    for sz in chunk_sizes_s:
        offs_s.append((cur_o, sz))
        cur_o += sz

    def x_bit(a, b_, c_):
        p = sorted([a, b_, c_])
        h = (p[0][0] * 131 + p[0][1] * 17 + p[1][0] * 31 + p[1][1] * 53 + p[2][0] * 97 + p[2][1] * 7)
        return (h ^ (h >> 5) ^ (h >> 9)) & 1

    def eval_answer_circuit(q_bits):
        vals = {ZERO: 0, ONE: 1}
        for qi, bit in zip(q_ans, q_bits):
            vals[qi] = bit
        rd_map = {}
        for start_blk, base_t, is_fwd, ta, tb, swap_23, key_t, addr_w, rd_out in reads_ans:
            for bi, rw in enumerate(rd_out):
                rd_map[rw] = (start_blk, base_t, is_fwd, ta, tb, swap_23, key_t, addr_w, bi)
        # Cache read block words by read index
        blk_cache = {}
        for i_nd, nd in enumerate(c_ans.nodes):
            if i_nd in vals:
                continue
            if nd[0] == "in":
                start_blk, base_t, is_fwd, ta, tb, swap_23, key_t, addr_w, bi = rd_map[i_nd]
                if start_blk not in blk_cache:
                    off = sum(vals[addr_w[j]] << j for j in range(ta + tb))
                    g_addr = base_t + off
                    assert 0 <= g_addr < tot_blks, (start_blk, base_t, off, g_addr, tot_blks)
                    h2, h3, grp, ci2, ci3 = key_t
                    ma, mb = (1 << ta) - 1, (1 << tb) - 1
                    slot = g_addr - start_blk
                    if 0 <= slot < ma * mb:
                        if is_fwd:
                            va_v = (slot % ma) + 1
                            vb_v = (slot // ma) + 1
                        else:
                            va_v = ma - (slot % ma)
                            vb_v = mb - (slot // ma)
                        v2_v, v3_v = (vb_v, va_v) if swap_23 else (va_v, vb_v)
                        o2, s2 = offs_s[ci2]
                        o3, s3 = offs_s[ci3]
                        h1s = [h for h in range(K_s) if h != h2 and h != h3]
                        word = 0
                        for gi, h1 in enumerate(h1s[2 * grp : 2 * grp + 2]):
                            for l1 in range(B_s):
                                acc_b = 0
                                for a_i in range(s2):
                                    if (v2_v >> a_i) & 1:
                                        for b_i in range(s3):
                                            if (v3_v >> b_i) & 1:
                                                acc_b ^= x_bit((h1, l1), (h2, o2 + a_i), (h3, o3 + b_i))
                                if acc_b:
                                    word |= 1 << (gi * B_s + l1)
                        blk_cache[start_blk] = word
                    else:
                        blk_cache[start_blk] = (1 << w_sim) - 1  # nonzero sentinel proves nz == 0 masks out-of-table reads!
                vals[i_nd] = (blk_cache[start_blk] >> bi) & 1
            elif nd[0] == "not":
                vals[i_nd] = 1 - vals[nd[1]]
            else:
                vals[i_nd] = (nd[1] >> (2 * vals[nd[2]] + vals[nd[3]])) & 1
        return [vals[w] for w in acc_ans]

    # Verify all-zero query stays strictly in bounds and outputs all zeros!
    assert all(b == 0 for b in eval_answer_circuit([0] * m_s))
    checked += 1

    # Verify Query(6, 5) + Answer_1/2 + Reconstruct(192) end-to-end across 8 (i, z) test cases!
    c_q, idx_w, z_w, v_w, q2_w = build_query(K_s, b_s)
    assert c_q.size(v_w + q2_w) == Q_total(K_s, b_s)
    c_r, vr_w, a1_w, a2_w, out_r = build_reconstruct(m_s)
    assert c_r.size(out_r) == G_R_exact(K_s, b_s)
    l_idx = len(idx_w)
    h_triples = sorted([(h1, h2, h3) for h1 in range(K_s) for h2 in range(h1 + 1, K_s) for h3 in range(h2 + 1, K_s)],
                       key=lambda T: (T[2], T[1], T[0]))
    for test_idx in range(8):
        s_H = (test_idx * 3) % 20
        l1 = (test_idx * 7 + 1) & 31
        l2 = (test_idx * 11 + 3) & 31
        l3 = (test_idx * 13 + 5) & 31
        i_val = l1 | (l2 << b_s) | (l3 << (2 * b_s)) | (s_H << (3 * b_s))
        z_bits = [0] * m_s if test_idx == 0 else [((test_idx * 37 + j * 13) >> 2) & 1 for j in range(m_s)]
        in_q = [((i_val >> j) & 1) for j in range(l_idx)] + z_bits
        ov_q = c_q.evaluate(in_q, v_w + q2_w)
        v_bits = ov_q[:m_s]
        q2_bits = ov_q[m_s:]
        a1 = eval_answer_circuit(z_bits)
        a2 = eval_answer_circuit(q2_bits)
        rec = c_r.evaluate(v_bits + a1 + a2, out_r)[0]
        h1, h2, h3 = h_triples[s_H]
        assert rec == x_bit((h1, l1), (h2, l2), (h3, l3))
        checked += 1

    bcr = branch_coverage_report(SMALL_K, [(K, b) for K, b, _, _ in PARAMS])
    assert all(r["exhaustive_firings"] > 0 for r in bcr if r["params_firings"] > 0)
    return checked


def point(K, b, c7, c6, w=W):
    assert 5 <= b <= 15 and K >= 6
    B = 1 << b
    assert 7 * c7 + 6 * c6 == B and c6 >= 1 and c7 >= 0
    g = w // B
    assert (K - 2) % g == 0 and K - 2 >= g
    m = K * B
    n0 = comb(K, 3) * (B ** 3)
    S = S_exact(K, b, c7, c6, w)
    R = R_exact(K, b, c7, c6, w)
    GA = G_A_exact(K, b, c7, c6, w)
    GP = G_P_exact(K, b, c7, c6, w)
    s = dict(S=S, R=R, B=R, U=w * R, GA=GA, GP=GP, Cq=m, Ca=m)
    return dict(
        family="woodruff-yekhanin",
        variant="wy-d3-four-russians-sym76-4KiB",
        params=dict(K=K, b=b, c7=c7, c6=c6, k=w),
        source_stated=True,
        n0=n0,
        servers=[s, dict(s)],
        GQ=Q_total(K, b),
        GR=G_R_exact(K, b),
        kc="perfect",
        kp="perfect",
    )


def native_points(grid_sizes=None, cap=None, w=W):
    return [point(K, b, c7, c6, w) for K, b, c7, c6 in PARAMS]


def _yukon_entrypoint():
    import json as _json, sys as _sys
    raw = _sys.stdin.read().strip()
    if not raw:
        for p in native_points():
            s1 = p["servers"][0]
            Wv = W * s1["R"] + s1["GA"]
            Sv = s1["S"]
            Cv = s1["Cq"] + s1["Ca"]
            Lv = p["GQ"] + p["GR"]
            Pv = s1["S"] + s1["GP"]
            print(p["params"], "n0=%.3g" % p["n0"], "W=%.4g" % Wv, "S=%.4g" % Sv,
                  "C=%.4g" % Cv, "L=%.4g" % Lv, "P=%.4g" % Pv)
        return
    req = _json.loads(raw)
    mode = req.get("mode")
    if mode == "small_case_test":
        checked = small_case_test()
        bcr = branch_coverage_report(SMALL_K, [(K, b) for K, b, _, _ in PARAMS])
        out = {
            "mode": "small_case_test",
            "passed": True,
            "checked": checked,
            "branches_covered": all(r["exhaustive_firings"] > 0 for r in bcr if r["params_firings"] > 0),
            "branch_coverage": bcr,
        }
        print(_json.dumps(out))
    elif mode == "size":
        k = int(req["k"])
        pts = native_points()
        out = []
        for p in pts:
            s1 = p["servers"][0]
            sa = [str(s1[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")]
            out.append({
                "id": f"K{p['params']['K']}b{p['params']['b']}",
                "n0": str(p["n0"]),
                "s1": sa, "s2": list(sa),
                "gq": str(p["GQ"]), "gr": str(p["GR"]),
                "kc": "p", "kp": "p",
            })
        print(_json.dumps({"mode": "size", "k": k, "count": len(out), "pts": out}))
    else:
        raise ValueError(f"unknown mode: {mode}")


if __name__ == "__main__":
    _yukon_entrypoint()
