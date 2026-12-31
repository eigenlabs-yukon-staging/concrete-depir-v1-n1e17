"""Exact concrete cost script for Weight-Trimmed Even-Degree Half-Storage Euler FD two-server PIR
with 3-Chunk Adaptive Table Ranking & Native Shared-Index DS2 Composition (rules.md rev 6.4).
"""
import gc
import bisect
import struct
import hashlib
from itertools import combinations
from math import comb

W = 32768
ZERO, ONE = -1, -2


def V(m, r):
    return sum(comb(m, s) for s in range(r + 1)) if r >= 0 else 0


def T_cnt(p, c):
    """Number of p-bit binary vectors of Hamming weight >= c."""
    if c <= 0:
        return 1 << p
    if c > p:
        return 0
    return sum(comb(p, j) for j in range(c, p + 1))


def canonical_counts_split(L, r):
    """Return (C_sing, C_pair): counts of singleton (L - |F| > r) and paired (L - |F| <= r)
    canonical masks F in {0,1}^L (|F| <= r) under complementation (L odd).
    """
    sing = sum(comb(L, t) for t in range(min(L, r) + 1) if L - t > r)
    pair = sum(comb(L - 1, t) for t in range(min(L, r) + 1) if L - t <= r)
    return sing, pair


def exact_ind2_sets(M3, M2, M1, K):
    """Exact sets of IDX_2 eq/ge indicator indices read by Layer A (proof.md §4.2.1):
    - (eq_dir, ge_dir): read for every canonical mask F_c (direct fl = 0 access);
    - (eq_both, ge_both): read for paired canonical masks F_c with M2 - |F_c| <= r (both fl = 0 and fl = 1).
    Every stored indicator bit has >= 1 consuming gate in Layer A (0 unused bits).
    """
    eq_dir = set(range(max(0, K - (M1 - 1) - M3), min(M2, K - 1) + 1))
    if K - M3 <= M2 <= K:
        eq_dir.add(M2)
    ge_dir = set(range(max(2, K - M3), min(M2 - 1, K) + 1))
    eq_comp = {M2 - a for a in eq_dir}
    ge_comp = {M2 - t + 1 for t in ge_dir}
    return sorted(eq_dir), sorted(ge_dir), sorted(eq_dir | eq_comp), sorted(ge_dir | ge_comp)


def Z(m, D):
    """Gates of the full subset zeta transform from the degree-D layer."""
    return sum(comb(m - p - 1, t - 1) * (2 ** p - V(p, D - t))
               for p in range(m) for t in range(1, min(D, m - p) + 1))


def Z_even(m, D):
    """Gates of the even-weight-output subset zeta transform (dead gates pruned, §4.1)."""
    dead = sum(
        comb(p, a)
        for p in range(m - D, m)
        for a in range(D - (m - p) + 1, p + 1)
        if (a + (m - p)) % 2 == 1
    )
    return Z(m, D) - dead


# ----------------------------------------------------------------------------- gate-level circuit builder
class Circuit:
    def __init__(self):
        self.nodes = []
        self.memo = {}
        self.inputs = []

    def input(self):
        self.nodes.append(("in",))
        idx = len(self.nodes) - 1
        self.inputs.append(idx)
        return idx

    def NOT(self, a):
        if a == ZERO:
            return ONE
        if a == ONE:
            return ZERO
        node = self.nodes[a]
        if node[0] == "not":
            return node[1]
        key = ("not", a)
        if key not in self.memo:
            self.nodes.append(key)
            self.memo[key] = len(self.nodes) - 1
        return self.memo[key]

    def gate(self, table, a, b):
        f = lambda x, y: (table >> (2 * x + y)) & 1
        consts = {ZERO: 0, ONE: 1}
        if a in consts and b in consts:
            return ONE if f(consts[a], consts[b]) else ZERO
        if a in consts or b in consts:
            if a in consts:
                x = consts[a]; g0, g1 = f(x, 0), f(x, 1); w = b
            else:
                y = consts[b]; g0, g1 = f(0, y), f(1, y); w = a
            if g0 == g1:
                return ONE if g0 else ZERO
            return w if (g0, g1) == (0, 1) else self.NOT(w)
        if a == b:
            g0, g1 = f(0, 0), f(1, 1)
            if g0 == g1:
                return ONE if g0 else ZERO
            return a if (g0, g1) == (0, 1) else self.NOT(a)
        na, nb = self.nodes[a], self.nodes[b]
        if (na[0] == "not" and na[1] == b) or (nb[0] == "not" and nb[1] == a):
            if na[0] == "not" and na[1] == b:
                w, g0, g1 = b, f(1, 0), f(0, 1)
            else:
                w, g0, g1 = a, f(0, 1), f(1, 0)
            if g0 == g1:
                return ONE if g0 else ZERO
            return w if (g0, g1) == (0, 1) else self.NOT(w)
        if a > b:
            a, b = b, a
            table = sum(((table >> (2 * y + x)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if table in (0b1100, 0b0011, 0b1010, 0b0101):
            if table == 0b1100: return a
            if table == 0b0011: return self.NOT(a)
            if table == 0b1010: return b
            return self.NOT(b)
        if table == 0:
            return ZERO
        if table == 0b1111:
            return ONE
        key = ("g", table, a, b)
        if key not in self.memo:
            self.nodes.append(key)
            self.memo[key] = len(self.nodes) - 1
        return self.memo[key]

    def AND(self, a, b): return self.gate(0b1000, a, b)
    def OR(self, a, b): return self.gate(0b1110, a, b)
    def XOR(self, a, b): return self.gate(0b0110, a, b)
    def XNOR(self, a, b): return self.gate(0b1001, a, b)

    def size(self, outputs):
        seen, stack = set(), [o for o in outputs if o >= 0]
        while stack:
            v = stack.pop()
            if v in seen:
                continue
            seen.add(v)
            node = self.nodes[v]
            if node[0] == "g":
                stack += [u for u in node[2:] if u >= 0]
            elif node[0] == "not":
                if node[1] >= 0:
                    stack.append(node[1])
        return sum(1 for v in seen if self.nodes[v][0] != "in")

    def evaluate(self, values, outputs):
        val = {ZERO: 0, ONE: 1}
        for idx, v in zip(self.inputs, values):
            val[idx] = v
        for i, node in enumerate(self.nodes):
            if node[0] == "g":
                val[i] = (node[1] >> (2 * val[node[2]] + val[node[3]])) & 1
            elif node[0] == "not":
                val[i] = 1 - val[node[1]]
        return [val[o] for o in outputs]


class _SignedCirc:
    """Minimal signed-literal 2-input gate builder for Reconstruct predicates."""
    def __init__(self, n_in):
        self.n_in = n_in
        self.nodes = [("in", i) for i in range(n_in)]

    def neg(self, l):
        return (l[0], l[1] ^ 1)

    def gate(self, tt, a, b, cache=None, force_pos=False):
        if a[0] == -1:
            va = a[1]
            r0 = (tt >> (2 * va)) & 1
            r1 = (tt >> (2 * va + 1)) & 1
            if r0 == r1:
                return (-1, r0)
            return b if (r0 == 0 and r1 == 1) else self.neg(b)
        if b[0] == -1:
            vb = b[1]
            r0 = (tt >> vb) & 1
            r1 = (tt >> (2 + vb)) & 1
            if r0 == r1:
                return (-1, r0)
            return a if (r0 == 0 and r1 == 1) else self.neg(a)
        if a[0] == b[0]:
            same = (a[1] == b[1])
            r0 = (tt >> (0 if same else 1)) & 1
            r1 = (tt >> (3 if same else 2)) & 1
            if r0 == r1:
                return (-1, r0)
            return a if (r0 == 0 and r1 == 1) else self.neg(a)
        w1, i1 = a
        w2, i2 = b
        if w1 > w2:
            w1, i1, w2, i2 = w2, i2, w1, i1
            tt = (tt & 9) | (((tt >> 1) & 1) << 2) | (((tt >> 2) & 1) << 1)
        ntt = 0
        for x in (0, 1):
            for y in (0, 1):
                ntt |= (((tt >> (2 * (x ^ i1) + (y ^ i2))) & 1) << (2 * x + y))
        if ntt == 0:
            return (-1, 0)
        if ntt == 15:
            return (-1, 1)
        if ntt == 12:
            return (w1, 0)
        if ntt == 3:
            return (w1, 1)
        if ntt == 10:
            return (w2, 0)
        if ntt == 5:
            return (w2, 1)
        out_inv = 0
        if (not force_pos) and (ntt & 1):
            ntt ^= 15
            out_inv = 1
        if cache is not None:
            key = (ntt, w1, w2)
            if key in cache:
                return (cache[key], out_inv)
        wid = len(self.nodes)
        self.nodes.append(("g", ntt, w1, w2))
        if cache is not None:
            cache[(ntt, w1, w2)] = wid
        return (wid, out_inv)

    def AND(self, a, b, cache=None, force_pos=False):
        return self.gate(0b1000, a, b, cache, force_pos)

    def OR(self, a, b, cache=None, force_pos=False):
        return self.gate(0b1110, a, b, cache, force_pos)

    def XOR(self, a, b, cache=None, force_pos=False):
        return self.gate(0b0110, a, b, cache, force_pos)


# ----------------------------------------------------------------------------- query circuit (procedure-defined GQ)
IV_CAP = 8
BLOCK_CAP = 4


def _max_masked_on_interval(a, b, clear_mask):
    if clear_mask == 0:
        return b
    best = b & ~clear_mask
    for k in range(b.bit_length() - 1, -1, -1):
        if (b >> k) & 1:
            cand = (b & ~((1 << (k + 1)) - 1)) | ((1 << k) - 1)
            if cand >= a:
                v = cand & ~clear_mask
                if v > best:
                    best = v
    return best


def _check_multistep_r4b(p, t, j, const, cap_t):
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


def build_unrank(c, s_wires, m, D, _trace_out=None, _branch_counts=None):
    """Uniform structural colex unranking circuit for every D_u with 3 <= D_u <= m/2 (proof.md §4.3)."""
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
    bus_iv = {D: [(0, comb(m, D) - 1)]}
    r4b_msb_only = {}
    pending_shifts = {D: frozenset()}
    r5b_fired = False
    s = [(w, 0) for w in s_wires]
    member_lits = [ZERO_L] * m

    for p in range(m - 1, -1, -1):
        max_cap = max(comb(p + 1, t) for t in T)
        w_s = max(1, (max_cap - 1).bit_length()) if max_cap > 1 else 0
        s = s[:w_s]
        bus_iv = ({t: mod_iv_c(iv, 1 << w_s) for t, iv in bus_iv.items() if t == 0 or t in T}
                  if w_s > 0 else {t: [(0, 0)] for t in bus_iv if t == 0 or t in T})

        if _trace_out is not None:
            _trace_out.append((p, dict(T), list(s), {k: list(v) for k, v in bus_iv.items()},
                               dict(r4b_msb_only), dict(pending_shifts), r5b_fired, w_s))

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
                    if const2 == 0 or (const2 <= const and min(len(s), max(1, (comb(p + 1, t2) - 1).bit_length())) >= w_t):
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
        inc_list = list(incs.values())
        inc_any = ZERO_L
        for idx_i, inc in enumerate(inc_list):
            inc_any = lgate(0b1110, inc_any, inc, allow_neg_out=(idx_i < len(inc_list) - 1))
        member_lits[p] = inc_any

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
                    stay = lgate(0b0100, stay, incs[t],
                                 allow_neg_out=not (is_final_m0 and (inc_above == ZERO_L or skip_or_above)))
            newT[t] = stay if skip_or_above else lgate(0b1110, stay, inc_above, allow_neg_out=not is_final_m0)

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
                            res_r.append((off_r + min(sr - 1, ylo + (1 << sj)),
                                          off_r + min(sr - 1, yhi + (1 << sj))))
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
    return [w_id if neg == 0 else c.NOT(w_id) for w_id, neg in member_lits]


def build_query(m, D):
    """Query circuit of proof.md §4.3.
    For D <= m/2: unrank D-subset directly via build_unrank(c, s, m, D).
    For D > m/2: unrank complement (m - D)-subset via build_unrank(c, s, m, m - D) and absorb
    complementation into q2_tail = z_tail ^ v_tail (and into Reconstruct's v-input literals; 0 extra gates).
    """
    D_u = min(D, m - D)
    comp = (D > m // 2)
    c = Circuit()
    width = max(1, (comb(m, D_u) - 1).bit_length())
    s = [c.input() for _ in range(width)]
    z_tail = [c.input() for _ in range(m - 1)]
    v_raw = build_unrank(c, s, m, D_u)
    q2_tail = []
    for zj, vj in zip(z_tail, v_raw[1:]):
        is_not = (vj >= 0 and c.nodes[vj][0] == "not")
        base = c.nodes[vj][1] if is_not else vj
        use_xnor = is_not ^ comp
        q2_tail.append(c.XNOR(zj, base) if use_xnor else c.XOR(zj, base))
    return c, s, z_tail, v_raw, q2_tail


_Q_UNRANK = {}


def Q_unrank(m, D):
    """Exact procedure-defined gate count of build_unrank(c, s, m, min(D, m - D)) (pure s-input circuit, 0 coin inputs, 0 NOT gates, 0 dead gates)."""
    D_u = min(D, m - D)
    if (m, D_u) not in _Q_UNRANK:
        c = Circuit()
        width = max(1, (comb(m, D_u) - 1).bit_length())
        s = [c.input() for _ in range(width)]
        v_raw = build_unrank(c, s, m, D_u)
        assert sum(1 for nd in c.nodes if nd[0] == "not") == 0, ("not_in_unrank", m, D_u)
        sz = c.size(v_raw)
        assert sz == sum(1 for nd in c.nodes if nd[0] != "in"), ("dead_in_unrank", m, D_u)
        _Q_UNRANK[(m, D_u)] = sz
    return _Q_UNRANK[(m, D_u)]


def Q(m, D):
    """Exact Query gate count G_Q = Q_unrank(m, D) + (m - 1) (proof.md §4.3)."""
    return Q_unrank(m, D) + (m - 1)


# ==============================================================================
# 3-Chunk Adaptive Table Ranking (proof.md §4.2)
# ==============================================================================

def _prng_u64(tag_bytes, idx):
    """Arbitrary-width deterministic BLAKE2b PRF (never overflows for large M_k >= 64)."""
    nbytes = max(1, (idx.bit_length() + 7) // 8)
    return int.from_bytes(hashlib.blake2b(tag_bytes + idx.to_bytes(nbytes, "little"), digest_size=8).digest(), "little")


def _det_shuffle(items, tag_bytes):
    arr = list(items)
    for i in range(len(arr) - 1, 0, -1):
        j = _prng_u64(tag_bytes, i) % (i + 1)
        arr[i], arr[j] = arr[j], arr[i]
    return arr


def table_packing_params(Mk, Lk, w):
    q_blk, rem = divmod(Lk, w)
    if rem == 0:
        return q_blk, 0, 0
    s_k = 0
    while s_k < Mk and (1 << (s_k + 1)) * rem <= w:
        s_k += 1
    return q_blk, rem, s_k


def exact_bit_widths(m, D, M3, M2, M1):
    M, K = m - 1, D - 1
    Nstore = T_cnt(M, K)
    B_all = (Nstore - 1).bit_length()
    max_b3 = Nstore - T_cnt(M2 + M1, K)
    B3 = max_b3.bit_length()
    w2, max_b2 = {}, {}
    for a3 in range(M3 + 1):
        c3 = K - a3
        cnt2 = T_cnt(M2 + M1, c3)
        mb = (cnt2 - 1) if c3 >= M1 else (cnt2 - T_cnt(M1, c3))
        max_b2[c3] = mb
        w2[c3] = mb.bit_length()
    w1 = {c: (T_cnt(M1, c) - 1).bit_length() for c in range(M1)}
    return B_all, B3, max_b3, w2, max_b2, w1


def shared_ind32_gates(M3, M2, r, K, M1):
    """Exact gate count of canonical-shared ind_{32}[0..M1-1] in Layer A (proof.md §4.2.3)."""
    c_max = M1 - 1
    total_and = 0
    total_or = 0
    for w3 in range(M3 // 2 + 1):
        n3 = comb(M3, w3)
        for w2 in range(M2 // 2 + 1):
            n2 = comb(M2, w2)
            variants = []
            for f3 in (0, 1):
                ww3 = (M3 - w3) if f3 else w3
                for f2 in (0, 1):
                    ww2 = (M2 - w2) if f2 else w2
                    if ww3 + ww2 <= r:
                        variants.append((f3, f2))
            if not variants:
                continue
            mult = n3 * n2
            gate_keys = set()
            for f3, f2 in variants:
                for c in range(1, c_max + 1):
                    a3_lo = max(0, K - c - M2)
                    a3_hi = min(M3, K - c)
                    cnt_terms = a3_hi - a3_lo + 1
                    if cnt_terms >= 2:
                        total_or += mult * (cnt_terms - 1)
                    for a3 in range(a3_lo, a3_hi + 1):
                        a2 = K - c - a3
                        a3_c = (M3 - a3) if f3 else a3
                        a2_c = (M2 - a2) if f2 else a2
                        gate_keys.add(("eq", a3_c, a2_c))
                a3_lo = max(0, K - M2)
                a3_hi = M3
                cnt_terms = a3_hi - a3_lo + 1
                if cnt_terms >= 2:
                    total_or += mult * (cnt_terms - 1)
                for a3 in range(a3_lo, a3_hi + 1):
                    t = K - a3  # >= K - M3 >= 4
                    a3_c = (M3 - a3) if f3 else a3
                    if t == M2:
                        gate_keys.add(("eq", a3_c, 0 if f2 else M2))
                    elif f2 == 0:
                        gate_keys.add(("ge_pos", a3_c, t))
                    else:
                        gate_keys.add(("ge_neg", a3_c, M2 - t + 1))
            total_and += mult * len(gate_keys)
    return total_and + total_or


def validate_3chunk_params(m, D, M3, M2, M1, w):
    assert w >= 64 and (w & (w - 1)) == 0, "w must be a power of two >= 64"
    assert m >= 18 and D % 2 == 0
    M = m - 1
    K = D - 1
    assert 10 <= D <= min((2 * M) // 3, 2 * ((m - 8) // 2))
    assert M3 + M2 + M1 == M
    assert M3 >= 5 and M3 % 2 == 1 and M2 >= 5 and M2 % 2 == 1 and M1 >= 5
    assert M3 <= min(K - 4, M - K - 1) and M3 + M2 >= D + 2 and M1 <= K
    assert any(T_cnt(M2 + M1, K - a3) & 1 for a3 in range(M3 + 1))
    Nstore = T_cnt(M, K)
    B_all = (Nstore - 1).bit_length()
    c3_star = K - M3
    tail_min = 1 if c3_star >= M1 else T_cnt(M1, c3_star)
    assert Nstore - T_cnt(M2 + M1, K) >= (1 << (B_all - 1)) + tail_min + 1
    assert comb(M2 + M1, c3_star) >= tail_min + 1


def closed_form_3chunk(m, D, M3, M2, M1, w=W):
    """Exact closed-form per-server costs for 3-Chunk Adaptive Table Ranking (proof.md §4.2)."""
    validate_3chunk_params(m, D, M3, M2, M1, w)
    M, K, r = m - 1, D - 1, D // 2
    B_all, B3, _, w2, _, w1 = exact_bit_widths(m, D, M3, M2, M1)
    assert B3 == B_all
    w2_max = max(w2.values())
    assert w2_max < B_all
    W1 = sum(w1.values())
    R_main = V(M, r)
    Nstore = T_cnt(M, K)

    eq_d, ge_d, eq_b, ge_b = exact_ind2_sets(M3, M2, M1, K)
    s3, p3 = canonical_counts_split(M3, r)
    s2, p2 = canonical_counts_split(M2, r)
    ind3_bits = (s3 + p3) * (M3 + 1)
    ind2_bits = s2 * (len(eq_d) + len(ge_d)) + p2 * (len(eq_b) + len(ge_b))
    L3 = ind3_bits + V(M3, r) * B3
    L2 = ind2_bits + V(M2, r) * sum(w2.values())
    L1 = V(M1, r) * W1

    q3, rem3, s3_p = table_packing_params(M3, L3, w)
    q2, rem2, s2_p = table_packing_params(M2, L2, w)
    q1, rem1, s1_p = table_packing_params(M1, L1, w)

    # Condition (4): non-degenerate collision-free tail packing
    assert ind3_bits <= q3 * w
    assert ind2_bits <= q2 * w
    for Mk, remk, sk, brec in (
        (M3, rem3, s3_p, B3),
        (M2, rem2, s2_p, sum(w2.values())),
        (M1, rem1, s1_p, W1),
    ):
        if remk > 0:
            assert Mk - sk >= 5
            if sk >= 1:
                assert V(Mk - sk, r) * brec >= remk

    def tbl_costs(Mk, qk, remk, sk):
        S_blks = qk * (1 << Mk) + ((1 << (Mk - sk)) if remk > 0 else 0)
        R_cnt = qk + (1 if remk > 0 else 0)
        U_bits = qk * w + (((1 << sk) * remk) if remk > 0 else 0)
        G_mux = (3 * ((1 << sk) - 1) * remk) if (remk > 0 and sk > 0) else 0
        return S_blks, R_cnt, U_bits, G_mux

    S3_b, R3, U3, Gm3 = tbl_costs(M3, q3, rem3, s3_p)
    S2_b, R2, U2, Gm2 = tbl_costs(M2, q2, rem2, s2_p)
    S1_b, R1, U1, Gm1 = tbl_costs(M1, q1, rem1, s1_p)

    n_pairs = V(M3 + M2, r)
    g_b2_per_pair = 2 * sum(w2.values()) - w2_max
    g_addA_per_pair = 2 + 5 * (w2_max - 1) + 2 * (B_all - 1 - w2_max) + 1
    G_layerA = n_pairs * (g_b2_per_pair + g_addA_per_pair) + shared_ind32_gates(M3, M2, r, K, M1)

    g_p1_per_leaf = 2 * W1 - M1
    g_addB_per_leaf = 2 + 5 * (M1 - 1) + 2 * (B_all - 1 - M1) + 1
    G_layerB = R_main * (g_p1_per_leaf + g_addB_per_leaf)

    G_mux_tot = Gm3 + Gm2 + Gm1
    G_A = G_mux_tot + G_layerA + G_layerB
    S_idx_blks = S3_b + S2_b + S1_b
    R_idx = R3 + R2 + R1
    return dict(
        S=w * (S_idx_blks + Nstore),
        R=R_idx + R_main,
        B=R_idx + R_main,
        U=U3 + U2 + U1 + w * R_main,
        GA=G_A,
        G_mux=G_mux_tot,
        G_layerA=G_layerA,
        G_layerB=G_layerB,
        S_idx_blks=S_idx_blks,
        R_idx=R_idx,
        L=(L3, L2, L1),
        q=(q3, q2, q1),
        rem=(rem3, rem2, rem1),
        s=(s3_p, s2_p, s1_p),
        B_all=B_all,
        B3=B3,
        w2_max=w2_max,
    )


def build_3chunk_tables(m, D, M3, M2, M1, seed=1):
    """Unconditional constructive construction of IDX_3, IDX_2, IDX_1 offset/bijection maps (proof.md §4.2.1, Lemma S2).
    Condition (3) guarantees 1 <= target <= max_b2[c3_star] - 1 directly for big3 = 1^{M3}, proving genuine
    carry propagation into bit B_all - 1 in BOTH Layer A and Layer B unconditionally!
    """
    M, K = m - 1, D - 1
    Nstore = T_cnt(M, K)
    B_all, B3, max_b3, w2, max_b2, w1 = exact_bit_widths(m, D, M3, M2, M1)
    half_pow = 1 << (B_all - 1)
    c3_star = K - M3
    tail_min = 1 if c3_star >= M1 else T_cnt(M1, c3_star)
    assert B3 == B_all and max_b3 >= half_pow + tail_min + 1 and comb(M2 + M1, c3_star) >= tail_min + 1

    big3 = (1 << M3) - 1
    tag3 = f"w7v4_ord3_{m}_{D}_{M3}_{M2}_{M1}_{seed}".encode()
    rest3 = _det_shuffle([u3 for u3 in range(1, big3)], tag3)
    P = [0]
    for u in rest3:
        P.append(P[-1] + T_cnt(M2 + M1, K - u.bit_count()))
    k3 = max(i for i, pv in enumerate(P) if pv < half_pow)
    ord3 = rest3[:k3] + [big3] + rest3[k3:] + [0]

    base3 = {}
    acc = 0
    for u3 in ord3:
        base3[u3] = acc
        acc += T_cnt(M2 + M1, K - u3.bit_count())
    assert acc == Nstore and max(base3.values()) == max_b3
    target = half_pow - base3[big3]
    # Unconditionally guaranteed by Condition (3) (Lemma S2): Layer A carries on (big3, last_u2) AND Layer B carries on (big3, u2*)!
    assert 1 <= target <= max_b2[c3_star] - 1

    base2 = {}
    for a3 in range(M3 + 1):
        c3 = K - a3
        tag2 = f"w7v4_ord2_{m}_{D}_{M3}_{M2}_{M1}_{c3}_{seed}".encode()
        pos_u2 = [u2 for u2 in range(1 << M2) if T_cnt(M1, c3 - u2.bit_count()) > 0]
        zero_u2 = [u2 for u2 in range(1 << M2) if T_cnt(M1, c3 - u2.bit_count()) == 0]
        last_u2 = ((1 << (c3 - M1)) - 1) if c3 >= M1 else 0
        big_u2 = (1 << M2) - 1
        assert big_u2 != last_u2

        if c3 == c3_star:
            rest2 = _det_shuffle([u2 for u2 in pos_u2 if u2 != last_u2 and u2 != big_u2], tag2)
            Q_pre = [0]
            for u2 in rest2:
                Q_pre.append(Q_pre[-1] + T_cnt(M1, c3 - u2.bit_count()))
            j = max(i for i, qv in enumerate(Q_pre) if qv < target)
            if Q_pre[j] + (1 << M1) > target:
                ord2_c = rest2[:j] + [big_u2] + rest2[j:] + [last_u2]
            else:
                idx_s = next(i for i, u2 in enumerate(rest2) if u2.bit_count() == c3 - 1)
                rest2[idx_s], rest2[j] = rest2[j], rest2[idx_s]
                ins = (j + 1) if idx_s > j else j
                ord2_c = rest2[:ins] + [big_u2] + rest2[ins:] + [last_u2]
        else:
            ord2_c = _det_shuffle([u2 for u2 in pos_u2 if u2 != last_u2], tag2) + [last_u2]

        b2_map, tot2 = {}, 0
        for u2 in ord2_c:
            b2_map[u2] = tot2
            tot2 += T_cnt(M1, c3 - u2.bit_count())
        assert tot2 == T_cnt(M2 + M1, c3) and max(b2_map.values()) == max_b2[c3]
        if c3 == c3_star:
            assert base3[big3] < half_pow < base3[big3] + b2_map[last_u2]
            assert any(b2_map[u2] < target < b2_map[u2] + T_cnt(M1, c3 - u2.bit_count()) for u2 in ord2_c)

        tag2z = f"w7v4_z2_{m}_{D}_{M3}_{M2}_{M1}_{c3}_{seed}".encode()
        for idx_z, u2 in enumerate(zero_u2):
            b2_map[u2] = _prng_u64(tag2z, idx_z) % (max_b2[c3] + 1)
        base2[c3] = b2_map

    phi1 = {}
    for c in range(M1):
        tag1 = f"w7v4_phi1_{m}_{D}_{M3}_{M2}_{M1}_{c}_{seed}".encode()
        cnt1 = T_cnt(M1, c)
        valid_u1 = [u1 for u1 in range(1 << M1) if u1.bit_count() >= c]
        inval_u1 = [u1 for u1 in range(1 << M1) if u1.bit_count() < c]
        perm = _det_shuffle(range(cnt1), tag1)
        p_map = {u1: perm[i] for i, u1 in enumerate(valid_u1)}
        tag1z = f"w7v4_z1_{m}_{D}_{M3}_{M2}_{M1}_{c}_{seed}".encode()
        for idx_z, u1 in enumerate(inval_u1):
            p_map[u1] = _prng_u64(tag1z, idx_z) % cnt1
        phi1[c] = p_map

    return base3, base2, phi1, B_all, B3, w2, w1


def eval_3chunk_addr(u_int, M3, M2, M1, K, base3, base2, phi1):
    """Exact 3-chunk address map for u in [0, 2^M) (u = (u3 << (M2+M1)) | (u2 << M1) | u1)."""
    u1 = u_int & ((1 << M1) - 1)
    u2 = (u_int >> M1) & ((1 << M2) - 1)
    u3 = u_int >> (M2 + M1)
    a3 = u3.bit_count()
    c3 = K - a3
    c2_raw = c3 - u2.bit_count()
    p1 = phi1[max(0, c2_raw)][u1] if c2_raw <= M1 - 1 else 0
    return base3[u3] + base2[c3][u2] + p1


# ==============================================================================
# Reconstruction Predicate Circuit & Exact Closed Form (proof.md §4.4)
# ==============================================================================

def G_pred(m, D):
    """Exact closed-form duplicate-free Reconstruct predicate gate count (proof.md §4.4)."""
    r = D // 2
    M = m - 1
    assert D % 2 == 0 and r >= 2 and 3 * r <= M
    g_base = 6 * m - 3 * D - 4
    g_base += sum(comb(m, s) for s in range(2, r + (r & 1)))
    if r >= 3:
        g_base += m
    g_base += (2 * r - 1 + (r & 1)) * comb(m, r)
    for s in range(r - 2, 0, -2):
        g_base += (2 * m) if s == 1 else (2 * s + 1) * comb(m, s)

    th_min = r - 1
    th_max = 3 * r - 1
    g_th = 0
    for i in range(1, M):
        rem = M - 1 - i
        k_lo = max(1, th_min - rem)
        k_hi = min(i + 1, th_max)
        for k in range(k_lo, k_hi + 1):
            if i == M - 1 and (k % 2 != (r - 1) % 2):
                continue
            g_th += 1 if (k == 1 or k == i + 1) else 2

    g_U = 0
    for sz in range(2, r + 1):
        cnt_F = comb(m, sz) if (sz % 2 == r % 2) else comb(m - 1, sz)
        g_U += (2 * sz - 2) * cnt_F
    g_U -= comb(D - 1, r)
    g_U -= r * (r - 1)
    if r % 2 == 0:
        g_U -= 1

    g_V = sum(2 * s * comb(m, s) for s in range(r, 0, -2)) - 2 * comb(D - 1, r)
    if r % 2 == 0:
        g_V -= 2
    R = V(M, r)
    return g_base + 2 * (g_th + g_U + g_V) + 2 * R


def build_reconstruct_preds(m, D):
    """Build exact duplicate-free Reconstruct predicate circuit alpha'_j(F) = alpha_j(F) & [|q^(j) ^ 1_F| >= D]."""
    r = D // 2
    M = m - 1
    ZERO_L, ONE_L = (-1, 0), (-1, 1)
    C = _SignedCirc(m + 2 * M)
    lc = {}
    v = [(i, 0) for i in range(m)]
    q1_tail = [(m + i, 0) for i in range(M)]
    q2_tail = [(m + M + i, 0) for i in range(M)]

    q1_0 = C.neg(C.XOR(q1_tail[0], q1_tail[1], lc)) if (r & 1) else C.XOR(q1_tail[0], q1_tail[1], lc)
    for w_in in q1_tail[2:]:
        q1_0 = C.XOR(q1_0, w_in, lc)
    q1 = [q1_0] + q1_tail
    q2_0 = C.XOR(v[0], q1[0], lc)
    q2 = [q2_0] + q2_tail

    u = [ZERO_L] * (m - D + 1)
    u[1] = v[0]
    for k in range(2, m - D + 1):
        u[k] = C.OR(u[k - 1], v[k - 1], lc)
    h = [q2_0]
    for a in range(1, m - D):
        h.append(C.XOR(C.AND(v[a], C.neg(u[a]), lc), q1[a], lc))
    h.append(C.neg(C.XOR(u[m - D], q1[m - D], lc)))
    for a in range(m - D + 1, m):
        h.append(q1[a])

    b_terms = [C.AND(v[p], q1[p], lc) for p in range(m)]
    beta = b_terms[0]
    for bt in b_terms[1:]:
        beta = C.XOR(beta, bt, lc)

    pi = {(): ONE_L}
    for p in range(m):
        pi[(p,)] = v[p]
    for sz in range(2, r + (r & 1)):
        for E in combinations(range(m), sz):
            pi[E] = C.AND(pi[E[:-1]], v[E[-1]], lc)
    g = [C.AND(C.neg(v[p]), q1[p], lc) for p in range(m)] if r >= 3 else []

    sets_F = [F for sz in range(r, -1, -2) for F in combinations(range(m), sz)]
    a1_raw, a2_raw = [], []
    for F in sets_F:
        sz = len(F)
        if sz == r:
            a = F[0]
            acc = C.AND(pi[F[1:]], h[a], lc)
            for idx_p in range(1, r):
                p = F[idx_p]
                Fm = F[:idx_p] + F[idx_p + 1:]
                acc = C.XOR(acc, C.AND(pi[Fm], q1[p], lc), lc)
            a1_raw.append(acc)
            a2_raw.append(C.XOR(acc, pi[F], lc) if (r & 1) else acc)
        elif sz == 0:
            a1_raw.append(C.neg(beta))
            a2_raw.append(C.neg(beta))
        elif sz == 1:
            p = F[0]
            wo = C.XOR(C.AND(v[p], beta, lc), g[p], lc)
            a1_raw.append(wo)
            a2_raw.append(wo)
        else:
            acc = C.AND(pi[F], beta, lc) if (r & 1) else C.AND(pi[F], C.neg(beta), lc)
            for idx_p in range(sz):
                p = F[idx_p]
                Fm = F[:idx_p] + F[idx_p + 1:]
                acc = C.XOR(acc, C.AND(pi[Fm], g[p], lc), lc)
            a1_raw.append(acc)
            a2_raw.append(acc)

    def build_V(q_vec):
        q_tail = q_vec[1:]
        th_min = r - 1
        th_max = 3 * r - 1
        dp = {0: ONE_L}
        dp_saved = {}
        for i in range(M):
            rem = M - 1 - i
            k_lo = max(1, th_min - rem)
            k_hi = min(i + 1, th_max)
            ndp = {0: ONE_L}
            for k in range(k_lo, k_hi + 1):
                if i == M - 1 and (k % 2 != (r - 1) % 2):
                    continue
                a = dp.get(k, ZERO_L)
                b = dp.get(k - 1, ZERO_L)
                if a == ZERO_L:
                    ndp[k] = C.AND(q_tail[i], b, lc)
                elif b == ONE_L:
                    ndp[k] = C.OR(a, q_tail[i], lc)
                else:
                    ndp[k] = C.OR(a, C.AND(q_tail[i], b, lc), lc)
            dp = ndp
            dp_saved[i] = dict(dp)
        W_th = {t: dp[t - 1] for t in range(r, 3 * r + 1, 2)}
        U = {(): {}}
        for sz in range(1, r + 1):
            lim = m if (sz % 2 == r % 2) else (m - 1)
            for F in combinations(range(lim), sz):
                Fp = F[:-1]
                p = F[-1]
                Up = U[Fp]
                cur = {}
                is_pref = (F == tuple(range(1, sz + 1)))
                for k in range(0, sz):
                    if k == 0 and sz == r and F[0] > m - D:
                        continue
                    if F == (0, m - 1) and sz == 2 and k == 1 and (D - 1) in dp_saved[M - 2]:
                        continue
                    if is_pref and (k + 1) in dp_saved.get(sz - 1, {}):
                        cur[k] = C.neg(dp_saved[sz - 1][k + 1])
                    elif k == 0:
                        cur[0] = C.neg(q_vec[p]) if sz == 1 else C.AND(Up[0], C.neg(q_vec[p]), lc)
                    elif k == sz - 1:
                        cur[k] = C.OR(Up[k - 1], C.neg(q_vec[p]), lc)
                    else:
                        cur[k] = C.OR(Up[k - 1], C.AND(Up[k], C.neg(q_vec[p]), lc), lc)
                U[F] = cur
        V_list = []
        for F in sets_F:
            s = len(F)
            if s == 0:
                V_list.append(W_th[D])
                continue
            k_lo = 1 if (s == r and F[0] > m - D) else 0
            if F == (0, m - 1) and s == 2 and (D - 1) in dp_saved[M - 2]:
                acc = dp_saved[M - 2][D - 1]
                k_hi_loop = 0
            else:
                acc = W_th[D + s]
                k_hi_loop = s - 1
            for k in range(k_hi_loop, k_lo - 1, -1):
                acc = C.OR(acc, C.AND(W_th[D - s + 2 * k], U[F][k], lc), lc)
            V_list.append(acc)
        return V_list

    V1 = build_V(q1)
    V2 = build_V(q2)
    out1 = [C.AND(a1_raw[i], V1[i], lc) for i in range(len(sets_F))]
    out2 = [C.AND(a2_raw[i], V2[i], lc) for i in range(len(sets_F))]
    return C, sets_F, out1, out2


# ==============================================================================
# Verification Helpers & small_case_test()
# ==============================================================================

def _slice(table, x, y, mask):
    out = 0
    if table & 1: out |= ~x & ~y
    if table & 2: out |= ~x & y
    if table & 4: out |= x & ~y
    if table & 8: out |= x & y
    return out & mask


def evaluate_sliced(c, columns, outputs):
    count = max(column.bit_length() for column in columns) if columns else 0
    mask = (1 << count) - 1 if count else 0
    val = {ZERO: 0, ONE: -1}
    for wire, column in zip(c.inputs, columns):
        val[wire] = column
    for i, node in enumerate(c.nodes):
        if node[0] == "g":
            val[i] = _slice(node[1], val[node[2]] & mask, val[node[3]] & mask, mask)
        elif node[0] == "not":
            val[i] = ~val[node[1]] & mask
    return [val[o] & mask for o in outputs], mask


def colex_subsets(m, D):
    return sorted(combinations(range(m), D), key=lambda S: tuple(reversed(S)))


SMALL_CASES = [(6, 3), (7, 3), (8, 4), (9, 4), (10, 4), (10, 5), (11, 4), (11, 5),
               (12, 4), (12, 6), (13, 6), (14, 6), (14, 7), (15, 3), (16, 4)]


def check_unrank_invariant(m, D):
    cap = comb(m, D)
    c = Circuit()
    width = max(1, (cap - 1).bit_length())
    s_wires = [c.input() for _ in range(width)]
    snaps = []
    v_out = build_unrank(c, s_wires, m, D, _trace_out=snaps)
    assert sum(1 for nd in c.nodes if nd[0] == "not") == 0, ("not_unrank", m, D)
    assert c.size(v_out) == sum(1 for nd in c.nodes if nd[0] != "in"), ("dead_unrank", m, D)
    mk = (1 << cap) - 1
    val = {ZERO: 0, ONE: mk}
    for bi, w in enumerate(s_wires):
        val[w] = int("".join("1" if (rk >> bi) & 1 else "0" for rk in range(cap - 1, -1, -1)), 2)
    for idx_n, nd in enumerate(c.nodes):
        if nd[0] == "g":
            val[idx_n] = _slice(nd[1], val[nd[2]], val[nd[3]], mk)
        elif nd[0] == "not":
            val[idx_n] = (~val[nd[1]]) & mk
    # Exhaustive functional-output check of build_unrank membership vector v_out across ALL C(m, D) ranks!
    subs = colex_subsets(m, D)
    exp_v = [0] * m
    for rk, S in enumerate(subs):
        for j in S:
            exp_v[j] |= 1 << rk
    for j in range(m):
        assert val[v_out[j]] == exp_v[j], ("unrank_output_mismatch", m, D, j)

    cur_t = [D] * cap
    cur_r = list(range(cap))
    for p, T_snap, s_snap, iv_snap, msb_snap, pend_snap, r5b_snap, w_s in snaps:
        t_cols = {tf: (val[w] ^ (mk if ng else 0)) for tf, (w, ng) in T_snap.items()}
        s_cols = [(val[w] ^ (mk if ng else 0)) for w, ng in s_snap]
        for rk in range(cap):
            ts, rs = cur_t[rk], cur_r[rk]
            for tf, col in t_cols.items():
                got = (col >> rk) & 1
                if tf >= 2 or not r5b_snap:
                    assert got == (1 if ts == tf else 0), ("I1", m, D, rk, p, tf, ts, got)
                else:
                    if ts == 1:
                        assert got == 1
                    elif ts == 0:
                        assert got == 0
                    elif rs < p:
                        assert got == 1
            s_bus = sum(((s_cols[bi] >> rk) & 1) << bi for bi in range(w_s))
            assert ts in iv_snap and any(a <= s_bus <= bv for a, bv in iv_snap[ts])
            if ts >= 1:
                w_ts = min(w_s, max(1, (comb(p + 1, ts) - 1).bit_length()))
                s_lo = s_bus & ((1 << w_ts) - 1)
                if s_lo != rs:
                    diff = s_lo - rs
                    assert diff > 0 and (diff & (diff - 1)) == 0
                    j_sh = diff.bit_length() - 1
                    assert j_sh in pend_snap.get(ts, ())
                    assert rs >= comb(p, ts) and rs < diff
                if ts in msb_snap:
                    j_m, th_m = msb_snap[ts]
                    if j_m < w_s:
                        assert ((s_bus >> j_m) & 1) == (1 if rs >= th_m else 0)
                c_pt = comb(p, ts)
                if rs >= c_pt:
                    cur_r[rk] = rs - c_pt
                    cur_t[rk] = ts - 1
    return cap * len(snaps)


def branch_coverage_report(cases=SMALL_CASES, target_params=None):
    if target_params is None:
        target_params = [(m, min(D, m - D)) for m, D, *_ in PARAMS]
    per_branch_exh, per_branch_cases = {}, {}
    for m, D in cases:
        bc = {}
        c = Circuit()
        sw = [c.input() for _ in range(max(1, (comb(m, D) - 1).bit_length()))]
        build_unrank(c, sw, m, D, _branch_counts=bc)
        for name, cnt in bc.items():
            per_branch_exh[name] = per_branch_exh.get(name, 0) + cnt
            per_branch_cases.setdefault(name, []).append(((m, D), cnt))
    per_branch_par = {}
    for m, D in target_params:
        bc = {}
        c = Circuit()
        sw = [c.input() for _ in range(max(1, (comb(m, D) - 1).bit_length()))]
        build_unrank(c, sw, m, D, _branch_counts=bc)
        for name, cnt in bc.items():
            per_branch_par[name] = per_branch_par.get(name, 0) + cnt
    missing = sorted(set(per_branch_par) - set(per_branch_exh))
    assert not missing, ("uncovered_branches_in_PARAMS", missing)
    return [{
        "branch": name,
        "exhaustive_firings": per_branch_exh.get(name, 0),
        "params_firings": per_branch_par.get(name, 0),
        "exhaustive_cases": per_branch_cases.get(name, []),
    } for name in sorted(set(per_branch_exh) | set(per_branch_par))]


def _eval_signed_circ(C, in_bits):
    vals = list(in_bits)
    for nd in C.nodes[C.n_in:]:
        vals.append((nd[1] >> (2 * vals[nd[2]] + vals[nd[3]])) & 1)
    return vals


def _sim_mobius_dce(m, D):
    cur = {mask: ("in", mask) for mask in range(1 << m) if mask.bit_count() == D}
    gates = {}
    nxt_id = 0
    for p in range(m):
        nxt = dict(cur)
        for y in range(1 << m):
            if (y >> p) & 1:
                y0 = y ^ (1 << p)
                a1, a0 = cur.get(y), cur.get(y0)
                if a1 is not None and a0 is not None:
                    gid = ("g", nxt_id); nxt_id += 1
                    gates[gid] = (a1, a0); nxt[y] = gid
                elif a0 is not None:
                    nxt[y] = a0
        cur = nxt
    vis = set()
    st = [cur[y] for y in range(1 << m) if y.bit_count() >= D and y.bit_count() % 2 == 0 and y in cur]
    while st:
        u = st.pop()
        if u in vis or u[0] == "in":
            continue
        vis.add(u)
        st.extend(gates[u])
    return len(vis)


def _rep_bits(val, width, times):
    res, cur, cur_w, n = 0, val, width, times
    while n:
        if n & 1:
            res = (res << cur_w) | cur
        n >>= 1
        if n:
            cur = (cur << cur_w) | cur
            cur_w <<= 1
    return res


def _audit_3chunk_small_case(m, D, M3, M2, M1, w_test, seed=1):
    """Low-memory (< 45 MB RSS) exact verification of IDX_3/2/1 uniqueness, 100% storage-bit consumer coverage
    (0 unused bits!), collision-free tail-packing muxes (every tail bit has F_k mod 2^{s_k} == 0, 0 local ODCs,
    0 duplicates), Layer A (ALL pairs: exact gate count, 0 local ODCs, 0 intra-pair dups; 64 diverse pairs
    including complement pairs: 0 cross-pair dups), and Layer B (8 diverse leaves over ALL 2^M inputs:
    exact bijection < Nstore, 0 local ODCs, 0 duplicates).
    """
    M, K, r = m - 1, D - 1, D // 2
    cf = closed_form_3chunk(m, D, M3, M2, M1, w=w_test)
    base3, base2, phi1, B_all, B3, w2, w1 = build_3chunk_tables(m, D, M3, M2, M1, seed=seed)
    Nstore = T_cnt(M, K)
    w2_max = max(w2.values())
    eq_d, ge_d, eq_b, ge_b = exact_ind2_sets(M3, M2, M1, K)

    def _order_masks(Mk, sk):
        """Place masks with (F mod 2^sk) == 0 LAST so every tail bit has distinct F >> sk (Condition 4c)."""
        ms = [f for f in range(1 << Mk) if f.bit_count() <= r]
        if sk <= 0:
            return ms
        low_m = (1 << sk) - 1
        return [f for f in ms if (f & low_m) != 0] + [f for f in ms if (f & low_m) == 0]

    F3_all = _order_masks(M3, cf["s"][0])
    F2_all = _order_masks(M2, cf["s"][1])
    F1_all = _order_masks(M1, cf["s"][2])

    def canon_F(f, Mk):
        comp = f ^ ((1 << Mk) - 1)
        if comp.bit_count() > r or (f & 1) == 0:
            return f, 0
        return comp, 1

    F3_canon = sorted({canon_F(f, M3)[0] for f in F3_all})
    F2_canon = sorted({canon_F(f, M2)[0] for f in F2_all})

    def ind2_sets_for(fc):
        return (eq_b, ge_b) if (M2 - fc.bit_count() <= r) else (eq_d, ge_d)

    def check_tbl(Mk, rec_fn):
        full_m = (1 << (1 << Mk)) - 1
        seen = {0}
        for j in range(Mk):
            tt = sum((1 << qk) for qk in range(1 << Mk) if (qk >> j) & 1)
            seen.add(min(tt, full_m ^ tt))
        nb = len(rec_fn(0))
        tts = [0] * nb
        for qk in range(1 << Mk):
            for bi, bv in enumerate(rec_fn(qk)):
                if bv:
                    tts[bi] |= 1 << qk
        for tt in tts:
            tc = min(tt, full_m ^ tt)
            assert tc not in seen
            seen.add(tc)
        return nb, tts

    n3, tts3 = check_tbl(M3, lambda q3: (
        [1 if (q3 ^ fc).bit_count() == a3 else 0 for fc in F3_canon for a3 in range(M3 + 1)]
        + [(base3[q3 ^ f3] >> j) & 1 for f3 in F3_all for j in range(B3)]
    ))
    n2, tts2 = check_tbl(M2, lambda q2: (
        [b for fc in F2_canon for eq_s, ge_s in (ind2_sets_for(fc),) for b in (
            [1 if (q2 ^ fc).bit_count() == a2 else 0 for a2 in eq_s]
            + [1 if (q2 ^ fc).bit_count() >= t else 0 for t in ge_s]
        )]
        + [(base2[K - a3][q2 ^ f2] >> j) & 1 for f2 in F2_all for a3 in range(M3 + 1) for j in range(w2[K - a3])]
    ))
    n1, tts1 = check_tbl(M1, lambda q1: [
        (phi1[c][q1 ^ f1] >> j) & 1 for f1 in F1_all for c in range(M1) for j in range(w1[c])
    ])
    assert (n3, n2, n1) == cf["L"]

    # Audit tail-packing muxes + assert EVERY tail bit belongs to a mask with (F_k mod 2^{s_k}) == 0!
    g_mux = 0
    for Mk, tts, qk_blk, remk, sk, F_ord, ind_len, brec in (
        (M3, tts3, cf["q"][0], cf["rem"][0], cf["s"][0], F3_all, len(F3_canon) * (M3 + 1), B3),
        (M2, tts2, cf["q"][1], cf["rem"][1], cf["s"][1], F2_all,
         sum(len(ind2_sets_for(fc)[0]) + len(ind2_sets_for(fc)[1]) for fc in F2_canon), sum(w2.values())),
        (M1, tts1, cf["q"][2], cf["rem"][2], cf["s"][2], F1_all, 0, sum(w1.values())),
    ):
        if remk == 0 or sk == 0:
            continue
        full_bits = qk_blk * w_test
        assert full_bits >= ind_len
        low_m = (1 << sk) - 1
        for bi in range(full_bits, full_bits + remk):
            f_owner = F_ord[(bi - ind_len) // brec]
            assert (f_owner & low_m) == 0, ("tail_mask_nonzero_low_bits", Mk, sk, f_owner)
        full_m = (1 << (1 << Mk)) - 1
        seen = {0}
        q_tts = [sum((1 << qk) for qk in range(1 << Mk) if (qk >> j) & 1) for j in range(Mk)]
        for tt in q_tts:
            seen.add(min(tt, full_m ^ tt))
        for bi in range(full_bits):
            seen.add(min(tts[bi], full_m ^ tts[bi]))
        for bi in range(full_bits, full_bits + remk):
            tt_orig = tts[bi]
            cur = []
            for slot in range(1 << sk):
                tt_s = sum((1 << qk) for qk in range(1 << Mk) if (tt_orig >> (((qk >> sk) << sk) | slot)) & 1)
                tc = min(tt_s, full_m ^ tt_s)
                assert tc not in seen
                seen.add(tc)
                cur.append(tt_s)
            for lvl in range(sk):
                sel = q_tts[lvl]
                nxt = []
                for j in range(0, len(cur), 2):
                    a, b = cur[j], cur[j + 1]
                    d = a ^ b
                    assert d not in (0, full_m, a, full_m ^ a, b, full_m ^ b)
                    td = min(d, full_m ^ d); assert td not in seen; seen.add(td)
                    u = sel & d
                    assert u not in (0, full_m, sel, full_m ^ sel, d, full_m ^ d)
                    tu = min(u, full_m ^ u); assert tu not in seen; seen.add(tu)
                    o = a ^ u
                    assert o not in (0, full_m, a, full_m ^ a, u, full_m ^ u)
                    to = min(o, full_m ^ o); assert to not in seen; seen.add(to)
                    g_mux += 3
                    nxt.append(o)
                cur = nxt
            assert cur[0] == tt_orig
    assert g_mux == cf["G_mux"]

    # Streaming Layer A audit on exact 2^(M3+M2) rows:
    # - ALL pairs: exact gate count == cf["G_layerA"], 100.000% IDX_3/IDX_2 consumer coverage, 0 local ODCs, 0 intra-pair dups!
    # - 64 diverse pairs (including complement pairs): global cross-pair 0 duplicate audit!
    N32 = 1 << (M3 + M2)
    mask32 = (1 << N32) - 1
    def fp32(tt):
        tc = min(tt, mask32 ^ tt)
        return hashlib.blake2b(tc.to_bytes((N32 + 7) // 8, "little"), digest_size=12).digest()

    seen_base = {fp32(0)}
    for bit_i in range(M3 + M2):
        seen_base.add(fp32(sum((1 << qv) for qv in range(N32) if (qv >> bit_i) & 1)))

    in_tts = []
    def add_inA(tt):
        wid = len(in_tts); in_tts.append(tt)
        f = fp32(tt); assert f not in seen_base; seen_base.add(f)
        return (wid, 0)

    blk2 = (1 << (1 << M2)) - 1
    w3_A = [add_inA(sum((blk2 << (q3 << M2)) for q3 in range(1 << M3) if (tts3[bi] >> q3) & 1)) for bi in range(n3)]
    w2_A = [add_inA(_rep_bits(tts2[bi], 1 << M2, 1 << M3)) for bi in range(n2)]
    n_inputsA = len(in_tts)
    consumed_inA = set()

    pos = 0
    ind3_c = {}
    for fc in F3_canon:
        ind3_c[fc] = w3_A[pos:pos + M3 + 1]; pos += M3 + 1
    b3_w = {}
    for f3 in F3_all:
        b3_w[f3] = w3_A[pos:pos + B3]; pos += B3
    assert pos == n3

    pos = 0
    ind2_eq_c, ind2_ge_c = {}, {}
    for fc in F2_canon:
        eq_s, ge_s = ind2_sets_for(fc)
        ind2_eq_c[fc] = {a2: w2_A[pos + idx_a] for idx_a, a2 in enumerate(eq_s)}; pos += len(eq_s)
        ind2_ge_c[fc] = {t: w2_A[pos + idx_t] for idx_t, t in enumerate(ge_s)}; pos += len(ge_s)
    b2_w = {}
    for f2 in F2_all:
        b2_w[f2] = {}
        for a3 in range(M3 + 1):
            c3 = K - a3; b2_w[f2][c3] = w2_A[pos:pos + w2[c3]]; pos += w2[c3]
    assert pos == n2

    def get_ind3(f3, a3):
        fc, fl = canon_F(f3, M3); return ind3_c[fc][M3 - a3 if fl else a3]
    def get_ind2_eq(f2, a2):
        fc, fl = canon_F(f2, M2); return ind2_eq_c[fc][M2 - a2 if fl else a2]
    def get_ind2_ge(f2, t):
        fc, fl = canon_F(f2, M2)
        if t == M2: return ind2_eq_c[fc][0 if fl else M2]
        if fl == 0: return ind2_ge_c[fc][t]
        l = ind2_ge_c[fc][M2 - t + 1]; return (l[0], l[1] ^ 1)

    test_leaves = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1),
                   (3, 1, 1), (7, 3, 0), (0, 7, 3), (31, 0, 0)]
    save_pairs = {(f3, f2) for f3, f2, _ in test_leaves}

    # Global memo ONLY for shared canonical ind32 AND gates (small!) + streaming local nodes per pair!
    shared_ind_memo = {}
    shared_ind_tts = {}
    seen_global = set(seen_base)
    g_layerA_total = 0
    saved_layerA = {}
    pair_idx = 0

    for f3 in F3_all:
        for f2 in F2_all:
            if f3.bit_count() + f2.bit_count() > r:
                continue
            track_global = (pair_idx < 64) or ((f3, f2) in save_pairs)
            pair_idx += 1
            local_tts = {}
            next_loc = n_inputsA + 1_000_000
            seen_pair = set()

            def _get_tt(wid):
                if wid < n_inputsA: return in_tts[wid]
                if wid in shared_ind_tts: return shared_ind_tts[wid]
                return local_tts[wid]

            def gA(op, a, b, is_shared_ind=False):
                nonlocal g_layerA_total, next_loc
                wa, ia = a; wb, ib = b
                if wa < n_inputsA: consumed_inA.add(wa)
                if wb < n_inputsA: consumed_inA.add(wb)
                if wa > wb:
                    wa, ia, wb, ib = wb, ib, wa, ia
                    op = (op & 9) | (((op >> 1) & 1) << 2) | (((op >> 2) & 1) << 1)
                nop = 0
                for x in (0, 1):
                    for y in (0, 1):
                        nop |= (((op >> (2 * (x ^ ia) + (y ^ ib))) & 1) << (2 * x + y))
                out_inv = 0
                if nop & 1:
                    nop ^= 15; out_inv = 1
                key = (nop, wa, wb)
                if is_shared_ind and key in shared_ind_memo:
                    return (shared_ind_memo[key], out_inv)
                ta, tb = _get_tt(wa), _get_tt(wb)
                vtt = _slice(nop, ta, tb, mask32)
                assert vtt not in (0, mask32, ta, mask32 ^ ta, tb, mask32 ^ tb)
                if track_global or is_shared_ind:
                    f = fp32(vtt)
                    assert f not in seen_base and f not in seen_pair
                    if track_global:
                        assert f not in seen_global
                        seen_global.add(f)
                    seen_pair.add(f)
                g_layerA_total += 1
                if is_shared_ind:
                    wid = n_inputsA + len(shared_ind_memo)
                    shared_ind_memo[key] = wid
                    shared_ind_tts[wid] = vtt
                else:
                    wid = next_loc; next_loc += 1
                    local_tts[wid] = vtt
                return (wid, out_inv)

            b2_mux = []
            for j in range(w2_max):
                terms = [gA(0b1000, get_ind3(f3, a3), b2_w[f2][K - a3][j])
                         for a3 in range(M3 + 1) if j < w2[K - a3]]
                acc_l = terms[0]
                for t_l in terms[1:]: acc_l = gA(0b1110, acc_l, t_l)
                b2_mux.append(acc_l)
            a_bits = b3_w[f3]
            s_bits = [gA(0b0110, a_bits[0], b2_mux[0])]
            carry = gA(0b1000, a_bits[0], b2_mux[0])
            for j in range(1, w2_max):
                t = gA(0b0110, a_bits[j], b2_mux[j])
                s_bits.append(gA(0b0110, t, carry))
                carry = gA(0b1110, gA(0b1000, a_bits[j], b2_mux[j]), gA(0b1000, t, carry))
            for j in range(w2_max, B_all - 1):
                s_bits.append(gA(0b0110, a_bits[j], carry))
                carry = gA(0b1000, a_bits[j], carry)
            s_bits.append(gA(0b0110, a_bits[B_all - 1], carry))
            ind32 = {}
            for c in range(1, M1):
                terms = [gA(0b1000, get_ind3(f3, a3), get_ind2_eq(f2, K - c - a3), is_shared_ind=True)
                         for a3 in range(max(0, K - c - M2), min(M3, K - c) + 1)]
                acc_l = terms[0]
                for t_l in terms[1:]: acc_l = gA(0b1110, acc_l, t_l)
                ind32[c] = acc_l
            terms0 = [gA(0b1000, get_ind3(f3, a3), get_ind2_ge(f2, K - a3), is_shared_ind=True)
                      for a3 in range(max(0, K - M2), M3 + 1)]
            acc0 = terms0[0]
            for t_l in terms0[1:]: acc0 = gA(0b1110, acc0, t_l)
            ind32[0] = acc0
            if (f3, f2) in save_pairs:
                saved_layerA[(f3, f2)] = (
                    [_get_tt(w_id) ^ (mask32 if inv else 0) for w_id, inv in s_bits],
                    {c: _get_tt(w_id) ^ (mask32 if inv else 0) for c, (w_id, inv) in ind32.items()},
                )
    assert g_layerA_total == cf["G_layerA"]
    assert len(consumed_inA) == n3 + n2, ("unused_idx3_idx2_bits", n3 + n2 - len(consumed_inA))

    # Free Layer A memory before Layer B!
    del in_tts, shared_ind_memo, shared_ind_tts, seen_global, seen_base

    # Low-memory Layer B audit across 8 diverse leaves over ALL 2^M inputs (0 local ODCs, 0 dups, exact bijection < Nstore)
    N_all = 1 << M
    mask_all = (1 << N_all) - 1
    def fp_all(tt):
        tc = min(tt, mask_all ^ tt)
        return hashlib.blake2b(tc.to_bytes((N_all + 7) // 8, "little"), digest_size=12).digest()
    byte_rep = 1 << (M1 - 3)
    b_one, b_zero = b"\xff" * byte_rep, b"\x00" * byte_rep
    def exp_all_32(tt32):
        return int.from_bytes(b"".join(b_one if (tt32 >> q32) & 1 else b_zero for q32 in range(N32)), "little")

    f1_pos = {}
    pos = 0
    for f1 in F1_all:
        f1_pos[f1] = pos
        pos += sum(w1.values())
    assert pos == n1

    seenB = {fp_all(0)}
    g_per_leaf_exp = cf["G_layerB"] // V(M, r)
    checked = g_layerA_total + g_mux + n3 + n2 + n1
    for idx_l, (f3, f2, f1) in enumerate(test_leaves):
        assert f3.bit_count() + f2.bit_count() + f1.bit_count() <= r
        s_bits_tt, ind32_tt = saved_layerA[(f3, f2)]
        sA_tt = [exp_all_32(t) for t in s_bits_tt]
        ind_tt = {c: exp_all_32(t) for c, t in ind32_tt.items()}
        for tt in sA_tt: seenB.add(fp_all(tt))
        for tt in ind_tt.values(): seenB.add(fp_all(tt))
        # Build phi1_tt ONLY for this single leaf f1 (100x less RAM!)
        p_cur = f1_pos[f1]
        phi1_leaf = {}
        for c in range(M1):
            phi1_leaf[c] = [_rep_bits(tts1[p_cur + j], 1 << M1, N32) for j in range(w1[c])]
            for tt in phi1_leaf[c]: seenB.add(fp_all(tt))
            p_cur += w1[c]

        g_cnt = 0
        def gB(op, ta, tb):
            nonlocal g_cnt
            g_cnt += 1
            vtt = _slice(op, ta, tb, mask_all)
            assert vtt not in (0, mask_all, ta, mask_all ^ ta, tb, mask_all ^ tb)
            f = fp_all(vtt); assert f not in seenB; seenB.add(f)
            return vtt

        p1_tt = []
        for j in range(M1):
            terms = [gB(0b1000, ind_tt[c], phi1_leaf[c][j]) for c in range(M1) if j < w1[c]]
            acc_t = terms[0]
            for t_v in terms[1:]: acc_t = gB(0b1110, acc_t, t_v)
            p1_tt.append(acc_t)
        addr_tt = [gB(0b0110, sA_tt[0], p1_tt[0])]
        carry = gB(0b1000, sA_tt[0], p1_tt[0])
        for j in range(1, M1):
            t = gB(0b0110, sA_tt[j], p1_tt[j])
            addr_tt.append(gB(0b0110, t, carry))
            carry = gB(0b1110, gB(0b1000, sA_tt[j], p1_tt[j]), gB(0b1000, t, carry))
        for j in range(M1, B_all - 1):
            addr_tt.append(gB(0b0110, sA_tt[j], carry))
            carry = gB(0b1000, sA_tt[j], carry)
        addr_tt.append(gB(0b0110, sA_tt[B_all - 1], carry))
        assert g_cnt == g_per_leaf_exp
        checked += g_cnt
        if idx_l < 2:
            seen_a = bytearray(Nstore)
            F_full = (f3 << (M2 + M1)) | (f2 << M1) | f1
            addr_bytes = [a.to_bytes(N_all // 8, "little") for a in addr_tt]
            for qv in range(N_all):
                b_idx, sh_i = qv >> 3, qv & 7
                av = 0
                for j in range(B_all):
                    if (addr_bytes[j][b_idx] >> sh_i) & 1:
                        av |= 1 << j
                u_v = qv ^ F_full
                assert av == eval_3chunk_addr(u_v, M3, M2, M1, K, base3, base2, phi1)
                assert 0 <= av < Nstore
                if u_v.bit_count() >= K:
                    assert seen_a[av] == 0
                    seen_a[av] = 1
            assert sum(seen_a) == Nstore
            checked += N_all
    return checked, base3, base2, phi1


def _pack_u32_rev(arr):
    return int.from_bytes(struct.pack(f"<{len(arr)}I", *arr[::-1]), "little")


def _pack_u32_dbl(arr):
    return int.from_bytes(struct.pack(f"<{2 * len(arr)}I", *(arr + arr)), "little")


def _pack_u32_win_a(a_arr, off, L, mod):
    """Pack A_arr[u] = a_arr[(off + L - 1 - u) % mod] for u = 0..mod+L-2 using C-speed list slicing."""
    a_rev = a_arr[::-1]
    st = (mod - 1 - (off + L - 1)) % mod
    end = st + mod + L - 1
    if end <= mod:
        sl = a_rev[st:end]
    elif end <= 2 * mod:
        sl = (a_rev + a_rev)[st:end]
    else:
        sl = (a_rev + a_rev + a_rev)[st:end]
    return int.from_bytes(struct.pack(f"<{mod + L - 1}I", *sl), "little")


def _unpack_u32_slice(pc_int, n_tot, skip, mod):
    bc = pc_int.to_bytes(n_tot * 4, "little")
    return list(struct.unpack_from(f"<{mod}I", bc, skip * 4))


def _build_coord_masks(L):
    N = 1 << L
    masks = []
    for j in range(L):
        unit = ((1 << (1 << j)) - 1) << (1 << j)
        step = 1 << (j + 1)
        m = unit
        while step < N:
            m |= m << step
            step <<= 1
        masks.append(m)
    return masks


def _walsh_cert_bits(bit_int, L, cmasks, target_rk=None):
    """Exact Walsh affine rank (target target_rk or L + 1) and shift/sign-invariant magnitude spectrum on {0, e_0..e_{L-1}}."""
    N = 1 << L
    tgt = (L + 1) if target_rk is None else target_rk
    basis, top, spec = [], 1 << L, []
    def add_b(alpha):
        v = top | alpha
        for b in basis:
            if (v ^ b) < v: v ^= b
        if v:
            basis.append(v); basis.sort(reverse=True)
    w0 = N - 2 * bit_int.bit_count()
    spec.append(abs(w0))
    if w0 != 0: add_b(0)
    for j in range(L):
        wj = N - 2 * (bit_int ^ cmasks[j]).bit_count()
        spec.append(abs(wj))
        if wj != 0 and len(basis) < tgt: add_b(1 << j)
    if len(basis) < tgt:
        for a in range(L):
            for b in range(a + 1, L):
                if N - 2 * (bit_int ^ cmasks[a] ^ cmasks[b]).bit_count() != 0:
                    add_b((1 << a) | (1 << b))
                    if len(basis) == tgt: break
            if len(basis) == tgt: break
    return len(basis), tuple(spec)


def _walsh_cert_real(vals, L):
    """Exact Walsh affine rank (target L + 1) and magnitude spectrum on {0, e_0..e_{L-1}} for int array of length 2^L."""
    N = 1 << L
    basis, top, spec = [], 1 << L, []
    def add_b(alpha):
        v = top | alpha
        for b in basis:
            if (v ^ b) < v: v ^= b
        if v:
            basis.append(v); basis.sort(reverse=True)
    s_all = sum(vals)
    spec.append(abs(s_all))
    if s_all != 0: add_b(0)
    for j in range(L):
        h = 1 << j; step = h << 1
        s1 = sum(sum(vals[i:i + h]) for i in range(h, N, step))
        wj = s_all - 2 * s1
        spec.append(abs(wj))
        if wj != 0 and len(basis) < L + 1: add_b(1 << j)
    if len(basis) < L + 1:
        for a in range(L):
            ha = 1 << a
            for b in range(a + 1, L):
                hb = 1 << b
                s1 = sum(vx for x, vx in enumerate(vals) if ((x >> a) ^ (x >> b)) & 1)
                if s_all - 2 * s1 != 0:
                    add_b(ha | hb)
                    if len(basis) == L + 1: break
            if len(basis) == L + 1: break
    return len(basis), tuple(spec)


def _sym_spec_u3(vals_by_wt, M3):
    w0 = sum(comb(M3, a) * vals_by_wt[a] for a in range(M3 + 1))
    we = sum((comb(M3 - 1, a) - (comb(M3 - 1, a - 1) if a > 0 else 0)) * vals_by_wt[a] for a in range(M3 + 1))
    return (abs(w0),) + (abs(we),) * M3


def _verify_headline_tables(m, D, M3, M2, M1, w=W, seed=1):
    """Complete direct circuit & cross-shift certification of a listed native point (Lemmas S3-S4, proof.md §4.2.5):
    1. Exact full-domain Walsh cross-shift certification of ALL base3 (2^{M3}), base2 (2^{M2}), and phi1 (2^{M1}) bits:
       affine Walsh rank M_k + 1 (0 self-shift collisions across all 2^{M_k}-1 shifts), pairwise-distinct |W| spectra
       disjoint from all indicator spectra (0 cross-bit/cross-shift collisions), and sp[0] not in sp[1:] (0 half-cube
       vanishing, disjoint from tail-mux AND gates).
    2. Complete tail-packing MUX audit across ALL G_mux gates (Condition 4c + registering ALL selector wires AND ALL
       slot read-wire operands in sigs_m BEFORE verifying every mux gate has 0 const, 0 local ODC, 0 duplicates).
    3. Exact all-bit carry-stop witnesses + full simultaneous unshifted (0,0,0) Layer A + Layer B circuit audit (0 const,
       0 local ODC, 0 dup across all ind32, B2-MUX, P1-MUX, and B_all-bit adders) + 4-orbit ind32 OR-uniqueness audit.
    4. Exact Walsh-marginal cross-shift certification (ZERO sampling, exact over ALL 2^{M3+M2+M1} inputs!) of ALL Layer A
       and Layer B adder gates: forces Delta_3 = 0, H = H' (disjoint from all symmetric ind32/B2-MUX/P1-MUX & base3 &
       cross-layer gates), Delta_2 = 0, and Delta_1 = 0 across ALL 2^{M3+M2+M1}-1 nonzero shift pairs!
    """
    M, K, r = m - 1, D - 1, D // 2
    N3, N2, N1 = 1 << M3, 1 << M2, 1 << M1
    Nstore = T_cnt(M, K)
    base3, base2, phi1, B_all, B3, w2, w1 = build_3chunk_tables(m, D, M3, M2, M1, seed=seed)
    w2_max = max(w2.values())
    cf = closed_form_3chunk(m, D, M3, M2, M1, w=w)
    cm3, cm2, cm1 = _build_coord_masks(M3), _build_coord_masks(M2), _build_coord_masks(M1)
    eq_dir, ge_dir, _, _ = exact_ind2_sets(M3, M2, M1, K)

    # Part 1: Exact full-domain Walsh cross-shift certification on ALL base3, base2, phi1 bits
    specs3 = set()
    for a3 in range(M3 + 1):
        bi = int("".join("1" if q.bit_count() == a3 else "0" for q in range(N3 - 1, -1, -1)), 2)
        _, sp = _walsh_cert_bits(bi, M3, cm3)
        specs3.add(sp)
    b3_specs_raw = []
    b3_rev = [base3[q] for q in range(N3 - 1, -1, -1)]
    for j in range(B3):
        bm = 1 << j
        bi = int("".join("1" if (v & bm) else "0" for v in b3_rev), 2)
        rk, sp = _walsh_cert_bits(bi, M3, cm3)
        assert rk == M3 + 1 and all(sp[0] + wj < N3 for wj in sp[1:]) and sp not in specs3, ("b3_walsh", m, D, j)
        specs3.add(sp); b3_specs_raw.append(sp)
    del b3_rev

    specs2 = set()
    for a2 in eq_dir:
        bi = int("".join("1" if q.bit_count() == a2 else "0" for q in range(N2 - 1, -1, -1)), 2)
        _, sp = _walsh_cert_bits(bi, M2, cm2)
        specs2.add(sp)
    for t in ge_dir:
        bi = int("".join("1" if q.bit_count() >= t else "0" for q in range(N2 - 1, -1, -1)), 2)
        _, sp = _walsh_cert_bits(bi, M2, cm2)
        specs2.add(sp)
    cnt2 = 0
    for c3, mp in base2.items():
        mp_rev = [mp[q] for q in range(N2 - 1, -1, -1)]
        for j in range(w2[c3]):
            bm = 1 << j
            bi = int("".join("1" if (v & bm) else "0" for v in mp_rev), 2)
            rk, sp = _walsh_cert_bits(bi, M2, cm2)
            assert rk == M2 + 1 and all(sp[0] + wj < N2 for wj in sp[1:]) and sp not in specs2, ("b2_walsh", m, D, c3, j)
            specs2.add(sp); cnt2 += 1
    del mp_rev

    specs1 = set()
    cnt1 = 0
    for c in range(M1):
        pm_rev = [phi1[c][q] for q in range(N1 - 1, -1, -1)]
        for j in range(w1[c]):
            bm = 1 << j
            bi = int("".join("1" if (v & bm) else "0" for v in pm_rev), 2)
            rk, sp = _walsh_cert_bits(bi, M1, cm1)
            assert rk == M1 + 1 and all(sp[0] + wj < N1 for wj in sp[1:]) and sp not in specs1, ("p1_walsh", m, D, c, j)
            specs1.add(sp); cnt1 += 1
    del pm_rev
    # Part 2: 100% exact zero-sampling full-domain Walsh tail-packing MUX audit across ALL G_mux gates!
    # Keep specs3/specs2/specs1 (ALL full-block table bits AND ALL full-block ind_eq/ind_ge indicator wires!)
    # Because Condition 4c ensures F mod 2^{s_k} == 0 for every F in tail_F, every shifted tail-mux gate and slot wire
    # satisfies g_{F, b_off}(q) == g_{0, b_off}(q ^ F) identically over all 2^{M_k} inputs!
    specs_full_k = (specs3, specs2, specs1)
    cms_k = (cm3, cm2, cm1)
    rems, ss, Ls = cf["rem"], cf["s"], cf["L"]
    Ms = (M3, M2, M1)
    W_recs = (B3, sum(w2.values()), sum(w1.values()))
    mux_audited = 0
    for k_idx, (Mk, Lk, rem_k, s_k, Brec) in enumerate(zip(Ms, Ls, rems, ss, W_recs)):
        if rem_k == 0 or s_k == 0:
            continue
        Nk = 1 << Mk
        all_Nk = (1 << Nk) - 1
        all_F = [F for F in range(Nk) if F.bit_count() <= r]
        F_ord = [F for F in all_F if (F & ((1 << s_k) - 1)) != 0] + [F for F in all_F if (F & ((1 << s_k) - 1)) == 0]
        n_tail_masks = (rem_k + Brec - 1) // Brec
        tail_F = F_ord[-n_tail_masks:]
        assert all((F & ((1 << s_k) - 1)) == 0 for F in tail_F), ("cond4c_fail", m, D, k_idx)
        tail_specs = []
        skip_first = n_tail_masks * Brec - rem_k
        for idx_m, F in enumerate(tail_F):
            for b_off in range(skip_first if idx_m == 0 else 0, Brec):
                tail_specs.append((F, b_off))
        assert len(tail_specs) == rem_k
        bit_map = []
        if k_idx == 0:
            for j in range(B3): bit_map.append((base3, j))
        elif k_idx == 1:
            for a3 in range(M3 + 1):
                c3 = K - a3
                for j in range(w2[c3]): bit_map.append((base2[c3], j))
        else:
            for c in range(M1):
                for j in range(w1[c]): bit_map.append((phi1[c], j))
        used_boffs = sorted({b_off for _, b_off in tail_specs})
        n_slots = 1 << s_k
        L_hi = Mk - s_k
        slot_rep = (1 << n_slots) - 1
        full_sp = specs_full_k[k_idx]
        cm_k = cms_k[k_idx]
        tail_sp = set()
        s1_str, s0_str = "1" * n_slots, "0" * n_slots
        for b_off in used_boffs:
            tab_d, bj = bit_map[b_off]
            bm = 1 << bj
            # Exact full-domain 2^{M_k}-bit truth table of unshifted bit_map[b_off]
            ref_bi = int("".join("1" if (tab_d[q] & bm) else "0" for q in range(Nk - 1, -1, -1)), 2)
            # 1) All 2^{s_k} slot read wires: exact active rank (M_k - s_k) + 1, non-const/non-input,
            #    disjoint from ALL full-block table bits AND ALL full-block ind_eq/ind_ge indicators, and pairwise distinct!
            slots_bi = []
            for d_sl in range(n_slots):
                bi = int("".join(s1_str if (tab_d[(uh << s_k) | d_sl] & bm) else s0_str for uh in range((1 << L_hi) - 1, -1, -1)), 2)
                rk_sl, sp_sl = _walsh_cert_bits(bi, Mk, cm_k, target_rk=L_hi + 1)
                assert rk_sl == L_hi + 1, ("slot_walsh_rk", m, D, k_idx, b_off, d_sl, rk_sl)
                assert sp_sl[0] < Nk and max(sp_sl[1:]) < Nk, ("slot_const_in", m, D, k_idx, b_off, d_sl)
                assert sp_sl not in full_sp, ("slot_vs_full_or_ind", m, D, k_idx, b_off, d_sl)
                assert sp_sl not in tail_sp, ("slot_vs_tail", m, D, k_idx, b_off, d_sl)
                tail_sp.add(sp_sl)
                slots_bi.append(bi)
            # 2) All 3*(2^{s_k}-1) mux gates (x_ab, and_v, out_v) on exact 2^{M_k}-bit truth tables!
            cur = slots_bi
            for lvl in range(s_k):
                sb = cm_k[lvl]
                nxt = []
                for p_i in range(0, len(cur), 2):
                    a_v, b_v = cur[p_i], cur[p_i + 1]
                    x_ab = a_v ^ b_v
                    and_v = sb & x_ab
                    out_v = a_v ^ and_v
                    # Exact full-domain local-ODC checks against operands
                    assert x_ab not in (0, all_Nk, a_v, all_Nk ^ a_v, b_v, all_Nk ^ b_v)
                    assert and_v not in (0, all_Nk, sb, all_Nk ^ sb, x_ab, all_Nk ^ x_ab)
                    assert out_v not in (0, all_Nk, a_v, all_Nk ^ a_v, b_v, all_Nk ^ b_v,
                                         sb, all_Nk ^ sb, x_ab, all_Nk ^ x_ab, and_v, all_Nk ^ and_v)
                    checks = [("x_ab", x_ab, lvl), ("and_v", and_v, lvl + 1)]
                    if lvl < s_k - 1:
                        checks.append(("out_v", out_v, lvl + 1))
                    else:
                        assert out_v == ref_bi, ("mux_out_mismatch", m, D, k_idx, b_off)
                        # Final out_v equals unshifted bit_map[b_off]: Part 1 already proved exact rank M_k+1 and
                        # disjointness from ALL other table bits & ALL ind_eq/ind_ge; verify disjoint from all tail_sp!
                        _, sp_fin = _walsh_cert_bits(out_v, Mk, cm_k, target_rk=Mk + 1)
                        assert sp_fin not in tail_sp, ("mux_fin_vs_tail", m, D, k_idx, b_off)
                    for nm, g_bi, lo_dep in checks:
                        tgt_rk = L_hi + lo_dep + 1
                        rk_g, sp_g = _walsh_cert_bits(g_bi, Mk, cm_k, target_rk=tgt_rk)
                        assert rk_g == tgt_rk, ("mux_walsh_rk", m, D, k_idx, b_off, lvl, p_i, nm, rk_g, tgt_rk)
                        assert sp_g[0] < Nk and max(sp_g[1:]) < Nk, ("mux_const_in", m, D, k_idx, b_off, lvl, p_i, nm)
                        assert sp_g not in full_sp, ("mux_vs_full_or_ind", m, D, k_idx, b_off, lvl, p_i, nm)
                        assert sp_g not in tail_sp, ("mux_vs_tail", m, D, k_idx, b_off, lvl, p_i, nm)
                        tail_sp.add(sp_g)
                    nxt.append(out_v)
                cur = nxt
        mux_audited += rem_k * 3 * (n_slots - 1)
    assert mux_audited == cf["G_mux"]
    del specs3, specs2, specs1, specs_full_k

    # Part 3a: Co-existing complement-orbit ind32 OR-uniqueness check (by Condition 3 M3+M2 >= 2r+2, opposite
    #          variants (f3,f2) and (1-f3,1-f2) never coexist; check every co-existing variant set!)
    all_pairs_wt = frozenset((a3, a2) for a3 in range(M3 + 1) for a2 in range(M2 + 1))
    var_sets = set()
    for wt3 in range(M3 // 2 + 1):
        for wt2 in range(M2 // 2 + 1):
            vs = tuple((f3, f2) for f3 in (0, 1) for f2 in (0, 1)
                       if ((M3 - wt3) if f3 else wt3) + ((M2 - wt2) if f2 else wt2) <= r)
            if vs: var_sets.add(vs)
    for vs in var_sets:
        seen_ind32_or, seen_ind32_and = set(), set()
        for f3, f2 in vs:
            for c in range(1, M1):
                cur_s = set()
                for idx_t, a3 in enumerate(a3_ for a3_ in range(M3 + 1) if 0 <= K - c - a3_ <= M2):
                    a2 = K - c - a3
                    pt = ((M3 - a3) if f3 else a3, (M2 - a2) if f2 else a2)
                    seen_ind32_and.add(frozenset([pt]))
                    cur_s.add(pt)
                    if idx_t >= 1:
                        fs = frozenset(cur_s)
                        norm_fs = fs if len(fs) * 2 <= len(all_pairs_wt) else (all_pairs_wt - fs)
                        assert norm_fs not in seen_ind32_or and norm_fs not in seen_ind32_and, ("ind32_or_dup", m, D, vs, f3, f2, c)
                        seen_ind32_or.add(norm_fs)
            cur_s0 = set()
            for idx_t, a3 in enumerate(a3_ for a3_ in range(M3 + 1) if K - a3_ <= M2):
                t_need = max(0, K - a3)
                a3_c = (M3 - a3) if f3 else a3
                pts0 = frozenset((a3_c, (M2 - a2) if f2 else a2) for a2 in range(t_need, M2 + 1))
                seen_ind32_and.add(pts0)
                cur_s0 |= pts0
                if idx_t >= 1:
                    fs = frozenset(cur_s0)
                    norm_fs = fs if len(fs) * 2 <= len(all_pairs_wt) else (all_pairs_wt - fs)
                    assert norm_fs not in seen_ind32_or and norm_fs not in seen_ind32_and, ("ind32_0_or_dup", m, D, vs, f3, f2)
                    seen_ind32_or.add(norm_fs)

    # Part 3b: Exact all-bit carry-stop witnesses + full unshifted (0,0,0) Layer A + Layer B circuit audit!
    b3_list = sorted((base3[u3], base3[u3] + T_cnt(M2 + M1, K - u3.bit_count()), u3, K - u3.bit_count())
                     for u3 in range(N3))
    b3_starts = [x[0] for x in b3_list]
    b2_sorted, b2_starts = {}, {}
    for c3 in range(K - M3, K + 1):
        arr = sorted((base2[c3][u2], base2[c3][u2] + T_cnt(M1, c3 - u2.bit_count()), u2, c3 - u2.bit_count())
                     for u2 in range(N2) if T_cnt(M1, c3 - u2.bit_count()) > 0)
        b2_sorted[c3] = arr
        b2_starts[c3] = [x[0] for x in arr]

    def _inv_rank(R):
        idx3 = bisect.bisect_right(b3_starts, R) - 1
        s3, _, u3, c3 = b3_list[idx3]
        rem2 = R - s3
        idx2 = bisect.bisect_right(b2_starts[c3], rem2) - 1
        s2, _, u2, c32 = b2_sorted[c3][idx2]
        rem1 = rem2 - s2
        c32_k = max(0, c32)
        if c32_k >= M1: u1 = N1 - 1
        else:
            p1 = phi1[c32_k]
            u1 = next(cand for cand in range(N1) if cand.bit_count() >= c32_k and p1[cand] == rem1)
        return u3, u2, u1, idx2, c3

    wits = []
    for j in range(1, B_all):
        step = 1 << j; got_A = got_B = 0; max_mult = (Nstore - 1) // step
        cand_ts = [1, 3, 5, 7, 9, 11, 13, 15]
        if max_mult > 15:
            cand_ts += [max_mult if max_mult % 2 == 1 else max_mult - 1,
                        (max_mult // 2) | 1, (max_mult // 3) | 1, (max_mult // 5) | 1, (2 * max_mult // 3) | 1]
        for mult in cand_ts + list(range(17, min(max_mult + 1, 2000), 2)):
            if mult < 1 or mult * step >= Nstore: continue
            R = mult * step
            u3, u2, u1, idx2, c3 = _inv_rank(R)
            v3 = base3[u3]; partA_v = v3 + base2[c3][u2]
            if got_A < 2 and v3 < R:
                if R <= partA_v < R + step:
                    wits.append((u3, u2, u1)); got_A += 1
                elif idx2 + 1 < len(b2_sorted[c3]):
                    s2_n, _, u2_n, _ = b2_sorted[c3][idx2 + 1]
                    if R <= v3 + s2_n < R + step:
                        wits.append((u3, u2_n, N1 - 1)); got_A += 1
            if got_B < 2 and partA_v < R:
                wits.append((u3, u2, u1)); got_B += 1
            if got_A >= 2 and got_B >= 2: break
        assert got_A > 0 or j < w2_max, ("missing_carry_A", m, D, j)
        assert got_B > 0 or j < M1, ("missing_carry_B", m, D, j)
    del b3_list, b3_starts, b2_sorted, b2_starts

    u3_wt, u2_wt_d = {}, {}
    for u3 in range(N3):
        wt = u3.bit_count()
        if len(u3_wt.get(wt, ())) < 8: u3_wt.setdefault(wt, []).append(u3)
    for u2 in range(N2):
        wt = u2.bit_count()
        if len(u2_wt_d.get(wt, ())) < 8: u2_wt_d.setdefault(wt, []).append(u2)
    for a3 in range(M3 + 1):
        for a2 in range(M2 + 1):
            u3_l, u2_l = u3_wt[a3], u2_wt_d[a2]
            for kr in range(3):
                wits.append((u3_l[(a3 + a2 + kr) % len(u3_l)], u2_l[(a3 * 3 + a2 + kr) % len(u2_l)],
                             (a3 * 131 + a2 * 17 + kr * 97) & (N1 - 1)))
    for a3 in range(M3 + 1):
        c3 = K - a3; u3_w = u3_wt[a3][0]; d2 = base2[c3]
        for j in range(w2[c3]):
            u2_0 = next(u2 for u2, v in d2.items() if ((v >> j) & 1) == 0)
            u2_1 = next(u2 for u2, v in d2.items() if ((v >> j) & 1) == 1)
            wits.append((u3_w, u2_0, (j * 73) & (N1 - 1)))
            wits.append((u3_w, u2_1, (j * 137 + 1) & (N1 - 1)))
    x = 0x9E3779B97F4A7C15
    for _ in range(1024):
        x = (x * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        wits.append((x & (N3 - 1), (x >> 20) & (N2 - 1), (x >> 40) & (N1 - 1)))

    N_w = len(wits); all_ones = (1 << N_w) - 1
    A3 = [0] * B_all
    b2_tab = {c3: [0] * w2[c3] for c3 in range(K - M3, K + 1)}
    ind3_eq = [0] * (M3 + 1)
    ind2_eq = {a2: 0 for a2 in eq_dir}
    ind2_ge = {t: 0 for t in ge_dir}
    p1_tab = {c: [0] * w1[c] for c in range(M1)}
    for i, (u3, u2, u1) in enumerate(wits):
        bit = 1 << i; a3, a2 = u3.bit_count(), u2.bit_count()
        ind3_eq[a3] |= bit
        if a2 in ind2_eq: ind2_eq[a2] |= bit
        for t in ge_dir:
            if a2 >= t: ind2_ge[t] |= bit
        v3 = base3[u3]
        for j in range(B_all):
            if (v3 >> j) & 1: A3[j] |= bit
        for c3 in range(K - M3, K + 1):
            v2 = base2[c3][u2]
            for j in range(w2[c3]):
                if (v2 >> j) & 1: b2_tab[c3][j] |= bit
        for c in range(M1):
            v1 = phi1[c][u1]
            for j in range(w1[c]):
                if (v1 >> j) & 1: p1_tab[c][j] |= bit
    sigs = set()
    def reg(v):
        assert v != 0 and v != all_ones, ("listed_gate_const", m, D)
        norm = min(v, all_ones ^ v)
        assert norm not in sigs, ("listed_gate_dup", m, D)
        sigs.add(norm)
    for v in A3: reg(v)
    for v in ind3_eq: reg(v)
    for v in ind2_eq.values(): reg(v)
    for v in ind2_ge.values(): reg(v)
    for arr in b2_tab.values():
        for v in arr: reg(v)
    for arr in p1_tab.values():
        for v in arr: reg(v)
    ind32 = {}
    for c in range(1, M1):
        terms = []
        for a3 in range(M3 + 1):
            a2 = K - c - a3
            if 0 <= a2 <= M2:
                g = ind3_eq[a3] & ind2_eq[a2]; reg(g); terms.append(g)
        acc = terms[0]
        for t_w in terms[1:]: acc = acc | t_w; reg(acc)
        ind32[c] = acc
    terms0 = []
    for a3 in range(M3 + 1):
        t_need = K - a3
        if t_need <= 0: terms0.append(ind3_eq[a3])
        elif t_need <= M2:
            w2_sel = ind2_eq[M2] if t_need == M2 else ind2_ge[t_need]
            g = ind3_eq[a3] & w2_sel; reg(g); terms0.append(g)
    acc0 = terms0[0]
    for t_w in terms0[1:]: acc0 = acc0 | t_w; reg(acc0)
    ind32[0] = acc0
    B2 = []
    for j in range(w2_max):
        terms = []
        for a3 in range(M3 + 1):
            c3 = K - a3
            if j < w2[c3]:
                g = ind3_eq[a3] & b2_tab[c3][j]; reg(g); terms.append(g)
        acc = terms[0]
        for t_w in terms[1:]: acc = acc | t_w; reg(acc)
        B2.append(acc)
    partA = []
    s0 = A3[0] ^ B2[0]; reg(s0); c = A3[0] & B2[0]; reg(c); partA.append(s0)
    for j in range(1, w2_max):
        p = A3[j] ^ B2[j]; reg(p); s = p ^ c; reg(s)
        g_a = A3[j] & B2[j]; reg(g_a); t_a = p & c; reg(t_a)
        c = g_a | t_a; reg(c); partA.append(s)
    for j in range(w2_max, B_all - 1):
        s = A3[j] ^ c; reg(s); c = A3[j] & c; reg(c); partA.append(s)
    s_top = A3[B_all - 1] ^ c; reg(s_top); partA.append(s_top)
    P1 = []
    for j in range(M1):
        terms = []
        for c_idx in range(M1):
            if j < w1[c_idx]:
                g = ind32[c_idx] & p1_tab[c_idx][j]; reg(g); terms.append(g)
        acc = terms[0]
        for t_w in terms[1:]: acc = acc | t_w; reg(acc)
        P1.append(acc)
    s0 = partA[0] ^ P1[0]; reg(s0); c = partA[0] & P1[0]; reg(c)
    for j in range(1, M1):
        p = partA[j] ^ P1[j]; reg(p); s = p ^ c; reg(s)
        g_a = partA[j] & P1[j]; reg(g_a); t_a = p & c; reg(t_a)
        c = g_a | t_a; reg(c)
    for j in range(M1, B_all - 1):
        s = partA[j] ^ c; reg(s); c = partA[j] & c; reg(c)
    s_top = partA[B_all - 1] ^ c; reg(s_top)
    n_sigs = len(sigs)
    del wits, A3, b2_tab, ind3_eq, ind2_eq, ind2_ge, p1_tab, sigs, ind32, B2, partA, P1

    # Part 4: Exact Walsh-marginal cross-shift certification over ALL 2^{M3+M2+M1} inputs (Lemma S4)!
    u3_c3 = [K - u3.bit_count() for u3 in range(N3)]
    u3_A = [base3[u3] for u3 in range(N3)]
    b2_arrs = {c3: [base2[c3][u2] for u2 in range(N2)] for c3 in range(K - M3, K + 1)}
    p1_arrs = {c: [phi1[c][u1] for u1 in range(N1)] for c in range(M1)}
    del base3, base2, phi1
    b2_bit1 = {c3: [sum((v >> j) & 1 for v in arr) for j in range(w2[c3])] for c3, arr in b2_arrs.items()}
    p1_bit1 = {c: [sum((v >> j) & 1 for v in arr) for j in range(w1[c])] for c, arr in p1_arrs.items()}
    u2_wt = [u2.bit_count() for u2 in range(N2)]
    p1_sorted = {c: sorted(p1_arrs[c]) for c in range(M1)}

    specs_all = set()
    ind32_cnt2 = {}
    for c in range(1, M1):
        cum = [0] * (M3 + 1)
        for a3 in range(M3 + 1):
            a2 = K - c - a3
            if 0 <= a2 <= M2:
                cnt2 = comb(M2, a2)
                specs_all.add(_sym_spec_u3([N2 * N1 - 2 * (cnt2 * N1 if x == a3 else 0) for x in range(M3 + 1)], M3))
                cum[a3] += cnt2
                specs_all.add(_sym_spec_u3([N2 * N1 - 2 * cum[x] * N1 for x in range(M3 + 1)], M3))
        ind32_cnt2[c] = cum
    cum0 = [0] * (M3 + 1)
    for a3 in range(M3 + 1):
        t_need = K - a3
        if t_need <= M2:
            cnt2 = T_cnt(M2, max(0, t_need))
            specs_all.add(_sym_spec_u3([N2 * N1 - 2 * (cnt2 * N1 if x == a3 else 0) for x in range(M3 + 1)], M3))
            cum0[a3] += cnt2
            specs_all.add(_sym_spec_u3([N2 * N1 - 2 * cum0[x] * N1 for x in range(M3 + 1)], M3))
    ind32_cnt2[0] = cum0
    for j in range(w2_max):
        cum = [0] * (M3 + 1)
        for a3 in range(M3 + 1):
            c3 = K - a3
            if j < w2[c3]:
                o2 = b2_bit1[c3][j]
                specs_all.add(_sym_spec_u3([N2 * N1 - 2 * (o2 * N1 if x == a3 else 0) for x in range(M3 + 1)], M3))
                cum[a3] += o2
                specs_all.add(_sym_spec_u3([N2 * N1 - 2 * cum[x] * N1 for x in range(M3 + 1)], M3))
    for j in range(M1):
        cum = [0] * (M3 + 1)
        for c in range(M1):
            if j < w1[c]:
                o1 = p1_bit1[c][j]
                specs_all.add(_sym_spec_u3([N2 * N1 - 2 * ind32_cnt2[c][x] * o1 for x in range(M3 + 1)], M3))
                for x in range(M3 + 1): cum[x] += ind32_cnt2[c][x] * o1
                specs_all.add(_sym_spec_u3([N2 * N1 - 2 * cum[x] for x in range(M3 + 1)], M3))
    for sp in b3_specs_raw:
        sp_sc = tuple(v * N2 * N1 for v in sp)
        assert sp_sc not in specs_all, ("b3_vs_sym", m, D)
        specs_all.add(sp_sc)

    big3 = N3 - 1
    b2_rev = {c3: arr[::-1] for c3, arr in b2_arrs.items()}
    b2_full_sorted = {c3: sorted(arr) for c3, arr in b2_arrs.items()}
    la_ones_s = {}
    def cert_A(name, ones_u3, u3_wit, eval_u2_fn):
        rk3, sp3 = _walsh_cert_real([N2 - 2 * c for c in ones_u3], M3)
        assert rk3 == M3 + 1, ("LA_rk3", m, D, name, rk3)
        sp_sc = tuple(v * N1 for v in sp3)
        assert sp_sc not in specs_all, ("LA_dup", m, D, name)
        specs_all.add(sp_sc)
        rk2, _ = _walsh_cert_bits(eval_u2_fn(u3_wit), M2, cm2)
        assert rk2 == M2 + 1, ("LA_rk2", m, D, name, rk2)

    ones_s0 = [(N2 - b2_bit1[u3_c3[u]][0]) if (u3_A[u] & 1) else b2_bit1[u3_c3[u]][0] for u in range(N3)]
    ones_c1 = [b2_bit1[u3_c3[u]][0] if (u3_A[u] & 1) else 0 for u in range(N3)]
    u3_a0_1 = next(u for u in range(N3) if (u3_A[u] & 1) == 1)
    cert_A("A_s0", ones_s0, big3, lambda u: int("".join("1" if ((u3_A[u] ^ v) & 1) else "0" for v in b2_rev[u3_c3[u]]), 2))
    cert_A("A_c1", ones_c1, u3_a0_1, lambda u: int("".join("1" if ((u3_A[u] & v) & 1) else "0" for v in b2_rev[u3_c3[u]]), 2))

    for j in range(1, w2_max):
        mask_lo = (1 << j) - 1; pow_j = 1 << j; mask_j1 = (pow_j << 1) - 1; pow_j1 = pow_j << 1
        s_b0, s_b1 = {}, {}
        for c3, arr in b2_arrs.items():
            a0, a1 = [], []
            for v in arr:
                if v & pow_j: a1.append(v & mask_lo)
                else: a0.append(v & mask_lo)
            a0.sort(); a1.sort()
            s_b0[c3] = a0; s_b1[c3] = a1
        ones_p, ones_g, ones_s, ones_t, ones_cn = [], [], [], [], []
        ug = ut = uc = None
        bl_ = bisect.bisect_left
        for u in range(N3):
            c3 = u3_c3[u]; A = u3_A[u]; aj = (A >> j) & 1; thr = pow_j - (A & mask_lo)
            a0, a1 = s_b0[c3], s_b1[c3]; n0, n1 = len(a0), len(a1)
            c0 = n0 - bl_(a0, thr); c1 = n1 - bl_(a1, thr)
            if aj == 0: op, og, os_, ot, ocn = n1, 0, (n1 - c1) + c0, c1, c1
            else: op, og, os_, ot, ocn = n0, n1, (n0 - c0) + c1, c0, n1 + c0
            ones_p.append(op); ones_g.append(og); ones_s.append(os_); ones_t.append(ot); ones_cn.append(ocn)
            if ug is None and 0 < og < N2: ug = u
            if ut is None and 0 < ot < N2: ut = u
            if uc is None and 0 < ocn < N2: uc = u
        if j >= M1: la_ones_s[j] = ones_s
        cert_A(f"A_p{j}", ones_p, big3, lambda u, pj=pow_j: int("".join("1" if ((u3_A[u] ^ v) & pj) else "0" for v in b2_rev[u3_c3[u]]), 2))
        cert_A(f"A_g{j}", ones_g, ug, lambda u, pj=pow_j: int("".join("1" if ((u3_A[u] & v) & pj) else "0" for v in b2_rev[u3_c3[u]]), 2))
        cert_A(f"A_s{j}", ones_s, big3, lambda u, pj=pow_j: int("".join("1" if ((u3_A[u] + v) & pj) else "0" for v in b2_rev[u3_c3[u]]), 2))
        cert_A(f"A_t{j}", ones_t, ut, lambda u, pj=pow_j, ml=mask_lo: int("".join("1" if (((u3_A[u] ^ v) & pj) and ((u3_A[u] & ml) + (v & ml) >= pj)) else "0" for v in b2_rev[u3_c3[u]]), 2))
        cert_A(f"A_c{j+1}", ones_cn, uc, lambda u, pj1=pow_j1, mj1=mask_j1: int("".join("1" if ((u3_A[u] & mj1) + (v & mj1) >= pj1) else "0" for v in b2_rev[u3_c3[u]]), 2))

    for j in range(w2_max, B_all):
        mask_lo = (1 << j) - 1; pow_j = 1 << j; mask_j1 = (pow_j << 1) - 1; pow_j1 = pow_j << 1
        ones_s, ones_cn = [], []
        us = uc = None
        bl_ = bisect.bisect_left
        for u in range(N3):
            c3 = u3_c3[u]; A = u3_A[u]; aj = (A >> j) & 1; thr = pow_j - (A & mask_lo)
            cj_cnt = N2 - bl_(b2_full_sorted[c3], thr)
            os_ = (N2 - cj_cnt) if aj else cj_cnt; ocn = cj_cnt if aj else 0
            ones_s.append(os_); ones_cn.append(ocn)
            if us is None and 0 < os_ < N2: us = u
            if uc is None and 0 < ocn < N2: uc = u
        if j >= M1: la_ones_s[j] = ones_s
        cert_A(f"A_s{j}", ones_s, us, lambda u, pj=pow_j: int("".join("1" if ((u3_A[u] + v) & pj) else "0" for v in b2_rev[u3_c3[u]]), 2))
        if j < B_all - 1:
            cert_A(f"A_c{j+1}", ones_cn, uc, lambda u, pj1=pow_j1, mj1=mask_j1: int("".join("1" if ((u3_A[u] & mj1) + (v & mj1) >= pj1) else "0" for v in b2_rev[u3_c3[u]]), 2))
    del b2_rev

    def cert_B(name, ones_u3, u3_wit, eval_u2_marg_fn, eval_u1_fn):
        rk3, sp3 = _walsh_cert_real([N2 * N1 - 2 * c for c in ones_u3], M3)
        assert rk3 == M3 + 1, ("LB_rk3", m, D, name, rk3)
        assert sp3 not in specs_all, ("LB_dup", m, D, name)
        specs_all.add(sp3)
        ones_u2 = eval_u2_marg_fn(u3_wit)
        rk2, _ = _walsh_cert_real([N1 - 2 * c for c in ones_u2], M2)
        assert rk2 == M2 + 1, ("LB_rk2", m, D, name, rk2)
        u2_wit = next(u2 for u2, cnt in enumerate(ones_u2) if 0 < cnt < N1)
        rk1, _ = _walsh_cert_bits(eval_u1_fn(u3_wit, u2_wit), M1, cm1)
        assert rk1 == M1 + 1, ("LB_rk1", m, D, name, rk1)

    u_by_c3 = {}
    for u in range(N3):
        u_by_c3.setdefault(u3_c3[u], []).append(u)
    p1_ge = [[N1 - bisect.bisect_left(p1_sorted[ck], d) for d in range(N1 + 1)] for ck in range(M1)]

    # Precompute cnt_cb ONCE at mod_top = 2^{M1} and fold downward (eliminates M1-1 full N2 scans)!
    mod_top = 1 << M1; mask_top = mod_top - 1
    cnt_cur = {}
    for c3 in range(K - M3, K + 1):
        cb = [[0] * mod_top for _ in range(M1 + 1)]
        for u2, bv in enumerate(b2_arrs[c3]):
            ck = c3 - u2_wt[u2]
            if ck < 0: ck = 0
            elif ck > M1: ck = M1
            cb[ck][bv & mask_top] += 1
        cnt_cur[c3] = cb
    for j in range(M1 - 1, -1, -1):
        mod = 1 << (j + 1); mask = mod - 1; pow_j = 1 << j; mask_lo = pow_j - 1
        if j < M1 - 1:
            for c3 in range(K - M3, K + 1):
                cb = cnt_cur[c3]
                for ck in range(M1 + 1):
                    oh = cb[ck]
                    cb[ck] = [oh[x] + oh[x + mod] for x in range(mod)]
        p1_by_r = {}
        p1_n01 = {}
        for c in range(M1):
            h0 = [0] * pow_j; h1 = [0] * pow_j; n0 = n1 = 0
            for v in p1_arrs[c]:
                if (v >> j) & 1: h1[v & mask_lo] += 1; n1 += 1
                else: h0[v & mask_lo] += 1; n0 += 1
            p1_n01[c] = (n0, n1)
            # Suffix sums: s0[t] = #{v in a0 : v >= t}
            s0 = [0] * (pow_j + 1); s1 = [0] * (pow_j + 1)
            a0s = a1s = 0
            for t in range(pow_j - 1, -1, -1):
                a0s += h0[t]; s0[t] = a0s
                a1s += h1[t]; s1[t] = a1s
            tp, tg, ts, tt, tc = [0]*mod, [0]*mod, [0]*mod, [0]*mod, [0]*mod
            for rlo in range(pow_j):
                thr = pow_j - rlo
                c0 = s0[thr]; c1 = s1[thr]
                tp[rlo] = n1; tg[rlo] = 0; ts[rlo] = (n1 - c1) + c0; tt[rlo] = c1; tc[rlo] = c1
                rhi = rlo + pow_j
                tp[rhi] = n0; tg[rhi] = n1; ts[rhi] = (n0 - c0) + c1; tt[rhi] = c0; tc[rhi] = n1 + c0
            p1_by_r[c] = (tp, tg, ts, tt, tc)
        zp = [N1 if ((rv >> j) & 1) else 0 for rv in range(mod)]; z0 = [0]*mod
        p1_by_r[M1] = (zp, z0, zp, z0, z0)
        p1_n01[M1] = (N1, 0)
        pb_tt = [_pack_u32_dbl(p1_by_r[ck][3]) if (mod >= 64 and any(p1_by_r[ck][3])) else 0 for ck in range(M1 + 1)]
        ones_p, ones_g, ones_s, ones_t, ones_cn = [0]*N3, [0]*N3, [0]*N3, [0]*N3, [0]*N3
        for c3 in range(K - M3, K + 1):
            cb = cnt_cur[c3]
            us_c3 = u_by_c3[c3]
            if mod >= 64:
                if len(us_c3) <= 24:
                    nz_ck = [(ck, [(bm, mult) for bm, mult in enumerate(cb[ck]) if mult]) for ck in range(M1 + 1)]
                    for u in us_c3:
                        am = u3_A[u] & mask
                        sp_v = sg_v = ss_v = st_v = sc_v = 0
                        for ck, items in nz_ck:
                            if not items: continue
                            pp, pg, ps, pt_, pc = p1_by_r[ck]
                            for bm, mult in items:
                                rv = (am + bm) & mask
                                sp_v += mult*pp[rv]; sg_v += mult*pg[rv]; ss_v += mult*ps[rv]; st_v += mult*pt_[rv]; sc_v += mult*pc[rv]
                        ones_p[u], ones_g[u], ones_s[u], ones_t[u], ones_cn[u] = sp_v, sg_v, ss_v, st_v, sc_v
                    continue
                w_tp = [0] * mod; w_tg = [0] * mod; base_tp = 0
                pc_tt = 0
                for ck in range(M1 + 1):
                    hb = cb[ck]
                    s_hb = sum(hb)
                    if not s_hb: continue
                    n0, n1 = p1_n01[ck]
                    base_tp += s_hb * n1
                    d01 = n0 - n1
                    if d01:
                        for bm, mult in enumerate(hb):
                            if mult: w_tp[bm] += mult * d01
                    if n1:
                        for bm, mult in enumerate(hb):
                            if mult: w_tg[bm] += mult * n1
                    if pb_tt[ck]:
                        pc_tt += _pack_u32_rev(hb) * pb_tt[ck]
                tt = _unpack_u32_slice(pc_tt, 3 * mod, mod - 1, mod) if pc_tt else [0] * mod
                pref_tp = [0] * (2 * mod + 1); pref_tg = [0] * (2 * mod + 1)
                atp = atg = 0
                for i_p in range(mod):
                    atp += w_tp[i_p]; pref_tp[i_p + 1] = atp
                    atg += w_tg[i_p]; pref_tg[i_p + 1] = atg
                for i_p in range(mod):
                    atp += w_tp[i_p]; pref_tp[mod + i_p + 1] = atp
                    atg += w_tg[i_p]; pref_tg[mod + i_p + 1] = atg
                for u in us_c3:
                    am = u3_A[u] & mask
                    st_hi = (pow_j - am) & mask
                    tp_v = base_tp + (pref_tp[st_hi + pow_j] - pref_tp[st_hi])
                    tg_v = pref_tg[st_hi + pow_j] - pref_tg[st_hi]
                    tv = tt[am]
                    ones_p[u] = tp_v; ones_g[u] = tg_v
                    ones_t[u] = tv; ones_cn[u] = tg_v + tv
                    ones_s[u] = tp_v - tv + tt[am ^ pow_j]
            else:
                tp, tg, ts, tt, tc = [0]*mod, [0]*mod, [0]*mod, [0]*mod, [0]*mod
                for ck in range(M1 + 1):
                    hb = cb[ck]
                    if not any(hb): continue
                    pp, pg, ps, pt_, pc = p1_by_r[ck]
                    for bm, mult in enumerate(hb):
                        if mult == 0: continue
                        sp = mod - bm
                        for rA in range(sp):
                            rp = rA + bm
                            tp[rA] += mult*pp[rp]; tg[rA] += mult*pg[rp]; ts[rA] += mult*ps[rp]; tt[rA] += mult*pt_[rp]; tc[rA] += mult*pc[rp]
                        for rA in range(sp, mod):
                            rp = rA - sp
                            tp[rA] += mult*pp[rp]; tg[rA] += mult*pg[rp]; ts[rA] += mult*ps[rp]; tt[rA] += mult*pt_[rp]; tc[rA] += mult*pc[rp]
                for u in us_c3:
                    am = u3_A[u] & mask
                    ones_p[u] = tp[am]; ones_g[u] = tg[am]; ones_s[u] = ts[am]; ones_t[u] = tt[am]; ones_cn[u] = tc[am]
        def _u2_m(u3_w, kidx, mask=mask, p1_by_r=p1_by_r):
            c3 = u3_c3[u3_w]; A = u3_A[u3_w]; arr = b2_arrs[c3]
            return [p1_by_r[0 if (c3 - u2_wt[u2]) < 0 else (M1 if (c3 - u2_wt[u2]) > M1 else (c3 - u2_wt[u2]))][kidx][(A + bv) & mask] for u2, bv in enumerate(arr)]
        def _ev_u1(u3_w, u2_w, kidx, j=j, pow_j=pow_j, mask=mask, mask_lo=mask_lo):
            c3 = u3_c3[u3_w]; pA = u3_A[u3_w] + b2_arrs[c3][u2_w]
            aj = (pA >> j) & 1; alo = pA & mask_lo; am = pA & mask; ck = max(0, c3 - u2_wt[u2_w])
            bi = 0
            for u1, pv in enumerate(p1_arrs[ck]):
                bj = (pv >> j) & 1
                if kidx == 0: bit = aj ^ bj
                elif kidx == 1: bit = aj & bj
                elif kidx == 2: bit = ((pA + pv) >> j) & 1
                elif kidx == 3: bit = (aj ^ bj) & (1 if (alo + (pv & mask_lo)) >= pow_j else 0)
                else: bit = 1 if (am + (pv & mask)) >= (pow_j << 1) else 0
                if bit: bi |= 1 << u1
            return bi
        if j == 0:
            cert_B("B_s0", ones_s, big3, lambda u: _u2_m(u, 2), lambda u, v: _ev_u1(u, v, 2))
            cert_B("B_c1", ones_cn, big3, lambda u: _u2_m(u, 4), lambda u, v: _ev_u1(u, v, 4))
        else:
            for nm, arr_o, kidx in [(f"B_p{j}", ones_p, 0), (f"B_g{j}", ones_g, 1), (f"B_s{j}", ones_s, 2), (f"B_t{j}", ones_t, 3), (f"B_c{j+1}", ones_cn, 4)]:
                cert_B(nm, arr_o, big3, lambda u, k=kidx: _u2_m(u, k), lambda u, v, k=kidx: _ev_u1(u, v, k))

    b2_filt_by_c3 = {}
    b2_filt_full_cols = {}
    for c3, arr in b2_arrs.items():
        flt = [(bv, 0 if (c3 - u2_wt[u2]) < 0 else (c3 - u2_wt[u2])) for u2, bv in enumerate(arr) if (c3 - u2_wt[u2]) < M1]
        b2_filt_by_c3[c3] = flt
        fls = sorted(flt)
        b2_filt_full_cols[c3] = ([x[0] for x in fls], [p1_ge[x[1]] for x in fls])

    del cnt_cur, b2_full_sorted
    poly_hi = min(M1 + 3, 16) if N3 > 8192 else min(M1 + 1, 14)
    L_w = N1 - 1
    pb_win = [int.from_bytes(struct.pack(f"<{L_w}I", *(p1_ge[ck][N1 - 1 - d] for d in range(L_w))), "little")
              for ck in range(M1)]
    bl = bisect.bisect_left; br = bisect.bisect_right
    for j in range(M1, B_all):
        pow_j = 1 << j; mask_lo = pow_j - 1; mod = pow_j << 1; mask_j1 = mod - 1
        ones_s, ones_cn = [0] * N3, [0] * N3
        u3_ws = u3_wc = None
        off_w = pow_j - N1 + 1
        la_s = la_ones_s[j]
        for c3 in range(K - M3, K + 1):
            us_c3 = u_by_c3[c3]
            n_u = len(us_c3)
            use_poly = (j <= poly_hi) and (n_u * N2 * N1 > 6 * pow_j * mod)
            if use_poly:
                cnt_cb = [[0]*mod for _ in range(M1)]
                for bv, ck in b2_filt_by_c3[c3]:
                    cnt_cb[ck][bv & mask_j1] += 1
                pc_acc = 0
                for ck in range(M1):
                    hb = cnt_cb[ck]
                    if any(hb):
                        pc_acc += _pack_u32_win_a(hb, off_w, L_w, mod) * pb_win[ck]
                acc = _unpack_u32_slice(pc_acc, mod + 2 * L_w, L_w - 1, mod) if pc_acc else [0] * mod
                for u in us_c3:
                    a_j1 = u3_A[u] & mask_j1
                    c_p0 = acc[a_j1]; c_p1 = acc[a_j1 ^ pow_j]
                    ones_s[u] = la_s[u] * N1 - c_p1 + c_p0; ones_cn[u] = c_p1
                    if u3_ws is None and c_p0 + c_p1 > 0: u3_ws = u
                    if u3_wc is None and c_p1 > 0: u3_wc = u
            elif n_u <= 16:
                flt = b2_filt_by_c3[c3]
                for u in us_c3:
                    A = u3_A[u]
                    c_p0 = c_p1 = 0
                    for bv, ck in flt:
                        pA = A + bv; plo = pA & mask_lo
                        if plo >= off_w:
                            cnt1 = p1_ge[ck][pow_j - plo]
                            if cnt1:
                                if pA & pow_j: c_p1 += cnt1
                                else: c_p0 += cnt1
                    ones_s[u] = la_s[u] * N1 - c_p1 + c_p0; ones_cn[u] = c_p1
                    if u3_ws is None and c_p0 + c_p1 > 0: u3_ws = u
                    if u3_wc is None and c_p1 > 0: u3_wc = u
            elif j >= w2[c3]:
                # Every bv < pow_j (bv >> j == 0)! Zero branches inside inner loop!
                keys, ges = b2_filt_full_cols[c3]
                nk = len(keys)
                for u in us_c3:
                    A = u3_A[u]; a_lo = A & mask_lo; aj = 1 if (A & pow_j) else 0
                    lo_r = (off_w - a_lo) & mask_lo; hi_r = (mask_lo - a_lo) & mask_lo
                    if lo_r <= hi_r:
                        d_b = pow_j - a_lo; s_v = 0
                        for i in range(bl(keys, lo_r), br(keys, hi_r)): s_v += ges[i][d_b - keys[i]]
                        c_p1, c_p0 = (s_v, 0) if aj else (0, s_v)
                    else:
                        d_hi = mod - a_lo; d_lo = pow_j - a_lo; s_hi = s_lo = 0
                        for i in range(bl(keys, lo_r), nk): s_hi += ges[i][d_hi - keys[i]]
                        for i in range(0, br(keys, hi_r)): s_lo += ges[i][d_lo - keys[i]]
                        c_p1, c_p0 = (s_lo, s_hi) if aj else (s_hi, s_lo)
                    ones_s[u] = la_s[u] * N1 - c_p1 + c_p0; ones_cn[u] = c_p1
                    if u3_ws is None and c_p0 + c_p1 > 0: u3_ws = u
                    if u3_wc is None and c_p1 > 0: u3_wc = u
            else:
                # Split by (bv & pow_j) so inner loop has ZERO bit-ops and ZERO branches!
                p0 = sorted((bv & mask_lo, ck) for bv, ck in b2_filt_by_c3[c3] if not (bv & pow_j))
                p1 = sorted((bv & mask_lo, ck) for bv, ck in b2_filt_by_c3[c3] if (bv & pow_j))
                k0 = [x[0] for x in p0]; g0 = [p1_ge[x[1]] for x in p0]; nk0 = len(k0)
                k1 = [x[0] for x in p1]; g1 = [p1_ge[x[1]] for x in p1]; nk1 = len(k1)
                for u in us_c3:
                    A = u3_A[u]; a_lo = A & mask_lo; aj = 1 if (A & pow_j) else 0
                    lo_r = (off_w - a_lo) & mask_lo; hi_r = (mask_lo - a_lo) & mask_lo
                    if lo_r <= hi_r:
                        d_b = pow_j - a_lo; s0 = s1 = 0
                        for i in range(bl(k0, lo_r), br(k0, hi_r)): s0 += g0[i][d_b - k0[i]]
                        for i in range(bl(k1, lo_r), br(k1, hi_r)): s1 += g1[i][d_b - k1[i]]
                    else:
                        d_hi = mod - a_lo; d_lo = pow_j - a_lo; s0 = s1 = 0
                        for i in range(0, br(k0, hi_r)): s0 += g0[i][d_lo - k0[i]]
                        for i in range(bl(k1, lo_r), nk1): s0 += g1[i][d_hi - k1[i]]
                        for i in range(0, br(k1, hi_r)): s1 += g1[i][d_lo - k1[i]]
                        for i in range(bl(k0, lo_r), nk0): s1 += g0[i][d_hi - k0[i]]
                    c_p1, c_p0 = (s0, s1) if aj else (s1, s0)
                    ones_s[u] = la_s[u] * N1 - c_p1 + c_p0; ones_cn[u] = c_p1
                    if u3_ws is None and c_p0 + c_p1 > 0: u3_ws = u
                    if u3_wc is None and c_p1 > 0: u3_wc = u
        def _u2_mh(u3_w, is_cn, j=j, pow_j=pow_j, mask_lo=mask_lo, off_w=off_w):
            c3 = u3_c3[u3_w]; A = u3_A[u3_w]; arr = b2_arrs[c3]
            out = []
            for u2, bv in enumerate(arr):
                pA = A + bv; pj = pA & pow_j; plo = pA & mask_lo; ck = c3 - u2_wt[u2]
                if ck >= M1 or plo < off_w: cnt1 = 0
                else:
                    if ck < 0: ck = 0
                    cnt1 = p1_ge[ck][pow_j - plo]
                out.append((cnt1 if pj else 0) if is_cn else ((N1 - cnt1) if pj else cnt1))
            return out
        def _ev_u1h(u3_w, u2_w, is_cn, j=j, pow_j=pow_j, mask_lo=mask_lo):
            c3 = u3_c3[u3_w]; pA = u3_A[u3_w] + b2_arrs[c3][u2_w]
            pj = (pA >> j) & 1; plo = pA & mask_lo; ck = max(0, c3 - u2_wt[u2_w])
            bi = 0
            for u1, pv in enumerate(p1_arrs[ck]):
                cj = 1 if (plo + pv) >= pow_j else 0
                if ((pj & cj) if is_cn else (pj ^ cj)): bi |= 1 << u1
            return bi
        cert_B(f"B_s{j}", ones_s, u3_ws, lambda u: _u2_mh(u, False), lambda u, v: _ev_u1h(u, v, False))
        if j < B_all - 1:
            cert_B(f"B_c{j+1}", ones_cn, u3_wc, lambda u: _u2_mh(u, True), lambda u, v: _ev_u1h(u, v, True))

    return B3 + cnt2 + cnt1 + mux_audited + n_sigs + len(specs_all)

def small_case_test(cases=SMALL_CASES):
    checked = 0
    # 1. Exhaustive build_unrank invariant test across all 15 even & odd D_u small cases
    for m, D in cases:
        check_unrank_invariant(m, D)
        checked += comb(m, D) * m

    # 2a. Branch-covering exhaustive functional-output test of build_query across ALL 15 SMALL_CASES
    #     (both direct D_u and complement m - D_u): verifies ALL C(m, D_u) ranks x (2 + (m - 1)) independent z vectors
    #     (0^M, 1^M, and every unit vector e_k) AND verifies 0 dead gates in build_query!
    for m, D_u in cases:
        M = m - 1
        N_sub = comb(m, D_u)
        w_s = (N_sub - 1).bit_length()
        subs_u = colex_subsets(m, D_u)
        s_cols = [0] * w_s
        for rk in range(N_sub):
            for j in range(w_s):
                if (rk >> j) & 1:
                    s_cols[j] |= 1 << rk
        exp_v = [0] * m
        for rk, Su in enumerate(subs_u):
            for j in Su:
                exp_v[j] |= 1 << rk
        all_mask = (1 << N_sub) - 1
        z_vecs = [0, (1 << M) - 1] + [1 << b for b in range(M)]
        for D_test in (D_u, m - D_u):
            comp = (D_test > m // 2)
            c_q, s_w, z_w, v_raw, q2_w = build_query(m, D_test)
            assert c_q.size(v_raw + q2_w) == sum(1 for nd in c_q.nodes if nd[0] != "in") == Q_unrank(m, D_test) + (m - 1), ("dead_query", m, D_test)
            for z_val in z_vecs:
                cols = s_cols + [(all_mask if ((z_val >> j) & 1) else 0) for j in range(M)]
                out_all, _ = evaluate_sliced(c_q, cols, v_raw + q2_w)
                out_v, out_q2 = out_all[:m], out_all[m:]
                for j in range(m):
                    assert out_v[j] == exp_v[j], ("q_v_mismatch", m, D_test, z_val, j)
                for j in range(1, m):
                    vj_mask = (all_mask ^ exp_v[j]) if comp else exp_v[j]
                    zj_mask = all_mask if ((z_val >> (j - 1)) & 1) else 0
                    assert out_q2[j - 1] == (zj_mask ^ vj_mask), ("q_q2_mismatch", m, D_test, z_val, j)
                checked += N_sub

    # 2b. Full ALL-z exhaustive build_query check across ALL C(m, D_u) * 2^(m-1) (rank, z) pairs at (8, 4) and complement (10, 6)!
    for m, D in ((8, 4), (10, 6)):
        M = m - 1
        D_u = min(D, m - D)
        comp = (D > m // 2)
        c_q, s_w, z_w, v_raw, q2_w = build_query(m, D)
        N_sub = comb(m, D_u)
        w_s = (N_sub - 1).bit_length()
        subs_u = colex_subsets(m, D_u)
        s_cols = [0] * w_s
        for rk in range(N_sub):
            for j in range(w_s):
                if (rk >> j) & 1:
                    s_cols[j] |= 1 << rk
        exp_v = [0] * m
        for rk, Su in enumerate(subs_u):
            for j in Su:
                exp_v[j] |= 1 << rk
        all_mask = (1 << N_sub) - 1
        for z_val in range(1 << M):
            cols = s_cols + [(all_mask if ((z_val >> j) & 1) else 0) for j in range(M)]
            out_all, _ = evaluate_sliced(c_q, cols, v_raw + q2_w)
            out_v, out_q2 = out_all[:m], out_all[m:]
            for j in range(m):
                assert out_v[j] == exp_v[j], ("v_mismatch", m, D, z_val, j)
            for j in range(1, m):
                vj_mask = (all_mask ^ exp_v[j]) if comp else exp_v[j]
                zj_mask = all_mask if ((z_val >> (j - 1)) & 1) else 0
                assert out_q2[j - 1] == (zj_mask ^ vj_mask), ("q2_mismatch", m, D, z_val, j)
            checked += N_sub

    # 3. Exhaustive Z_even, duplicate-free G_pred, and end-to-end 2-server PIR recovery using actual build_query!
    for m, D in ((8, 4), (10, 4), (10, 6)):
        M, r = m - 1, D // 2
        D_u, comp = min(D, m - D), (D > m // 2)
        assert Z_even(m, D) == _sim_mobius_dce(m, D)
        checked += 1

        C_pr, sets_F, out1, out2 = build_reconstruct_preds(m, D)
        vis_pr = set()
        st_pr = [w_id for w_id, _ in out1 + out2 if w_id >= C_pr.n_in]
        while st_pr:
            x = st_pr.pop()
            if x in vis_pr: continue
            vis_pr.add(x)
            nd = C_pr.nodes[x]
            if nd[2] >= C_pr.n_in: st_pr.append(nd[2])
            if nd[3] >= C_pr.n_in: st_pr.append(nd[3])
        assert len(vis_pr) == len(C_pr.nodes) - C_pr.n_in == G_pred(m, D)

        c_q, s_w, z_w, v_raw, q2_w = build_query(m, D)
        w_s = max(1, (comb(m, D_u) - 1).bit_length())
        subs_u = colex_subsets(m, D_u)
        monoms = [tuple(p for p in range(m) if p not in Su) for Su in subs_u] if comp else subs_u
        a_poly = {T: ((idx * 7 + 3) & 1) for idx, T in enumerate(monoms)}
        DS_map = {}
        for y in range(1 << m):
            if y.bit_count() % 2 == 0 and y.bit_count() >= D:
                val = 0
                for T in monoms:
                    if all((y >> p) & 1 for p in T):
                        val ^= a_poly[T]
                DS_map[y >> 1] = val
        s_step = 1 if m <= 8 else 7
        z_step = 1 if m <= 8 else 16
        for rk in range(0, len(monoms), s_step):
            S = monoms[rk]
            s_bits = [(rk >> j) & 1 for j in range(w_s)]
            for z_mask in range(0, 1 << M, z_step):
                z_bits = [(z_mask >> i) & 1 for i in range(M)]
                q_eval = c_q.evaluate(s_bits + z_bits, v_raw + q2_w)
                v_bits = [(1 - b) if comp else b for b in q_eval[:m]]
                q2_bits = q_eval[m:]
                vals = _eval_signed_circ(C_pr, v_bits + z_bits + q2_bits)
                q1_0 = (sum(z_bits) ^ (r & 1)) & 1
                q1_full = [q1_0] + z_bits
                q2_full = [q1_0 ^ v_bits[0]] + q2_bits
                acc = 0
                for idx_f, F in enumerate(sets_F):
                    y1_u = sum((q1_full[p] ^ (1 if p in F else 0)) << (p - 1) for p in range(1, m))
                    y2_u = sum((q2_full[p] ^ (1 if p in F else 0)) << (p - 1) for p in range(1, m))
                    b1 = DS_map.get(y1_u, 1)  # sentinel 1 on trimmed entries to prove masking!
                    b2 = DS_map.get(y2_u, 1)
                    m1 = (vals[out1[idx_f][0]] ^ out1[idx_f][1]) if out1[idx_f][0] >= 0 else out1[idx_f][1]
                    m2 = (vals[out2[idx_f][0]] ^ out2[idx_f][1]) if out2[idx_f][0] >= 0 else out2[idx_f][1]
                    acc ^= (m1 & b1) ^ (m2 & b2)
                assert acc == a_poly[S]
                checked += 1

    # 4. Full 3-Chunk Adaptive Table Ranking audit at (20, 10, 5, 7, 7) with power-of-two w_test = 256 = 2^8 (s = (0, 2, 0))!
    c3, base3, base2, phi1 = _audit_3chunk_small_case(20, 10, 5, 7, 7, w_test=256, seed=1)
    checked += c3
    gc.collect()

    # End-to-end 3-chunk PIR recovery at (20, 10, 5, 7, 7) using actual build_query(20, 10)
    m, D, M3, M2, M1 = 20, 10, 5, 7, 7
    M, K, r = m - 1, D - 1, D // 2
    Nstore = T_cnt(M, K)
    c_q20, _, _, v_raw20, q2_w20 = build_query(m, D)
    w_s20 = (comb(m, D) - 1).bit_length()
    subs20 = colex_subsets(m, D)
    # Build sparse database on 16 active monomials, preprocess trimmed DS20[0..Nstore-1] via 3-chunk bijection!
    active_rks = [rk for rk in range(0, len(subs20), 11549)]
    a_poly20 = {}
    active_masks = []
    for idx_a, rk in enumerate(active_rks):
        S = subs20[rk]
        bit_val = (idx_a * 5 + 1) & 1
        a_poly20[rk] = (S, bit_val)
        if bit_val:
            active_masks.append(sum(1 << p for p in S))
    DS20 = bytearray(Nstore)
    for u_int in range(1 << M):
        if u_int.bit_count() >= K:
            y_mask = (u_int << 1) | (u_int.bit_count() & 1)
            val = 0
            for sm in active_masks:
                if (y_mask & sm) == sm:
                    val ^= 1
            if val:
                DS20[eval_3chunk_addr(u_int, M3, M2, M1, K, base3, base2, phi1)] = 1
    sets_F20 = [F for sz in range(r, -1, -2) for F in combinations(range(m), sz)]
    for rk in active_rks[:6]:
        S, exp_bit = a_poly20[rk]
        s_bits = [(rk >> j) & 1 for j in range(w_s20)]
        for z_mask in (0, 0x55555, 0x7FFFF, 0x2ABCD):
            z_bits = [(z_mask >> i) & 1 for i in range(M)]
            q_ev = c_q20.evaluate(s_bits + z_bits, v_raw20 + q2_w20)
            v_bits = q_ev[:m]
            q2_bits = q_ev[m:]
            q1_0 = (sum(z_bits) ^ (r & 1)) & 1
            q1_full = [q1_0] + z_bits
            q2_full = [q1_0 ^ v_bits[0]] + q2_bits
            a_min = min(S)
            beta = sum(v_bits[p] & q1_full[p] for p in range(m)) & 1
            acc = 0
            for F in sets_F20:
                sz = len(F)
                if sz == r:
                    al1 = 0
                    for idx_p, p in enumerate(F):
                        if all(v_bits[x] for x in F if x != p):
                            if idx_p == 0:
                                hp = q1_full[p] ^ (1 if p == a_min else 0)
                                al1 ^= hp
                            else:
                                al1 ^= q1_full[p]
                    al2 = al1 ^ (1 if all(v_bits[x] for x in F) else 0)
                else:
                    al1 = (1 if all(v_bits[x] for x in F) else 0) & (beta if (r & 1) else (1 - beta))
                    for p in F:
                        if all(v_bits[x] for x in F if x != p):
                            al1 ^= ((1 - v_bits[p]) & q1_full[p])
                    al2 = al1
                y1 = [q1_full[p] ^ (1 if p in F else 0) for p in range(m)]
                y2 = [q2_full[p] ^ (1 if p in F else 0) for p in range(m)]
                u1_int = sum(y1[p] << (p - 1) for p in range(1, m))
                u2_int = sum(y2[p] << (p - 1) for p in range(1, m))
                b1 = DS20[eval_3chunk_addr(u1_int, M3, M2, M1, K, base3, base2, phi1)]
                b2 = DS20[eval_3chunk_addr(u2_int, M3, M2, M1, K, base3, base2, phi1)]
                if sum(y1) >= D:
                    acc ^= al1 & b1
                if sum(y2) >= D:
                    acc ^= al2 & b2
            assert acc == exp_bit
            checked += 1
    del base3, base2, phi1, DS20, c_q20, subs20, sets_F20
    gc.collect()

    # 5. Verify G_pred exact closed form at (12, 6), (14, 8), DS2_shared end-to-end recovery, and ALL PARAMS!
    for m_p, D_p in ((12, 6), (14, 8)):
        Cp, _, o1p, o2p = build_reconstruct_preds(m_p, D_p)
        vis_p = set()
        st_p = [w_id for w_id, _ in o1p + o2p if w_id >= Cp.n_in]
        while st_p:
            x = st_p.pop()
            if x in vis_p: continue
            vis_p.add(x)
            nd = Cp.nodes[x]
            if nd[2] >= Cp.n_in: st_p.append(nd[2])
            if nd[3] >= Cp.n_in: st_p.append(nd[3])
        assert len(vis_p) == len(Cp.nodes) - Cp.n_in == G_pred(m_p, D_p)
        checked += len(vis_p)
        del Cp, vis_p
    # End-to-end DS2_shared routing & shared-copy recovery test (a=2 copies of (8,4) + b=3 copies of (10,4), w_s=4)
    w_s = 4; a_s, b_s = 2, 3
    subs8 = colex_subsets(8, 4); subs10 = colex_subsets(10, 4)
    nA_s, nB_s = w_s * len(subs8), w_s * len(subs10); nZ_s = a_s * nA_s + b_s * nB_s
    dbZ = [((i * 1103515245 + 12345) >> 16) & 1 for i in range(nZ_s)]
    for idx_z in (0, 1, nA_s - 1, nA_s, a_s * nA_s - 1, a_s * nA_s, a_s * nA_s + nB_s + 5, nZ_s - 1):
        flag = 1 if idx_z >= a_s * nA_s else 0
        tA, oA = divmod(idx_z, nA_s)
        tB, oB = divmod((idx_z - a_s * nA_s) % (1 << _rc_index_width(nZ_s)), nB_s)
        outA = dbZ[(tA if tA < a_s else 0) * nA_s + oA]
        outB = dbZ[a_s * nA_s + (tB if tB < b_s else 0) * nB_s + oB]
        assert (outB if flag else outA) == dbZ[idx_z]
        checked += 1
    gc.collect()
    for m_p, D_p, M3_p, M2_p, M1_p in PARAMS:
        checked += _verify_headline_tables(m_p, D_p, M3_p, M2_p, M1_p, w=W, seed=1)
        gc.collect()

    bcr = branch_coverage_report()
    assert all(row["exhaustive_firings"] > 0 for row in bcr if row["params_firings"] > 0)
    return checked


def point(m, D, M3, M2, M1, w=W):
    cf = closed_form_3chunk(m, D, M3, M2, M1, w=w)
    R_main = V(m - 1, D // 2)
    s = dict(
        S=cf["S"],
        R=cf["R"],
        B=cf["B"],
        U=cf["U"],
        GA=cf["GA"],
        GP=w * Z_even(m, D),
        Cq=m - 1,
        Ca=w * R_main,
    )
    GR = G_pred(m, D) + w * (4 * R_main - 1) + 3 * (w - 1)
    return dict(
        family="finite-differences",
        variant="fd-even-weight-trimmed-3chunk-4KiB",
        params=dict(m=m, D=D, M3=M3, M2=M2, M1=M1, k=w),
        source_stated=True,
        n0=w * comb(m, D),
        servers=[s, dict(s)],
        GQ=Q(m, D),
        GR=GR,
        kc="perfect",
        kp="perfect",
    )


def ds2_shared_point(spec1, a, spec2, b, pid, w=W):
    assert a >= 2 and b >= 2
    p1 = point(*spec1, w=w); cf1 = closed_form_3chunk(*spec1, w=w)
    p2 = point(*spec2, w=w); cf2 = closed_form_3chunk(*spec2, w=w)
    def _sh(p, cf, cnt):
        s0 = p["servers"][0]
        S_idx = w * cf["S_idx_blks"]; R_idx = cf["R_idx"]
        R_main = s0["R"] - R_idx; U_idx = s0["U"] - w * R_main
        S_main = s0["S"] - S_idx
        Gp = p["GR"] - w * (4 * R_main - 1) - 3 * (w - 1)
        return dict(
            n0=cnt * p["n0"], S=S_idx + cnt * S_main, R=R_idx + cnt * R_main,
            U=U_idx + cnt * w * R_main, GA=s0["GA"], GP=cnt * s0["GP"],
            Cq=s0["Cq"], Ca=cnt * s0["Ca"], GQ=p["GQ"],
            GR=Gp + cnt * w * (4 * R_main - 1) + 3 * (cnt * w - 1),
        )
    c1, c2 = _sh(p1, cf1, a), _sh(p2, cf2, b)
    nZ = c1["n0"] + c2["n0"]
    sZ = dict(
        S=c1["S"] + c2["S"], R=c1["R"] + c2["R"], B=c1["R"] + c2["R"],
        U=c1["U"] + c2["U"], GA=c1["GA"] + c2["GA"], GP=c1["GP"] + c2["GP"],
        Cq=c1["Cq"] + c2["Cq"], Ca=c1["Ca"] + c2["Ca"],
    )
    GQ_Z = c1["GQ"] + c2["GQ"] + _rc_D(nZ, p1["n0"]) + _rc_E(nZ, c1["n0"]) + _rc_D(nZ, p2["n0"])
    GR_Z = c1["GR"] + c2["GR"] + 3
    return dict(
        id_override=pid, family="finite-differences", variant="fd-even-wt-3chunk-ds2-shared-4KiB",
        params=dict(a=a, b=b, k=w), source_stated=True, n0=nZ,
        servers=[sZ, dict(sZ)], GQ=GQ_Z, GR=GR_Z, kc="perfect", kp="perfect",
    )


PARAMS = [
    (44, 24, 15, 15, 13),
    (42, 22, 15, 13, 13),
    (38, 20, 13, 13, 11),
]

DIRECT_SUMS_K17 = [
    ("ds_1xm44D24_1xds2_2xm42D22_8xm38D20", "m44D24", "ds2_2xm42D22_8xm38D20", 1, 1),
]


def native_points(grid_sizes=None, cap=None, w=W):
    pts = [point(m, D, M3, M2, M1, w) for m, D, M3, M2, M1 in PARAMS]
    pts.append(ds2_shared_point(PARAMS[1], 2, PARAMS[2], 8, "ds2_2xm42D22_8xm38D20", w=w))
    return pts


def _rc_index_width(n):
    return max(1, (n - 1).bit_length())


def _rc_D(n, m):
    l = _rc_index_width(n)
    k = (m & -m).bit_length() - 1
    m_odd = m >> k
    lh = l - k
    d = (m_odd - 1).bit_length()
    if m_odd == 1 or lh < d:
        return 0
    return (
        (2 * d - 1 + max(0, ((1 << d) - 1 - m_odd).bit_length() - 1))
        + (lh - d) * (3 * d - 1)
        - max(0, lh - d - 1) * int(3 * m_odd <= (1 << (d + 1)))
    )


def _rc_E(n, m):
    l = _rc_index_width(n)
    c_val = ((1 << l) - (m % (1 << l))) & ((1 << l) - 1)
    if c_val == 0:
        return 0
    k = (c_val & -c_val).bit_length() - 1
    if m >= (1 << l):
        return 0 if k == l - 1 else (1 + 2 * (l - 2 - k) + 1)
    return 1 + 2 * (l - 1 - k)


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
        bcr = branch_coverage_report()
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
            s1, s2 = p["servers"][0], p["servers"][1]
            s1_arr = [str(s1[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")]
            s2_arr = [str(s2[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")]
            out.append({
                "id": p.get("id_override") or f"m{p['params']['m']}D{p['params']['D']}",
                "n0": str(p["n0"]),
                "s1": s1_arr, "s2": s2_arr,
                "gq": str(p["GQ"]), "gr": str(p["GR"]),
                "kc": "p" if p["kc"] == "perfect" else str(p["kc"]),
                "kp": "p" if p["kp"] == "perfect" else str(p["kp"]),
            })
        by_id = {item["id"]: item for item in out}
        direct_sums = []
        if k == 17:
            def _align(v):
                return ((v + W - 1) // W) * W
            def _sel(pt_d, cnt):
                gr_v = int(pt_d["gr"])
                if cnt == 1:
                    return gr_v
                ca1 = int(pt_d["s1"][7])
                ca2 = int(pt_d["s2"][7])
                return min(gr_v + 3 * (cnt - 1) * (ca1 + ca2), cnt * gr_v + 3 * (cnt - 1))
            n_grid = 10 ** k
            for ds_id, x_id, y_id, a_cnt, b_cnt in DIRECT_SUMS_K17:
                px, py = by_id[x_id], by_id[y_id]
                ds_servers = []
                for skey in ("s1", "s2"):
                    sx = [int(v) for v in px[skey]]
                    sy = [int(v) for v in py[skey]]
                    ds_servers.append([
                        a_cnt * _align(sx[0]) + (b_cnt - 1) * _align(sy[0]) + sy[0],
                        a_cnt * sx[1] + b_cnt * sy[1],
                        a_cnt * sx[2] + b_cnt * sy[2],
                        a_cnt * sx[3] + b_cnt * sy[3],
                        a_cnt * sx[4] + b_cnt * sy[4],
                        a_cnt * sx[5] + b_cnt * sy[5],
                        sx[6] + sy[6],
                        a_cnt * sx[7] + b_cnt * sy[7],
                    ])
                L_ds = (
                    int(px["gq"]) + int(py["gq"])
                    + _rc_D(n_grid, int(px["n0"]))
                    + _rc_E(n_grid, a_cnt * int(px["n0"]))
                    + _rc_D(n_grid, int(py["n0"]))
                    + _sel(px, a_cnt)
                    + _sel(py, b_cnt)
                    + 3
                )
                direct_sums.append({
                    "id": ds_id,
                    "kind": "direct_sum",
                    "x": x_id, "y": y_id,
                    "a": str(a_cnt), "b": str(b_cnt),
                    "n0": str(a_cnt * int(px["n0"]) + b_cnt * int(py["n0"])),
                    "s1": [str(v) for v in ds_servers[0]],
                    "s2": [str(v) for v in ds_servers[1]],
                    "W": str(max(W * s[1] + s[4] for s in ds_servers)),
                    "S": str(max(s[0] for s in ds_servers)),
                    "C": str(max(s[6] + s[7] for s in ds_servers)),
                    "L": str(L_ds),
                    "P": str(max(s[0] + s[5] for s in ds_servers)),
                })
        print(_json.dumps({"mode": "size", "k": k, "count": len(out), "pts": out, "direct_sums": direct_sums}))
    else:
        raise ValueError(f"unknown mode: {mode}")


if __name__ == "__main__":
    _yukon_entrypoint()
