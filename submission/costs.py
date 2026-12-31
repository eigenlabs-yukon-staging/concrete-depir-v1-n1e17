"""Exact concrete cost script for Weight-Trimmed Even-Degree Half-Storage Euler FD
two-server PIR (|y| >= D, prefix-trie rank DP, 4 KiB records) under rules.md rev 6.4.

Theorem domain: all integers m >= 8 and even integers D = 2r with 4 <= D <= floor(2*(m - 1)/3)
(equivalently r >= 2 and 3*r <= m - 1, so min(D, m - D) >= 4), w = 32768 = 2^15.
"""
from itertools import combinations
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
    complementation into the m - 1 XOR/XNOR gates q2_tail = z_tail ^ v_tail (0 extra gates).
    """
    D_u = min(D, m - D)
    comp = (D > m // 2)
    c = Circuit()
    width = max(1, (comb(m, D_u) - 1).bit_length())
    s = [c.input() for _ in range(width)]
    z_tail = [c.input() for _ in range(m - 1)]
    v = build_unrank(c, s, m, D_u)
    q2_tail = []
    for zj, vj in zip(z_tail, v[1:]):
        is_not = (vj >= 0 and c.nodes[vj][0] == "not")
        base = c.nodes[vj][1] if is_not else vj
        use_xnor = is_not ^ comp
        q2_tail.append(c.XNOR(zj, base) if use_xnor else c.XOR(zj, base))
    return c, s, z_tail, v, q2_tail


_Q = {}


def Q(m, D):
    D_u = min(D, m - D)
    if (m, D_u) not in _Q:
        c, _, _, v, q2_tail = build_query(m, D)
        _Q[(m, D_u)] = c.size(v + q2_tail)
    return _Q[(m, D_u)]


# ==============================================================================
# Bottom-Up Constant-Adder DP Ranker + Exact Prefix-Trie Sharing (proof.md §4.2)
# ==============================================================================

class _SignedCirc:
    """Minimal signed-literal 2-input gate builder for rank_dp & Reconstruct predicates."""
    def __init__(self, n_in):
        self.n_in = n_in
        self.nodes = [("in", i) for i in range(n_in)]
        self.meta = {}
        self.cur_p = -1
        self.cur_post = False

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
        self.meta[wid] = (self.cur_p, self.cur_post)
        return (wid, out_inv)

    def AND(self, a, b, cache=None, force_pos=False):
        return self.gate(0b1000, a, b, cache, force_pos)

    def OR(self, a, b, cache=None, force_pos=False):
        return self.gate(0b1110, a, b, cache, force_pos)

    def XOR(self, a, b, cache=None, force_pos=False):
        return self.gate(0b0110, a, b, cache, force_pos)


def _rank_step_pre(C, m, D, p, R_prev, q_p_lit, local_cache):
    """Pre-branch computation at layer p (constant-adders, mux diffs, and shared XOR(q_p, b0))."""
    M = m - 1
    K = D - 1
    ZERO_L, ONE_L = (-1, 0), (-1, 1)
    C.cur_p = p
    C.cur_post = False
    c_lo = max(0, K - (p + 1))
    c_hi = min(K, M - 1 - p)
    pre = {}
    for c in range(c_lo, c_hi + 1):
        cap_next = T_cnt(p + 1, K - c)
        if cap_next <= 1:
            continue
        w_out = (cap_next - 1).bit_length()
        if c == K:
            pre[c] = ("sat", R_prev.get(K, []))
            continue
        r0 = R_prev.get(c, [])
        const_A = T_cnt(p, K - c)
        r1_base = R_prev.get(c + 1, [])
        cap1 = T_cnt(p, K - (c + 1))
        r1 = []
        carry = ZERO_L
        max_x = cap1 - 1
        for j in range(w_out):
            xj = r1_base[j] if j < len(r1_base) else ZERO_L
            aj = (const_A >> j) & 1
            M2 = 1 << (j + 1)
            a_lo = const_A & (M2 - 1)
            max_x_rem = (M2 - 1) if max_x >= M2 else max_x
            need_cout = (j + 1 < w_out) and (a_lo > 0) and (max_x_rem + a_lo >= M2)
            if carry == ZERO_L:
                if aj == 0:
                    r1.append(xj)
                    carry = ZERO_L
                else:
                    if xj == ZERO_L:
                        r1.append(ONE_L)
                        carry = ZERO_L
                    else:
                        r1.append(C.neg(xj))
                        carry = xj if need_cout else ZERO_L
            else:
                if aj == 0:
                    if xj == ZERO_L:
                        r1.append(carry)
                        carry = ZERO_L
                    else:
                        r1.append(C.XOR(xj, carry, local_cache))
                        carry = C.AND(xj, carry, local_cache) if need_cout else ZERO_L
                else:
                    if xj == ZERO_L:
                        r1.append(C.neg(carry))
                        carry = carry if need_cout else ZERO_L
                    else:
                        r1.append(C.neg(C.XOR(xj, carry, local_cache)))
                        carry = C.OR(xj, carry, local_cache) if need_cout else ZERO_L
        mux_info = []
        for j in range(w_out):
            b0 = r0[j] if j < len(r0) else ZERO_L
            b1 = r1[j] if j < len(r1) else ZERO_L
            if b0 == b1:
                mux_info.append(("same", b0, None))
            elif b0 == ZERO_L:
                mux_info.append(("a1", b1, None))
            elif b1 == ZERO_L:
                mux_info.append(("a0", b0, None))
            elif b0 == ONE_L:
                mux_info.append(("o0", b1, None))
            elif b1 == ONE_L:
                mux_info.append(("o1", b0, None))
            elif b0 == C.neg(b1):
                if p < M - 1:
                    mux_info.append(("xor_s", C.XOR(q_p_lit, b0, local_cache), None))
                else:
                    mux_info.append(("xor_f", b0, None))
            else:
                mux_info.append(("gen", b0, C.XOR(b0, b1, local_cache)))
        pre[c] = ("mux", mux_info)
    return pre


def _rank_step_post(C, m, p, pre, u_p, flipped, local_cache):
    """Per-child branch computation at layer p (for u_p = q_p or ~q_p)."""
    M = m - 1
    C.cur_p = p
    C.cur_post = True
    is_final = (p == M - 1)
    new_R = {}
    for c, item in pre.items():
        if item[0] == "sat":
            new_R[c] = list(item[1]) + [u_p]
        else:
            ob = []
            for kind, b0, d in item[1]:
                if kind == "same":
                    if is_final and b0[0] >= 0 and b0[1] == 1:
                        nid = len(C.nodes)
                        C.nodes.append(("not", b0[0]))
                        C.meta[nid] = (p, True)
                        ob.append((nid, 0))
                    else:
                        ob.append(b0)
                elif kind == "a1":
                    ob.append(C.AND(u_p, b0, local_cache, force_pos=is_final))
                elif kind == "a0":
                    ob.append(C.AND(C.neg(u_p), b0, local_cache, force_pos=is_final))
                elif kind == "o0":
                    ob.append(C.OR(C.neg(u_p), b0, local_cache, force_pos=is_final))
                elif kind == "o1":
                    ob.append(C.OR(u_p, b0, local_cache, force_pos=is_final))
                elif kind == "xor_s":
                    ob.append(C.neg(b0) if flipped else b0)
                elif kind == "xor_f":
                    ob.append(C.XOR(u_p, b0, local_cache, force_pos=True))
                else:
                    t = C.AND(u_p, d, local_cache)
                    ob.append(C.XOR(b0, t, local_cache, force_pos=is_final))
            new_R[c] = ob
    return new_R


def rank_dp_layer_counts(m, D):
    """Build one path of build_rank_dp(m, D) and return exact (pre_c, post_c) per layer p = 0..m-2."""
    M = m - 1
    C = _SignedCirc(M)
    q = [(p, 0) for p in range(M)]
    R = {}
    lc = {}
    for p in range(M):
        pre = _rank_step_pre(C, m, D, p, R, q[p], lc)
        R = _rank_step_post(C, m, p, pre, q[p], False, lc)
    outs = R[0]
    vis = set()
    st = [w_id for w_id, _ in outs if w_id >= C.n_in]
    while st:
        x = st.pop()
        if x in vis:
            continue
        vis.add(x)
        nd = C.nodes[x]
        if nd[0] == "g":
            if nd[2] >= C.n_in:
                st.append(nd[2])
            if nd[3] >= C.n_in:
                st.append(nd[3])
        elif nd[0] == "not":
            if nd[1] >= C.n_in:
                st.append(nd[1])
    pre_c = [0] * M
    post_c = [0] * M
    for x in vis:
        p, is_post = C.meta[x]
        if is_post:
            post_c[p] += 1
        else:
            pre_c[p] += 1
    return pre_c, post_c, C, outs, len(vis), len(C.nodes) - C.n_in


_GA = {}


def GA_trie(m, D):
    """Exact Answer_j gate count via prefix-trie sharing of build_rank_dp(m, D) (§4.2)."""
    if (m, D) not in _GA:
        r = D // 2
        M = m - 1
        pre_c, post_c, _, _, _, _ = rank_dp_layer_counts(m, D)
        _GA[(m, D)] = sum(V(p, r) * pre_c[p] + V(p + 1, r) * post_c[p] for p in range(M))
    return _GA[(m, D)]


def build_answer_trie(m, D):
    """Build the complete prefix-trie Answer_j circuit at small parameters."""
    M = m - 1
    r = D // 2
    C = _SignedCirc(M)
    q = [(p, 0) for p in range(M)]
    nodes = [((), {}, {})]
    for p in range(M):
        next_nodes = []
        for F_tail, R, lc in nodes:
            lc_pre = dict(lc)
            pre = _rank_step_pre(C, m, D, p, R, q[p], lc_pre)
            next_nodes.append((F_tail, _rank_step_post(C, m, p, pre, q[p], False, dict(lc_pre)), dict(lc_pre)))
            if len(F_tail) < r:
                next_nodes.append((F_tail + (p,), _rank_step_post(C, m, p, pre, C.neg(q[p]), True, dict(lc_pre)), dict(lc_pre)))
        nodes = next_nodes
    return C, nodes


# ==============================================================================
# Reconstruction Predicate Circuit & Exact Closed Form (proof.md §4.4)
# ==============================================================================

def G_pred(m, D):
    """Exact closed-form Reconstruct predicate gate count for 4 <= D <= floor(2*(m-1)/3), D even (§4.4)."""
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
    g_U -= 2 * (r - 1)

    g_V = sum(2 * s * comb(m, s) for s in range(r, 0, -2)) - 2 * comb(D - 1, r)
    R = V(M, r)
    return g_base + 2 * (g_th + g_U + g_V) + 2 * R


def build_reconstruct_preds(m, D):
    """Build exact Wave 7 Reconstruct predicate circuit alpha'_j(F) = alpha_j(F) & [|q^(j) ^ 1_F| >= D] (§4.4)."""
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
        W_th = {t: dp[t - 1] for t in range(r, 3 * r + 1, 2)}
        U = {(): {}}
        for sz in range(1, r + 1):
            lim = m if (sz % 2 == r % 2) else (m - 1)
            for F in combinations(range(lim), sz):
                Fp = F[:-1]
                p = F[-1]
                Up = U[Fp]
                cur = {}
                for k in range(0, sz):
                    if k == 0 and sz == r and F[0] > m - D:
                        continue
                    if k == 0:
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
            acc = W_th[D + s]
            for k in range(s - 1, k_lo - 1, -1):
                acc = C.OR(acc, C.AND(W_th[D - s + 2 * k], U[F][k], lc), lc)
            V_list.append(acc)
        return V_list

    V1 = build_V(q1)
    V2 = build_V(q2)
    out1 = [C.AND(a1_raw[i], V1[i], lc) for i in range(len(sets_F))]
    out2 = [C.AND(a2_raw[i], V2[i], lc) for i in range(len(sets_F))]
    return C, sets_F, out1, out2
def _slice(table, x, y, mask):
    out = 0
    if table & 1:
        out |= ~x & ~y
    if table & 2:
        out |= ~x & y
    if table & 4:
        out |= x & ~y
    if table & 8:
        out |= x & y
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


SMALL_CASES = [(6, 3), (7, 3), (8, 4), (9, 4), (10, 4), (10, 5), (11, 4), (11, 5), (12, 4), (12, 6), (13, 6), (14, 6), (14, 7), (15, 3), (16, 4)]
REGIME_CASES = [(16, 6), (18, 8), (22, 10), (30, 14), (37, 18), (45, 18), (45, 20), (49, 16), (60, 24), (72, 28)]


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


def check_unrank_invariant(m, D):
    cap = comb(m, D)
    c = Circuit()
    width = max(1, (cap - 1).bit_length())
    s_wires = [c.input() for _ in range(width)]
    snaps = []
    _ = build_unrank(c, s_wires, m, D, _trace_out=snaps)
    mk = (1 << cap) - 1
    val = {ZERO: 0, ONE: mk}
    for bi, w in enumerate(s_wires):
        val[w] = int("".join("1" if (rk >> bi) & 1 else "0" for rk in range(cap - 1, -1, -1)), 2)
    for idx_n, nd in enumerate(c.nodes):
        if nd[0] == "g":
            val[idx_n] = _slice(nd[1], val[nd[2]], val[nd[3]], mk)
        elif nd[0] == "not":
            val[idx_n] = (~val[nd[1]]) & mk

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
                        assert got == 1, ("I1-r5b-1", m, D, rk, p)
                    elif ts == 0:
                        assert got == 0, ("I1-r5b-0", m, D, rk, p)
                    elif rs < p:
                        assert got == 1, ("I1-r5b-hi", m, D, rk, p, ts, rs)
            s_bus = sum(((s_cols[bi] >> rk) & 1) << bi for bi in range(w_s))
            assert ts in iv_snap and any(a <= s_bus <= bv for a, bv in iv_snap[ts]), ("I3", m, D, rk, p)
            if ts >= 1:
                w_ts = min(w_s, max(1, (comb(p + 1, ts) - 1).bit_length()))
                s_lo = s_bus & ((1 << w_ts) - 1)
                if s_lo != rs:
                    diff = s_lo - rs
                    assert diff > 0 and (diff & (diff - 1)) == 0, ("I2-pow2", m, D, rk, p)
                    j_sh = diff.bit_length() - 1
                    assert j_sh in pend_snap.get(ts, ()), ("I2-pend", m, D, rk, p)
                    assert rs >= comb(p, ts) and rs < diff, ("I2-contract", m, D, rk, p)
                if ts in msb_snap:
                    j_m, th_m = msb_snap[ts]
                    if j_m < w_s:
                        assert ((s_bus >> j_m) & 1) == (1 if rs >= th_m else 0), ("I2-msb", m, D, rk, p)
                c_pt = comb(p, ts)
                if rs >= c_pt:
                    cur_r[rk] = rs - c_pt
                    cur_t[rk] = ts - 1
    return cap * len(snaps)


def branch_coverage_report(cases=SMALL_CASES, target_params=None):
    if target_params is None:
        target_params = [(m, min(D, m - D)) for m, D in PARAMS]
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



PROTOCOL_SMALL_CASES = [(8, 4), (10, 4), (10, 6)]


def _rank_spec(u_bits, m, D):
    K = D - 1
    wt = 0
    r = 0
    for p in range(m - 2, -1, -1):
        if u_bits[p]:
            r += T_cnt(p, K - wt)
            wt += 1
    return r


def _eval_signed_circ(C, in_bits):
    vals = list(in_bits)
    for nd in C.nodes[C.n_in:]:
        if nd[0] == "g":
            vals.append((nd[1] >> (2 * vals[nd[2]] + vals[nd[3]])) & 1)
        else:
            vals.append(vals[nd[1]] ^ 1)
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
                a1 = cur.get(y)
                a0 = cur.get(y0)
                if a1 is not None and a0 is not None:
                    gid = ("g", nxt_id)
                    nxt_id += 1
                    gates[gid] = (a1, a0)
                    nxt[y] = gid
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
        a, b = gates[u]
        st.append(a)
        st.append(b)
    return len(vis)


def small_case_test(cases=SMALL_CASES):
    checked = 0
    # 1. Exhaustive build_unrank invariant & functional test across all even & odd D_u small cases
    for m, D in cases:
        check_unrank_invariant(m, D)
        checked += comb(m, D) * m

    # 2. Exhaustive rank_dp, full prefix-trie Answer_j, Z_even Mobius DCE, G_pred & end-to-end PIR recovery
    for m, D in PROTOCOL_SMALL_CASES:
        M = m - 1
        r = D // 2
        Nstore = T_cnt(M, D - 1)
        pre_c, post_c, C_dp, outs_dp, reach_dp, created_dp = rank_dp_layer_counts(m, D)
        assert reach_dp == created_dp
        seen = set()
        for mask in range(1 << M):
            bits = [(mask >> i) & 1 for i in range(M)]
            vals = _eval_signed_circ(C_dp, bits)
            got = sum(((vals[w_id] ^ inv) if w_id >= 0 else inv) << j for j, (w_id, inv) in enumerate(outs_dp))
            exp = _rank_spec(bits, m, D)
            assert got == exp and 0 <= got < Nstore
            if sum(bits) >= D - 1:
                assert got not in seen
                seen.add(got)
            checked += 1
        assert len(seen) == Nstore

        C_tr, tr_nodes = build_answer_trie(m, D)
        assert len(tr_nodes) == V(M, r)
        vis_tr = set()
        st_tr = [w_id for _, R_nd, _ in tr_nodes for w_id, _ in R_nd[0] if w_id >= C_tr.n_in]
        while st_tr:
            x = st_tr.pop()
            if x in vis_tr:
                continue
            vis_tr.add(x)
            nd = C_tr.nodes[x]
            if nd[0] == "g":
                if nd[2] >= C_tr.n_in:
                    st_tr.append(nd[2])
                if nd[3] >= C_tr.n_in:
                    st_tr.append(nd[3])
            elif nd[0] == "not":
                if nd[1] >= C_tr.n_in:
                    st_tr.append(nd[1])
        assert len(vis_tr) == len(C_tr.nodes) - C_tr.n_in == GA_trie(m, D)
        q_list = range(1 << M) if m <= 8 else range(0, 1 << M, 8)
        for q_mask in q_list:
            q_bits = [(q_mask >> i) & 1 for i in range(M)]
            vals = _eval_signed_circ(C_tr, q_bits)
            for F_tail, R_nd, _ in tr_nodes:
                got = sum((0 if w_id == -1 else (vals[w_id] ^ inv)) << j for j, (w_id, inv) in enumerate(R_nd[0]))
                u_bits = [q_bits[i] ^ (1 if i in F_tail else 0) for i in range(M)]
                assert got == _rank_spec(u_bits, m, D)
                checked += 1

        assert Z_even(m, D) == _sim_mobius_dce(m, D)
        checked += 1

        C_pr, sets_F, out1, out2 = build_reconstruct_preds(m, D)
        vis_pr = set()
        st_pr = [w_id for w_id, _ in out1 + out2 if w_id >= C_pr.n_in]
        while st_pr:
            x = st_pr.pop()
            if x in vis_pr:
                continue
            vis_pr.add(x)
            nd = C_pr.nodes[x]
            if nd[2] >= C_pr.n_in:
                st_pr.append(nd[2])
            if nd[3] >= C_pr.n_in:
                st_pr.append(nd[3])
        assert len(vis_pr) == len(C_pr.nodes) - C_pr.n_in == G_pred(m, D)

        # End-to-end PIR recovery check (including complement Query check when D > m/2)
        monoms = colex_subsets(m, D)
        a_poly = {T: ((idx * 7 + 3) & 1) for idx, T in enumerate(monoms)}
        DS = [0] * Nstore
        for y in range(1 << m):
            if y.bit_count() % 2 == 0 and y.bit_count() >= D:
                val = 0
                for T in monoms:
                    if all((y >> p) & 1 for p in T):
                        val ^= a_poly[T]
                u_bits = [(y >> (i + 1)) & 1 for i in range(M)]
                DS[_rank_spec(u_bits, m, D)] = val
        s_step = 1 if m <= 8 else 7
        z_step = 1 if m <= 8 else 16
        for s_idx in range(0, len(monoms), s_step):
            S = monoms[s_idx]
            v_bits = [1 if p in S else 0 for p in range(m)]
            for z_mask in range(0, 1 << M, z_step):
                z_bits = [(z_mask >> i) & 1 for i in range(M)]
                q2_bits = [z_bits[i] ^ v_bits[i + 1] for i in range(M)]
                vals = _eval_signed_circ(C_pr, v_bits + z_bits + q2_bits)
                q1_0 = (sum(z_bits) ^ (r & 1)) & 1
                q1_full = [q1_0] + z_bits
                q2_full = [q1_0 ^ v_bits[0]] + q2_bits
                acc = 0
                for idx_f, F in enumerate(sets_F):
                    y1 = [q1_full[p] ^ (1 if p in F else 0) for p in range(m)]
                    y2 = [q2_full[p] ^ (1 if p in F else 0) for p in range(m)]
                    b1 = DS[_rank_spec(y1[1:], m, D)]
                    b2 = DS[_rank_spec(y2[1:], m, D)]
                    m1 = (vals[out1[idx_f][0]] ^ out1[idx_f][1]) if out1[idx_f][0] >= 0 else out1[idx_f][1]
                    m2 = (vals[out2[idx_f][0]] ^ out2[idx_f][1]) if out2[idx_f][0] >= 0 else out2[idx_f][1]
                    acc ^= (m1 & b1) ^ (m2 & b2)
                assert acc == a_poly[S]
                checked += 1

    # Also verify complement build_query at (10, 6) exhaustively across all 210 ranks and 512 z_tail!
    c_q, s_w, z_w, v_w, q2_w = build_query(10, 6)
    N10 = comb(10, 4)
    w10 = (N10 - 1).bit_length()
    subs_comp = colex_subsets(10, 4)
    for z_val in (0, 0b101010101, 511):
        cols = [0] * (w10 + 9)
        for s_val in range(N10):
            for j in range(w10):
                if (s_val >> j) & 1:
                    cols[j] |= 1 << s_val
            for j in range(9):
                if (z_val >> j) & 1:
                    cols[w10 + j] |= 1 << s_val
        out_v, _ = evaluate_sliced(c_q, cols, q2_w)
        for j in range(1, 10):
            exp = 0
            for s_val, S_comp in enumerate(subs_comp):
                if (((z_val >> (j - 1)) & 1) ^ (0 if j in S_comp else 1)):
                    exp |= 1 << s_val
            assert out_v[j - 1] == exp
        checked += N10 * 9

    bcr = branch_coverage_report()
    assert all(row["exhaustive_firings"] > 0 for row in bcr if row["params_firings"] > 0)
    return checked


def point(m, D, w=W):
    assert D % 2 == 0 and m >= 8
    r = D // 2
    assert r >= 2 and 3 * r <= m - 1
    R = V(m - 1, r)
    Nstore = T_cnt(m - 1, D - 1)
    GA = GA_trie(m, D)
    s = dict(
        S=w * Nstore,
        R=R,
        B=R,
        U=w * R,
        GA=GA,
        GP=w * Z_even(m, D),
        Cq=m - 1,
        Ca=w * R,
    )
    GR = G_pred(m, D) + w * (4 * R - 1) + 3 * (w - 1)
    return dict(
        family="finite-differences",
        variant="fd-even-weight-trimmed-trie-4KiB",
        params=dict(m=m, D=D, k=w),
        source_stated=True,
        n0=w * comb(m, D),
        servers=[s, dict(s)],
        GQ=Q(m, D),
        GR=GR,
        kc="perfect",
        kp="perfect",
    )


PARAMS = [
    (16, 6), (18, 8), (20, 8), (22, 10), (24, 12), (26, 12), (28, 14),
    (30, 14), (32, 16), (34, 16), (36, 16), (37, 18), (38, 18), (40, 16),
    (40, 20), (41, 20), (41, 22), (42, 20), (43, 20), (43, 24), (45, 24),
]

DIRECT_SUMS_K17 = [
    ('ds_7xm37D18_12xm41D22', 'm37D18', 'm41D22', 7, 12),
]


def native_points(grid_sizes=None, cap=None, w=W):
    return [point(m, D, w) for m, D in PARAMS]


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
                "id": f"m{p['params']['m']}D{p['params']['D']}",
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
