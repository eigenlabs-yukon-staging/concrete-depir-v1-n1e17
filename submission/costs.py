#!/usr/bin/env python3
"""Block-Aligned 3-Chunk XOR-Triangle Two-Server PIR (Sub-1n Storage, W = n/3 + w + 1).

Exact concrete costs under rules.md revision 6.4 for all integers L >= 2 and even t >= 128:
  w = 32768 (4 KiB block), n_0 = (3L + 2) * w,
  Server 1: S_1 = (3L + 1)*w, R_1 = B_1 = L + 1, U_1 = (L + 1)*w,
            G_A,1 = 1[L & (2L) != 0], G_P,1 = 0, C_q,1 = 2, C_a,1 = (L + 1)*w,
  Server 2: S_2 = (3L + 1)*w, R_2 = B_2 = L + 1, U_2 = (L + 1)*w,
            G_A,2 = 1[L & (2L) != 0], G_P,2 = 3*L*w, C_q,2 = 2, C_a,2 = (L + 1)*w,
  Client:   G_Q = D_3(L) + (4*t - 6) + 7 = D_3(L) + 4*t + 1,
            G_R = (5*L + 6)*w - 3,
  Errors:   kc = "p" (perfect correctness, epsilon_c = 0),
            kp = t  (exact statistical distance 2^{-t} <= 2^{-128}).

Stdlib only (Python 3.12). Reads JSON from stdin:
  {"mode": "small_case_test"}
  {"mode": "size", "k": 17}
"""
import json
import random
import sys

W = 32768
ZERO = -1
ONE = -2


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


# ----------------------------------------------------------------------------- Query, Answer, Reconstruct circuits
def mod3_add(c, x1, x0, y1, y0):
    """Exact 6-gate mod-3 adder on valid pairs in {(0,0)=0, (0,1)=1, (1,0)=2}.
    Returns (s1, s0, e1, e0) where (s1, s0) encodes (x + y) mod 3 and e_k = x_k ^ y_k."""
    e0 = c.XOR(x0, y0)
    e1 = c.XOR(x1, y1)
    u1 = c.OR(x0, e1)
    s1 = c.gate(0b0010, e0, u1)  # ~e0 & u1
    u0 = c.OR(x1, e0)
    s0 = c.gate(0b0010, e1, u0)  # ~e1 & u0
    return s1, s0, e1, e0


def _make_lgate(c):
    ZERO_L, ONE_L = (ZERO, 0), (ZERO, 1)

    def lg(table, a, b, allow_neg=True):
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
        if allow_neg and (table & 1):
            return (c.gate(table ^ 15, wa, wb), 1)
        return (c.gate(table, wa, wb), 0)

    return lg


def _cond_sub_lits(lg, x_lits, K, max_val, out_width, final_nonneg=False):
    """Range-aware trial subtraction of constant K from x in [0, max_val] (0 < K <= max_val).
    Computes q = [x >= K] and r = x - q*K on out_width wires with zero ODCs (proof.md §4.3)."""
    w = len(x_lits)
    tz = (K & -K).bit_length() - 1
    neg = (1 << w) - K
    max_rem_q1 = max_val - K
    need_r_bits = max_rem_q1.bit_length() if max_rem_q1 > 0 else 0
    carry = (ZERO, 0)
    carries = {}
    for j in range(tz, w):
        kb = (neg >> j) & 1
        carries[j] = (carry, kb)
        if j >= need_r_bits and kb == 1 and ((K >> j) & 1) == 0:
            hi_prefix = K & ~((1 << (j + 1)) - 1)
            if (hi_prefix | (1 << j)) > max_val:
                continue
        carry = lg(0b1110, x_lits[j], carry) if kb else lg(0b1000, x_lits[j], carry)
    ql = carry
    rl = []
    for j in range(out_width):
        an = not final_nonneg
        if j < tz:
            rl.append(x_lits[j])
        elif (1 << j) > max_rem_q1:
            if K <= (1 << j):
                rl.append((ZERO, 0))
            else:
                rl.append(lg(0b0100, x_lits[j], ql, allow_neg=an))
        else:
            cy, kb = carries[j]
            flip = lg(0b1000, ql, lg(0b0110, cy, (ZERO, kb)))
            rl.append(lg(0b0110, x_lits[j], flip, allow_neg=an))
    return ql, rl


def build_query(L, t=128):
    """Build exact Query circuit for L >= 2 and even t >= 2 (theorem requires even t >= 128).
    Inputs: blk (block index floor(i/w) in [0, 3L + 2), d_blk wires) and z (t fair coins).
    (Low 15 bits o = i mod w are forwarded straight to client state as pure wiring.)
    Outputs: q1=(r1, r0), q2=(s0, s1), is_rem, use_a2, loc[0..w_loc-1]."""
    if L < 2 or t < 2 or (t % 2) != 0:
        raise ValueError("requires L >= 2 and even t >= 2")
    max_blk = 3 * L + 1
    d_blk = max_blk.bit_length()
    w_rem1 = (2 * L - 1).bit_length()
    w_loc = (L - 1).bit_length()
    c = Circuit()
    blk = [c.input() for _ in range(d_blk)]
    z = [c.input() for _ in range(t)]
    lg = _make_lgate(c)
    blk_lits = [(w, 0) for w in blk]

    # Part A: 2-stage range-aware division of blk in [0, 3L + 2) by L -> (q1, q0, loc)
    q1_blk, rem1 = _cond_sub_lits(lg, blk_lits, 2 * L, max_blk, w_rem1, final_nonneg=False)
    q0_blk, loc_lits = _cond_sub_lits(lg, rem1, L, 2 * L - 1, w_loc, final_nonneg=True)
    for _, neg in loc_lits:
        assert neg == 0
    loc_w = [u for u, _ in loc_lits]
    is_rem = lg(0b1000, q1_blk, q0_blk, allow_neg=False)[0]
    c1 = lg(0b0100, q1_blk, q0_blk, allow_neg=False)[0]
    c0 = lg(0b0010, q1_blk, q0_blk, allow_neg=False)[0]

    # Part B: t-coin balanced binary mod-3 tree (4*t - 6 gates)
    vals = []
    for k in range(t // 2):
        r0_k = c.gate(0b0100, z[2 * k], z[2 * k + 1])  # z_{2k} & ~z_{2k+1}
        r1_k = c.gate(0b0010, z[2 * k], z[2 * k + 1])  # ~z_{2k} & z_{2k+1}
        vals.append((r1_k, r0_k))
    while len(vals) > 1:
        nxt = []
        for idx_i in range(0, len(vals), 2):
            if idx_i + 1 < len(vals):
                s1_i, s0_i, _, _ = mod3_add(c, vals[idx_i][0], vals[idx_i][1], vals[idx_i + 1][0], vals[idx_i + 1][1])
                nxt.append((s1_i, s0_i))
            else:
                nxt.append(vals[idx_i])
        vals = nxt
    r1, r0 = vals[0]

    # Part C: q2 = -(c + r) mod 3 (swap wires of s = c + r) and use_a2 = [r != c] = e0 | e1 (7 gates total)
    s1, s0, e1, e0 = mod3_add(c, c1, c0, r1, r0)
    use_a2 = c.OR(e0, e1)

    outs = [r1, r0, s0, s1, is_rem, use_a2] + loc_w
    return c, blk, z, outs


_DIV_CACHE = {}


def D_3(L):
    """Exact procedure-defined gate count of Part A (blk -> is_rem, c1, c0, loc) for L >= 2."""
    if L not in _DIV_CACHE:
        c, _, _, outs = build_query(L, t=2)
        tot = c.size(outs)
        assert tot == sum(1 for nd in c.nodes if nd[0] != "in")
        assert sum(1 for nd in c.nodes if nd[0] == "not") == 0
        # For t = 2: Part B is 2 gates, Part C is 7 gates -> Part A is tot - 9
        _DIV_CACHE[L] = tot - 9
    return _DIV_CACHE[L]


def G_Q_exact(L, t=128):
    """Exact Query gate count G_Q = D_3(L) + 4*t + 1 for L >= 2, even t >= 2."""
    return D_3(L) + 4 * t + 1


def G_A_exact(L):
    """Exact Answer_j gate count: 1 if L & (2*L) != 0 else 0."""
    return 1 if (L & (2 * L)) else 0


def G_R_exact(L, w=W):
    """Exact Reconstruct gate count: (5*L + 6)*w - 3."""
    return (5 * L + 6) * w - 3


def build_answer_offset(L):
    """Build exact offset circuit computing off = q * L for q = (q1, q0) in {(0,0), (0,1), (1,0)}."""
    d_off = (2 * L).bit_length()
    c = Circuit()
    q1 = c.input()
    q0 = c.input()
    or_q = c.OR(q0, q1) if (L & (2 * L)) else None
    off_wires = []
    for p in range(d_off):
        b1 = (L >> p) & 1
        b2 = ((2 * L) >> p) & 1
        if b1 == 0 and b2 == 0:
            off_wires.append(ZERO)
        elif b1 == 1 and b2 == 0:
            off_wires.append(q0)
        elif b1 == 0 and b2 == 1:
            off_wires.append(q1)
        else:
            off_wires.append(or_q)
    return c, [q1, q0], off_wires


def build_mux_tree(c, strings, sel_wires):
    """Exact 3*(len(strings)-1)*len(strings[0])-gate LSB-first binary MUX tree."""
    cur = [list(s) for s in strings]
    bit_i = 0
    while len(cur) > 1:
        s = sel_wires[bit_i]
        nxt = []
        for idx_i in range(0, len(cur), 2):
            if idx_i + 1 < len(cur):
                a, b = cur[idx_i], cur[idx_i + 1]
                row = []
                for aw, bw in zip(a, b):
                    d = c.XOR(aw, bw)
                    m = c.AND(s, d)
                    row.append(c.XOR(aw, m))
                nxt.append(row)
            else:
                nxt.append(cur[idx_i])
        cur = nxt
        bit_i += 1
    return cur[0]


def build_reconstruct(L, w_blk):
    """Build exact Reconstruct circuit for small-case testing ((5*L + 6)*w_blk - 3 gates)."""
    w_loc = (L - 1).bit_length()
    w_o = (w_blk - 1).bit_length()
    c = Circuit()
    a1_main = [[c.input() for _ in range(w_blk)] for _ in range(L)]
    a1_rem = [c.input() for _ in range(w_blk)]
    a2_main = [[c.input() for _ in range(w_blk)] for _ in range(L)]
    a2_rem = [c.input() for _ in range(w_blk)]
    loc = [c.input() for _ in range(w_loc)]
    o = [c.input() for _ in range(w_o)]
    is_rem = c.input()
    use_a2 = c.input()

    M = []
    for b_i in range(L):
        row = []
        for j in range(w_blk):
            m = c.AND(use_a2, a2_main[b_i][j])
            row.append(c.XOR(a1_main[b_i][j], m))
        M.append(row)
    B_main = build_mux_tree(c, M, loc)
    B_rem = build_mux_tree(c, [a1_rem, a2_rem], [loc[0]])
    B_fin = build_mux_tree(c, [B_main, B_rem], [is_rem])
    out = build_mux_tree(c, [[bit] for bit in B_fin], o)
    in_w = [w for row in a1_main for w in row] + a1_rem + [w for row in a2_main for w in row] + a2_rem + loc + o + [
        is_rem,
        use_a2,
    ]
    return c, in_w, out


# ----------------------------------------------------------------------------- native points & verification
def _L_for_k(k):
    n = 10 ** k
    blocks = (n + W - 1) // W
    return max(2, (blocks - 2 + 2) // 3)


PARAMS = [(_L_for_k(k), 128) for k in range(9, 25)]


def point(L, t=128, w=W):
    if L < 2 or t < 128 or (t % 2) != 0:
        raise ValueError("requires L >= 2 and even t >= 128")
    n0 = (3 * L + 2) * w
    S = (3 * L + 1) * w
    R = L + 1
    GA = G_A_exact(L)
    s1 = dict(S=S, R=R, B=R, U=R * w, GA=GA, GP=0, Cq=2, Ca=R * w)
    s2 = dict(S=S, R=R, B=R, U=R * w, GA=GA, GP=3 * L * w, Cq=2, Ca=R * w)
    return dict(
        family="xor-triangle",
        variant="xor-triangle-3chunk-aligned-4KiB",
        params=dict(L=L, t=t, w=w),
        source_stated=True,
        n0=n0,
        servers=[s1, s2],
        GQ=G_Q_exact(L, t),
        GR=G_R_exact(L, w),
        kc="perfect",
        kp=t,
    )


def native_points(grid_sizes=None, cap=None, w=W):
    return [point(L, t, w) for L, t in PARAMS]


def small_case_test():
    checked = 0
    rng = random.Random(20261231)

    # 1. Exhaustive verification of Query (all blk in [0, 3L+2) x all 2^t coins) + exact privacy distribution for L=2..12, t=4,6
    for L in range(2, 13):
        for t in (4, 6):
            cq, blk, z, outs = build_query(L, t=t)
            exp_gq = G_Q_exact(L, t)
            assert cq.size(outs) == sum(1 for nd in cq.nodes if nd[0] != "in") == exp_gq
            assert sum(1 for nd in cq.nodes if nd[0] == "not") == 0
            d_blk = len(blk)
            w_loc = (L - 1).bit_length()
            n_coins = 1 << t
            # Check every blk and every coin assignment!
            for b_val in range(3 * L + 2):
                q1_hist = [0, 0, 0]
                q2_hist = [0, 0, 0]
                for zv in range(n_coins):
                    in_b = [(b_val >> j) & 1 for j in range(d_blk)] + [(zv >> j) & 1 for j in range(t)]
                    res = cq.evaluate(in_b, outs)
                    r_val = 2 * res[0] + res[1]
                    q2_val = 2 * res[2] + res[3]
                    ir_v, ua_v = res[4], res[5]
                    loc_v = sum(res[6 + j] << j for j in range(w_loc))
                    exp_ir = 1 if b_val >= 3 * L else 0
                    exp_c = 0 if exp_ir else (b_val // L)
                    exp_loc = b_val % L
                    exp_r = zv % 3
                    exp_q2 = (-exp_c - exp_r) % 3
                    exp_ua = 1 if exp_r != exp_c else 0
                    assert (r_val, q2_val, ir_v, ua_v, loc_v) == (exp_r, exp_q2, exp_ir, exp_ua, exp_loc)
                    q1_hist[r_val] += 1
                    q2_hist[q2_val] += 1
                    checked += 1
                # Exact marginal distributions: one entry is (2^t + 2)/3, two entries are (2^t - 1)/3
                M = (n_coins - 1) // 3
                assert q1_hist == [M + 1, M, M]
                exp_c = 0 if b_val >= 3 * L else (b_val // L)
                exp_q2_hist = [M, M, M]
                exp_q2_hist[(-exp_c) % 3] = M + 1
                assert q2_hist == exp_q2_hist

        # Answer offset circuit verification for L=2..12
        ca, q_in, off_w = build_answer_offset(L)
        assert ca.size([u for u in off_w if u >= 0]) == G_A_exact(L)
        for qv in range(3):
            bits = ca.evaluate([(qv >> 1) & 1, qv & 1], off_w)
            got_off = sum(bit << p for p, bit in enumerate(bits))
            assert got_off == qv * L
            checked += 1

    # 2. Full End-to-End Protocol (Query + Answer_1 + Answer_2 + Reconstruct) for L=2..7, w_blk in {2, 4}
    for L in range(2, 8):
        for w_blk in (2, 4):
            n0 = (3 * L + 2) * w_blk
            cq, blk, z, q_outs = build_query(L, t=4)
            ca, q_in, off_w = build_answer_offset(L)
            cr, r_in, r_out = build_reconstruct(L, w_blk)
            assert cr.size(r_out) == sum(1 for nd in cr.nodes if nd[0] != "in") == G_R_exact(L, w_blk)
            for _ in range(128):
                x = [rng.randrange(2) for _ in range(n0)]
                DS1 = [x[b_i * w_blk:(b_i + 1) * w_blk] for b_i in range(3 * L + 1)]
                Y_blks = [
                    [x[(L + b_i) * w_blk + j] ^ x[(2 * L + b_i) * w_blk + j] for j in range(w_blk)]
                    for b_i in range(L)
                ] + [
                    [x[(2 * L + b_i) * w_blk + j] ^ x[b_i * w_blk + j] for j in range(w_blk)]
                    for b_i in range(L)
                ] + [
                    [x[b_i * w_blk + j] ^ x[(L + b_i) * w_blk + j] for j in range(w_blk)]
                    for b_i in range(L)
                ]
                DS2 = Y_blks + [x[(3 * L + 1) * w_blk:(3 * L + 2) * w_blk]]
                i_val = rng.randrange(n0)
                b_idx, o_idx = i_val // w_blk, i_val % w_blk
                zv = rng.randrange(16)
                q_in_bits = [(b_idx >> j) & 1 for j in range(len(blk))] + [(zv >> j) & 1 for j in range(4)]
                qv = cq.evaluate(q_in_bits, q_outs)
                off1 = sum(bit << p for p, bit in enumerate(ca.evaluate([qv[0], qv[1]], off_w)))
                off2 = sum(bit << p for p, bit in enumerate(ca.evaluate([qv[2], qv[3]], off_w)))
                a1 = [bit for t_i in range(L) for bit in DS1[off1 + t_i]] + DS1[3 * L]
                a2 = [bit for t_i in range(L) for bit in DS2[off2 + t_i]] + DS2[3 * L]
                o_bits = [(o_idx >> j) & 1 for j in range((w_blk - 1).bit_length())]
                got = cr.evaluate(a1 + a2 + qv[6:] + o_bits + [qv[4], qv[5]], r_out)[0]
                assert got == x[i_val], ("E2E", L, w_blk, i_val)
                checked += 1

    # 3. Verify Query + Answer_offset on all 16 PARAMS (including headline L = 1,017,252,604,166, t = 128)
    for L, t in PARAMS:
        cq, blk, z, outs = build_query(L, t=t)
        assert cq.size(outs) == sum(1 for nd in cq.nodes if nd[0] != "in") == G_Q_exact(L, t)
        assert sum(1 for nd in cq.nodes if nd[0] == "not") == 0
        d_blk = len(blk)
        w_loc = (L - 1).bit_length()
        boundary_blks = [0, 1, L - 1, L, L + 1, 2 * L - 1, 2 * L, 2 * L + 1, 3 * L - 1, 3 * L, 3 * L + 1]
        test_blks = boundary_blks + [rng.randrange(3 * L + 2) for _ in range(32)]
        for b_val in test_blks:
            zv = rng.getrandbits(t)
            in_b = [(b_val >> j) & 1 for j in range(d_blk)] + [(zv >> j) & 1 for j in range(t)]
            res = cq.evaluate(in_b, outs)
            r_val = 2 * res[0] + res[1]
            q2_val = 2 * res[2] + res[3]
            ir_v, ua_v = res[4], res[5]
            loc_v = sum(res[6 + j] << j for j in range(w_loc))
            exp_ir = 1 if b_val >= 3 * L else 0
            exp_c = 0 if exp_ir else (b_val // L)
            assert (r_val, q2_val, ir_v, ua_v, loc_v) == (zv % 3, (-exp_c - (zv % 3)) % 3, exp_ir, 1 if (zv % 3) != exp_c else 0, b_val % L)
            checked += 1
        ca, _, off_w = build_answer_offset(L)
        assert ca.size([u for u in off_w if u >= 0]) == G_A_exact(L)
        for qv in range(3):
            got_off = sum(bit << p for p, bit in enumerate(ca.evaluate([(qv >> 1) & 1, qv & 1], off_w)))
            assert got_off == qv * L
            checked += 1

    return checked


def _yukon_entrypoint():
    raw = sys.stdin.read().strip()
    if not raw:
        for p in native_points():
            s1, s2 = p["servers"]
            print(
                p["params"],
                f"n0={p['n0']:,}",
                f"W={W * s1['R'] + s1['GA']:,}",
                f"S={s1['S']:,}",
                f"L={p['GQ'] + p['GR']:,}",
            )
        return
    req = json.loads(raw)
    mode = req.get("mode")
    if mode == "small_case_test":
        checked = small_case_test()
        print(json.dumps({"mode": "small_case_test", "passed": True, "checked": checked}))
    elif mode == "size":
        k = int(req["k"])
        pts = native_points()
        out = []
        for idx_k, p in enumerate(pts, start=9):
            s1, s2 = p["servers"]
            out.append({
                "id": f"tri1e{idx_k}",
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
