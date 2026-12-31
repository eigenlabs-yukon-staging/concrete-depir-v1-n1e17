"""Two-Server CGKS 3D Cube PIR (no preprocessing, 4 KiB read blocks) — exact concrete costs (rules.md rev 6.4).

Parameters: any integers m1, m2, m3 >= 2; database size n0 = m1 * m2 * m3.
All quantities are exact integers (standard library only).
"""
import hashlib
import json
import sys
from pathlib import Path

W_BLOCK = 32768
ZERO, ONE = -1, -2


# ----------------------------------------------------------------------------- minimal exact Boolean circuit builder
class Circuit:
    """Two-input Boolean circuit builder (rules.md §3): folds constants, single-arg gates, f(x, x), f(x, ~x),
    and merges identical gates."""

    def __init__(self):
        self.nodes = []  # ("in",) or ("g", table, a, b) or ("not", a)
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
        """table: 4-bit integer where bit (2*x + y) is f(x, y)."""
        consts = {ZERO: 0, ONE: 1}
        if a in consts and b in consts:
            return ONE if ((table >> (2 * consts[a] + consts[b])) & 1) else ZERO
        if a in consts or b in consts:
            if a in consts:
                x = consts[a]
                g0, g1 = (table >> (2 * x)) & 1, (table >> (2 * x + 1)) & 1
                w = b
            else:
                y = consts[b]
                g0, g1 = (table >> y) & 1, (table >> (2 + y)) & 1
                w = a
            if g0 == g1:
                return ONE if g0 else ZERO
            return w if (g0, g1) == (0, 1) else self.NOT(w)
        if a == b:
            g0, g1 = table & 1, (table >> 3) & 1
            if g0 == g1:
                return ONE if g0 else ZERO
            return a if (g0, g1) == (0, 1) else self.NOT(a)
        na, nb = self.nodes[a], self.nodes[b]
        if (na[0] == "not" and na[1] == b) or (nb[0] == "not" and nb[1] == a):
            if na[0] == "not" and na[1] == b:
                w, g0, g1 = b, (table >> 2) & 1, (table >> 1) & 1
            else:
                w, g0, g1 = a, (table >> 1) & 1, (table >> 2) & 1
            if g0 == g1:
                return ONE if g0 else ZERO
            return w if (g0, g1) == (0, 1) else self.NOT(w)
        if a > b:
            a, b = b, a
            table = sum(((table >> (2 * y + x)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if table == 0:
            return ZERO
        if table == 0b1111:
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
        if key not in self.memo:
            self.nodes.append(key)
            self.memo[key] = len(self.nodes) - 1
        return self.memo[key]

    def AND(self, a, b):
        return self.gate(0b1000, a, b)

    def OR(self, a, b):
        return self.gate(0b1110, a, b)

    def XOR(self, a, b):
        return self.gate(0b0110, a, b)

    def XNOR(self, a, b):
        return self.gate(0b1001, a, b)

    def size(self, outputs):
        seen, stack = set(), [o for o in outputs if o >= 0]
        while stack:
            v = stack.pop()
            if v in seen:
                continue
            seen.add(v)
            nd = self.nodes[v]
            if nd[0] == "g":
                if nd[2] >= 0:
                    stack.append(nd[2])
                if nd[3] >= 0:
                    stack.append(nd[3])
            elif nd[0] == "not":
                if nd[1] >= 0:
                    stack.append(nd[1])
        return sum(1 for v in seen if self.nodes[v][0] != "in")

    def evaluate(self, values, outputs):
        val = {ZERO: 0, ONE: 1}
        for idx, v in zip(self.inputs, values):
            val[idx] = v
        for i, nd in enumerate(self.nodes):
            if nd[0] == "g":
                val[i] = (nd[1] >> (2 * val[nd[2]] + val[nd[3]])) & 1
            elif nd[0] == "not":
                val[i] = 1 - val[nd[1]]
        return [val[o] for o in outputs]


def index_width(n):
    return max(1, (n - 1).bit_length())


def bits_of(value, width):
    return [(value >> p) & 1 for p in range(width)]


def from_bits(bits):
    return sum(b << p for p, b in enumerate(bits))


# ----------------------------------------------------------------------------- Query subcircuits & exact closed forms
def build_divmod_for_onehot(c, x, m, n_max, feeds_onehot=True):
    """Exact range-aware carry-delta restoring long division of x in [0, n_max) by constant m >= 2,
    where n_max = q_cnt * m with integer q_cnt >= 2 (proof.md §4.2).

    Returns (q_wires[0..l_q-1], r_wires[0..l_r-1]), LSB first.
    When feeds_onehot=True and m != 2^t + 1 (so m_R = m - 2^floor(log2(m-1)) >= 2), at the final step
    j = 0, bit p = d - 1 uses delta = carries[d - 1] (since ge = 0 and cp = 1 implies r_low >= m_R, where
    build_onehot_clean does not observe r's MSB).
    """
    k = (m & -m).bit_length() - 1
    m_odd = m >> k
    q_cnt = n_max // m
    assert n_max == q_cnt * m and q_cnt >= 2 and m >= 2
    l_q = index_width(q_cnt)
    if m_odd == 1:
        return x[k:k + l_q], x[:k]

    x_hi = x[k:]
    lh = len(x_hi)
    d = (m_odd - 1).bit_length()
    small_m = (3 * m_odd <= (1 << (d + 1)))
    m_R = m - (1 << (k + d - 1))
    r, rmax = [], 0
    reduced = False
    q_hi = [ZERO] * lh

    for j in range(lh - 1, -1, -1):
        xv = [x_hi[j]] + r
        xmax = ((n_max - 1) >> (k + j)) if not reduced else (2 * rmax + 1)
        if xmax < m_odd:
            r, rmax = xv, xmax
            continue
        reduced = True
        w_diff = (xmax - m_odd).bit_length()
        w_xv = len(xv)
        neg_w = (1 << w_xv) - m_odd
        diff_mask = (1 << (m_odd ^ xmax).bit_length()) - 1
        or_mask = m_odd | xmax | diff_mask

        carry = ZERO
        carries = [ZERO] * w_xv
        for p in range(w_xv):
            carries[p] = carry
            kb = (neg_w >> p) & 1
            xp = xv[p]
            if (m_odd >> p) == (xmax >> p) and ((m_odd >> p) & 1) == 0:
                continue
            carry = c.AND(xp, carry) if kb == 0 else c.OR(xp, carry)
        ge = carry
        q_hi[j] = ge

        new_r = []
        for p in range(d):
            if p >= w_diff:
                if ((or_mask >> p) & 1) == 0:
                    new_r.append(xv[p])
                else:
                    new_r.append(c.gate(0b0100, xv[p], ge))
            elif p == 0 or (j > 0 and p == d - 1 and small_m):
                new_r.append(c.XOR(xv[p], ge))
            elif j == 0 and p == d - 1 and feeds_onehot and m_R >= 2:
                new_r.append(c.XOR(xv[p], carries[p]))
            else:
                kb = (neg_w >> p) & 1
                cp = carries[p]
                delta = c.gate(0b0100 if kb else 0b1000, ge, cp)
                new_r.append(c.XOR(xv[p], delta))
        r = new_r
        rmax = m_odd - 1

    return q_hi[:l_q], x[:k] + r


def divmod_gates(n_max, m):
    """Exact closed-form gate count of build_divmod_for_onehot(c, x, m, n_max, feeds_onehot=True) (proof.md §4.2)."""
    k = (m & -m).bit_length() - 1
    m_odd = m >> k
    if m_odd == 1:
        return 0
    q_cnt = n_max // m
    assert n_max == q_cnt * m and q_cnt >= 2 and m >= 2
    l = index_width(n_max)
    lh = l - k
    d = (m_odd - 1).bit_length()
    small_m = (3 * m_odd <= (1 << (d + 1)))
    m_R = m - (1 << (k + d - 1))
    j0 = index_width(q_cnt) - 1  # largest j with ((n_max - 1) >> (k + j)) >= m_odd
    xmax0 = (n_max - 1) >> (k + j0)
    w_xv0 = lh - j0
    w_diff0 = (xmax0 - m_odd).bit_length()
    diff_mask0 = (1 << (m_odd ^ xmax0).bit_length()) - 1
    or_mask0 = m_odd | xmax0 | diff_mask0

    g_carry0 = sum(
        1 for p in range(1, w_xv0)
        if not ((m_odd >> p) == (xmax0 >> p) and ((m_odd >> p) & 1) == 0)
    )
    g_rem0 = 0
    for p in range(d):
        if p >= w_diff0:
            if ((or_mask0 >> p) & 1) == 1:
                g_rem0 += 1
        elif p == 0 or (j0 > 0 and p == d - 1 and small_m) or (j0 == 0 and p == d - 1 and m_R >= 2):
            g_rem0 += 1
        else:
            g_rem0 += 2

    tot = g_carry0 + g_rem0
    if j0 >= 1:
        tot += (j0 - 1) * (3 * d - 1 - int(small_m))
        tot += 3 * d - 1 - int(m_R >= 2)
    return tot


def build_full_pow2_lits(c, x_bits, k):
    """Exact one-hot decoder for x in [0, 2^k) (k >= 1): returns 2^k signed literals (wire, neg), 2*2^k - 4 gates."""
    assert k >= 1
    if k == 1:
        return [(x_bits[0], 1), (x_bits[0], 0)]

    def rec(en_lit, bit_idx):
        b = x_bits[bit_idx]
        if en_lit is None:
            en_L, en_R = (b, 1), (b, 0)
        else:
            ew, eneg = en_lit
            en_L = (c.gate(0b0001 if eneg else 0b0100, ew, b), 0)
            en_R = (c.gate(0b0010 if eneg else 0b1000, ew, b), 0)
        if bit_idx == 0:
            return [en_L, en_R]
        return rec(en_L, bit_idx - 1) + rec(en_R, bit_idx - 1)

    return rec(None, k - 1)


def build_onehot_clean(c, x_bits, m):
    """Exact LSB-shared range-aware one-hot decoder for x in [0, m) (m >= 2) (proof.md §4.2).
    Returns list of m signed literals (wire, neg) using dec_gates(m) gates."""
    assert m >= 2
    if (m & (m - 1)) == 0:
        return build_full_pow2_lits(c, x_bits, m.bit_length() - 1)
    k = (m - 1).bit_length() - 1  # 2^k < m < 2^(k+1)
    m_R = m - (1 << k)
    low = build_full_pow2_lits(c, x_bits[:k], k)
    msb = x_bits[k]
    out = [None] * m
    if m_R == 1:
        ew, eneg = low[0]
        out[0] = (c.gate(0b0001 if eneg else 0b0100, ew, msb), 0)
        for j in range(1, 1 << k):
            out[j] = low[j]
        out[1 << k] = (msb, 0)
    else:
        for j in range(m_R):
            ew, eneg = low[j]
            out[j] = (c.gate(0b0001 if eneg else 0b0100, ew, msb), 0)
            out[(1 << k) + j] = (c.gate(0b0010 if eneg else 0b1000, ew, msb), 0)
        for j in range(m_R, 1 << k):
            out[j] = low[j]
    return out


def dec_gates(m):
    """Exact gate count of build_onehot_clean(c, x_bits, m) for m >= 2:
    0 if m = 2; 2m - 5 if m = 2^k + 1 (k >= 1); else 2m - 4."""
    assert m >= 2
    if m == 2:
        return 0
    if ((m - 1) & (m - 2)) == 0:
        return 2 * m - 5
    return 2 * m - 4


def GQ(m1, m2, m3):
    """Exact closed-form gate count of Query(m1, m2, m3) (proof.md §4.2)."""
    n0 = m1 * m2 * m3
    return (
        divmod_gates(n0, m3)
        + divmod_gates(m1 * m2, m2)
        + dec_gates(m1)
        + dec_gates(m2)
        + dec_gates(m3)
        + (m1 + m2 + m3)
    )


def GA(m1, m2, m3):
    """Exact closed-form gate count of Answer_j(m1, m2, m3) (proof.md §4.3)."""
    return 4 * m1 * m2 * m3 + 4 * m1 * m2 - m1 - m2 - m3


def GR(m1, m2, m3):
    """Exact closed-form gate count of Reconstruct(m1, m2, m3) (proof.md §4.4)."""
    return 3 * (m1 + m2 + m3) - 1


def build_query(m1, m2, m3):
    """Build exact Query circuit for (m1, m2, m3)."""
    n0 = m1 * m2 * m3
    l = index_width(n0)
    M = m1 + m2 + m3
    c = Circuit()
    i_wires = [c.input() for _ in range(l)]
    z_wires = [c.input() for _ in range(M)]
    q12, i3 = build_divmod_for_onehot(c, i_wires, m3, n0, True)
    i1, i2 = build_divmod_for_onehot(c, q12, m2, m1 * m2, True)
    lits = (
        build_onehot_clean(c, i1, m1)
        + build_onehot_clean(c, i2, m2)
        + build_onehot_clean(c, i3, m3)
    )
    q2_wires = [c.XNOR(zk, wk) if neg else c.XOR(zk, wk) for zk, (wk, neg) in zip(z_wires, lits)]
    return c, i_wires, z_wires, lits, q2_wires


def build_answer(m1, m2, m3):
    """Build exact Answer_j circuit for (m1, m2, m3)."""
    c = Circuit()
    x = [[[c.input() for _ in range(m3)] for _ in range(m2)] for _ in range(m1)]
    q1 = [c.input() for _ in range(m1)]
    q2 = [c.input() for _ in range(m2)]
    q3 = [c.input() for _ in range(m3)]

    T12 = []
    for a1 in range(m1):
        row = []
        for a2 in range(m2):
            acc = c.AND(x[a1][a2][0], q3[0])
            for a3 in range(1, m3):
                acc = c.XOR(acc, c.AND(x[a1][a2][a3], q3[a3]))
            row.append(acc)
        T12.append(row)

    A1 = []
    for a1 in range(m1):
        acc = c.AND(T12[a1][0], q2[0])
        for a2 in range(1, m2):
            acc = c.XOR(acc, c.AND(T12[a1][a2], q2[a2]))
        A1.append(acc)

    A2 = []
    for a2 in range(m2):
        acc = c.AND(T12[0][a2], q1[0])
        for a1 in range(1, m1):
            acc = c.XOR(acc, c.AND(T12[a1][a2], q1[a1]))
        A2.append(acc)

    q12 = [[c.AND(q1[a1], q2[a2]) for a2 in range(m2)] for a1 in range(m1)]
    A3 = []
    for a3 in range(m3):
        acc = None
        for a1 in range(m1):
            for a2 in range(m2):
                tm = c.AND(x[a1][a2][a3], q12[a1][a2])
                acc = tm if acc is None else c.XOR(acc, tm)
        A3.append(acc)

    return c, x, q1, q2, q3, A1 + A2 + A3


def build_reconstruct_on(c, e_lits, a1_wires, a2_wires):
    """Append Reconstruct circuit onto circuit c using client state signed literals e_lits."""
    d = [c.XOR(u, v) for u, v in zip(a1_wires, a2_wires)]
    u = [c.gate(0b0100 if neg else 0b1000, dt, wk) for dt, (wk, neg) in zip(d, e_lits)]
    acc = u[0]
    for ut in u[1:]:
        acc = c.XOR(acc, ut)
    return acc


# ----------------------------------------------------------------------------- native points (10^9 .. 10^24)
# Exact factorizations of 10^k (k = 9..24) minimizing C = 2*(m1 + m2 + m3) and m1*m2 at S = 10^k = 1.00n.
PARAMS = [
    (1_000, 1_000, 1_000),
    (2_000, 2_000, 2_500),
    (4_000, 5_000, 5_000),
    (10_000, 10_000, 10_000),
    (20_000, 20_000, 25_000),
    (40_000, 50_000, 50_000),
    (100_000, 100_000, 100_000),
    (200_000, 200_000, 250_000),
    (400_000, 500_000, 500_000),
    (1_000_000, 1_000_000, 1_000_000),
    (2_000_000, 2_000_000, 2_500_000),
    (4_000_000, 5_000_000, 5_000_000),
    (10_000_000, 10_000_000, 10_000_000),
    (20_000_000, 20_000_000, 25_000_000),
    (40_000_000, 50_000_000, 50_000_000),
    (100_000_000, 100_000_000, 100_000_000),
]


def point(m1, m2, m3):
    assert isinstance(m1, int) and isinstance(m2, int) and isinstance(m3, int)
    assert m1 >= 2 and m2 >= 2 and m3 >= 2
    n0 = m1 * m2 * m3
    R = (n0 + W_BLOCK - 1) // W_BLOCK
    M = m1 + m2 + m3
    ga = GA(m1, m2, m3)
    s_rec = (n0, R, R, n0, ga, 0, M, M)
    return {
        "id": f"c{m1}x{m2}x{m3}",
        "n0": n0,
        "s1": s_rec,
        "s2": s_rec,
        "gq": GQ(m1, m2, m3),
        "gr": GR(m1, m2, m3),
        "kc": "p",
        "kp": "p",
    }


def native_points():
    return [point(m1, m2, m3) for m1, m2, m3 in PARAMS]


# ----------------------------------------------------------------------------- small-case verification
def small_case_test():
    """Verify exact closed forms, zero dead gates, functional correctness, and end-to-end recovery."""
    import random

    total_checks = 0

    # 1. Verify Query (divmod + one-hot + XORs) created == reachable == GQ(m1,m2,m3) and exhaustive functional
    #    correctness on diverse small cubes including powers of 2, 2^k+1, 2^k-1, small_m True/False, and j0=0 (m1=2).
    query_cases = [
        (2, 2, 2), (2, 2, 3), (2, 3, 2), (3, 2, 2), (2, 3, 3), (3, 3, 2), (3, 3, 3),
        (2, 2, 5), (2, 3, 5), (3, 3, 5), (3, 4, 5), (4, 5, 5), (5, 5, 5),
        (2, 4, 7), (2, 6, 7), (2, 7, 3), (2, 9, 5), (2, 10, 3), (2, 16, 3), (2, 17, 3),
        (3, 5, 7), (4, 6, 9), (5, 7, 9),
    ]
    for m1, m2, m3 in query_cases:
        n0 = m1 * m2 * m3
        l = index_width(n0)
        M = m1 + m2 + m3
        c, i_w, z_w, lits, q2_w = build_query(m1, m2, m3)
        created = sum(1 for nd in c.nodes if nd[0] != "in")
        reach = c.size(q2_w)
        want_gq = GQ(m1, m2, m3)
        assert created == reach == want_gq, f"GQ mismatch ({m1},{m2},{m3}): {created}, {reach}, {want_gq}"
        # Exhaustive index verification with z=0 and z=all-1s
        for z_bit in (0, 1):
            z_vals = [z_bit] * M
            for iv in range(n0):
                i3v = iv % m3
                t = iv // m3
                i2v = t % m2
                i1v = t // m2
                out = c.evaluate(bits_of(iv, l) + z_vals, q2_w)
                want = (
                    [(1 if k == i1v else 0) ^ z_bit for k in range(m1)]
                    + [(1 if k == i2v else 0) ^ z_bit for k in range(m2)]
                    + [(1 if k == i3v else 0) ^ z_bit for k in range(m3)]
                )
                assert out == want, f"Query func fail ({m1},{m2},{m3}) i={iv} z={z_bit}"
                total_checks += M

    # 2. Verify divmod_gates closed form against built divmod circuits for ALL 16 listed PARAMS (10^9..10^24)
    #    plus boundary + random functional spot checks on the headline (400000, 500000, 500000).
    for m1, m2, m3 in PARAMS:
        n0 = m1 * m2 * m3
        l = index_width(n0)
        c = Circuit()
        ib = [c.input() for _ in range(l)]
        q12, i3 = build_divmod_for_onehot(c, ib, m3, n0, True)
        i1, i2 = build_divmod_for_onehot(c, q12, m2, m1 * m2, True)
        created = sum(1 for nd in c.nodes if nd[0] != "in")
        reach = c.size(i1 + i2 + i3)
        want = divmod_gates(n0, m3) + divmod_gates(m1 * m2, m2)
        assert created == reach == want, f"divmod mismatch ({m1},{m2},{m3}): {created}, {reach}, {want}"
        total_checks += 1
        if (m1, m2, m3) == (400_000, 500_000, 500_000):
            rng = random.Random(2026)
            spot = list(range(64)) + list(range(n0 - 64, n0)) + [rng.randrange(n0) for _ in range(256)]
            for iv in spot:
                out = c.evaluate(bits_of(iv, l), i1 + i2 + i3)
                l1, l2 = len(i1), len(i2)
                v1 = from_bits(out[:l1])
                v2 = from_bits(out[l1:l1 + l2])
                v3 = from_bits(out[l1 + l2:])
                want3 = iv % m3
                t = iv // m3
                want2 = t % m2
                want1 = t // m2
                assert v1 == want1
                for got, wv, mv in [(v2, want2, m2), (v3, want3, m3)]:
                    km = (mv - 1).bit_length() - 1
                    mR = mv - (1 << km)
                    assert (got & ((1 << km) - 1)) == (wv & ((1 << km) - 1))
                    if (wv & ((1 << km) - 1)) < mR:
                        assert got == wv
                total_checks += 3

    # 3. Verify Answer_j and Reconstruct exact gate counts + end-to-end recovery across ALL 2^n0 databases
    #    (by F_2-linearity over all n0 basis databases) on (2,2,2), (2,2,3), (2,3,3), (3,3,3).
    rng = random.Random(17)
    for m1, m2, m3 in [(2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (3, 3, 3)]:
        n0 = m1 * m2 * m3
        M = m1 + m2 + m3
        l = index_width(n0)
        ca, xa, qa1, qa2, qa3, a_outs = build_answer(m1, m2, m3)
        created_a = sum(1 for nd in ca.nodes if nd[0] != "in")
        reach_a = ca.size(a_outs)
        assert created_a == reach_a == GA(m1, m2, m3), f"GA mismatch ({m1},{m2},{m3})"

        cq, iq_w, zq_w, lits, q2_w = build_query(m1, m2, m3)
        base_q = cq.size(q2_w)
        a1_w = [cq.input() for _ in range(M)]
        a2_w = [cq.input() for _ in range(M)]
        rec_out = build_reconstruct_on(cq, lits, a1_w, a2_w)
        created_tot = sum(1 for nd in cq.nodes if nd[0] != "in")
        reach_tot = cq.size(q2_w + [rec_out])
        assert created_tot == reach_tot == base_q + GR(m1, m2, m3), f"GR mismatch ({m1},{m2},{m3})"

        # Exhaustive over all basis databases, all indices, and all coins (for n0=8) or sampled coins
        coin_samples = (
            [bits_of(zm, M) for zm in range(1 << M)]
            if n0 == 8
            else [[0] * M, [1] * M] + [[rng.randint(0, 1) for _ in range(M)] for _ in range(8)]
        )
        for db_idx in range(n0):
            db = [1 if k == db_idx else 0 for k in range(n0)]
            for z_vals in coin_samples:
                ans1 = ca.evaluate(db + z_vals, a_outs)
                for iv in range(n0):
                    q2_vals = cq.evaluate(bits_of(iv, l) + z_vals + [0] * (2 * M), q2_w)
                    ans2 = ca.evaluate(db + q2_vals, a_outs)
                    got = cq.evaluate(bits_of(iv, l) + z_vals + ans1 + ans2, [rec_out])[0]
                    assert got == db[iv], f"E2E fail ({m1},{m2},{m3}) db={db_idx} i={iv}"
                    total_checks += 1

    return {
        "ok": True,
        "query_cases": len(query_cases),
        "params_verified": len(PARAMS),
        "checked": total_checks,
    }


def _str_point(pt):
    return {
        "id": pt["id"],
        "n0": str(pt["n0"]),
        "s1": [str(x) for x in pt["s1"]],
        "s2": [str(x) for x in pt["s2"]],
        "gq": str(pt["gq"]),
        "gr": str(pt["gr"]),
        "kc": str(pt["kc"]),
        "kp": str(pt["kp"]),
    }


def _main():
    req = json.load(sys.stdin)
    mode = req["mode"]
    if mode == "small_case_test":
        out = small_case_test()
    elif mode == "size":
        k = int(req["k"])
        pts = native_points()
        out = {
            "k": k,
            "n": str(10 ** k),
            "costs_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            "pts": [_str_point(p) for p in pts],
        }
    else:
        raise ValueError(f"unknown mode: {mode}")
    json.dump(out, sys.stdout)
    sys.stdout.write("\n")


if __name__ == "__main__":
    _main()
