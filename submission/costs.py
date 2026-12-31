#!/usr/bin/env python3
"""Block-Interleaved 4-Chunk Odd/Even Hadamard Two-Server PIR (Perfect Privacy, S = 2n, W = n/4).

Exact concrete costs under rules.md revision 6.4 for all integers L >= 1 (w = 32768 = 4 KiB block, n_0 = 4*L*w):
  Server 1: S_1 = 8*L*w, R_1 = B_1 = L, U_1 = L*w, G_A,1 = 0, G_P,1 = 6*L*w, C_q,1 = 3, C_a,1 = L*w,
  Server 2: S_2 = 7*L*w, R_2 = B_2 = L, U_2 = L*w, G_A,2 = 0, G_P,2 = 7*L*w, C_q,2 = 3, C_a,2 = L*w,
  Client:   G_Q = 11, G_R = 5*L*w - 3,
  Errors:   kc = "p" (perfect correctness), kp = "p" (perfect privacy, 3 fair coins).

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


class Circuit:
    """DAG of 2-input Boolean gates, with constant folding and structural CSE."""

    def __init__(self):
        self.nodes = []
        self.seen = {}

    def input(self):
        i = len(self.nodes)
        self.nodes.append(("in",))
        return i

    def gate(self, table, a, b):
        if a > b:
            a, b = b, a
            table = sum(((table >> (2 * y + x)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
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
        return sum(1 for u in reach if self.nodes[u][0] != "in")

    def evaluate(self, input_bits, outputs):
        vals = {ZERO: 0, ONE: 1}
        it = iter(input_bits)
        for i, nd in enumerate(self.nodes):
            if nd[0] == "in":
                vals[i] = next(it)
            else:
                vals[i] = (nd[1] >> (2 * vals[nd[2]] + vals[nd[3]])) & 1
        return [vals[u] for u in outputs]


def build_query():
    """Exact 11-gate Query circuit (independent of L!).
    Inputs: c0, c1 (2-bit chunk index from index bits 15, 16) and u0, u1, u2 (3 fair coins).
    Outputs: q1 = (u0, u1, u2), q2 = (q2_0, q2_1, q2_2), use_a2.
    (Remaining index bits (o, loc) are forwarded straight to client state as pure wiring.)"""
    c = Circuit()
    c0, c1 = c.input(), c.input()
    u0, u1, u2 = c.input(), c.input(), c.input()
    e0 = c.gate(0b0001, c1, c0)  # ~c1 & ~c0
    e1 = c.gate(0b0010, c1, c0)  # ~c1 & c0
    e2 = c.gate(0b0100, c1, c0)  # c1 & ~c0
    d0 = c.XOR(u0, e0)
    d1 = c.XOR(u1, e1)
    d2 = c.XOR(u2, e2)
    use_a2 = c.OR(c.OR(d0, d1), d2)
    q2_0 = c.gate(0b0010, d0, use_a2)  # ~d0 & use_a2
    q2_1 = c.gate(0b0010, d1, use_a2)  # ~d1 & use_a2
    q2_2 = c.gate(0b0010, d2, use_a2)  # ~d2 & use_a2
    return c, [c0, c1], [u0, u1, u2], [u0, u1, u2, q2_0, q2_1, q2_2, use_a2]


def build_preprocess_bit(server):
    """Exact per-bit preprocessing circuit for 4 database bits (x0, x1, x2, x3).
    Server 1: 6 XORs producing all 8 odd-weight linear combinations (index u in 0..7).
    Server 2: 7 XORs producing all 7 nonzero even-weight linear combinations (index v in 0..6, mask = 7 - v)."""
    c = Circuit()
    x0, x1, x2, x3 = c.input(), c.input(), c.input(), c.input()
    if server == 1:
        a = c.XOR(x0, x1)
        b = c.XOR(x2, x3)
        # u = 0..7 -> low 3 bits are (m2, m1, m0), m3 = 1 ^ m2 ^ m1 ^ m0:
        # 0: 1000 (x3), 1: 0001 (x0), 2: 0010 (x1), 3: 1011 (a^x3),
        # 4: 0100 (x2), 5: 1101 (x0^b), 6: 1110 (x1^b), 7: 0111 (a^x2)
        outs = [x3, x0, x1, c.XOR(a, x3), x2, c.XOR(x0, b), c.XOR(x1, b), c.XOR(a, x2)]
        return c, [x0, x1, x2, x3], outs
    else:
        p01 = c.XOR(x0, x1)  # 0011 (d_low=3 -> v=4)
        p02 = c.XOR(x0, x2)  # 0101 (d_low=5 -> v=2)
        p12 = c.XOR(x1, x2)  # 0110 (d_low=6 -> v=1)
        p03 = c.XOR(x0, x3)  # 1001 (d_low=1 -> v=6)
        p13 = c.XOR(x1, x3)  # 1010 (d_low=2 -> v=5)
        p23 = c.XOR(x2, x3)  # 1100 (d_low=4 -> v=3)
        p0123 = c.XOR(p01, p23)  # 1111 (d_low=7 -> v=0)
        outs = [p0123, p12, p02, p23, p01, p13, p03]
        return c, [x0, x1, x2, x3], outs


def build_mux_tree(c, bits, sel_wires):
    """Exact 3*(len(bits)-1)-gate LSB-first binary MUX tree."""
    cur = list(bits)
    bit_i = 0
    while len(cur) > 1:
        s = sel_wires[bit_i]
        nxt = []
        for idx_i in range(0, len(cur), 2):
            if idx_i + 1 < len(cur):
                a, b = cur[idx_i], cur[idx_i + 1]
                nxt.append(c.XOR(a, c.AND(s, c.XOR(a, b))))
            else:
                nxt.append(cur[idx_i])
        cur = nxt
        bit_i += 1
    return cur[0]


def build_reconstruct(L, w_blk):
    """Build exact Reconstruct circuit (5*L*w_blk - 3 gates)."""
    N = L * w_blk
    d_sel = (N - 1).bit_length()
    c = Circuit()
    a1 = [c.input() for _ in range(N)]
    a2 = [c.input() for _ in range(N)]
    sel = [c.input() for _ in range(d_sel)]
    use_a2 = c.input()
    M = [c.XOR(a1[k], c.AND(use_a2, a2[k])) for k in range(N)]
    out = build_mux_tree(c, M, sel)
    return c, a1 + a2 + sel + [use_a2], [out]


def _L_for_k(k):
    n = 10 ** k
    return (n + 4 * W - 1) // (4 * W)


PARAMS = [_L_for_k(k) for k in range(9, 25)]


def point(L, w=W):
    if L < 1:
        raise ValueError("requires L >= 1")
    n0 = 4 * L * w
    s1 = dict(S=8 * L * w, R=L, B=L, U=L * w, GA=0, GP=6 * L * w, Cq=3, Ca=L * w)
    s2 = dict(S=7 * L * w, R=L, B=L, U=L * w, GA=0, GP=7 * L * w, Cq=3, Ca=L * w)
    return dict(
        family="hadamard-4chunk",
        variant="hadamard-4chunk-interleaved-4KiB",
        params=dict(L=L, w=w),
        source_stated=True,
        n0=n0,
        servers=[s1, s2],
        GQ=11,
        GR=5 * L * w - 3,
        kc="perfect",
        kp="perfect",
    )


def native_points(grid_sizes=None, cap=None, w=W):
    return [point(L, w) for L in PARAMS]


def small_case_test():
    checked = 0
    # 1. Exhaustive verification of 11-gate Query + exact perfect privacy histograms (all 4 c x 8 u = 32 inputs)
    cq, cw, uw, qouts = build_query()
    assert cq.size(qouts) == sum(1 for nd in cq.nodes if nd[0] != "in") == 11
    cp1, xw1, o1 = build_preprocess_bit(1)
    cp2, xw2, o2 = build_preprocess_bit(2)
    assert cp1.size(o1) == sum(1 for nd in cp1.nodes if nd[0] != "in") == 6
    assert cp2.size(o2) == sum(1 for nd in cp2.nodes if nd[0] != "in") == 7

    for cv in range(4):
        h1, h2 = [0] * 8, [0] * 7
        for uv in range(8):
            res = cq.evaluate([cv & 1, (cv >> 1) & 1, uv & 1, (uv >> 1) & 1, (uv >> 2) & 1], qouts)
            q1v = res[0] | (res[1] << 1) | (res[2] << 2)
            q2v = res[3] | (res[4] << 1) | (res[5] << 2)
            ua = res[6]
            assert 0 <= q1v < 8 and 0 <= q2v < 7
            h1[q1v] += 1
            h2[q2v] += 1
            # Verify recovery across ALL 16 4-bit databases!
            for db4 in range(16):
                xb = [(db4 >> j) & 1 for j in range(4)]
                s1_bits = cp1.evaluate(xb, o1)
                s2_bits = cp2.evaluate(xb, o2)
                got = s1_bits[q1v] ^ (ua & s2_bits[q2v])
                assert got == xb[cv], (cv, uv, db4, got, xb[cv])
                checked += 1
        assert h1 == [1] * 8
        assert h2 == [2, 1, 1, 1, 1, 1, 1]

    # 2. Full End-to-End protocol verification with interleaved blocks + Reconstruct for L = 1..5, w_blk in {2, 4}
    rng = random.Random(20261231)
    for L in range(1, 6):
        for w_blk in (2, 4):
            N = L * w_blk
            n0 = 4 * N
            cr, r_in, r_out = build_reconstruct(L, w_blk)
            assert cr.size(r_out) == sum(1 for nd in cr.nodes if nd[0] != "in") == 5 * N - 3
            d_sel = (N - 1).bit_length()
            b_o = (w_blk - 1).bit_length()
            for _ in range(128):
                x = [rng.randrange(2) for _ in range(n0)]
                # Index layout: bits [0..b_o-1] = o, bits [b_o..b_o+1] = c, bits [b_o+2..] = loc
                DS1 = [[0] * w_blk for _ in range(8 * L)]
                DS2 = [[0] * w_blk for _ in range(7 * L)]
                for t_i in range(L):
                    for o_i in range(w_blk):
                        xb = [x[((t_i << (b_o + 2)) | (c_i << b_o) | o_i)] for c_i in range(4)]
                        s1b = cp1.evaluate(xb, o1)
                        s2b = cp2.evaluate(xb, o2)
                        for u_i in range(8):
                            DS1[8 * t_i + u_i][o_i] = s1b[u_i]
                        for v_i in range(7):
                            DS2[7 * t_i + v_i][o_i] = s2b[v_i]
                i_val = rng.randrange(n0)
                o_i = i_val & (w_blk - 1)
                c_i = (i_val >> b_o) & 3
                loc_i = i_val >> (b_o + 2)
                uv = rng.randrange(8)
                res = cq.evaluate([c_i & 1, (c_i >> 1) & 1, uv & 1, (uv >> 1) & 1, (uv >> 2) & 1], qouts)
                q1v = res[0] | (res[1] << 1) | (res[2] << 2)
                q2v = res[3] | (res[4] << 1) | (res[5] << 2)
                ua = res[6]
                a1 = [bit for t_i in range(L) for bit in DS1[8 * t_i + q1v]]
                a2 = [bit for t_i in range(L) for bit in DS2[7 * t_i + q2v]]
                sel_val = (loc_i << b_o) | o_i
                sel_bits = [(sel_val >> j) & 1 for j in range(d_sel)]
                got = cr.evaluate(a1 + a2 + sel_bits + [ua], r_out)[0]
                assert got == x[i_val], ("E2E", L, w_blk, i_val)
                checked += 1
    return checked


def _yukon_entrypoint():
    raw = sys.stdin.read().strip()
    if not raw:
        for p in native_points():
            s1, s2 = p["servers"]
            print(p["params"], f"n0={p['n0']:,}", f"W={W * s1['R']:,}", f"S={s1['S']:,}")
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
                "id": f"had4_1e{idx_k}",
                "n0": str(p["n0"]),
                "s1": [str(s1[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "s2": [str(s2[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "gq": str(p["GQ"]),
                "gr": str(p["GR"]),
                "kc": "p",
                "kp": "p",
            })
        print(json.dumps({"mode": "size", "k": k, "n": str(10 ** k), "pts": out}))
    else:
        raise SystemExit(f"unknown mode: {mode!r}")


if __name__ == "__main__":
    _yukon_entrypoint()
