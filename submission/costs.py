"""Disjoint-Halves Full-Download Two-Server PIR (Storage & Preprocessing Floor S = P = ceil(n/2), 4 KiB blocks).

Parameters: any integer n0 >= 2.
All quantities are exact integers (standard library only, rules.md rev 6.4).
"""
import hashlib
import json
import sys
from pathlib import Path

W_BLOCK = 32768
ZERO, ONE = -1, -2


class Circuit:
    """Two-input Boolean circuit builder (rules.md §3)."""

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

    def XOR(self, a, b):
        return self.gate(0b0110, a, b)

    def MUX(self, s, a, b):
        """s ? b : a, as a XOR (s AND (a XOR b)): 3 gates."""
        return self.XOR(a, self.AND(s, self.XOR(a, b)))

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


def build_reconstruct(n0):
    """Build exact Reconstruct multiplexer tree selecting bit i of a1 || a2 = x[0..n0-1]: 3*(n0 - 1) gates."""
    assert n0 >= 2
    l = index_width(n0)
    c = Circuit()
    x_wires = [c.input() for _ in range(n0)]
    i_wires = [c.input() for _ in range(l)]
    items = list(x_wires)
    level = 0
    while len(items) > 1:
        nxt = []
        for a in range(0, len(items) - 1, 2):
            nxt.append(c.MUX(i_wires[level], items[a], items[a + 1]))
        if len(items) % 2:
            nxt.append(items[-1])
        items = nxt
        level += 1
    return c, x_wires, i_wires, items[0]


def ceil_div(a, b):
    return (a + b - 1) // b


# Exact grid sizes n = 10^9 .. 10^24
PARAMS = [10 ** k for k in range(9, 25)]


def point(n0):
    assert isinstance(n0, int) and n0 >= 2
    s1_bits = (n0 + 1) // 2
    s2_bits = n0 // 2
    r1 = ceil_div(s1_bits, W_BLOCK)
    r2 = ceil_div(s2_bits, W_BLOCK)
    s1 = (s1_bits, r1, r1, s1_bits, 0, 0, 0, s1_bits)
    s2 = (s2_bits, r2, r2, s2_bits, 0, 0, 0, s2_bits)
    # Canonical ID: e.g. n1e17 for exact power of 10, else n{n0}
    s_n0 = str(n0)
    if s_n0[0] == "1" and set(s_n0[1:]) == {"0"}:
        pid = f"n1e{len(s_n0) - 1}"
    else:
        pid = f"n{n0}"
    return {
        "id": pid,
        "n0": n0,
        "s1": s1,
        "s2": s2,
        "gq": 0,
        "gr": 3 * (n0 - 1),
        "kc": "p",
        "kp": "p",
    }


def native_points():
    return [point(n0) for n0 in PARAMS]


def small_case_test():
    """Verify exact gate count 3*(n0 - 1), zero dead gates, and exhaustive correctness across small even & odd n0."""
    checked = 0
    for n0 in range(2, 13):
        l = index_width(n0)
        c, xw, iw, out = build_reconstruct(n0)
        created = sum(1 for nd in c.nodes if nd[0] != "in")
        reach = c.size([out])
        assert created == reach == 3 * (n0 - 1), f"GR mismatch n0={n0}: {created}, {reach}"
        # Exhaustive over all 2^n0 databases and all n0 indices for n0 <= 9; basis databases for n0 = 10..12
        if n0 <= 9:
            for xm in range(1 << n0):
                xb = bits_of(xm, n0)
                for iv in range(n0):
                    got = c.evaluate(xb + bits_of(iv, l), [out])[0]
                    assert got == ((xm >> iv) & 1), f"Fail n0={n0} x={xm} i={iv}"
                    checked += 1
        else:
            for pos in range(n0):
                xb = [1 if k == pos else 0 for k in range(n0)]
                for iv in range(n0):
                    got = c.evaluate(xb + bits_of(iv, l), [out])[0]
                    assert got == (1 if iv == pos else 0), f"Fail n0={n0} pos={pos} i={iv}"
                    checked += 1
    return {"ok": True, "n0_tested": list(range(2, 13)), "checked": checked}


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
