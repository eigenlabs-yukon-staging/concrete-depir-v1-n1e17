# Block-Interleaved 4-Chunk Odd/Even Hadamard Two-Server PIR (Perfect Privacy, S = 2n, W = n/4)

> Written against `rules.md` revision 6.4, sections 2 to 8. Every cost below is exact for the explicit Boolean
> circuits constructed in §4 and implemented in `costs.py`.

Notation. `w = 32768 = 2^{15}` (one 4 KiB block). `[N] = {0, …, N − 1}`. All bit arithmetic is over `F_2`; `⊕` is
XOR, `∧` is AND, `∨` is OR.

---

## 0. The Theorem

**Theorem.** Let `L ≥ 1` be any integer, and put `w = 32768` and `n_0 = 4 L w`. There is a two-server PIR scheme for
databases of `n_0` bits with **perfect correctness** (`ε_c = 0`, `kc = "p"`) and **perfect one-server privacy**
(`ε_p = 0`, `kp = "p"`), using only `3` fair coins, whose circuits have exact per-server quantities:

| Quantity | Server 1 (8 odd-weight XORs) | Server 2 (7 nonzero even-weight XORs) |
|---|---|---|
| `S_j` (bits stored) | `8 L w = 2 n_0` | `7 L w = 1.75 n_0` |
| `R_j` (read nodes) | `L` | `L` |
| `B_j` (distinct blocks read) | `L` | `L` |
| `U_j` (distinct stored bits used) | `L w` | `L w` |
| `G_A,j` (answer gates) | `0` | `0` |
| `G_P,j` (preprocessing gates) | `6 L w` | `7 L w` |
| `C_q,j`, `C_a,j` (message lengths) | `3`, `L w` | `3`, `L w` |

and exact closed-form client gate counts:

    G_Q = 11,      G_R = 5 L w − 3.

Hence the five scored costs are:

    W = L w = n_0 / 4,
    S = 8 L w = 2 n_0,
    C = 3 + L w,
    L = 5 L w + 8,
    P = 14 L w = 3.5 n_0,

with `ε_c = ε_p = 0` (`kc = "p"`, `kp = "p"`).

### Headline Point at `n = 10^{17}`: `pad(had4_1e17)` (`L = 762,939,453,125`)

Because `10^{17} / (4 · 32768) = 10^{17} / 131,072 = 762,939,453,125` is an exact integer, setting
`L = 762,939,453,125` hits `n_0 = 10^{17}` **exactly** with zero padding:
- `L w = 25,000,000,000,000,000`, `S_1 = 200,000,000,000,000,000` (`2.00 n`), `S_2 = 175,000,000,000,000,000` (`1.75 n`).
- `G_P,1 = 150,000,000,000,000,000`, `G_P,2 = 175,000,000,000,000,000`, so `P_1 = P_2 = 350,000,000,000,000,000`.
- `G_Q = 11`, `G_R = 124,999,999,999,999,997`.

Exact headline scored costs at `n = 10^{17}`:
- `W = 25,000,000,000,000,000` (`n / 4`, **2.00× lower** than `50,000,000,000,000,000` inside `S ≤ 2 n`!)
- `S = 200,000,000,000,000,000` (`2.00 n` exact)
- `C = 25,000,000,000,000,003`
- `L = 125,000,000,000,000,008`
- `P = 350,000,000,000,000,000`
- `kc = "p"`, `kp = "p"`.

---

## 1. The Scheme and Block-Interleaved Layout

**Index decomposition (zero gates).** The input index `i ∈ [4 L w]` arrives as `⌈log_2(4 L w)⌉` unsigned binary
wires (LSB first). Split `i` by pure wiring into:
- `o = i mod w ∈ [w]` (bits `0 .. 14`, in-block bit offset),
- `c = (i ≫ 15) mod 4 ∈ {0, 1, 2, 3}` (bits `15, 16`: `c = (c_1, c_0)`, chunk index),
- `loc = i ≫ 17 ∈ [L]` (remaining high bits, block-group index).
Write `X_c[t]` (`c ∈ [4], t ∈ [L]`) for the `w`-bit block whose bit `o` is `x_{(t ≪ 17) | (c ≪ 15) | o}`.

**Block-interleaved server storage (`DS_1`, `DS_2`).** For each block-group `t ∈ [L]`:
- **Server 1 (`8 L` aligned 4 KiB blocks, `S_1 = 8 L w`):** stores the 8 odd-weight bitwise XORs of
  `(X_0[t], X_1[t], X_2[t], X_3[t])` at block addresses `8 t + u` (`u ∈ [8]`), where `u = (u_2, u_1, u_0)` names
  the odd-weight mask `M_1(u) = (m_3, u_2, u_1, u_0) ∈ {0, 1}^4` with `m_3 = 1 ⊕ u_2 ⊕ u_1 ⊕ u_0`:
  - `u = 0 (1000)`: `X_3[t]`, `u = 1 (0001)`: `X_0[t]`, `u = 2 (0010)`: `X_1[t]`, `u = 3 (1011)`: `X_0[t] ⊕ X_1[t] ⊕ X_3[t]`,
  - `u = 4 (0100)`: `X_2[t]`, `u = 5 (1101)`: `X_0[t] ⊕ X_2[t] ⊕ X_3[t]`, `u = 6 (1110)`: `X_1[t] ⊕ X_2[t] ⊕ X_3[t]`, `u = 7 (0111)`: `X_0[t] ⊕ X_1[t] ⊕ X_2[t]`.
- **Server 2 (`7 L` aligned 4 KiB blocks, `S_2 = 7 L w`):** stores the 7 nonzero even-weight bitwise XORs at block
  addresses `7 t + v` (`v ∈ [7]`), where `v` names the even-weight mask `M_2(v) = (d_3, d_2, d_1, d_0)` with
  `(d_2, d_1, d_0) = 7 − v ∈ {1, …, 7}` and `d_3 = d_2 ⊕ d_1 ⊕ d_0`:
  - `v = 0 (1111)`: `X_0 ⊕ X_1 ⊕ X_2 ⊕ X_3`, `v = 1 (0110)`: `X_1 ⊕ X_2`, `v = 2 (0101)`: `X_0 ⊕ X_2`,
    `v = 3 (1100)`: `X_2 ⊕ X_3`, `v = 4 (0011)`: `X_0 ⊕ X_1`, `v = 5 (1010)`: `X_1 ⊕ X_3`, `v = 6 (1001)`: `X_0 ⊕ X_3`.

**Query.** On `(c_1, c_0)` and 3 fair coins `u = (u_2, u_1, u_0) ∈ [8]`:
1. Form the low 3 bits of `d = M_1(u) ⊕ e_c`: `d_0 = u_0 ⊕ [c = 0]`, `d_1 = u_1 ⊕ [c = 1]`, `d_2 = u_2 ⊕ [c = 2]`.
2. Set `use_a2 = d_0 ∨ d_1 ∨ d_2 = [M_1(u) ≠ e_c]` and `q_2 = (¬d_2 ∧ use_a2, ¬d_1 ∧ use_a2, ¬d_0 ∧ use_a2) ∈ [7]`.
3. Send `q_1 = u` (3 bits) to Server 1 and `q_2` (3 bits) to Server 2; keep `(loc, o, use_a2)` in client state.

**Answer.** Because of the block-interleaved layout:
- Server 1 issues `L` read nodes with offset `q_1 ∈ [8]` (3 wires directly, **zero gates**) and hard-wired constant
  bases `0, 8, 16, …, 8(L − 1)` (all addresses `8 t + q_1 ∈ [8 L]` are distinct), forwarding all `L w` bits verbatim.
- Server 2 issues `L` read nodes with offset `q_2 ∈ [7]` (3 wires directly, **zero gates**) and hard-wired constant
  bases `0, 7, 14, …, 7(L − 1)` (all addresses `7 t + q_2 ∈ [7 L]` are distinct), forwarding all `L w` bits verbatim.

**Reconstruct.** Compute `M[k] = a_1[k] ⊕ (use_a2 ∧ a_2[k])` for `k ∈ [L w]` and select bit `(loc ≪ 15) | o` via an
LSB-first `(L w)`-way MUX tree.

---

## 2. Perfect Correctness (`ε_c = 0`)

Fix any `x ∈ {0, 1}^{n_0}`, index `i` with `(loc, c, o)`, and coins `u ∈ [8]`. Because `M_1(u)` has odd weight and
`e_c` has weight `1`, `d = M_1(u) ⊕ e_c` has even weight, so its top bit is `d_3 = d_2 ⊕ d_1 ⊕ d_0` and `d` is
uniquely determined by `(d_2, d_1, d_0)`.
- If `(d_2, d_1, d_0) = (0, 0, 0)`: then `d = 0000`, so `M_1(u) = e_c` and `use_a2 = 0`. Thus `M = a_1` holds `X_c`.
- If `(d_2, d_1, d_0) ≠ (0, 0, 0)`: then `use_a2 = 1` and `q_2 = (¬d_2, ¬d_1, ¬d_0) = 7 − (d_2, d_1, d_0) ∈ [7]`,
  whose stored mask is `M_2(q_2) = d = M_1(u) ⊕ e_c`. Thus `M = a_1 ⊕ a_2` has mask `M_1(u) ⊕ (M_1(u) ⊕ e_c) = e_c`,
  again holding `X_c`.
In both cases, selecting bit `(loc ≪ 15) | o` of `M` outputs `X_c[loc][o] = x_i` on every `(x, i, u)`: `ε_c = 0`. ∎

---

## 3. Perfect One-Server Privacy (`ε_p = 0`)

Fix any index `i` (hence chunk `c ∈ [4]`). Over uniform `u ∈ [8]`:
- **Server 1:** `q_1 = u` is uniform on `[8]` (`Pr[q_1 = u] = 1/8` for every `u ∈ [8]`), independent of `c`.
- **Server 2:** As `u` ranges over `[8]`, `M_1(u)` ranges bijectively over all 8 odd-weight vectors, so
  `d = M_1(u) ⊕ e_c` ranges bijectively over all 8 even-weight vectors, hence `(d_2, d_1, d_0)` ranges bijectively
  over `{0, 1, …, 7}` (each with probability `1/8`). Both `(0, 0, 0)` and `(1, 1, 1)` map to `q_2 = 0`, while each
  `v ∈ {1, …, 6}` has the unique preimage `7 − v`. Therefore, for **every** `c ∈ [4]`:

      Pr[q_2 = 0 | c] = 2/8,      Pr[q_2 = v | c] = 1/8   (v = 1, …, 6).

Because Server 2's query distribution is **identical** for every index `i` (and Server `j` runs a deterministic circuit
on `(DS_j, q_j)`), one-server privacy is **perfect**: `ε_p = 0` (`kp = "p"`). ∎

---

## 4. Circuits and Exact Gate Counts

Every gate is a Boolean function of at most two input bits (cost 1); wires, fan-out, and constants are free (rules §3).

### 4.1 Preprocessing (`G_P,1 = 6 L w`, `G_P,2 = 7 L w`)
Per bit position across `(x_0, x_1, x_2, x_3)` (`L w` independent positions):
- **Server 1 (`6` XORs/bit):** `a = x_0 ⊕ x_1`, `b = x_2 ⊕ x_3`, and the 4 weight-3 outputs `a ⊕ x_3`, `x_0 ⊕ b`,
  `x_1 ⊕ b`, `a ⊕ x_2` (weight-1 outputs `x_0, x_1, x_2, x_3` are wiring). Total: `6 L w` gates.
- **Server 2 (`7` XORs/bit):** the 6 pairwise XORs `p_{ab} = x_a ⊕ x_b` (`0 ≤ a < b ≤ 3`) plus `p_{01} ⊕ p_{23}`.
  Total: `7 L w` gates.

### 4.2 Answer Circuits (`G_A,1 = G_A,2 = 0`, `R_j = B_j = L`, `U_j = C_a,j = L w`)
Server 1 fans `q_1` (3 wires) to `L` read nodes with constant bases `0, 8, …, 8(L − 1)`. Server 2 fans `q_2` (3 wires)
to `L` read nodes with constant bases `0, 7, …, 7(L − 1)`. Both use `0` gates, read `L` pairwise distinct aligned
blocks on every valid query, and forward all `L w` bits verbatim.

### 4.3 Query Circuit (`G_Q = 11`)
`build_query()` uses 11 two-input gates (`0` NOT gates, `0` dead gates, independent of `L`):
- `e_0 = ¬c_1 ∧ ¬c_0`, `e_1 = ¬c_1 ∧ c_0`, `e_2 = c_1 ∧ ¬c_0` (`3` gates),
- `d_0 = u_0 ⊕ e_0`, `d_1 = u_1 ⊕ e_1`, `d_2 = u_2 ⊕ e_2` (`3` gates),
- `use_a2 = (d_0 ∨ d_1) ∨ d_2` (`2` gates),
- `q_{2,0} = ¬d_0 ∧ use_a2`, `q_{2,1} = ¬d_1 ∧ use_a2`, `q_{2,2} = ¬d_2 ∧ use_a2` (`3` gates).

### 4.4 Reconstruction Circuit (`G_R = 5 L w − 3`)
Compute `M[k] = a_1[k] ⊕ (use_a2 ∧ a_2[k])` for `k ∈ [L w]` (`2 L w` gates), then select bit `sel = (loc ≪ 15) | o`
using the LSB-first `(L w)`-way MUX tree (`3(L w − 1)` gates, exact for every integer `L w ≥ 1`). Total: `5 L w − 3`.

---

## 5. No-Padding Verification (Rules §5, Kinds 1–5)

1. **Kind 1 (unused stored bits):** Every block `8 t + u` of `DS_1` (`u ∈ [8]`) is read on `q_1 = u`, and every block
   `7 t + v` of `DS_2` (`v ∈ [7]`) is read on `q_2 = v`; all read bits are forwarded verbatim to `a_j`.
2. **Kind 2 (ignored/duplicate message bits):** All 3 bits of `q_1` distinguish `[8]` and all 3 bits of `q_2`
   distinguish `[7]`; all `L w` bits of `a_1` and `a_2` feed `Reconstruct`.
3. **Kind 3 (removable gates/reads):** `Answer_j` has `0` gates; `Query`, `Preprocess_1`, and `Preprocess_2` each have
   `0` ODC findings in exhaustive `full=True` mode (`checkers/odc_scan.py`); `Reconstruct` has `0` true-protocol-output
   ODC findings (`L = 1, 2, 3`).
4. **Kind 4 (static duplicate reads):** All `L` block addresses on each server are pairwise distinct on every query.
5. **Kind 5 (error-only subcircuits):** `ε_c = ε_p = 0`.

---

## 6. Native Points and Verification Script (`costs.py`)

`costs.py` emits 16 native points (`had4_1e9` … `had4_1e24`) covering `n = 10^9, …, 10^{24}` (`L = ⌈n / (4 w)⌉`,
exact `n_0 = n` for every `k ≥ 17`), and runs `small_case_test()` checking exhaustive recovery across all 32 `(c, u)`
and all 16 4-bit databases, exact perfect privacy histograms, and end-to-end block-interleaved recovery for `L = 1..5`.

---

## 7. Relation to Published Work and What Is New

- **Published foundations.** Two-server PIR with coded storage builds on Chor, Goldreich, Kushilevitz, and Sudan
  (FOCS 1995; JACM 1998), Beimel, Ishai, and Malkin (CRYPTO 2000; JACM 2004), and Fazeli, Vardy, and Yaakobi
  (ISIT 2015, *PIR with Low Storage Overhead*). Splitting the 4-bit Hadamard space `{0, 1}^4` into its 8 odd-weight
  vectors (Server 1) and 7 nonzero even-weight vectors (Server 2) achieves the sharp 1-read linear-code trade-off at
  `S ≤ 2 n` (`W = n/4`; by hypercube degree counting, `B = 5` requires `S ≥ 16/5 = 3.2 n` for 1-read linear codes).
- **What is new here.**
  1. **Zero-coin-overhead perfect privacy (`ε_p = 0`, 3 fair coins total):** Instead of approximately sampling a
     uniform dummy query in `[7]` when `M_1(u) = e_c` (which would require `~130` coins and a mod-7 circuit), mapping
     `d = 0000` deterministically to `q_2 = 0` produces the exact `c`-independent marginal `(2/8, 1/8, …, 1/8)` on
     Server 2, achieving **perfect** privacy (`kp = "p"`) in only **11 Query gates** (`G_Q = 11`, independent of `n`!).
  2. **Block-interleaved layout eliminating all server answer gates (`G_A,1 = G_A,2 = 0`):** Interleaving the 8
     (resp. 7) coded blocks per group `t ∈ [L]` allows `q_1` and `q_2` to drive all `L` read nodes directly with free
     constant bases `8 t` and `7 t` (rules §3), eliminating all multiplication/offset arithmetic on both servers.
  3. **Exact concrete `S ≤ 2 n` record:** Achieves exact `W = n / 4 = 25,000,000,000,000,000` at `S = 2.00 n`
     (`n = 10^{17}`), cutting `W` by **50.0%** (2.00×) vs disjoint-halves (`50.00 × 10^{15}`) and by **25.0%** vs
     the 3-chunk XOR-triangle (`33.33 × 10^{15}`), with balanced preprocessing `P_1 = P_2 = 3.50 n`.
