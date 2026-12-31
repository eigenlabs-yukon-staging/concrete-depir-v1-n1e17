# Block-Aligned 3-Chunk XOR-Triangle Two-Server PIR (Sub-1n Storage, W = n/3 + w + 1)

> Written against `rules.md` revision 6.4, sections 2 to 8. Every cost below is exact for the explicit Boolean
> circuits constructed in §4 and implemented in `costs.py`.

Notation. `w = 32768 = 2^{15}` (one 4 KiB block). `[N] = {0, …, N − 1}`. All bit arithmetic is over `F_2`; `⊕` is
XOR, `∧` is AND, `∨` is OR.

---

## 0. The Theorem

**Theorem.** Let `L ≥ 2` and even `t ≥ 128` be integers, and put `w = 32768` and `n_0 = (3L + 2) · w`. There is a
two-server PIR scheme for databases of `n_0` bits with perfect correctness (`ε_c = 0`, `kc = "p"`) and exact
statistical privacy error `ε_p = 2^{-t} ≤ 2^{-128}` (`kp = t`), whose circuits have per-server quantities:

| Quantity | Server 1 | Server 2 |
|---|---|---|
| `S_j` (bits stored) | `(3L + 1) · w` | `(3L + 1) · w` |
| `R_j` (read nodes) | `L + 1` | `L + 1` |
| `B_j` (distinct blocks read) | `L + 1` | `L + 1` |
| `U_j` (distinct stored bits used) | `(L + 1) · w` | `(L + 1) · w` |
| `G_A,j` (answer gates) | `1[L & (2L) ≠ 0]` | `1[L & (2L) ≠ 0]` |
| `G_P,j` (preprocessing gates) | `0` | `3L · w` |
| `C_q,j`, `C_a,j` (message lengths) | `2`, `(L + 1) · w` | `2`, `(L + 1) · w` |

and client gate counts:

    G_Q = D_3(L) + 4t + 1,
    G_R = (5L + 6) · w − 3,

where `D_3(L)` is the exact procedure-defined gate count of the 2-stage range-aware block-index divider of §4.3
(computed deterministically by `costs.py`). Hence the five scored costs are:

    W = (L + 1) · w + 1[L & (2L) ≠ 0],
    S = (3L + 1) · w = n_0 − w < n_0,
    C = 2 + (L + 1) · w,
    L = D_3(L) + 4t + 1 + (5L + 6) · w − 3,
    P = (6L + 1) · w,

with `ε_c = 0` (`kc = "p"`) and exact `ε_p = 2^{-t}` (`kp = t`).

### Headline Point at `n = 10^{17}`: `pad(tri1e17)` (`L = 1,017,252,604,166`, `t = 128`)

Because `10^{17} / 32768 = 3,051,757,812,500 = 3 · 1,017,252,604,166 + 2`, setting `L = 1,017,252,604,166` and
`t = 128` hits `n_0 = 10^{17}` **exactly** (and `L & (2L) ≠ 0`, so `G_A,1 = G_A,2 = 1`; `D_3(L) = 234`):
- `R_1 = R_2 = L + 1 = 1,017,252,604,167`, `(L + 1) · w = 33,333,333,333,344,256`.
- `S_1 = S_2 = (3L + 1) · w = 99,999,999,999,967,232` (`< 1.00 n`).
- `G_P,1 = 0`, `G_P,2 = 3L · w = 99,999,999,999,934,464`.
- `G_Q = 234 + 4 · 128 + 1 = 747`; `G_R = (5 · 1,017,252,604,166 + 6) · 32768 − 3 = 166,666,666,666,754,045`.

Exact headline scored costs at `n = 10^{17}`:
- `W = 33,333,333,333,344,257` (33.33% below `n / 2 = 50,000,000,000,000,000` inside `S ≤ 1.0 n` and `S ≤ 1.1 n`!)
- `S = 99,999,999,999,967,232` (`< 1.00 n`)
- `C = 33,333,333,333,344,258`
- `L = 166,666,666,666,754,792`
- `P = 199,999,999,999,901,696`
- `kc = "p"`, `kp = "128"`.

---

## 1. The Scheme and Block Layout

**Database partition.** Partition the `n_0 = (3L + 2) · w` bits of `x` into `3L + 2` aligned `w`-bit blocks:
- Three equal main chunks `X_0, X_1, X_2`, each of `L` blocks (`L · w` bits): blocks `[0, L)`, `[L, 2L)`, `[2L, 3L)`.
- Two remainder blocks `U_1` (block `3L`) and `U_2` (block `3L + 1`), each `w` bits.

**Stored structures and block layout.**
- **Server 1 (`DS_1`, `3L + 1` aligned blocks, `S_1 = (3L + 1) · w`):** stores `[X_0, X_1, X_2, U_1]` verbatim at
  block addresses `[0, L)`, `[L, 2L)`, `[2L, 3L)`, and `3L`. (`G_P,1 = 0`.)
- **Server 2 (`DS_2`, `3L + 1` aligned blocks, `S_2 = (3L + 1) · w`):** stores `[Y_0, Y_1, Y_2, U_2]` at block
  addresses `[0, L)`, `[L, 2L)`, `[2L, 3L)`, and `3L`, where:
  `Y_0 = X_1 ⊕ X_2`, `Y_1 = X_2 ⊕ X_0`, `Y_2 = X_0 ⊕ X_1` (bitwise XOR, `3L · w` XOR gates total, `G_P,2 = 3L · w`).

**Encoding of `{0, 1, 2}`.** Represent any residue `v ∈ {0, 1, 2}` by two wires `(v_1, v_0) ∈ {(0, 0), (0, 1), (1, 0)}`
(`v = 2 v_1 + v_0`; the code `(1, 1)` never occurs). Note that negation `-v mod 3` is simply wire swap `(v_0, v_1)`
(`0` gates).

**Query.** On index `i ∈ [n_0]` and `t` independent uniform coins `z ∈ [2^t)`:
1. Split `i` into its low 15 bits `o = i mod w ∈ [w]` and high bits `blk = ⌊i / w⌋ ∈ [3L + 2]` (wiring).
2. Compute `q_blk = ⌊blk / L⌋ ∈ {0, 1, 2, 3}` (valid for all `L ≥ 2` since `3L + 1 < 4L`) and
   `loc = blk mod L ∈ [L]`. Set `is_rem = [q_blk = 3]`, and `c = 0` if `is_rem = 1` else `q_blk ∈ {0, 1, 2}`.
   Note that when `is_rem = 1`, `blk = 3L + rem_bit` (`rem_bit ∈ {0, 1}`), so `loc = rem_bit` and `loc[0] = rem_bit`.
3. Compute `r = z mod 3 ∈ {0, 1, 2}`.
4. Send `q_1 = r` (2 bits) to Server 1 and `q_2 = (-c - r) mod 3` (2 bits) to Server 2. Keep `(loc, o, is_rem, use_a2)`
   in client state, where `use_a2 = [r ≠ c]`.

**Answer.** Server `j ∈ {1, 2}` receives `q_j ∈ {0, 1, 2}`, computes the block offset `off_j = q_j · L ∈ {0, L, 2L}`,
issues `L` read nodes at `(off_j + 0), (off_j + 1), …, (off_j + L − 1)` (using free hard-wired constant bases
`0, …, L − 1`, rules §3) plus `1` read node at constant address `3L` (reading `U_j`), and forwards all `(L + 1) · w`
bits verbatim: `a_1 = (X_{q_1}, U_1)` and `a_2 = (Y_{q_2}, U_2)`.

**Reconstruct.** From `(a_1, a_2)` and client state `(loc, o, is_rem, use_a2)`:
1. Form `M = X_{q_1} ⊕ (use_a2 ∧ Y_{q_2})` bitwise over `L · w` bits.
2. Select block `loc ∈ [L]` of `M` (`B_main = M[loc]`), select `B_rem = U_1` if `loc[0] = 0` else `U_2`, select
   `B_fin = B_main` if `is_rem = 0` else `B_rem`, and select bit `o ∈ [w]` of `B_fin`.

---

## 2. Perfect Correctness (`ε_c = 0`)

Fix any database `x ∈ {0, 1}^{n_0}`, any index `i ∈ [n_0]` with `(blk, o)`, and any coins `z ∈ [2^t)`.
- **Case 1 (`is_rem = 1`, i.e., `blk ∈ {3L, 3L + 1}`):** `B_fin = B_rem` equals `U_1` if `blk = 3L` (`loc[0] = 0`)
  and `U_2` if `blk = 3L + 1` (`loc[0] = 1`). Bit `o` of `B_fin` is `x_i`.
- **Case 2 (`is_rem = 0`, i.e., `blk = c · L + loc` with `c ∈ {0, 1, 2}, loc ∈ [L]`):**
  - If `r = c`: `use_a2 = 0` and `q_1 = c`, so `M = X_c`.
  - If `r ≠ c`: `use_a2 = 1`, `q_1 = r`, and `q_2 = (-c - r) mod 3`. Since `{c, r, (-c - r) mod 3} = {0, 1, 2}`
    (as `c + r + (-c - r) ≡ 0 ≡ 0 + 1 + 2 (mod 3)` and `r ≠ c` forces all three distinct!), `q_2` is the unique
    element of `{0, 1, 2} \ {c, r}`. By definition `Y_{q_2} = X_c ⊕ X_r`, so `M = X_r ⊕ (X_c ⊕ X_r) = X_c`.
  In both subcases `M = X_c`, so `B_fin = B_main = M[loc] = X_c[loc]`, whose bit `o` is `x_i`.

Correctness holds on every `(x, i, z)` with zero failure probability: `ε_c = 0` (`kc = "p"`). ∎

---

## 3. Exact Statistical Privacy (`ε_p = 2^{-t}`)

Because `t` is even, `2^t ≡ 1 (mod 3)`. Write `2^t = 3M + 1` with integer `M = (2^t − 1) / 3`. Over uniform
`z ∈ [2^t)`, the residue `r = z mod 3` has exact probabilities:

    Pr[r = 0] = (M + 1) / 2^t = 1/3 + 2 / (3 · 2^t),    Pr[r = 1] = Pr[r = 2] = M / 2^t = 1/3 − 1 / (3 · 2^t).

- **Server 1:** `q_1 = r` does not depend on `i` at all; its distribution is identical for every two indices `i, i'`,
  so Server 1's statistical distance is `0`.
- **Server 2:** For an index `i` with effective chunk `c(i) ∈ {0, 1, 2}` (`0` when `is_rem = 1`), `q_2 = (-c(i) - r) mod 3`
  is a bijection of `r`, so `Pr[q_2 = (-c(i)) mod 3] = (M + 1) / 2^t` and `Pr[q_2 = v] = M / 2^t` for the other two
  values `v ∈ {0, 1, 2}`. For any two indices `i, i'`:
  - if `c(i) = c(i')`, the distributions of `q_2` are identical (distance `0`);
  - if `c(i) ≠ c(i')`, the `ℓ_1` difference is `|(M+1) − M|/2^t + |M − (M+1)|/2^t + |M − M|/2^t = 2 / 2^t`, so the
    total variation (statistical) distance is **exactly**

        SD(q_2(i), q_2(i')) = (1/2) · (2 / 2^t) = 2^{-t}.

Since Server `j`'s view is a deterministic function of `(DS_j, q_j)`, the scheme's exact privacy error is
`ε_p = 2^{-t} ≤ 2^{-128}` (`kp = t`) for every even `t ≥ 128`. ∎

---

## 4. Circuits and Exact Gate Counts

Every gate is a Boolean function of at most two input bits (cost 1); wires, fan-out, and constants are free (rules §3).

### 4.1 Preprocessing (`G_P,1 = 0`, `G_P,2 = 3L · w`)

Server 1 writes `[X_0, X_1, X_2, U_1]` directly (`0` gates). Server 2 computes `Y_0 = X_1 ⊕ X_2`, `Y_1 = X_2 ⊕ X_0`,
`Y_2 = X_0 ⊕ X_1` (`3L · w` XOR gates) and writes `U_2` directly (`0` gates).

### 4.2 Answer Circuits (`G_A,1 = G_A,2 = 1[L & (2L) ≠ 0]`, `R_j = B_j = L + 1`, `U_j = (L + 1) · w`)

Server `j` receives `q_j = (q_{j,1}, q_{j,0}) ∈ {(0, 0), (0, 1), (1, 0)}` and needs the unsigned binary offset
`off_j = q_j · L = q_{j,0} · L + q_{j,1} · (2L)` (width `d_off = ⌈log_2(2L + 1)⌉` bits). Because `q_{j,0}` and
`q_{j,1}` are never simultaneously `1`, bit `p` of `off_j` is:
- constant `0` if `L_p = 0, (2L)_p = 0` (`0` gates),
- wire `q_{j,0}` if `L_p = 1, (2L)_p = 0` (`0` gates),
- wire `q_{j,1}` if `L_p = 0, (2L)_p = 1` (`0` gates),
- `or_q = q_{j,0} ∨ q_{j,1}` if `L_p = 1, (2L)_p = 1`.
Sharing the single wire `or_q` across all bit positions `p` where `L_p = (2L)_p = 1` uses **at most one gate total**:
`G_A,j = 1` if `L & (2L) ≠ 0`, and `G_A,j = 0` otherwise.

The circuit fans `off_j` to `L` read nodes with free hard-wired constant bases `0, 1, …, L − 1` (each address lies in
`[0, 3L)` on every valid `q_j`) plus `1` read node at constant base `3L` (empty offset). All `L + 1` block addresses
are pairwise distinct on every `q_j` (`B_j = L + 1`), and all `(L + 1) · w` read bits are forwarded verbatim to `a_j`
(`U_j = C_a,j = (L + 1) · w`).

### 4.3 Query Circuit (`G_Q = D_3(L) + 4t + 1`)

`build_query(L, t)` consists of three disjoint parts with zero standalone NOT gates and zero dead gates:

1. **Part A — 2-stage range-aware block-index divider (`D_3(L)` gates):**
   Given `blk ∈ [0, 3L + 1]` (`d_blk = ⌈log_2(3L + 2)⌉` wires, `L ≥ 2`), apply the range-aware trial subtractor
   `_cond_sub_lits` twice:
   - Stage 1 subtracts `K = 2L` from `blk ∈ [0, 3L + 1]`, emitting `q_1 = [blk ≥ 2L]` and `rem_1 = blk − q_1 · 2L` on
     `w_rem1 = ⌈log_2(2L)⌉` wires.
   - Stage 2 subtracts `K = L` from `rem_1 ∈ [0, 2L − 1]`, emitting `q_0 = [rem_1 ≥ L]` and `loc = rem_1 − q_0 · L` on
     `w_loc = ⌈log_2 L⌉` non-negated wires.
   - Each call `_cond_sub_lits(x, K, max_val, out_width)` (all internal wires tracked as signed literals):
     - Skips trailing zero bits `j < tz = ctz(K)` (bits `< tz` pass through unchanged and never affect `[x ≥ K]`).
     - Forms the ripple carry chain of `x + (2^w − K)` from `j = tz` to `w − 1`, omitting any OR gate at
       `j ≥ need_r_bits = ⌈log_2(max_val − K + 1)⌉` where `kb_j = 1`, `K_j = 0`, and `(K & ¬(2^{j+1} − 1)) | 2^j > max_val`
       (since `x ≤ max_val` cannot match `K` above `j` while having `x_j = 1`).
     - For each output bit `j < out_width`: if `j < tz`, outputs `x_j`; if `2^j > max_val − K`, then `q = 1` forces
       `x − K ≤ max_val − K < 2^j`, so bit `j` of `x − K` is `0` and `r_j = x_j ∧ ¬q` (or `0` if `K ≤ 2^j`); otherwise
       outputs `r_j = x_j ⊕ (q ∧ (c_j ⊕ kb_j))`.
   - From `(q_1, q_0)`, form `is_rem = q_1 ∧ q_0`, `c_1 = q_1 ∧ ¬q_0`, `c_0 = ¬q_1 ∧ q_0` (3 gates).
   `D_3(L)` is the exact procedure-defined gate count of Part A (`costs.py`).

2. **Part B — `t`-coin balanced binary mod-3 tree (`4t − 6` gates):**
   - **Mod-3 adder (`mod3_add`, 6 gates):** On valid inputs `(x_1, x_0), (y_1, y_0) ∈ {(0, 0), (0, 1), (1, 0)}`,
     compute `e_0 = x_0 ⊕ y_0`, `e_1 = x_1 ⊕ y_1`, `u_1 = x_0 ∨ e_1`, `s_1 = ¬e_0 ∧ u_1`, `u_0 = x_1 ∨ e_0`,
     `s_0 = ¬e_1 ∧ u_0`. Checking all 9 valid pairs confirms `2 s_1 + s_0 = (x + y) mod 3`:
     - if `x_0 ≠ y_0` (`e_0 = 1`), the only valid pairs are `(0,1),(1,0),(1,2),(2,1)`, all having `s_1 = 0`;
     - if `x_0 = y_0 = 1` (`(1,1)`), `u_1 = 1` gives `s_1 = 1`;
     - if `x_0 = y_0 = 0`, `s_1 = x_1 ⊕ y_1 = e_1` (matches `(0,0)→0, (0,2)→1, (2,0)→1, (2,2)→0`).
     By `0 ↔ 1` symmetry, `s_0` is exact on all 9 valid pairs.
   - **Coin-pair leaves (`t` gates):** Since `2^{2k} ≡ 1 (mod 3)` and `2^{2k+1} ≡ 2 (mod 3)`, pair `k ∈ [t/2]` holds
     `(z_{2k} + 2 z_{2k+1}) mod 3`, encoded by `r_{k,0} = z_{2k} ∧ ¬z_{2k+1}` and `r_{k,1} = ¬z_{2k} ∧ z_{2k+1}`
     (`2` gates per pair, `t` gates total).
   - **Binary reduction (`6 · (t/2 − 1) = 3t − 6` gates):** `t/2 − 1` instances of `mod3_add` sum the `t/2` pairs
     modulo 3 into `q_1 = (r_1, r_0)`. Subtotal: `t + (3t − 6) = 4t − 6` gates.

3. **Part C — Second query `q_2` and `use_a2` (`7` gates):**
   Apply one `mod3_add` to `(c_1, c_0)` and `(r_1, r_0)` (`6` gates), yielding `(s_1, s_0) = (c + r) mod 3` together
   with `e_1 = c_1 ⊕ r_1` and `e_0 = c_0 ⊕ r_0`. Output `q_2 = (s_0, s_1) = (-c - r) mod 3` (`0` gates, wire swap!)
   and `use_a2 = e_0 ∨ e_1 = [r ≠ c]` (`1` gate).

Total Query gates: `G_Q = D_3(L) + (4t − 6) + 7 = D_3(L) + 4t + 1`.

**Exact `D_3(L)` and `G_Q` (`t = 128`) for all 16 listed native points (`costs.py`):**

| Grid `n` | `L` | `D_3(L)` | `G_Q` | `W` | `S` |
|---|---:|---:|---:|---:|---:|
| `10^9` | 10,172 | 71 | 584 | 333,348,865 | 999,981,056 |
| `10^{10}` | 101,725 | 102 | 615 | 3,333,357,569 | 10,000,007,168 |
| `10^{11}` | 1,017,252 | 108 | 621 | 33,333,346,305 | 99,999,973,376 |
| `10^{12}` | 10,172,526 | 137 | 650 | 333,333,364,737 | 1,000,000,028,672 |
| `10^{13}` | 101,725,260 | 150 | 663 | 3,333,333,352,449 | 9,999,999,991,808 |
| `10^{14}` | 1,017,252,604 | 168 | 681 | 33,333,333,360,641 | 100,000,000,016,384 |
| `10^{15}` | 10,172,526,041 | 203 | 716 | 333,333,333,344,257 | 999,999,999,967,232 |
| `10^{16}` | 101,725,260,416 | 180 | 693 | 3,333,333,333,344,257 | 9,999,999,999,967,232 |
| `10^{17}` | 1,017,252,604,166 | 234 | 747 | 33,333,333,333,344,257 | 99,999,999,999,967,232 |
| `10^{18}` | 10,172,526,041,666 | 257 | 770 | 333,333,333,333,344,257 | 999,999,999,999,967,232 |
| `10^{19}` | 101,725,260,416,666 | 276 | 789 | 3,333,333,333,333,344,257 | 9,999,999,999,999,967,232 |
| `10^{20}` | 1,017,252,604,166,666 | 294 | 807 | 33,333,333,333,333,344,257 | 99,999,999,999,999,967,232 |
| `10^{21}` | 10,172,526,041,666,666 | 317 | 830 | 333,333,333,333,333,344,257 | 999,999,999,999,999,967,232 |
| `10^{22}` | 101,725,260,416,666,666 | 336 | 849 | 3,333,333,333,333,333,344,257 | 9,999,999,999,999,999,967,232 |
| `10^{23}` | 1,017,252,604,166,666,666 | 354 | 867 | 33,333,333,333,333,333,344,257 | 99,999,999,999,999,999,967,232 |
| `10^{24}` | 10,172,526,041,666,666,666 | 377 | 890 | 333,333,333,333,333,333,344,257 | 999,999,999,999,999,999,967,232 |

### 4.4 Reconstruction Circuit (`G_R = (5L + 6) · w − 3`)

Using standard 3-gate two-way multiplexers `MUX(sel, a, b) = a ⊕ (sel ∧ (a ⊕ b))` and LSB-first binary pairing
(`build_mux_tree`, using `3(k − 1)` gates per bit to select from `k` entries for any `k ≥ 1`):
1. `M[b][j] = a_{1,main}[b][j] ⊕ (use_a2 ∧ a_{2,main}[b][j])` for `b ∈ [L], j ∈ [w]`: `2L · w` gates.
2. `B_main = M[loc]` via an `L`-way `w`-bit MUX tree on `loc`: `3(L − 1) · w` gates.
3. `B_rem = MUX(loc[0], U_1, U_2)`: `3w` gates.
4. `B_fin = MUX(is_rem, B_main, B_rem)`: `3w` gates.
5. Output bit `o ∈ [w]` of `B_fin` via a `w`-way 1-bit MUX tree on `o`: `3(w − 1)` gates.

Total: `G_R = 2Lw + 3(L − 1)w + 3w + 3w + 3(w − 1) = (5L + 6) · w − 3`.

---

## 5. No-Padding Verification (Rules §5, Kinds 1–5)

1. **Kind 1 (unused stored bits):** Every block of `DS_1` (`X_0, X_1, X_2, U_1`) and `DS_2` (`Y_0, Y_1, Y_2, U_2`) is
   read for valid `q_j ∈ {0, 1, 2}` and forwarded verbatim to `a_j`.
2. **Kind 2 (ignored/duplicate message bits):** Both bits of `q_j = (q_{j,1}, q_{j,0})` are needed to distinguish the
   3 values `{0, 1, 2}`; all `(L + 1) · w` bits of `a_1` and `a_2` feed `Reconstruct`.
3. **Kind 3 (removable gates/reads):** `Preprocess_1` has `0` gates, `Preprocess_2` has `3Lw` distinct XORs;
   `Answer_j` has at most `1` OR gate `q_{j,0} ∨ q_{j,1}` (evaluates to `(0, 1, 1)` on `{0, 1, 2}`, distinct from
   constants and both inputs/negations); `Query` has `0` standalone NOTs, `0` dead gates, and `0` ODC findings even
   in `full=True` mode across `L = 2..10, t = 4` (and `0` ODCs in Part A across all `L = 2..100`); `Reconstruct` has
   `0` NOTs, `0` dead gates, and `0` true-protocol-output ODC findings (`L = 2..5`).
4. **Kind 4 (static duplicate reads):** All `L + 1` block addresses read by Server `j` are pairwise distinct on every `q_j`.
5. **Kind 5 (error-only subcircuits):** Removing any coin pair from Part B increases the privacy error from `2^{-t}`
   to `2^{-(t-2)}` (at `t = 128`, this violates `ε_p ≤ 2^{-128}`).

---

## 6. Native Points and Verification Script (`costs.py`)

`costs.py` implements `build_query`, `build_answer_offset`, `build_reconstruct`, and `point(L, t)`, emits 16 native
points covering `n = 10^9, …, 10^{24}` (`{"mode": "size", "k": 17}`), and runs `small_case_test()` verifying
exhaustive `Query` correctness and exact marginal privacy histograms over `L = 2..12, t ∈ {4, 6}`, full end-to-end
recovery for `L = 2..7, w ∈ {2, 4}`, and exact `Query` + `Answer_offset` gate counts and boundary checks on all 16
`PARAMS` including headline `tri1e17`.

---

## 7. Relation to Published Work and What Is New

- **Published foundations.** Two-server information-theoretic PIR with linear XOR-coded server storage builds on the
  classic two-server PIR paradigm of Chor, Goldreich, Kushilevitz, and Sudan (FOCS 1995; JACM 1998) and the
  preprocessing / coded-storage trade-offs of Beimel, Ishai, and Malkin (CRYPTO 2000; JACM 2004) and Fazeli, Vardy,
  and Yaakobi (ISIT 2015, *PIR with Low Storage Overhead: Coding instead of Replication*). The 3-chunk XOR-triangle
  code (Server 1 storing `(X_0, X_1, X_2)`, Server 2 storing `(X_1 ⊕ X_2, X_2 ⊕ X_0, X_0 ⊕ X_1)`) is a rate-1/2
  two-server linear systematic/parity code over `F_2` achieving 1-chunk download (`n/3`) per server at storage `S = n`.
  The standard baseline at `S ≤ 1.0 n` is trivial disjoint-halves full download (`S = ⌈n/2⌉`, `W = ⌈n/2⌉`).
- **What is new here.**
  1. **Exact block-aligned `n_0 = (3L + 2) · w` remainder-splitting layout:** Exploiting `10^k / 32768 ≡ 2 (mod 3)`
     for every `k ≥ 15`, splitting the two remainder 4 KiB blocks disjointly across the two servers (`U_1` on Server 1,
     `U_2` on Server 2) yields exact `n_0 = 10^k` coverage with strictly sub-`1.0 n` storage (`S = n − 32768 < 1.0 n`),
     100% 4 KiB block alignment, and zero wasted bits or alignment gaps.
  2. **Explicit ODC-irredundant Boolean circuits and exact concrete costs under `rules.md` rev 6.4:**
     - a single-gate (`G_A,j = 1[L & (2L) ≠ 0]`) server address-offset circuit `off_j = q_j · L` exploiting the
       disjoint 2-bit encoding `(q_{j,1}, q_{j,0}) ≠ (1, 1)` together with free hard-wired constant bases `0, …, L − 1`,
     - an exact 6-gate mod-3 adder (`mod3_add`, verified 0 ODCs in `full=True` mode) and `(4t − 6)`-gate balanced
       coin-to-mod-3 reduction tree establishing the exact statistical privacy error `ε_p = 2^{-t}` (`kp = t`) with
       zero failure probability (`kc = "p"`),
     - a 2-stage range-aware block-index divider (`D_3(L)` gates, verified 0 ODCs across `L = 2..100`) and factored
       `(5L + 6) · w − 3`-gate reconstruction circuit.
  3. **Concrete record:** Cuts server work `W` inside both `S ≤ 1.0 n` and `S ≤ 1.1 n` by **33.33%** compared to
     disjoint-halves (`33.33 × 10^{15}` vs `50.00 × 10^{15}` at `n = 10^{17}`) while simultaneously reducing `C` by
     33.33% and `L` by 44.44%.
