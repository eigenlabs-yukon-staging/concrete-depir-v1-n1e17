# Bilinear Four-Russians (8×4) Block-Partitioned Binary Woodruff–Yekhanin Degree-3 Two-Server PIR

> Written against `rules.md` revision 6.4, sections 2 to 8. Every cost below is exact for the explicit Boolean
> circuits constructed in §4 and implemented in `costs.py`.

Notation. `w = 32768 = 2^{15}` (one 4 KiB block). `C(a, b)` is the binomial coefficient (zero when `b < 0` or `b > a`).
`[N] = {0, …, N − 1}`. All bit arithmetic is over `F_2`; `⊕` is XOR, `∧` is AND, `∨` is OR.

---

## 0. The Theorem

**Theorem.** Let `K` and `b` be integers with `3 ≤ b ≤ 15` and `K ≥ 6` such that `g = w / 2^b = 2^{15 − b}`
divides `K − 2` (so `G = (K − 2) / g ≥ 1` is an integer). Put `B = 2^b`, `m = K · B`,
`n_0 = C(K, 3) · B^3 = C(K, 3) · 2^{3b}`,
`R = C(K, 2) · G · (B / 8) · (B / 4) = 3 · n_0 / (32 · w)` (an exact integer), and
`D_blk(b) = B + 2^{⌊b/2⌋ + 1} + 2^{⌈b/2⌉ + 1} − 6`.
There is a two-server PIR scheme for databases of `n_0` bits with Bilinear Four-Russians `(8 × 4)` preprocessed
tables, perfect correctness (`ε_c = 0`), and perfect one-server privacy (`ε_p = 0`), whose circuits have, for each
server `j ∈ {1, 2}`:

| Quantity | Exact Value |
|---|---|
| `S_j` (bits stored) | `3825 · w · R = 3 · 255 · 15 · n_0 / 32 = 11475 · n_0 / 32` |
| `R_j` (read nodes) | `R = C(K, 2) · G · (B / 8) · (B / 4)` |
| `B_j` (distinct blocks read) | `R` |
| `U_j` (distinct stored bits used) | `w · R = 3 · n_0 / 32` |
| `G_A,j` (answer gates) | `(2 · w · R − m) + (2B + (K − 2) · 11B / 8) + 33 · C(K, 2) · (B / 8) · (B / 4)` |
| `G_P,j` (preprocessing gates) | `S_j − 3 · n_0 = 3793 · w · R` |
| `C_q,j`, `C_a,j` (message lengths) | `m`, `m` |

and for the client:

    G_Q = Q(K, b) = Q_unrank(K) + (4K − 9) · b + K · D_blk(b) + m,
    G_R = 3m − 1,

where `Q_unrank(K)` is the exact procedure-defined gate count of the uniform `D = 3` unranking circuit
`build_unrank3(K)` (§4.3, computed deterministically by `costs.py`). Hence the five scored costs are:

    W = w · R + G_A,j = 3 · w · R − m + (2B + (K − 2) · 11B / 8) + 33 · C(K, 2) · (B / 8) · (B / 4),
    S = 3825 · w · R,
    C = 2m,
    L = Q(K, b) + 3m − 1,
    P = S + G_P,j = 7618 · w · R = 2 · S − 3 · n_0,

with `ε_c = ε_p = 0` (`kc = "p"`, `kp = "p"`).

### Headline Point at `n = 10^{17}`: `pad(K418b11)`

Setting `K = 418, b = 11` (`B = 2048`, `g = 16`, `G = 26`, `m = 856,064`,
`C(418, 3) = 12,085,216`, `C(418, 2) = 87,153`, `B^3 = 8,589,934,592`):
- `n_0 = 103,811,214,970,191,872 ≥ 10^{17}` (so `pad` applies directly).
- `R = 87,153 × 26 × 256 × 512 = 297,006,268,416` reads per server (`B_j = R`, `U_j = w · R = 9,732,301,403,455,488`).
- `S_1 = S_2 = 3825 × 32768 × 297,006,268,416 = 37,226,052,868,217,241,600` bits (`372.26 n ≤ 1000 n`).
- `G_P,1 = G_P,2 = 3793 × 32768 × 297,006,268,416 = 36,914,619,223,306,665,984` XOR gates.
- `G_A,1 = G_A,2 = 19,464,602,806,054,912 + 1,175,552 + 376,969,494,528 = 19,464,979,776,724,992` gates.
- `Q_unrank(418) = 30,351`; `(4·418 − 9)·11 = 18,293`; `D_blk(11) = 2,234`;
  `418 · 2,234 = 933,812`; `m = 856,064`; so `G_Q = 1,838,520`.
- `G_R = 3 · 856,064 − 1 = 2,568,191`.

Exact headline scored costs at `n = 10^{17}`:
- `W = 32768 × 297,006,268,416 + 19,464,979,776,724,992 = 29,197,281,180,180,480`
- `S = 37,226,052,868,217,241,600` (`372.26 n`)
- `C = 2 × 856,064 = 1,712,128`
- `L = 1,838,520 + 2,568,191 = 4,406,711`
- `P = 37,226,052,868,217,241,600 + 36,914,619,223,306,665,984 = 74,140,672,091,523,907,584`
- Products: `W · C = 49,989,482,632,460,044,861,440` (`4.9989e+22`), `W · L = 128,663,980,146,794,303,201,280` (`1.2866e+23`).

---

## 1. The Scheme and Bilinear Four-Russians `(8 × 4)` Storage Layout

### 1.1 Coordinate partition, index decoding, and degree-3 polynomial

Partition the `m = K · B` variable indices into `K` disjoint blocks of size `B = 2^b`, writing each coordinate as
`(h, l) ∈ [K] × [B]` mapped to linear index `h · B + l ∈ [m]`.

The input index `i ∈ [n_0]` arrives as `ℓ = ⌈log_2 n_0⌉` unsigned binary wires (LSB first). Because `B = 2^b` is a
power of two, splitting `i` into `l_1 = i mod B`, `l_2 = ⌊i / B⌋ mod B`, `l_3 = ⌊i / B^2⌋ mod B`, and
`s_H = ⌊i / B^3⌋ ∈ [C(K, 3)]` is pure wiring (`0` gates). The rank `s_H` uniquely names the 3-subset
`{h_1 < h_2 < h_3} ⊆ [K]` in colex order, `s_H = C(h_3, 3) + C(h_2, 2) + h_1`. Every index `i ∈ [n_0]` uniquely
names a triple of coordinates in three distinct blocks:
`S(i) = {(h_1, l_1), (h_2, l_2), (h_3, l_3)} ⊆ [m]`, `|S(i)| = 3`.

Define the homogeneous degree-3 multilinear polynomial over `F_2`:

    F(y) = ⊕_{0 ≤ h_1 < h_2 < h_3 < K} ⊕_{l_1, l_2, l_3 ∈ [B]} x_{(h_1, l_1), (h_2, l_2), (h_3, l_3)} · y_{h_1, l_1} y_{h_2, l_2} y_{h_3, l_3},

where `x_T` is symmetric in the three coordinates of `T` and equals `x_i` for `T = S(i)`. For every `(h_1, l_1) ∈ [m]`,
its discrete partial derivative is the homogeneous quadratic polynomial

    Δ_{h_1, l_1} F(y) := F(y) ⊕ F(y ⊕ e_{h_1, l_1})
      = ⊕_{0 ≤ h_2 < h_3 < K, h_2 ≠ h_1, h_3 ≠ h_1} ⊕_{l_2, l_3 ∈ [B]} x_{(h_1, l_1), (h_2, l_2), (h_3, l_3)} · y_{h_2, l_2} y_{h_3, l_3}.

### 1.2 Bilinear Four-Russians `(8 × 4)` decomposition and flat block layout

Since `b ≥ 3`, `B = 2^b` is divisible by both `8` and `4`. Partition each block `h_2`'s `B` coordinates into `B / 8`
disjoint 8-bit chunks (`c_2 ∈ [B / 8]`, coordinates `8 c_2 + a`, `a ∈ [8]`) and each block `h_3`'s `B` coordinates into
`B / 4` disjoint 4-bit chunks (`c_3 ∈ [B / 4]`, coordinates `4 c_3 + b'`, `b' ∈ [4]`). For every unordered pair of
distinct blocks `0 ≤ h_2 < h_3 < K` (`C(K, 2)` pairs), list the remaining `K − 2` blocks
`H_1(h_2, h_3) = [K] \ {h_2, h_3}` in increasing order and partition them into `G = (K − 2) / g` disjoint groups of
`g = w / B` consecutive blocks (`grp ∈ [G]`). Each group holds exactly `g · B = w = 32768` output coordinates
`(h_1, l_1)` — filling **one exact 4 KiB block** with zero unused tail bits.

For each table index `t = (h_2, h_3, c_2, c_3, grp)` — there are exactly
`R = C(K, 2) · G · (B / 8) · (B / 4)` tables — define the `8 × 4` array of `w`-bit database words
`X_t[a][b'] ∈ {0, 1}^w` (`a ∈ [8], b' ∈ [4]`), whose `(gi · B + l_1)`-th bit is
`x_{(h_1, l_1), (h_2, 8 c_2 + a), (h_3, 4 c_3 + b')}` where `h_1` is the `gi`-th block in group `grp` of
`H_1(h_2, h_3)`. Then the contribution of table `t` to the `w`-bit output vector of group `grp` on query `q` is the
**bilinear rank-1 XOR sum**:

    M_t(v_2, v_3) := ⊕_{a ∈ [8], b' ∈ [4]} (v_2[a] ∧ v_3[b']) · X_t[a][b'] ∈ {0, 1}^w,

where `v_2 ∈ [256]` is the 8-bit chunk `(q_{h_2, 8 c_2 + a})_{a=0..7}` and `v_3 ∈ [16]` is the 4-bit chunk
`(q_{h_3, 4 c_3 + b'})_{b'=0..3}`.

Whenever `v_2 = 0` or `v_3 = 0`, `M_t(v_2, v_3) = 0^w` identically, so we store **only the `255 × 15 = 3825` nonzero
pairs** `(v_2, v_3) ∈ {1, …, 255} × {1, …, 15}` (no zero blocks stored; zero Kind-1 padding). Index each nonzero
pair by the reversed indices

    u_2 = 255 − v_2 ∈ {0, …, 254},    u_3 = 15 − v_3 ∈ {0, …, 14},
    addr(u_2, u_3) = 255 · u_3 + u_2 ∈ {0, …, 3824},

and pack table `t ∈ [R]` contiguously in blocks `[3825 · t, 3825 · (t + 1) − 1]` of `DS_j` (`j ∈ {1, 2}`).
Both servers store the identical structure `DS_1 = DS_2` of exact length:

    S_1 = S_2 = 3825 · w · R = 3825 · C(K, 2) · (K − 2) · B · (B / 8) · (B / 4) = 3 · 3825 · n_0 / 32 bits.

Since `S_j / w = 3825 · R` is an exact integer, every block of `DS_j` is completely filled with active table entries.

### 1.3 Protocol summary

- **Preprocess (`j ∈ {1, 2}`):** From `x`, build all `3825 · w · R` bits of `DS_j` by running `w · R` independent
  1-bit copies of the exact `3793`-XOR tile circuit (§4.1): `G_P,j = 3793 · w · R = S_j − 3 · n_0`.
- **Query:** Identical to the block-partitioned degree-3 query circuit (§4.3): from `i` and `m` uniform coins
  `z ∈ {0, 1}^m`, compute `v = 1_{S(i)} ∈ {0, 1}^m`, keep `v` in client state, send `q_1 = z` (`m` bits, wiring)
  to Server 1, and send `q_2 = z ⊕ v` (`m` bits) to Server 2.
- **Answer (`j ∈ {1, 2}`):** From `q_j`, compute chunk indicators and local offsets `addr(u_2, u_3) ∈ [3825]` plus
  nonzero flags `nz = nz_2 ∧ nz_3` for every `(h_2 < h_3, c_2, c_3)` pair; issue `R` read nodes — one per table
  `t ∈ [R]`, at hard-wired constant base `3825 · t` plus computed 12-bit unsigned offset `addr` (rules §3); mask each
  read bit with `nz` and XOR all `C(K − 1, 2) · (B / 8) · (B / 4)` contributing masked bits for each output coordinate
  `(h_1, l_1) ∈ [m]` to produce `a_j[h_1, l_1] = Δ_{h_1, l_1} F(q_j)`.
- **Reconstruct:** Output `y_out = ⊕_{k ∈ [m]} v_k ∧ (a_1[k] ⊕ a_2[k])` (`3m − 1` gates, §4.4).

---

## 2. Perfect Correctness (`ε_c = 0`)

Fix any database `x ∈ {0, 1}^{n_0}`, any index `i ∈ [n_0]` with `S = S(i) = {c_1, c_2, c_3}` (`|S| = 3`), and any
coin vector `z ∈ {0, 1}^m`.

**Lemma 1 (Exact bilinear table evaluation of `Δ F`).** For every `q ∈ {0, 1}^m` and every `(h_1, l_1) ∈ [m]`, the
`Answer_j` output equals `Δ_{h_1, l_1} F(q)`.
*Proof.* Every unordered pair `{h_2, h_3} ⊆ [K] \ {h_1}` (`h_2 < h_3`) has `h_1` in a unique group `grp ∈ [G]` of
`H_1(h_2, h_3)`, and the Cartesian product of the `B / 8` chunks of `h_2` and the `B / 4` chunks of `h_3` partitions
`[B] × [B]`. For each chunk pair `(c_2, c_3)`, when `v_2 > 0` and `v_3 > 0`, `nz = 1`, `u_2 = 255 − v_2 ∈ [255]`,
`u_3 = 15 − v_3 ∈ [15]`, and the read at `3825 · t + 255 · u_3 + u_2` returns `M_t(v_2, v_3)`, whose `(h_1, l_1)` bit
equals `⊕_{a ∈ [8], b' ∈ [4]} x_{(h_1, l_1), (h_2, 8 c_2 + a), (h_3, 4 c_3 + b')} · q_{h_2, 8 c_2 + a} q_{h_3, 4 c_3 + b'}`.
When `v_2 = 0` or `v_3 = 0`, `u_2 ∈ [255]` and `u_3 ∈ [15]` still satisfy `0 ≤ 255 · u_3 + u_2 ≤ 3824` (valid in-bounds
read), while `nz = 0` masks the read bit to `0 = M_t(v_2, v_3)`. XORing over all `(h_2 < h_3, c_2, c_3)` yields
`Δ_{h_1, l_1} F(q)` identically. ∎

**Lemma 2 (Exact derivative cancellation).** For every `x`, `S = {c_1, c_2, c_3}`, and `z`,
`⊕_{k ∈ S} (Δ_k F(z) ⊕ Δ_k F(z ⊕ 1_S)) = x_S`.
*Proof.* By linearity over `F_2`, check a single monomial `g(y) = y_u y_v y_w` for any valid triple `T = {u, v, w}`.
Write `σ(g) = ⊕_{k ∈ S} (Δ_k g(z) ⊕ Δ_k g(z ⊕ 1_S))`:
1. `|S ∩ T| = 0`: `Δ_k g ≡ 0` for all `k ∈ S`, so `σ(g) = 0`.
2. `S ∩ T = {u}`: only `k = u` has `Δ_k g ≠ 0`, and `v, w ∉ S`, so `Δ_u g(z) = z_v z_w = Δ_u g(z ⊕ 1_S)`, hence `σ(g) = 0`.
3. `S ∩ T = {u, v}`: `w ∉ S`, so `k = u` and `k = v` both contribute `z_w`, hence `σ(g) = z_w ⊕ z_w = 0`.
4. `S = T = {u, v, w}`: `k = u` gives `z_v ⊕ z_w ⊕ 1`, `k = v` gives `z_u ⊕ z_w ⊕ 1`, `k = w` gives `z_u ⊕ z_v ⊕ 1`;
   XORing all three gives `1`.
Summing over all `T` yields `y_out = x_S = x_i` on every `(x, i, z)`. ∎

---

## 3. Perfect One-Server Privacy (`ε_p = 0`)

Each server `j` receives only `q_j ∈ {0, 1}^m` and runs a deterministic circuit on `(DS_j, q_j)`. Because `z` is
uniform on `{0, 1}^m`, `q_1 = z` is uniform on `{0, 1}^m`, and for every fixed `i` (hence fixed `v = 1_{S(i)}`),
`q_2 = z ⊕ v` is also uniform on `{0, 1}^m`. Thus `ε_p = 0`.

---

## 4. Circuits and Exact Gate Counts

Every gate is a Boolean function of at most two input bits (cost 1); wires, fan-out, constants, and adding a hard-wired
constant integer base to a read node's unsigned binary offset are free (`rules.md` §3).

### 4.1 Preprocessing Circuit (`G_P,1 = G_P,2 = 3793 · w · R = S_j − 3 · n_0`)

Each of the `w · R` 1-bit slices of the `R` tables takes `32` database bits `X[a][b']` (`a ∈ [8], b' ∈ [4]`) and
computes all `3825 = 255 · 15` bilinear XOR sums `T[v_3][v_2] = ⊕_{a ∈ v_2, b' ∈ v_3} X[a][b']`
(`v_2 ∈ {1, …, 255}, v_3 ∈ {1, …, 15}`) via `build_preprocess_tile_8x4()` in `costs.py`:
1. **Row-wise column sums (`88` XORs):** For each row `a ∈ [8]` and each `v_3 ∈ {1, …, 15}` in increasing order, let
   `lsb` be the lowest set bit of `v_3` and `prev = v_3 ⊕ 2^{lsb}`. If `prev = 0` (`|v_3| = 1`, 4 masks), wire
   `Y[a][v_3] = X[a][lsb]` (`0` gates). Otherwise (`11` masks per row), compute `Y[a][v_3] = Y[a][prev] ⊕ X[a][lsb]`
   (`1` XOR gate). Notice that `Y[a][v_3]` IS the final table entry `T[v_3][2^a]` (`|v_2| = 1`). Total: `8 · 11 = 88`
   XOR gates.
2. **Column-wise row sums (`3705` XORs):** For each `v_3 ∈ {1, …, 15}` and each `v_2 ∈ {1, …, 255}` in increasing
   order, let `lsb` be the lowest set bit of `v_2` and `prev = v_2 ⊕ 2^{lsb}`. If `prev = 0` (`|v_2| = 1`, 8 masks),
   wire `T[v_3][v_2] = Y[lsb][v_3]` (`0` new gates). Otherwise (`247` masks per `v_3`), compute
   `T[v_3][v_2] = T[v_3][prev] ⊕ Y[lsb][v_3]` (`1` XOR gate). Output `T[15 − u_3][255 − u_2]` at position
   `255 · u_3 + u_2`. Total: `15 · 247 = 3705` XOR gates.

**Exact optimality and zero ODCs.** Across all `3825` outputs of one 1-bit tile, exactly `32` have Hamming weight `1`
(the `32` input wires `X[a][b']`, `0` gates), and the remaining `3825 − 32 = 3793` are pairwise distinct non-input
linear functions of the 32 inputs. Every single gate in the tile is itself a distinct output wire (`88 + 3705 = 3793`),
matching the exact information-theoretic lower bound of `1` gate per non-input output wire (zero intermediate non-output
gates, zero NOT gates, zero ODCs possible). Summing over `w · R` slices:

    G_P,j = 3793 · w · R = 3825 · w · R − 32 · w · R = S_j − 3 · n_0.

### 4.2 Answer Circuit (`G_A,1 = G_A,2`)

Server `j` computes `a_j = Δ F(q_j)` in three stages (`build_boundary_prep_h0`, `build_boundary_prep_hlast`,
`build_shared_prep_8x4`, `build_pair_addr_8x4`, and `build_answer_small` in `costs.py`):

1. **Stage 1 — Per-block chunk preparation (`2B + (K − 2) · 11B / 8` gates):**
   For any `t`-bit query chunk `v = (v_0, …, v_{t−1})` (`t ∈ {4, 8}`), define:
   - `r = ∨_{j=1}^{t−1} v_j`,
   - `nz = v_0 ∨ r = [v ≠ 0]`,
   - `u_0 = (¬v_0) ∧ r`, and signed literals `u_j = ¬v_j` for `j = 1, …, t − 1`.
   Check the value of the `t`-bit unsigned integer `u = Σ_{j=0}^{t−1} u_j 2^j`:
   - If `v ≠ 0` and `v_0 = 1`: `u_0 = 0 = ¬v_0`, so `u = (2^t − 1) − v`.
   - If `v ≠ 0` and `v_0 = 0`: then `r = 1`, so `u_0 = 1 = ¬v_0`, and again `u = (2^t − 1) − v ∈ [0, 2^t − 2]`.
   - If `v = 0`: `r = 0`, so `u_0 = 0` and `u_1 = … = u_{t−1} = 1`, giving `u = 2^t − 2` (in bounds!).
   Because `u_1, …, u_{t−1}` are consumed exclusively by 2-input gates in Stage 2, their negations are absorbed into
   those gates' 4-bit truth tables at `0` cost (zero standalone NOT gates).
   - **Boundary block `h = 0`** (only appears as `h_2 < h_3`, needs `B / 8` 8-bit chunks): `6` ORs for `r_2`, `1` OR
     for `nz_2`, `1` gate `(¬v_0) ∧ r_2` for `u_{2,0}` (`8` gates/chunk × `B / 8` = `B` gates).
   - **Boundary block `h = K − 1`** (only appears as `h_3 > h_2`, needs `B / 4` 4-bit chunks): `2` ORs for `r_3`, `1`
     OR for `nz_3`, `1` gate `(¬v_0) ∧ r_3` for `u_{3,0}` (`4` gates/chunk × `B / 4` = `B` gates).
   - **Interior blocks `1 ≤ h ≤ K − 2`** (used both as `h_2` and as `h_3`, `B / 8` 8-bit chunks each = two 4-bit
     halves `lo` and `hi`): compute `r_{3,lo}, nz_{3,lo}, u_{3,lo,0}` (`4` gates) and
     `r_{3,hi}, nz_{3,hi}, u_{3,hi,0}` (`4` gates), then share them to form `r_2 = r_{3,lo} ∨ nz_{3,hi}`,
     `nz_2 = nz_{3,lo} ∨ nz_{3,hi}`, and `u_{2,0} = (¬v_0) ∧ r_2` (`3` gates). Total: `11` gates per 8-bit
     chunk × `B / 8` × `(K − 2)` = `(K − 2) · 11B / 8` gates.
   - Stage 1 subtotal: `2B + (K − 2) · 11B / 8` gates.

2. **Stage 2 — Per-chunk-pair offset & mask (`33 · C(K, 2) · (B / 8) · (B / 4)` gates):**
   For each ordered pair `0 ≤ h_2 < h_3 < K` and each chunk pair `(c_2, c_3) ∈ [B / 8] × [B / 4]` (`C(K, 2) · B^2 / 32`
   pairs total), compute:
   - `nz = nz_2 ∧ nz_3` (`1` AND gate),
   - `addr = 255 · u_3 + u_2 = ((u_3 ≪ 8) | u_2) − u_3 ∈ {0, …, 3824}` (12-bit unsigned offset, `32` gates):
     put `X = (u_2[0..7], u_3[0..3])` (pure wiring; `X = (u_3 ≪ 8) | u_2 ≥ u_3` since `u_3 ≤ 14` and `X ≥ u_3 · 256`),
     and subtract the 4-bit integer `u_3` from the 12-bit integer `X`:
     - bit `j = 0`: `diff_0 = X_0 ⊕ u_{3,0}`, `bor_1 = (¬X_0) ∧ u_{3,0}` (`2` gates);
     - bits `j = 1, 2, 3`: full subtractor `s_1 = X_j ⊕ u_{3,j}`, `diff_j = s_1 ⊕ bor_j`,
       `bor_{j+1} = ((¬X_j) ∧ u_{3,j}) ∨ ((¬s_1) ∧ bor_j)` (`5` gates × 3 = `15` gates);
     - bits `j = 4, …, 10`: half subtractor `diff_j = X_j ⊕ bor_j`, `bor_{j+1} = (¬X_j) ∧ bor_j` (`2` gates × 7 = `14` gates);
     - bit `j = 11`: `diff_{11} = X_{11} ⊕ bor_{11}` (`1` gate; no borrow out since `X ≥ u_3`).
   Notice every output wire `diff_0, …, diff_{11}` is produced by a 2-input gate, so all input negations on `u_2[1..7]`
   and `u_3[1..3]` are completely absorbed with zero NOT gates. Moreover, `0 ≤ addr ≤ 255 · 14 + 254 = 3824 < 3825` on
   **every** input `(v_2, v_3) ∈ [256] × [16]` (including `v_2 = 0` or `v_3 = 0`).
   - Stage 2 subtotal: `33 · C(K, 2) · (B / 8) · (B / 4)` gates.

3. **Stage 3 — `R` block reads and masked accumulation (`2 · w · R − m` gates):**
   Each chunk pair `(h_2, h_3, c_2, c_3)` fans out its shared 12-bit offset `addr` and mask `nz` to all `G` group tables
   `grp ∈ [G]`. For each table `t ∈ [R]`, `Answer_j` issues one read node with computed unsigned offset `addr ∈ [3825]`
   and hard-wired integer constant base `3825 · t` (free per `rules.md` §3). The read address lies in
   `[3825 · t, 3825 · (t + 1) − 1] ⊆ [0, S_j / w)` with no wrap, and the `R` address ranges are pairwise disjoint, so
   `R_j = B_j = R` and `U_j = w · R` on every execution.
   Each of the `w · R` read output bits is masked with `nz` (`w · R` AND gates). Every output coordinate `(h_1, l_1) ∈ [m]`
   receives `M_1 = C(K − 1, 2) · (B / 8) · (B / 4) ≥ 10 · 1 · 2 = 20` masked bits (since `K ≥ 6, b ≥ 3`), and
   `m · M_1 = K B · C(K − 1, 2) · B^2 / 32 = 3 · C(K, 3) · B^3 / 32 = w · R`. Summing the `M_1` masked bits per output
   uses `M_1 − 1` XOR gates per output, or `w · R − m` XOR gates in total.
   - Stage 3 subtotal: `2 · w · R − m` gates.

Summing Stages 1–3 gives the exact theorem formula for `G_A,j`, with zero NOT gates and zero dead gates.

### 4.3 Query Circuit (`G_Q = Q(K, b)`) and Self-Contained Whole-Range Unranking Proof

`build_query(K, b)` receives `i` (wired directly as `l_1, l_2, l_3 ∈ {0, 1}^b` and `s_H` on `⌈log_2 C(K, 3)⌉` wires)
and `z ∈ {0, 1}^m`, and builds `v = 1_{S(i)}` and `q_2 = z ⊕ v` in three parts:

#### Part A — Uniform structural `D = 3` unranking (`build_unrank3`, `Q_unrank(K)` gates)

`build_unrank3(c, s_H, K)` specializes the uniform structural colex unranker to `D = 3` over all `K ≥ 6`, emitting
signed literals `E[p]`, `H_2[p]`, `H_3[p]` (`p ∈ [K]`) where `E[p] = [p ∈ {h_1, h_2, h_3}]`, `H_2[p] = [p = h_2]`,
and `H_3[p] = [p = h_3]`. Every internal wire is stored as a signed literal `(wire, polarity)` so all internal
negations are absorbed into the 4-bit truth table of each consuming two-input gate (zero standalone NOT gates).

Specifically, `build_unrank3` maintains physical state flags `τ_1, τ_2, τ_3` (`τ_3 = 1` initially; `t = 0` emits no
gate), residual bus `s`, compile-time interval lists `I_{t*}` (`merge_iv_c` collapses to `[(res[0][0], res[-1][1])]`
when `len(res) > 8`; `split_blocks_c` collapses to `[(k ≪ width, ((ke + 1) ≪ width) − 1)]` when `ke − k > 4`),
pending-shift sets `P_{t*}`, and optional marker `msb_only[t*] = (j_m, th_m)` stored only when `t*` was entered
exclusively from `t* + 1` via a Rule-4b fold at bit `j_m` with `P_{t*+1} = ∅` and `th_m = s_min − C(p + 1, t* + 1)`.
At each step `p = K − 1` down to `0`:
1. **Bus trim.** Truncate `s` to `b_p = ⌈log_2 max_{t ∈ T} C(p + 1, t)⌉` wires (`0` if max is `1`) and reduce every
   `I_{t*}` (`t* ∈ {0} ∪ T`) modulo `2^{b_p}` via `mod_iv_c`.
2. **Comparison and Rule 3.** For each active `t ∈ T` (`t ≥ 1`): if `C(p, t) = 0`, set `ι_t = τ_t`; if
   `C(p, t) ≥ C(p + 1, t)`, skip `t`. Otherwise let `cap_t = C(p + 1, t)`, `const_t = C(p, t)`,
   `w_t = min(b_p, ⌈log_2 cap_t⌉)`, `r_t = ⌈log_2 C(p, t − 1)⌉` (`0` if `C(p, t − 1) ≤ 1`), and
   `neg = 2^{w_t + 1} − const_t` with bits `k_j`. Compute carries `c_0 = 0`, `c_{j+1} = s_j ∨ c_j` (`k_j = 1`) or
   `s_j ∧ c_j` (`k_j = 0`):
   - *Rule 3a (`only_msb_ge`):* If `msb_only.get(t) == (w_t − 1, const_t)` (exact tuple equality), skip carries for
     `j ≥ r_t` and set `c_{w_t} = s_{w_t − 1}`.
   - *Rule 3b (cap-prefix carry skip):* Otherwise, if `P_t = ∅`, `j ≥ r_t`, `k_j = 1`, bit `j` of `const_t` is `0`, and
     `(const_t & ¬(2^{j+1} − 1)) | 2^j ≥ cap_t`, omit the OR gate (`c_{j+1} = c_j`) and set bit `j` in `M_skip`.
3. **Rule 5 (sound guard omission & `r5b` stay folding).** Set `ι_t = c_{w_t}` iff for every other
   `t' ∈ dom(I) \ {t}`, either (a) `max(I_{t'} mod 2^{w_t}) < 2^{w_t − 1}` (under `only_msb_ge`) or
   `max_{x ∈ I_{t'} mod 2^{w_t}} (x & ¬M_skip) < const_t` (otherwise), or (b) `t = 1, t' ≥ 1` and either
   `C(p, t') = 0` or (`C(p, t') ≤ C(p, 1)` and `w_{t'} ≥ w_1`); else set `ι_t = τ_t ∧ c_{w_t}`.
   Record `H_2[p] = ι_2` (if `2 ∈ incs`), `H_3[p] = ι_3` (if `3 ∈ incs`), and `E[p] = ∨_{t ∈ T} ι_t` (all as signed
   literals). Update each reachable `t ∈ {1, 2, 3}` by `τ'_t = stay_t ∨ ι_{t+1}` with `stay_t = τ_t ∧ ¬ι_t`, except
   when `t = 1, 0 ∉ dom(I), p ≤ 4` (for `D = 3, K ≥ 6`, state `1` is first reachable at `p = K − 3`, so `p ≤ 4` holds
   **iff** `K ∈ {6, 7}` at `p = K − 3`): set `stay_1 = ¬ι_1`, mark `r5b_fired = True`, omit `∨ ι_2` if `ι_1` was
   guarded (`K = 7, p = 4`), and omit `∨ ι_2` at `p = 1` when `r5b_fired`.
4. **Rules 1, 2, and 4 (carry-delta residual update).** Skip `t = 1` (Rule 1). For each `t ∈ {2, 3}` with `const_t > 0`,
   Rule 4b adds `(t, j)` to `r4_fold` for `j < min(w_t, r_t)` iff every `j_1 ∈ P_t` satisfies `(j_1 ≥ r_t ∧ j < j_1)` or
   `(j_1 = j ∧ k_j = 1)`, `c_j ≠ 0`, `low = const_t mod 2^j > 0`, `s_min = (const_t & ¬(2^j − 1)) + 2^j` satisfies
   `s_min + 2^j ≥ cap_t`, and `_check_multistep_r4b` verifies the forced-take chain on
   `[s_min − const_t, min(cap_t − 1, s_min + low − 1) − const_t]`. When `(t, j) ∈ r4_fold` and `j = r_t − 1`, record
   `r4b_applied[t] = (j, s_min − const_t)`. After trimming `s` to `b_{p−1}`, update each `j < min(b_{p−1}, w_t, r_t)`
   by `s_j ← s_j ⊕ ι_t` (`k_j = 0`) or unchanged (`k_j = 1`) when `(t, j) ∈ r4_fold`, else `s_j ← s_j ⊕ (ι_t ∧ (c_j ⊕ k_j))`.
5. **Compile-time metadata updates.** Update `I'_0`, `I'_t` (merging `stay` and `enter` via `_sub_top` / `_shift_blk`),
   `P'_t = shifts_in` on `enter` (`∅` if `stay`-only), and `msb_only'[t] = r4b_applied[t + 1]` iff `has_true_above`,
   `not has_true_stay`, `(t + 1) ∈ r4b_applied`, and `P_{t+1} = ∅`.

**Whole-range correctness theorem for `build_unrank3` (all `K ≥ 6`).**
For any valid rank `s_H ∈ [0, C(K, 3))` naming `{h_1 < h_2 < h_3} ⊆ [K]`, let `(t*, r*)` be the exact greedy state at
the start of step `p`: `t* = |{h_1, h_2, h_3} ∩ {0, …, p}|`, `r* = Σ_{u=1..t*} C(h_u, u) ∈ [0, C(p + 1, t*))`, and
`s_bus = int(s[:b_p])`.

- **Lemma U1 (Unique fold bit).** Whenever `(t, j) ∈ r4_fold`, necessarily `j = r_t − 1`.
  *Proof.* `rem_cap = C(p, t − 1) = cap_t − const_t > 2^{r_t − 1}`. If `j ≤ r_t − 2`, then
  `s_min + 2^j ≤ const_t + 2^{j+1} ≤ const_t + 2^{r_t − 1} < const_t + rem_cap = cap_t`, contradicting `s_min + 2^j ≥ cap_t`. ∎

- **Lemma U2 (Single-shift arithmetic preservation).** Suppose at step `p`, `t* ∈ {2, 3}`, `const_{t*} > 0`, and
  `s_bus mod 2^{w_{t*}} = r* + δ` with either `δ = 0` or `δ = 2^{j_1}` (`j_1 ∈ P_{t*}`, active forced-take chain
  `const_{t*} ≤ r* < 2^{j_1}`). Then (1) `c_{w_{t*}} = [r* ≥ const_{t*}]`, and if `r* ≥ const_{t*}`, then
  `s'_bus mod 2^{r_{t*}} = r*' + δ'` (`r*' = r* − const_{t*}`) with `δ' = 0` or a single shift `δ' = 2^{j'}`
  (`j' ∈ shifts_in`, `j' < r_{t*}`, forced-take chain active at `(p − 1, t* − 1, r*', j')`); and (2) whenever `δ ≠ 0`,
  `r* ≥ const_{t*}` (the execution cannot stay in `t*`).
  *Proof.*
  - *Comparison `c_{w_{t*}}`:* For `δ = 0`, Rule 3b (`P_{t*} = ∅`) is exact since `r* < cap_{t*}`, and Rule 3a is exact
    by Lemma U3. For `δ = 2^{j_1}` (`P_{t*} ≠ ∅`), Rule 3a/3b are disabled (`M_skip = 0`); if `j_1 ≥ w_{t*}`, then
    `2^{j_1} ≡ 0 (mod 2^{w_{t*}})` so `s_bus mod 2^{w_{t*}} = r*`; if `j_1 < w_{t*}`, then `const_{t*} ≤ r* < 2^{j_1}`
    gives `const_{t*} ≤ r* + 2^{j_1} < 2^{j_1 + 1} ≤ 2^{w_{t*}}` (no wrap), so `c_{w_{t*}} = 1 = [r* ≥ const_{t*}]` and
    bits `< j_1` match `r*`.
  - *Update on a take (`bits 0 .. r_{t*} − 1`), with `j_f = r_{t*} − 1` (Lemma U1):*
    - *Case 1 (`δ = 0` or `j_1 ≥ r_{t*}`):* Low `r_{t*}` bits and carries `c_0, …, c_{r_{t*} − 1}` match unshifted `r*`.
      If `(t*, j_f) ∉ r4_fold`, exact subtraction gives `δ' = 0`. If `(t*, j_f) ∈ r4_fold`: when `c_{j_f} = 1`, exact
      subtraction gives `δ' = 0`; when `c_{j_f} = 0`, `r* ∈ [s_min, min(cap_{t*} − 1, s_min + low − 1)]`, so
      `r*' ∈ [y_min, y_max]` with `y_max < 2^{j_f}` and Rule 4b adds exactly `+2^{j_f}` (`j_f ∈ shifts_in`), with the
      forced-take chain verified by `_check_multistep_r4b`.
    - *Case 2 (`δ = 2^{j_1}`, `j_1 < r_{t*}`, `(t*, j_f) ∉ r4_fold`):* `0 < const_{t*} ≤ r* < 2^{j_1}` implies bit `l`
      of `r*` and `const_{t*}` is `0` (`k_l = 1`) for all `l ≥ j_1`, and `r* ≥ const_{t*}` gives no borrow into `j_1`
      (`c_{j_1} = 1`, hence `c_l = 1` for all `l ≥ j_1`). Thus bits `< j_1` receive exact `r*' < 2^{j_1}`, and for
      `l ∈ [j_1, r_{t*} − 1]` we have `flip_l = c_l ⊕ k_l = 0`, preserving `s'_{j_1} = 1` and `s'_l = 0` (`l > j_1`):
      `s'_bus mod 2^{r_{t*}} = r*' + 2^{j_1}`.
    - *Case 3 (`δ = 2^{j_1}`, `j_1 < r_{t*}`, `(t*, j_f) ∈ r4_fold`):* The pending-shift guard forces `j_1 = j_f` and
      `k_{j_f} = 1`. As in Case 2, `s_{j_f} = 1`, bits `< j_f` receive exact `r*' < 2^{j_f}`, and Rule 4b with
      `k_{j_f} = 1` leaves `s_{j_f} = 1` unchanged: `s'_bus mod 2^{r_{t*}} = r*' + 2^{j_f}` (never doubled). ∎

- **Lemma U3 (Exact stored `msb_only` invariant).** Whenever `msb_only[t] = (j_m, th_m)` is stored at the start of step
  `p`, every execution with `t* = t` satisfies `s_{j_m} = [r* ≥ th_m]` (when `j_m < b_p`). Hence when
  `msb_only.get(t) == (w_t − 1, C(p, t))` passes, `s_{w_t − 1} = [r* ≥ C(p, t)]`.
  *Proof.* `msb_only[t] = (j_m, th_m)` is set only when step `p + 1` entered `t` exclusively from `t + 1` with
  `P_{t+1} = ∅` (`δ = 0`), `(t + 1, j_m) ∈ r4_fold`, `j_m = r_{t+1} − 1`, `const = C(p + 1, t + 1)`,
  `low = const mod 2^{j_m} > 0`, `s_min = const − low + 2^{j_m}`, `th_m = s_min − const`. Since
  `s_min + low − const = 2^{j_m}` identically: for `0 ≤ r* < th_m`, `c_{j_m} = 1` and `r* < 2^{j_m}` gives `s_{j_m} = 0`;
  for `th_m ≤ r* < 2^{j_m}`, `c_{j_m} = 0` and Rule 4b sets `s_{j_m} = 1`; for `2^{j_m} ≤ r* < C(p + 1, t) ≤ 2^{j_m+1}`,
  `c_{j_m} = 1` and bit `j_m` of `r*` is `1`, giving `s_{j_m} = 1`. Thus `s_{j_m} = [r* ≥ th_m]` in all cases. ∎

- **Lemma U4 (Interval containment).** If `s_bus ∈ I_{t*}` at step `p` and Lemma U2 holds, then `s'_bus ∈ I'_{t*'}`
  after step `p`'s update and `b_{p−1}`-bit trim.
  *Proof.* `mod_iv_c`, `merge_iv_c`, and `split_blocks_c` are monotone over-approximations. On `stay` (`δ = 0` by
  Lemma U2(2)), `s_bus` is unchanged with `s_bus mod 2^{w_{t*}} < C(p, t*)`, matching the `stay` split. On `enter`
  (`t*' = t* − 1 ≥ 1`), `const_{t*} ≤ s_bus mod 2^{w_{t*}} ≤ hi_cap`, only bits `< r_{t*}` change, and in every case
  of Lemma U2 the new low `r_{t*}` bits equal either `(r_rem − const_{t*}) mod sr` or that value `+ 2^{j_f} < sr`
  (`j_f ∈ shifts_in`), both emitted by `_shift_blk`. On `t* = 1 → t*' = 0`, `r* = p`; if `δ = 2^{j_1}` is active, the
  forced-take chain at `t = 1` gives `p = r* < 2^{j_1} ⇒ w_1 = ⌈log_2(p + 1)⌉ ≤ j_1 ⇒ 2^{j_1} ≡ 0 (mod 2^{w_1})`, so
  `s_bus mod 2^{w_1} = p` in both `δ = 0` and `δ = 2^{j_1}`, placing `s_bus = off + p ∈ I'_0`. On `t* = 0 → 0`,
  `s_bus` is unchanged and `I_0 ⊆ I'_0`. ∎

**Induction invariants at the start of step `p` (`p = K − 1, …, 0`):**
- **(I1)** For `t ∈ {2, 3}` in `T`, `τ_t = [t* = t]`. For `t = 1 ∈ T`: if `r5b_fired = False`, `τ_1 = [t* = 1]`; if
  `r5b_fired = True` (solely `K ∈ {6, 7}` at `p ≤ 3`), `τ_1 = 1` on `t* = 1`, `τ_1 = 0` on `t* = 0`, and `τ_1 = 1`
  whenever `t* ≥ 2` and `r* < p`.
- **(I2)** If `t* ≥ 1`, `s_bus mod 2^{w_{t*}} = r* + δ` with `δ = 0` or `δ = 2^{j_1}` (`j_1 ∈ P_{t*}`, forced-take
  chain active), and whenever `msb_only[t*] = (j_m, th_m)` is stored with `j_m < b_p`, `s_{j_m} = [r* ≥ th_m]`.
- **(I3)** `t* ∈ dom(I)` and `s_bus ∈ I_{t*}`.

*Proof of induction.* Base `p = K − 1`: immediate (`t* = 3`, `r* = s_H ∈ I_3`, `δ = 0`, `r5b_fired = False`).
At step `p`: by (I2) and Lemmas U2–U3, `c_{w_{t*}} = [r* ≥ C(p, t*)]` for `t* ∈ {2, 3}`; and for `t* = 1`, `δ = 0`
gives `s_bus mod 2^{w_1} = r*`, while `δ = 2^{j_1}` gives `p = r* < 2^{j_1} ⇒ w_1 ≤ j_1 ⇒ s_bus mod 2^{w_1} = p`, so
again `c_{w_1} = [r* ≥ p]`. For any active `t ≠ t*`, (I3) gives `s_bus ∈ I_{t*}`: clause (a) forces `c_{w_t} = 0`
(hence `ι_t = 0`), and clause (b) (which applies **only** when `t = 1`, NEVER `t ∈ {2, 3}`) ensures `ι_1 = 1` on
`t* ≥ 2` only when `ι_{t*} = 1` already fires (and Rule 1 prevents `t = 1` from altering `s`). When `r5b_fired`
(`K ∈ {6, 7}, p ≤ 3`), `C(p, t') ≤ C(p, 1)` for all `t' ≥ 2`, so `ι_1 = 1` on `t* ≥ 2` again implies `ι_{t*} = 1`.
Consequently:
- `H_3[p] = ι_3 = [t* = 3 ∧ r* ≥ C(p, 3)] = [p = h_3]` is **exact** for every `p`,
- `H_2[p] = ι_2 = [t* = 2 ∧ r* ≥ C(p, 2)] = [p = h_2]` is **exact** for every `p`, and
- `E[p] = ∨_{t ∈ T} ι_t = [p ∈ {h_1, h_2, h_3}]` is **exact** for every `p`.
Preservation to `p − 1`: exact `ι_2, ι_3` preserve (I1) for `t ∈ {2, 3}`; for `t = 1` outside `K ∈ {6, 7}`,
`τ'_1 = [t*' = 1]` directly; when `r5b` fires (`K = 6, p = 3` or `K = 7, p = 4`), `stay_1 = ¬ι_1` gives `τ'_1 = 1` on
`t*' = 1` and `0` on `t*' = 0`; on `K = 7, p = 4` (`ι_1` guarded), `t* ≥ 2 ⇒ ι_1 = 0 ⇒ stay_1 = 1` (making `∨ ι_2`
redundant); on `K = 6, p = 3` (`ι_1` unguarded), `r*' < 2 ⇒ r* < 3 = C(3, 1)` (`δ = 0`), giving `ι_1 = 0` and
`τ'_1 = 1`; at subsequent `p ≤ 3` with `r5b_fired`, `t*' ≥ 2, r*' < p − 1 ⇒ t* ≥ 2, r* < p ⇒ τ_1 = 1, ι_1 = 0 ⇒ τ'_1 = 1`,
and at `p = 1`, `t* = 2 ⇒ r* = 0 ⇒ τ_1 = 1, ι_1 = 0 ⇒ stay_1 = 1` (making `∨ ι_2` redundant). Lemmas U2–U3 preserve
(I2), and Lemma U4 preserves (I3). ∎

#### Part B — Per-block offset selector (`(4K − 9) · b` gates)

Precompute `d_{12} = l_1 ⊕ l_2`, `d_{13} = l_1 ⊕ l_3`, `d_{23} = l_2 ⊕ l_3` (`3b` XORs). Since `h_1 < h_2 < h_3`:
- `p = 0`: `l̃_0 = l_1` (`0` gates);
- `p = 1`: `l̃_1[j] = l_1[j] ⊕ (H_2[1] ∧ d_{12}[j])` (`2b` gates);
- `2 ≤ p ≤ K − 3`: `l̃_p[j] = l_1[j] ⊕ ((H_2[p] ∧ d_{12}[j]) ⊕ (H_3[p] ∧ d_{13}[j]))` (`4(K − 4) b` gates);
- `p = K − 2`: `l̃_{K−2}[j] = l_2[j] ⊕ (H_3[K − 2] ∧ d_{23}[j])` (`2b` gates);
- `p = K − 1`: `l̃_{K−1} = l_3` (`0` gates).
Total selector gates: `(4K − 9) · b`.

#### Part C — Enabled 2-level block decoders (`K · D_blk(b)` gates) and query mask (`m` gates)

Split `b = b_hi + b_lo` with `b_hi = ⌊b / 2⌋ ≥ 1`, `b_lo = ⌈b / 2⌉ ≥ 2` (since `b ≥ 3`). For each block `p ∈ [K]`:
1. Enabled high decoder from `[E[p]]` over `b_hi` bits: `2^{b_hi + 1} − 2` gates.
2. Unenabled low decoder over `b_lo` bits: `2^{b_lo + 1} − 4` gates.
3. Non-negated product layer `hi[a] ∧ lo[c]`: `2^b = B` gates.
Total per block: `D_blk(b) = B + 2^{⌊b/2⌋ + 1} + 2^{⌈b/2⌉ + 1} − 6` gates (`0` standalone NOTs).
Finally `q_2[k] = z[k] ⊕ v[k]` adds `m = K B` XOR gates, giving `G_Q = Q(K, b)`.

**Exact values for all 12 listed native points (`costs.py`):**

| `(K, b)` | `B` | `g` | `G` | `m = KB` | `n_0` | `R` | `Q_unrank(K)` | `G_Q` | `G_R` | `W` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| (6, 13) | 8,192 | 4 | 1 | 49,152 | 10,995,116,277,760 | 31,457,280 | 44 | 100,811 | 147,455 | 3,093,414,555,648 |
| (10, 12) | 4,096 | 8 | 1 | 40,960 | 8,246,337,208,320 | 23,592,960 | 154 | 84,946 | 122,879 | 2,320,060,919,808 |
| (18, 12) | 4,096 | 8 | 2 | 73,728 | 56,075,093,016,576 | 160,432,128 | 437 | 153,149 | 221,183 | 15,773,767,065,600 |
| (34, 12) | 4,096 | 8 | 4 | 139,264 | 411,217,348,788,224 | 1,176,502,272 | 1,159 | 289,711 | 417,791 | 115,664,585,539,584 |
| (66, 12) | 4,096 | 8 | 8 | 270,336 | 3,144,603,255,439,360 | 8,996,782,080 | 2,924 | 563,156 | 811,007 | 884,456,777,416,704 |
| (106, 12) | 4,096 | 8 | 13 | 434,176 | 13,257,361,451,909,120 | 37,929,615,360 | 5,475 | 905,307 | 1,302,527 | 3,728,729,191,378,944 |
| (210, 12) | 4,096 | 8 | 26 | 860,160 | 104,558,058,243,358,720 | 299,143,004,160 | 13,039 | 1,795,831 | 2,580,479 | 29,407,333,562,769,408 |
| (418, 11) | 2,048 | 16 | 26 | 856,064 | 103,811,214,970,191,872 | 297,006,268,416 | 30,351 | 1,838,520 | 2,568,191 | 29,197,281,180,180,480 |
| (27, 15) | 32,768 | 1 | 25 | 884,736 | 102,914,288,359,833,600 | 294,440,140,800 | 823 | 1,792,354 | 2,654,207 | 28,945,032,262,496,256 |
| (112, 14) | 16,384 | 2 | 55 | 1,835,008 | 1,002,402,760,810,823,680 | 2,867,897,303,040 | 5,897 | 3,738,731 | 5,505,023 | 281,927,497,217,101,824 |
| (240, 14) | 16,384 | 2 | 119 | 3,932,160 | 10,006,787,265,784,709,120 | 28,629,648,015,360 | 15,420 | 8,014,494 | 11,796,479 | 2,814,416,857,817,567,232 |
| (516, 14) | 16,384 | 2 | 257 | 8,454,144 | 100,121,792,708,073,226,240 | 286,450,746,654,720 | 39,089 | 17,237,243 | 25,362,431 | 28,159,290,980,762,136,576 |

### 4.4 Reconstruction Circuit (`G_R = 3m − 1`)

From `(v, a_1, a_2)`: compute `d_k = a_1[k] ⊕ a_2[k]` (`m` XORs), `t_k = v_k ∧ d_k` (`m` ANDs), and XOR all `m` terms
`t_0 ⊕ … ⊕ t_{m−1}` (`m − 1` XORs). Total: `G_R = 3m − 1` gates (`0` NOT gates, `0` dead gates).

---

## 5. No-Padding Verification (Rules §5, Kinds 1–5)

1. **Kind 1 (unused stored bits):** Every block of `DS_j` (`3825 · R` full 4 KiB blocks, `0` tail padding) holds a
   distinct nonzero bilinear XOR sum `M_t(v_2, v_3)` for `(v_2, v_3) ∈ {1, …, 255} × {1, …, 15}`. Every such pair
   occurs on valid uniform queries `q_j ∈ {0, 1}^m`, causing `Answer_j` to read that block with `nz = 1` and feed all
   `w` bits into output XOR trees.
2. **Kind 2 (ignored/duplicate message bits):** `q_1` and `q_2` are `m` independent uniform bits, all used in `Answer_j`;
   the `m` partial derivatives `a_j[k] = Δ_k F(q_j)` are pairwise distinct quadratic polynomials in `q_j` with distinct
   monomial supports in `x`, and every `a_j[k]` feeds `Reconstruct`.
3. **Kind 3 (removable gates/reads):**
   - `Preprocess_j`: exact information-theoretic minimum (`3793` gates = `3825 − 32` distinct non-input linear outputs
     per slice; `0` NOTs, `0` dead gates, `0` ODCs).
   - `Query`: `0` standalone NOTs, `0` dead gates, and `0` ODC findings on `checkers/odc_scan.py` (verified on `(6, 3)`
     and across `K = 6..15`).
   - `Answer_j`: `0` standalone NOTs, `0` dead gates, and `0` single-gate ODCs on `checkers/odc_scan.py` for
     `build_shared_prep_8x4` (all 256 inputs), boundary + `pair_addr` combined (all 4,096 inputs), and even under strict
     answer-level don't-care relaxation (allowing any in-bounds `addr < 3825` whenever `nz = 0` — still **0** removable
     gates, confirming both `u_{2,0} = (¬v_0) ∧ r_2` and `u_{3,0} = (¬v_0) ∧ r_3` are strictly necessary to prevent
     out-of-bounds reads `addr ≥ 3825` when `v_2 = 0` or `v_3 = 0`).
   - `Reconstruct`: `0` NOTs, `0` dead gates, `0` true-protocol-output ODCs.
4. **Kind 4 (static duplicate reads):** The `R` read nodes address pairwise disjoint table ranges
   `[3825 · t, 3825 · (t + 1) − 1]` (`B_j = R` on every execution).
5. **Kind 5 (error-only subcircuits):** `ε_c = ε_p = 0`.

---

## 6. Native Points and Verification Script (`costs.py`)

`costs.py` implements `build_unrank3`, `build_query`, `build_boundary_prep_h0`, `build_boundary_prep_hlast`,
`build_shared_prep_8x4`, `build_pair_addr_8x4`, `build_preprocess_tile_8x4`, `build_answer_small`, `build_reconstruct`,
and `point(K, b)`, emits the 12 native points (`{"mode": "size", "k": 17}`), and runs `small_case_test()` verifying:
1. 100% branch coverage of `build_unrank3` across `SMALL_K = 6..15` vs `PARAMS` and exhaustive step-by-step `(I1)–(I3)`
   invariants across all `C(K, 3)` ranks;
2. Exhaustive truth-table and exact gate-count verification of `build_boundary_prep_h0` (`8` gates, 256 inputs),
   `build_boundary_prep_hlast` (`4` gates, 16 inputs), `build_shared_prep_8x4` (`11` gates, 256 inputs), and
   `build_pair_addr_8x4` (`33` gates, all 4,096 `(v_2, v_3)` pairs, checking exact `255 · u_3 + u_2 ∈ [0, 3824]`);
3. Exact gate count (`3793` XORs) and exact linearity of `build_preprocess_tile_8x4` across all 32 unit basis vectors
   (proving all 3,825 outputs);
4. Full end-to-end 2-server PIR recovery at `(K = 6, b = 3, w_sim = 16, g = 2, G = 2)` using the **actual built**
   `Query`, `Preprocess`, `Answer_j` (`2,922` gates == `G_A_exact(6, 3, 16)`, `60` read nodes with pairwise disjoint
   in-bounds addresses), and `Reconstruct` (`143` gates) circuits across 128 `(i, z)` pairs.

---

## 7. Relation to Published Work and What Is New

- **Published foundations.** Two-server PIR with `O(n^{1/3})` communication builds on Chor–Goldreich–Kushilevitz–Sudan
  (FOCS 1995; JACM 1998) and Woodruff–Yekhanin (CCC 2005; IEEE Trans. Inf. Theory 2007). The Method of Four Russians
  (Arlazarov–Dinic–Kronrod–Faradzev, 1970) accelerates Boolean matrix-vector multiplication by precomputing subset XORs
  over `t`-bit chunks; for two-server PIR preprocessing, Beimel–Ishai–Malkin (CRYPTO 2000; J. Cryptology 2004)
  introduced preprocessing to trade server storage for online server work in linear PIR.
- **Prior work in this benchmark.** Our earlier submission *Block-Partitioned Binary Woodruff–Yekhanin Degree-3
  Two-Server PIR (Verbatim Storage, Zero Preprocessing)* (`pad(K207b12)`) introduced the `F(q_j)`-free binary
  partial-derivative protocol, the `K × 2^b` block partition with zero-gate index splitting, the `build_unrank3`
  `(E, H_2, H_3)` unranker (adapting the starter's uniform structural colex unranking architecture), the `(4K − 9) b`
  offset selector, the enabled 2-level half-word block decoder `D_blk(b)`, and `(3m − 1)`-gate reconstruction,
  achieving `C = 1,695,744`, `L = 4,313,745`, `W = 500,600,471,194,636,288` (`W · C = 8.489 × 10^{23}`,
  `W · L = 2.159 × 10^{24}`).
- **What is new here.**
  1. **Bilinear Four-Russians `(8 × 4)` quadratic-form preprocessing (`32×` reduction in `R`, `17.1×` reduction in `W`):**
     Instead of linear Four-Russians over a single query vector (which cannot directly contract quadratic terms
     `y_{h_2, l_2} y_{h_3, l_3}`), we group `8` coordinates of `h_2` against `4` coordinates of `h_3` and
     precompute all `255 × 15 = 3825` nonzero rank-1 bilinear subset XORs `⊕_{a ∈ v_2, b' ∈ v_3} X[a][b']` across
     `w = 32768`-bit aligned slices of `g = w / B` target blocks `h_1`. This cuts block reads per server from
     `3.055 × 10^{12}` to `2.970 × 10^{11}` and total server work `W` by **17.15×**
     (`29,197,281,180,180,480` vs `500,600,471,194,636,288`), while keeping `S = 372.26 n` well inside `S ≤ 1000 n`
     and keeping `C = 1,712,128` and `L = 4,406,711` within `1%–2%` of verbatim WY!
  2. **Zero-padding `(3825)`-entry reversed-index addressing (`255 · u_3 + u_2 = ((u_3 ≪ 8) | u_2) − u_3`):**
     Eliminating the `271` all-zero entries `(v_2 = 0 ∨ v_3 = 0)` removes 6.6% of storage with zero Kind-1 padding,
     while reversing indices (`u_2 = 255 − v_2`, `u_3 = 15 − v_3`, clamped to `254` and `14` on zero chunks via
     `u_0 = (¬v_0) ∧ r`) collapses the `255 · u_3 + u_2` address calculation into a single **32-gate** 4-bit-from-12-bit
     subtractor with zero NOT gates and **zero strict answer-level ODCs**.
  3. **Shared `11`-gate interior `(8 × 4)` chunk preparation:** Exploits `t_2 = 8 = 2 · 4 = 2 · t_3` so every interior
     block's 8-bit `h_2` preparation reuses the OR-reduction trees of its two 4-bit `h_3` halves (`11` gates instead of
     `16` per 8-bit chunk).
  4. **Exact minimum-gate `(3793)`-XOR bilinear preprocessing tile (`G_P = S − 3 n_0`):** Constructs all `3825` bilinear
     outputs with `1` XOR gate per non-input output wire and `0` intermediate non-output gates.
  5. **Massive frontier breakthroughs on `W · C` and `W · L` at `n = 10^{17}`:** Cuts `W · C` by **17.0×**
     (`4.999 × 10^{22}` vs `8.489 × 10^{23}`) and `W · L` by **16.8×** (`1.287 × 10^{23}` vs `2.159 × 10^{24}`).
