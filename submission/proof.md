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
| `G_A,j` (answer gates) | `(2 · w · R − m) + (7K − 1) · B / 8 + 33 · C(K, 2) · (B / 8) · (B / 4)` |
| `G_P,j` (preprocessing gates) | `10215 · n_0 / 32` |
| `C_q,j`, `C_a,j` (message lengths) | `m`, `m` |

and for the client:

    G_Q = Q(K, b) = Q_unrank(K) + (4K − 9) · b + K · D_blk(b) + m,
    G_R = 3m − 1,

where `Q_unrank(K)` is the exact procedure-defined gate count of the uniform `D = 3` unranking circuit
`build_unrank3(K)` (§4.3, computed deterministically by `costs.py`). Hence the five scored costs are:

    W = w · R + G_A,j = 3 · w · R − m + (7K − 1) · B / 8 + 33 · C(K, 2) · (B / 8) · (B / 4),
    S = 3825 · w · R = 11475 · n_0 / 32,
    C = 2m,
    L = Q(K, b) + 3m − 1,
    P = S + G_P,j = 21690 · n_0 / 32,

with `ε_c = ε_p = 0` (`kc = "p"`, `kp = "p"`).

### Headline Point at `n = 10^{17}`: `pad(K418b11)`

Setting `K = 418, b = 11` (`B = 2048`, `g = 16`, `G = 26`, `m = 856,064`,
`C(418, 3) = 12,085,216`, `C(418, 2) = 87,153`, `B^3 = 8,589,934,592`):
- `n_0 = 103,811,214,970,191,872 ≥ 10^{17}` (so `pad` applies directly).
- `R = 87,153 × 26 × 256 × 512 = 297,006,268,416` reads per server (`B_j = R`, `U_j = w · R = 9,732,301,403,455,488`).
- `S_1 = S_2 = 3825 × 32768 × 297,006,268,416 = 37,226,052,868,217,241,600` bits (`372.26 n ≤ 1000 n`).
- `G_P,1 = G_P,2 = 10215 × 103,811,214,970,191,872 / 32 = 33,138,486,278,765,936,640` XOR gates.
- `G_A,1 = G_A,2 = 19,464,602,806,054,912 + 748,800 + 376,969,494,528 = 19,464,979,776,298,240` gates.
- `Q_unrank(418) = 30,351`; `(4·418 − 9)·11 = 18,293`; `D_blk(11) = 2,234`;
  `418 · 2,234 = 933,812`; `m = 856,064`; so `G_Q = 1,838,520`.
- `G_R = 3 · 856,064 − 1 = 2,568,191`.

Exact headline scored costs at `n = 10^{17}`:
- `W = 32768 × 297,006,268,416 + 19,464,979,776,298,240 = 29,197,281,179,753,728`
- `S = 37,226,052,868,217,241,600` (`372.26 n`)
- `C = 2 × 856,064 = 1,712,128`
- `L = 1,838,520 + 2,568,191 = 4,406,711`
- `P = 37,226,052,868,217,241,600 + 33,138,486,278,765,936,640 = 70,364,539,146,983,178,240`
- Products: `W · C = 49,989,482,631,729,390,813,184` (`4.9989e+22`), `W · L = 128,663,980,144,913,730,468,608` (`1.2866e+23`).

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

Order the `R = C(K, 2) · G · (B / 8) · (B / 4)` tables `t ∈ [R]` lexicographically by `(h_2, h_3, c_2, c_3, grp)`.
For each table `t`, define the `8 × 4` array of `w`-bit database words `X_t[a][b'] ∈ {0, 1}^w` (`a ∈ [8], b' ∈ [4]`),
whose `(gi · B + l_1)`-th bit is `x_{(h_1, l_1), (h_2, 8 c_2 + a), (h_3, 4 c_3 + b')}` where `h_1` is the `gi`-th
block in group `grp` of `H_1(h_2, h_3)`. The contribution of table `t` on query `q` is the bilinear rank-1 XOR sum

    M_t(v_2, v_3) := ⊕_{a ∈ [8], b' ∈ [4]} (v_2[a] ∧ v_3[b']) · X_t[a][b'] ∈ {0, 1}^w,

where `v_2 ∈ [256]` is `(q_{h_2, 8 c_2 + a})_{a=0..7}` and `v_3 ∈ [16]` is `(q_{h_3, 4 c_3 + b'})_{b'=0..3}`.

Whenever `v_2 = 0` or `v_3 = 0`, `M_t(v_2, v_3) = 0^w` identically, so we store **only the `255 × 15 = 3825` nonzero
pairs** `(v_2, v_3) ∈ {1, …, 255} × {1, …, 15}` in contiguous blocks `[3825 · t, 3825 · (t + 1) − 1]` of `DS_j`:
- **All tables `t ∈ {0, …, R − G − 1}`** (all chunk pairs except the single last chunk pair
  `(h_2, h_3, c_2, c_3) = (K − 2, K − 1, B/8 − 1, B/4 − 1)`): stored in **reversed** slot order
  `slot_rev(v_2, v_3) = 255 · (15 − v_3) + (255 − v_2) ∈ [0, 3824]`.
- **The final `G` tables `t ∈ {R − G, …, R − 1}`** (the single last chunk pair
  `(K − 2, K − 1, B/8 − 1, B/4 − 1)`): stored in **forward** slot order
  `slot_fwd(v_2, v_3) = 255 · (v_3 − 1) + (v_2 − 1) ∈ [0, 3824]`.

Both servers store `DS_1 = DS_2` of exact length
`S_1 = S_2 = 3825 · w · R = 11475 · n_0 / 32` bits (`3825 · R` full 4 KiB blocks, zero unused bits).

### 1.3 Protocol summary

- **Preprocess (`j ∈ {1, 2}`):** Across each of the `C(K, 3)` disjoint block triples `(h_a < h_b < h_c)`, compute all
  `3 · 3825 · B^3 / 32` output wires across all three roles while sharing all common 1D subset sums across roles
  (`10215 · B^3 / 32` pairwise-distinct non-input XOR gates per block triple, §4.1): `G_P,j = 10215 · n_0 / 32`.
- **Query:** From `i` and `m` uniform coins `z ∈ {0, 1}^m`, compute `v = 1_{S(i)}`, retain `v`, send `q_1 = z`
  (`m` bits, wiring) to Server 1 and `q_2 = z ⊕ v` (`m` bits) to Server 2 (§4.3).
- **Answer (`j ∈ {1, 2}`):** Compute chunk nonzero flags `nz_2, nz_3` via pure OR trees (zero clamp gates); for each
  chunk pair `(h_2 < h_3, c_2, c_3)`, compute `nz = nz_2 ∧ nz_3` and the 12-bit unsigned offset
  `addr = 255 · u_3 + u_2 = ((u_3 ≪ 8) | u_2) − u_3 ∈ [0, 4080]` using `u = ¬v` (hard-wired base `3825 · t`) on all
  tables `t < R − G`, and `u = v` (hard-wired negative-shifted base `3825 · t − 256`, `rules.md` §3) on the final `G`
  tables `t ≥ R − G`; read all `R` blocks, mask each read bit by `nz`, and XOR into the `m` derivative outputs (§4.2).
- **Reconstruct:** Output `y_out = ⊕_{k ∈ [m]} v_k ∧ (a_1[k] ⊕ a_2[k])` (`3m − 1` gates, §4.4).

---

## 2. Perfect Correctness (`ε_c = 0`)

Fix any database `x ∈ {0, 1}^{n_0}`, any index `i ∈ [n_0]` with `S = S(i) = {c_1, c_2, c_3}`, and any `z ∈ {0, 1}^m`.

**Lemma 1 (Exact bilinear evaluation and unconditional global address bounds).** For every `q ∈ {0, 1}^m`:
1. Every read node `t ∈ [R]` evaluates a global block address in `[0, 3825 · R)` with no wrap:
   - For `t ∈ {0, …, R − G − 1}` (reversed mode, `u_2 = 255 − v_2 ∈ [0, 255]`, `u_3 = 15 − v_3 ∈ [0, 15]`):
     `0 ≤ addr = 255 · u_3 + u_2 ≤ 255 · 15 + 255 = 4080`. Since `G ≥ 1`, `t ≤ R − G − 1 ≤ R − 2`, so
     `0 ≤ 3825 · t + addr ≤ 3825 · (R − 2) + 4080 = 3825 · R − 3570 < 3825 · R`.
   - For `t ∈ {R − G, …, R − 1}` (forward mode, `u_2 = v_2 ∈ [0, 255]`, `u_3 = v_3 ∈ [0, 15]`):
     since `K ≥ 6` and `B ≥ 8`, `R = C(K, 2) · G · (B/8) · (B/4) ≥ 15 · G · 2 = 30 G`, so `t ≥ R − G ≥ 29 G ≥ 29`,
     and `3825 · t − 256 + addr ≥ 3825 · 29 − 256 > 0`. When `nz = 1`, `addr = 255 · v_3 + v_2 ∈ [256, 4080]`, giving
     `3825 · t − 256 + addr = 3825 · t + 255 · (v_3 − 1) + (v_2 − 1) ∈ [3825 · t, 3825 · (t + 1) − 1]`. When `nz = 0`,
     either `v_2 = 0` (`addr = 255 · v_3 ≤ 3825`) or `v_3 = 0` (`addr = v_2 ≤ 255`), so in both cases `addr ≤ 3825` and
     `3825 · t − 256 + addr ≤ 3825 · (R − 1) − 256 + 3825 = 3825 · R − 256 < 3825 · R`.
2. For every `(h_1, l_1) ∈ [m]`, `Answer_j` outputs `Δ_{h_1, l_1} F(q)`: when `nz = 1`, read `t` lands in exact slot
   `slot_rev(v_2, v_3)` (for `t < R − G`) or `slot_fwd(v_2, v_3)` (for `t ≥ R − G`), returning `M_t(v_2, v_3)`; when
   `nz = 0`, `M_t(v_2, v_3) = 0^w` and `nz ∧ word_bit = 0`. Summing over all `(h_2 < h_3, c_2, c_3)` gives
   `Δ_{h_1, l_1} F(q)` identically. ∎

**Lemma 2 (Exact derivative cancellation).** For every `x`, `S = {c_1, c_2, c_3}`, and `z`,
`⊕_{k ∈ S} (Δ_k F(z) ⊕ Δ_k F(z ⊕ 1_S)) = x_S`.
*Proof.* By linearity over `F_2`, check a single monomial `g(y) = y_u y_v y_w` for any valid triple `T = {u, v, w}`.
1. `|S ∩ T| = 0`: `Δ_k g ≡ 0` for all `k ∈ S`.
2. `S ∩ T = {u}`: only `k = u` is nonzero, and `z_v z_w ⊕ z_v z_w = 0`.
3. `S ∩ T = {u, v}`: `k = u` and `k = v` each contribute `z_w`, so `z_w ⊕ z_w = 0`.
4. `S = T = {u, v, w}`: `(z_v ⊕ z_w ⊕ 1) ⊕ (z_u ⊕ z_w ⊕ 1) ⊕ (z_u ⊕ z_v ⊕ 1) = 1`.
Summing over all `T` yields `y_out = x_S = x_i` on every `(x, i, z)`. ∎

---

## 3. Perfect One-Server Privacy (`ε_p = 0`)

Each server `j` receives only `q_j ∈ {0, 1}^m` and runs a deterministic circuit on `(DS_j, q_j)`. Because `z` is
uniform on `{0, 1}^m`, `q_1 = z` and `q_2 = z ⊕ 1_{S(i)}` are each uniform on `{0, 1}^m` independently of `i`:
`ε_p = 0`.

---

## 4. Circuits and Exact Gate Counts

Every gate is a Boolean function of at most two input bits (cost 1); wires, fan-out, constants, and adding a hard-wired
integer constant base (which may be negative) to a read node's unsigned binary offset are free (`rules.md` §3).

### 4.1 Preprocessing Circuit (`G_P,1 = G_P,2 = 10215 · n_0 / 32`)

The `n_0 = C(K, 3) · B^3` database bits partition into `C(K, 3)` disjoint block triples `0 ≤ h_a < h_b < h_c < K`, each
holding `B^3` independent input bits `X[l_a][l_b][l_c]` (`l_a, l_b, l_c ∈ [B]`). Each block triple feeds three roles:
- **Role 1** (`h_a` output, `h_b` in 8-bit chunks, `h_c` in 4-bit chunks): needs all bilinear XOR sums
  `⊕_{l_b ∈ S_b, l_c ∈ S_c} X[l_a][l_b][l_c]` over `l_a ∈ [B]`, 8-bit chunk subset `S_b ≠ ∅`, 4-bit chunk subset `S_c ≠ ∅`.
- **Role 2** (`h_b` output, `h_a` in 8-bit chunks, `h_c` in 4-bit chunks): needs all `⊕_{l_a ∈ S_a, l_c ∈ S_c} X[l_a][l_b][l_c]`.
- **Role 3** (`h_c` output, `h_a` in 8-bit chunks, `h_b` in 4-bit chunks): needs all `⊕_{l_a ∈ S_a, l_b ∈ S_b'} X[l_a][l_b][l_c]`.

Across all three roles of a single block triple (`build_preprocess_triple_8x4` in `costs.py`), we share every common 1D
subset sum so that **every single XOR gate produces a globally unique non-input output bit of `DS_j`**:
1. **Shared 1D sums (computed once, fanned out to the two sharing roles):**
   - `Y_c(l_a, l_b, c_c, v_c)` (`|v_c| ≥ 2`, shared by Roles 1 and 2): `B · B · (B / 4) · 11 = (11 / 4) B^3 = (88 / 32) B^3` XORs.
   - `Y_{b4}(l_a, c_{b4}, v_{b4}, l_c)` (`|v_{b4}| ≥ 2`, shared by Roles 1 and 3): `B · (B / 4) · 11 · B = (88 / 32) B^3` XORs.
   - `Y_a(c_a, v_a, l_b, l_c)` (`|v_a| ≥ 2`, shared by Roles 2 and 3): `(B / 8) · 247 · B · B = (988 / 32) B^3` XORs.
   Each 1D family builds `v` in increasing order via `Y[v] = Y[v ⊕ 2^{lsb}] ⊕ X[lsb]` (`1` XOR per `|v| ≥ 2`, `0` gates for `|v| = 1`).
2. **Disjoint role-specific 2D sums:**
   - **Role 1:** For `|v_c| = 1` and `v_{b8}` touching both 4-bit halves (`lo ≠ 0` and `hi ≠ 0`, `15 · 15 = 225` masks),
     `Y_{b4}(lo) ⊕ Y_{b4}(hi)` uses `B · (B / 8) · B · 225 = (900 / 32) B^3` XORs (when `v_{b8}` lies in one 4-bit
     half, wire `Y_{b4}` directly: `0` gates). For `|v_c| ≥ 2` (`11` masks) and `|v_{b8}| ≥ 2` (`247` masks), DP over
     `v_{b8}` from `Y_c` uses `B · (B / 8) · (B / 4) · 11 · 247 = (2717 / 32) B^3` XORs.
   - **Role 2:** For `|v_c| = 1`, wire `Y_a` (`0` gates). For `|v_c| ≥ 2, |v_a| ≥ 2`, DP over `v_a` from `Y_c` uses
     `B · (B / 8) · (B / 4) · 11 · 247 = (2717 / 32) B^3` XORs.
   - **Role 3:** For `|v_{b4}| = 1`, wire `Y_a` (`0` gates). For `|v_{b4}| ≥ 2, |v_a| ≥ 2`, DP over `v_a` from `Y_{b4}`
     uses `B · (B / 8) · (B / 4) · 11 · 247 = (2717 / 32) B^3` XORs.

**Global optimality and zero ODCs.** Summing all XOR gates for one block triple:

    (88 + 88 + 988 + 900 + 2717 + 2717 + 2717) · B^3 / 32 = 10215 · B^3 / 32.

Each gate outputs a distinct linear combination of weight `≥ 2` of the `B^3` input bits of its triple (`(1, 1, ≥ 2)`,
`(1, ≥ 2_4bit, 1)`, `(≥ 2, 1, 1)`, `(1, cross_4bit, 1)`, `(1, ≥ 2, ≥ 2)`, `(≥ 2, 1, ≥ 2)`, `(≥ 2, ≥ 2, 1)` are seven
pairwise-disjoint support classes), every gate wire is directly an output bit of `DS_j` (`0` intermediate non-output
gates), and different block triples depend on pairwise-disjoint subsets of `x`. Thus `G_P,j = 10215 · n_0 / 32` is the
**exact global minimum** number of gates over all possible Boolean circuits computing `DS_j`, with zero duplicate gates
across tiles and zero ODCs possible.

### 4.2 Answer Circuit (`G_A,1 = G_A,2`)

Server `j` computes `a_j = Δ F(q_j)` in three stages (`build_prep_h0`, `build_prep_hlast`, `build_shared_prep_8x4`,
`build_pair_addr_8x4`, and `build_answer_small` in `costs.py`):

1. **Stage 1 — Clamp-free pure OR-tree chunk preparation (`(7K − 1) · B / 8` gates):**
   - **Boundary block `h = 0`** (`B / 8` 8-bit chunks): `nz_2 = ∨_{a=0..7} v_a` (`7` OR gates/chunk × `B / 8` = `7B / 8` gates).
   - **Boundary block `h = K − 1`** (`B / 4` 4-bit chunks): `nz_3 = ∨_{b'=0..3} v_{b'}` (`3` OR gates/chunk × `B / 4` = `6B / 8` gates).
   - **Interior blocks `1 ≤ h ≤ K − 2`** (`B / 8` 8-bit chunks each = two 4-bit halves `lo, hi`): compute `nz_{3,lo}`
     (`3` ORs), `nz_{3,hi}` (`3` ORs), and `nz_2 = nz_{3,lo} ∨ nz_{3,hi}` (`1` OR) = `7` OR gates/chunk × `B / 8` × `(K − 2)`.
   - Stage 1 subtotal: `(7 + 6 + 7(K − 2)) · B / 8 = (7K − 1) · B / 8` gates (zero clamp gates!).

2. **Stage 2 — Per-chunk-pair offset & mask (`33 · C(K, 2) · (B / 8) · (B / 4)` gates):**
   For each ordered pair `0 ≤ h_2 < h_3 < K` and each chunk pair `(c_2, c_3) ∈ [B / 8] × [B / 4]`, set
   `(u_2, u_3) = (¬v_2, ¬v_3)` (reversed mode) if `(h_2, h_3, c_2, c_3) ≠ (K − 2, K − 1, B/8 − 1, B/4 − 1)`, and
   `(u_2, u_3) = (v_2, v_3)` (forward mode) on the single last chunk pair. Compute:
   - `nz = nz_2 ∧ nz_3` (`1` AND gate),
   - `addr = 255 · u_3 + u_2 = ((u_3 ≪ 8) | u_2) − u_3 ∈ [0, 4080]` (12-bit unsigned offset, `32` gates):
     put `X = (u_2[0..7], u_3[0..3])` (pure wiring; `X ≥ u_3` identically) and subtract 4-bit `u_3` from 12-bit `X`:
     - bit `j = 0`: `diff_0 = X_0 ⊕ u_{3,0}`, `bor_1 = (¬X_0) ∧ u_{3,0}` (`2` gates);
     - bits `j = 1, 2, 3`: full subtractor (`5` gates × 3 = `15` gates);
     - bits `j = 4, …, 10`: half subtractor (`2` gates × 7 = `14` gates);
     - bit `j = 11`: `diff_{11} = X_{11} ⊕ bor_{11}` (`1` gate; no borrow out since `X ≥ u_3`).
   Every output `diff_0, …, diff_{11}` is produced by a 2-input gate, absorbing all negations on `u_2 = ¬v_2` and
   `u_3 = ¬v_3` with zero standalone NOT gates.
   - Stage 2 subtotal: `33 · C(K, 2) · (B / 8) · (B / 4)` gates.

3. **Stage 3 — `R` block reads and masked accumulation (`2 · w · R − m` gates):**
   Each chunk pair `(h_2, h_3, c_2, c_3)` fans out its shared 12-bit `addr` and `nz` to all `G` group tables `grp ∈ [G]`.
   Read node `t ∈ [R]` uses computed unsigned offset `addr` plus hard-wired integer constant base `3825 · t` (for
   `t < R − G`) or `3825 · t − 256` (for `t ≥ R − G`, free per `rules.md` §3). By Lemma 1, all `R` global addresses lie
   in `[0, 3825 · R)` on every execution, and are pairwise distinct whenever all chunks are nonzero (`R_j = B_j = R`,
   `U_j = w · R`). Masking each of the `w · R` read bits with `nz` (`w · R` ANDs) and XORing the
   `M_1 = C(K − 1, 2) · (B / 8) · (B / 4)` masked terms for each of the `m` outputs (`w · R − m` XORs) uses
   `2 · w · R − m` gates.

Summing Stages 1–3 gives `G_A,j = (2 · w · R − m) + (7K − 1) · B / 8 + 33 · C(K, 2) · (B / 8) · (B / 4)` with zero
NOT gates, zero dead gates, zero clamp gates, and zero ODCs or existing-wire duplicates.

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
| (6, 13) | 8,192 | 4 | 1 | 49,152 | 10,995,116,277,760 | 31,457,280 | 44 | 100,811 | 147,455 | 3,093,414,536,192 |
| (10, 12) | 4,096 | 8 | 1 | 40,960 | 8,246,337,208,320 | 23,592,960 | 154 | 84,946 | 122,879 | 2,320,060,901,888 |
| (18, 12) | 4,096 | 8 | 2 | 73,728 | 56,075,093,016,576 | 160,432,128 | 437 | 153,149 | 221,183 | 15,773,767,031,296 |
| (34, 12) | 4,096 | 8 | 4 | 139,264 | 411,217,348,788,224 | 1,176,502,272 | 1,159 | 289,711 | 417,791 | 115,664,585,472,512 |
| (66, 12) | 4,096 | 8 | 8 | 270,336 | 3,144,603,255,439,360 | 8,996,782,080 | 2,924 | 563,156 | 811,007 | 884,456,777,284,096 |
| (106, 12) | 4,096 | 8 | 13 | 434,176 | 13,257,361,451,909,120 | 37,929,615,360 | 5,475 | 905,307 | 1,302,527 | 3,728,729,191,164,416 |
| (210, 12) | 4,096 | 8 | 26 | 860,160 | 104,558,058,243,358,720 | 299,143,004,160 | 13,039 | 1,795,831 | 2,580,479 | 29,407,333,562,341,888 |
| (418, 11) | 2,048 | 16 | 26 | 856,064 | 103,811,214,970,191,872 | 297,006,268,416 | 30,351 | 1,838,520 | 2,568,191 | 29,197,281,179,753,728 |
| (27, 15) | 32,768 | 1 | 25 | 884,736 | 102,914,288,359,833,600 | 294,440,140,800 | 823 | 1,792,354 | 2,654,207 | 28,945,032,262,074,368 |
| (112, 14) | 16,384 | 2 | 55 | 1,835,008 | 1,002,402,760,810,823,680 | 2,867,897,303,040 | 5,897 | 3,738,731 | 5,505,023 | 281,927,497,216,194,560 |
| (240, 14) | 16,384 | 2 | 119 | 3,932,160 | 10,006,787,265,784,709,120 | 28,629,648,015,360 | 15,420 | 8,014,494 | 11,796,479 | 2,814,416,857,815,611,392 |
| (516, 14) | 16,384 | 2 | 257 | 8,454,144 | 100,121,792,708,073,226,240 | 286,450,746,654,720 | 39,089 | 17,237,243 | 25,362,431 | 28,159,290,980,757,919,744 |

### 4.4 Reconstruction Circuit (`G_R = 3m − 1`)

From `(v, a_1, a_2)`: compute `d_k = a_1[k] ⊕ a_2[k]` (`m` XORs), `t_k = v_k ∧ d_k` (`m` ANDs), and XOR all `m` terms
`t_0 ⊕ … ⊕ t_{m−1}` (`m − 1` XORs). Total: `G_R = 3m − 1` gates (`0` NOT gates, `0` dead gates).

---

## 5. No-Padding Verification (Rules §5, Kinds 1–5)

1. **Kind 1 (unused stored bits):** Every block of `DS_j` (`3825 · R` full 4 KiB blocks, `0` tail padding) holds a
   distinct nonzero bilinear XOR sum `M_t(v_2, v_3)` for `(v_2, v_3) ∈ {1, …, 255} × {1, …, 15}`, read with `nz = 1`
   and used in output XOR trees on valid uniform queries `q_j ∈ {0, 1}^m`.
2. **Kind 2 (ignored/duplicate message bits):** `q_1` and `q_2` are `m` independent uniform bits, all used in `Answer_j`;
   the `m` partial derivatives `a_j[k] = Δ_k F(q_j)` are pairwise distinct quadratic polynomials in `q_j` with distinct
   monomial supports in `x`, and every `a_j[k]` feeds `Reconstruct`.
3. **Kind 3 (removable gates/reads):**
   - `Preprocess_j`: exact **global** minimum (`10215 · n_0 / 32` gates; every gate is a globally unique non-input
     output bit of `DS_j` with cross-role sharing of `Y_c`, `Y_{b4}`, `Y_a` across Roles 1–3; `0` intermediate
     non-output gates, `0` cross-tile duplicates, `0` ODCs possible).
   - `Query`: `0` standalone NOTs, `0` dead gates, `0` ODCs on `checkers/odc_scan.py` (verified on `(6, 3)` and `K = 6..15`).
   - `Answer_j`: `0` standalone NOTs, `0` dead gates, `0` clamp gates, `0` semantic duplicates, and `0` single-gate ODCs
     in BOTH reversed and forward modes even under the **unconstrained don't-care relaxation** allowing arbitrary
     12-bit offsets `addr ∈ [0, 4095]` whenever `nz = 0`.
   - `Reconstruct`: `0` NOTs, `0` dead gates, `0` true-protocol-output ODCs.
4. **Kind 4 (static duplicate reads):** Every read node `t ∈ [R]` has distinct table base (`3825 · t` or `3825 · t − 256`),
   and all `R` addresses are pairwise distinct whenever all chunks are nonzero (`B_j = R`).
5. **Kind 5 (error-only subcircuits):** `ε_c = ε_p = 0`.

---

## 6. Native Points and Verification Script (`costs.py`)

`costs.py` implements `build_unrank3`, `build_query`, `build_prep_h0`, `build_prep_hlast`, `build_shared_prep_8x4`,
`build_pair_addr_8x4`, `build_preprocess_triple_8x4`, `build_answer_small`, `build_reconstruct`, and `point(K, b)`,
emits the 12 native points (`{"mode": "size", "k": 17}`), and runs `small_case_test()` verifying:
1. 100% branch coverage of `build_unrank3` across `SMALL_K = 6..15` vs `PARAMS` and exhaustive `(I1)–(I3)` invariants;
2. Exhaustive truth-table verification of `build_prep_h0` (`7` gates), `build_prep_hlast` (`3` gates),
   `build_shared_prep_8x4` (`7` gates), and `build_pair_addr_8x4` (`33` gates in BOTH reversed and forward modes across
   all `4,096` inputs, checking `0 ≤ addr ≤ 4080` and `addr ≤ 3825` when `nz = 0` in forward mode);
3. Exact global minimum-gate & uniqueness verification of `build_preprocess_triple_8x4(B = 8)` (`163,440` gates, every
   gate a pairwise-distinct weight `≥ 2` output bit across Roles 1–3, exact linearity);
4. Full end-to-end 2-server PIR recovery at `(K = 6, b = 3, w_sim = 16)` using the actual built `Query`, `Preprocess`,
   `Answer_j` (`2,903` gates == `G_A_exact(6, 3, 16)`, `60` reads all globally in bounds `[0, 60 · 3825)` including on
   the all-zero query `q = 0^m`), and `Reconstruct` (`143` gates) circuits across 128 `(i, z)` pairs.

---

## 7. Relation to Published Work and What Is New

- **Published foundations.** Two-server PIR with `O(n^{1/3})` communication builds on Chor–Goldreich–Kushilevitz–Sudan
  (FOCS 1995; JACM 1998) and Woodruff–Yekhanin (CCC 2005; IEEE Trans. Inf. Theory 2007). The Method of Four Russians
  (Arlazarov–Dinic–Kronrod–Faradzev, 1970) precomputes subset XORs over small chunks; Beimel–Ishai–Malkin (CRYPTO 2000;
  J. Cryptology 2004) introduced server preprocessing for two-server PIR.
- **Prior work in this benchmark.** Our earlier submission *Block-Partitioned Binary Woodruff–Yekhanin Degree-3
  Two-Server PIR (Verbatim Storage, Zero Preprocessing)* (`pad(K207b12)`) introduced the `F(q_j)`-free binary
  partial-derivative protocol, the `K × 2^b` block partition with zero-gate index splitting, the `build_unrank3`
  `(E, H_2, H_3)` unranker (adapting the starter's uniform structural colex unranking architecture), the `(4K − 9) b`
  offset selector, the enabled 2-level half-word block decoder `D_blk(b)`, and `(3m − 1)`-gate reconstruction,
  achieving `C = 1,695,744`, `L = 4,313,745`, `W = 500,600,471,194,636,288` (`W · C = 8.489 × 10^{23}`,
  `W · L = 2.159 × 10^{24}`).
- **What is new here.**
  1. **Bilinear Four-Russians `(8 × 4)` quadratic-form preprocessing (`17.15×` reduction in `W`):** Grouping `8`
     coordinates of `h_2` against `4` coordinates of `h_3` across `g = w / B` target blocks `h_1` (filling one exact
     4 KiB block) cuts server work `W` from `500.6 × 10^{15}` to `29.20 × 10^{15}` while keeping `S = 372.26 n`
     inside `S ≤ 1000 n` and keeping `C = 1,712,128` and `L = 4,406,711` within `1%–2%` of verbatim WY.
  2. **Clamp-free reversed/forward addressing (`(7K − 1) B / 8` OR-tree prep + `32`-gate subtractor):** Using reversed
     indexing (`base_t = 3825 · t`) on tables `t < R − G` and negative-shifted forward indexing
     (`base_t = 3825 · t − 256`, `rules.md` §3) on the final `G` tables guarantees `0 ≤ global_addr < 3825 · R` on
     every execution with **zero clamp gates**, zero standalone NOTs, zero semantic duplicates, and zero ODCs even
     under unconstrained don't-care relaxation when `nz = 0`.
  3. **Globally minimum-gate cross-role shared preprocessing (`G_P = 10215 · n_0 / 32`):** Sharing the three 1D subset
     sum families (`Y_c`, `Y_{b4}`, `Y_a`) across Roles 1–3 of every block triple `(h_a < h_b < h_c)` achieves the exact
     global lower bound of `1` XOR gate per distinct non-input output bit of `DS_j` (`0` cross-tile duplicates, `0`
     intermediate gates), cutting `G_P` by 10.0% compared to independent per-tile preprocessing.
  4. **Frontier breakthroughs on `W · C` and `W · L` at `n = 10^{17}`:** Cuts `W · C` by **17.0×**
     (`4.999 × 10^{22}` vs `8.489 × 10^{23}`) and `W · L` by **16.8×** (`1.287 × 10^{23}` vs `2.159 × 10^{24}`).
