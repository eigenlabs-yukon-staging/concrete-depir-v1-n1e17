# Symmetric (7, 6)-Partitioned Bilinear Four-Russians Block-Partitioned Binary Woodruff–Yekhanin Degree-3 Two-Server PIR

> Written against `rules.md` revision 6.4, sections 2 to 8. Every cost below is exact for the explicit Boolean
> circuits constructed in §4 and implemented in `costs.py`.

Notation. `w = 32768 = 2^{15}` (one 4 KiB block). `C(a, b)` is the binomial coefficient (zero when `b < 0` or `b > a`).
`[N] = {0, …, N − 1}`. All bit arithmetic is over `F_2`; `⊕` is XOR, `∧` is AND, `∨` is OR.

---

## 0. The Theorem

**Theorem.** Let `b` and `K` be integers with `5 ≤ b ≤ 15` and `K ≥ 6` such that `g = w / 2^b = 2^{15 − b}`
divides `K − 2` (so `G = (K − 2) / g ≥ 1` is an integer), and let `(c_7, c_6)` be non-negative integers with
`7 c_7 + 6 c_6 = B := 2^b` and `c_6 ≥ 1` (such pairs exist for every `b ≥ 5`, and `c_6 ≥ 1` always holds since `7 ∤ 2^b`).
Put `N_c = c_7 + c_6`, `U = 127 c_7 + 63 c_6`, `m = K · B`, `n_0 = C(K, 3) · B^3`,
`R = C(K, 2) · G · N_c^2`, and `D_blk(b) = B + 2^{⌊b/2⌋ + 1} + 2^{⌈b/2⌉ + 1} − 6`.
There is a two-server PIR scheme for databases of `n_0` bits with Symmetric `(7, 6)`-Partitioned Bilinear Four-Russians
preprocessed tables, perfect correctness (`ε_c = 0`), and perfect one-server privacy (`ε_p = 0`), whose circuits have,
for each server `j ∈ {1, 2}`:

| Quantity | Exact Value |
|---|---|
| `S_j` (bits stored) | `3 · C(K, 3) · B · U^2 = C(K, 2) · G · U^2 · w` |
| `R_j` (read nodes) | `R = C(K, 2) · G · N_c^2` |
| `B_j` (distinct blocks read) | `R` |
| `U_j` (distinct stored bits used) | `w · R` |
| `G_A,j` (answer gates) | `(2 · w · R − m) + K · (6 c_7 + 5 c_6) + C(K, 2) · (46 c_7^2 + 82 c_7 c_6 + 39 c_6^2)` |
| `G_P,j` (preprocessing gates) | `3 · C(K, 3) · B · U · (U − B)` |
| `C_q,j`, `C_a,j` (message lengths) | `m`, `m` |

and for the client:

    G_Q = Q(K, b) = Q_unrank(K) + (4K − 9) · b + K · D_blk(b) + m,
    G_R = 3m − 1,

where `Q_unrank(K)` is the exact procedure-defined gate count of the uniform `D = 3` unranking circuit
`build_unrank3(K)` (§4.3, computed deterministically by `costs.py`). Hence the five scored costs are:

    W = w · R + G_A,j = 3 · w · R − m + K · (6 c_7 + 5 c_6) + C(K, 2) · (46 c_7^2 + 82 c_7 c_6 + 39 c_6^2),
    S = 3 · C(K, 3) · B · U^2,
    C = 2m,
    L = Q(K, b) + 3m − 1,
    P = S + G_P,j = 3 · C(K, 3) · B · U · (2U − B),

with `ε_c = ε_p = 0` (`kc = "p"`, `kp = "p"`).

### Headline Point at `n = 10^{17}`: `pad(K418b11)`

Setting `K = 418, b = 11, c_7 = 284, c_6 = 10` (`B = 2048 = 7·284 + 6·10`, `g = 16`, `G = 26`,
`N_c = 294`, `U = 36,698`, `m = 856,064`, `C(418, 3) = 12,085,216`, `C(418, 2) = 87,153`):
- `n_0 = 103,811,214,970,191,872 ≥ 10^{17}` (so `pad` applies directly).
- `R = 87,153 × 26 × 294^2 = 195,862,074,408` reads per server (`B_j = R`, `U_j = w · R = 6,418,008,454,201,344`).
- `S_1 = S_2 = 99,997,793,383,661,961,216` bits (`999.97793 n ≤ 1000 n`).
- `G_P,1 = G_P,2 = 94,417,230,932,036,812,800` XOR gates.
- `G_A,1 = G_A,2 = 12,836,016,907,546,624 + 733,172 + 343,989,056,268 = 12,836,360,897,336,064` gates.
- `Q_unrank(418) = 30,351`; `(4·418 − 9)·11 = 18,293`; `D_blk(11) = 2,234`;
  `418 · 2,234 = 933,812`; `m = 856,064`; so `G_Q = 1,838,520`.
- `G_R = 3 · 856,064 − 1 = 2,568,191`.

Exact headline scored costs at `n = 10^{17}`:
- `W = 32768 × 195,862,074,408 + 12,836,360,897,336,064 = 19,254,369,351,537,408`
- `S = 99,997,793,383,661,961,216` (`999.97793 n`)
- `C = 2 × 856,064 = 1,712,128`
- `L = 1,838,520 + 2,568,191 = 4,406,711`
- `P = 99,997,793,383,661,961,216 + 94,417,230,932,036,812,800 = 194,415,024,315,698,774,016`
- Products: `W · C = 32,965,944,889,109,039,284,224` (`3.2966e+22`), `W · L = 84,848,441,219,482,762,745,088` (`8.4848e+22`).

---

## 1. The Scheme and Symmetric `(7, 6)` Bilinear Four-Russians Storage Layout

### 1.1 Coordinate partition, index decoding, and degree-3 polynomial

Partition the `m = K · B` variable indices into `K` disjoint blocks of size `B = 2^b`, writing each coordinate as
`(h, l) ∈ [K] × [B]` mapped to linear index `h · B + l ∈ [m]`.

The input index `i ∈ [n_0]` splits by pure wiring into `l_1, l_2, l_3 ∈ [B]` (low `3b` bits) and
`s_H = ⌊i / B^3⌋ ∈ [C(K, 3)]`, which names the 3-subset `{h_1 < h_2 < h_3} ⊆ [K]` in colex order, defining
`S(i) = {(h_1, l_1), (h_2, l_2), (h_3, l_3)} ⊆ [m]`. Define the homogeneous degree-3 multilinear polynomial over `F_2`:

    F(y) = ⊕_{0 ≤ h_1 < h_2 < h_3 < K} ⊕_{l_1, l_2, l_3 ∈ [B]} x_{(h_1, l_1), (h_2, l_2), (h_3, l_3)} · y_{h_1, l_1} y_{h_2, l_2} y_{h_3, l_3},

whose discrete partial derivatives are

    Δ_{h_1, l_1} F(y) = ⊕_{0 ≤ h_2 < h_3 < K, h_2 ≠ h_1, h_3 ≠ h_1} ⊕_{l_2, l_3 ∈ [B]} x_{(h_1, l_1), (h_2, l_2), (h_3, l_3)} · y_{h_2, l_2} y_{h_3, l_3}.

### 1.2 Symmetric `(7, 6)` chunk partition and flat block layout

Partition EVERY block `h ∈ [K]`'s `B = 2^b` coordinates identically into `N_c = c_7 + c_6` disjoint chunks: first `c_7`
chunks of width `7`, followed by `c_6 ≥ 1` chunks of width `6` (`7 c_7 + 6 c_6 = B`). Write `(o_ci, s_ci)` for the bit
offset and width `s_ci ∈ {6, 7}` of chunk `ci ∈ [N_c]`.

For every unordered block pair `0 ≤ h_2 < h_3 < K` (`C(K, 2)` pairs), partition the remaining `K − 2` blocks
`H_1(h_2, h_3) = [K] \ {h_2, h_3}` into `G = (K − 2) / g` disjoint groups of `g = w / B` blocks (`grp ∈ [G]`), each
holding exactly `g · B = w = 32768` output coordinates `(h_1, l_1)` (one exact 4 KiB block, zero tail bits).

Order the `R = C(K, 2) · G · N_c^2` tables `t ∈ [R]` lexicographically by `(h_2, h_3, ci_2, ci_3, grp)`. For each table
`t`, let `(s_2, s_3) = (s_{ci_2}, s_{ci_3}) ∈ {6, 7}^2`; put `(t_a, t_b) = (max(s_2, s_3), min(s_2, s_3))` (swapping
the roles of chunk `ci_2` and chunk `ci_3` when `s_2 = 6, s_3 = 7` so `t_a ≥ t_b` always), `m_a = 2^{t_a} − 1`,
`m_b = 2^{t_b} − 1`, and store ONLY the `m_a · m_b` nonzero bilinear XOR sums

    M_t(v_2, v_3) := ⊕_{a ∈ [s_2], b' ∈ [s_3]} (v_2[a] ∧ v_3[b']) · X_t[a][b'] ∈ {0, 1}^w

for `(v_a, v_b) ∈ {1, …, m_a} × {1, …, m_b}` contiguously in `m_a · m_b` blocks starting at `start_block(t)`:
- **All tables `t ∈ {0, …, R − G − 1}`**: stored in **reversed** slot order
  `slot_rev(v_a, v_b) = m_a · (m_b − v_b) + (m_a − v_a) ∈ [0, m_a m_b − 1]`.
- **The final `G` tables `t ∈ {R − G, …, R − 1}`** (the single last chunk pair
  `(h_2, h_3, ci_2, ci_3) = (K − 2, K − 1, N_c − 1, N_c − 1)`, which is ALWAYS a `(6, 6)` pair since `c_6 ≥ 1`, with
  `m_a = m_b = 63` and table size `3969` blocks): stored in **forward** slot order
  `slot_fwd(v_a, v_b) = 63 · (v_b − 1) + (v_a − 1) ∈ [0, 3968]`.

Summing `m_a · m_b` over all `N_c^2` chunk pairs gives `(127 c_7 + 63 c_6)^2 = U^2` blocks per `(h_2, h_3, grp)`.
Hence both servers store `DS_1 = DS_2` of exact length:

    S_1 = S_2 = C(K, 2) · G · U^2 · w = 3 · C(K, 3) · B · U^2 bits

(`C(K, 2) · G · U^2` full 4 KiB blocks, zero unused bits).

### 1.3 Protocol summary

- **Preprocess (`j ∈ {1, 2}`):** Across each of the `C(K, 3)` disjoint block triples `(h_a < h_b < h_c)`, share all
  three 1D subset-sum families (`Y_c`, `Y_b`, `Y_a`) across Roles 1–3 (§4.1):
  `G_P,j = 3 · C(K, 3) · B · U · (U − B)` pairwise-distinct non-input output XOR gates.
- **Query:** Identical to the block-partitioned degree-3 query circuit (§4.3): `G_Q = Q(K, b)`.
- **Answer (`j ∈ {1, 2}`):** Compute chunk nonzero flags `nz` via pure balanced OR trees (`6` gates per 7-bit chunk,
  `5` per 6-bit chunk); for each `(h_2 < h_3, ci_2, ci_3)`, compute `nz = nz_2 ∧ nz_3` and the clamp-free
  `(t_a + t_b)`-bit unsigned offset `addr = m_a · u_b + u_a = ((u_b ≪ t_a) | u_a) − u_b` using `u = ¬v`
  (hard-wired base `start_block(t)`) on `t < R − G` and `u = v` (hard-wired negative-shifted base `start_block(t) − 64`,
  `rules.md` §3) on `t ≥ R − G`; read all `R` blocks, mask each read bit with `nz`, and XOR into the `m` derivative
  outputs (§4.2).
- **Reconstruct:** Output `y_out = ⊕_{k ∈ [m]} v_k ∧ (a_1[k] ⊕ a_2[k])` (`3m − 1` gates, §4.4).

---

## 2. Perfect Correctness (`ε_c = 0`)

Fix any database `x ∈ {0, 1}^{n_0}`, any index `i ∈ [n_0]` with `S = S(i) = {c_1, c_2, c_3}`, and any `z ∈ {0, 1}^m`.

**Lemma 1 (Exact bilinear evaluation and unconditional global address bounds).** For every `q ∈ {0, 1}^m`:
1. Every read node `t ∈ [R]` evaluates a global block address in `[0, S_j / w)` with no wrap:
   - For `t ∈ {0, …, R − G − 1}` (reversed mode, `u_a = m_a − v_a ∈ [0, m_a]`, `u_b = m_b − v_b ∈ [0, m_b]`):
     `0 ≤ addr = m_a · u_b + u_a ≤ m_a · m_b + m_a = m_a m_b + m_a` (`m_a ≤ 127`). Wait: the maximum occurs at
     `u_a = m_a, u_b = m_b`, giving `m_a · m_b + m_a`, so the overshoot beyond `start_block(t) + m_a m_b − 1` is at most
     `m_a + 1 ≤ 128` blocks! Because `t ≤ R − G − 1` precedes at least `G ≥ 1` final `(6, 6)` tables of size `3969`
     blocks each, `0 ≤ start_block(t) + addr ≤ S_j / w − 3969 + 128 < S_j / w` ALWAYS!
   - For `t ∈ {R − G, …, R − 1}` (forward mode on `(6, 6)`, `m_a = m_b = 63`, `u_a = v_a ∈ [0, 63]`,
     `u_b = v_b ∈ [0, 63]`, `base_t = start_block(t) − 64`): since `K ≥ 6` and `N_c ≥ 5` (for `b ≥ 5`),
     `R = C(K, 2) · G · N_c^2 ≥ 15 · 25 · G = 375 G`, so `start_block(t) ≥ 374 · 3969 > 64` and `base_t + addr > 0`.
     When `nz = 1`, `addr = 63 · v_b + v_a ∈ [64, 4032]`, giving
     `start_block(t) − 64 + addr = start_block(t) + 63 · (v_b − 1) + (v_a − 1) ∈ [start_block(t), start_block(t) + 3968]`.
     When `nz = 0`, either `v_a = 0` (`addr = 63 · v_b ≤ 3969`) or `v_b = 0` (`addr = v_a ≤ 63`), so `addr ≤ 3969` and
     `start_block(t) − 64 + addr ≤ start_block(t) + 3905 < start_block(t) + 3969 ≤ S_j / w`.
2. For every `(h_1, l_1) ∈ [m]`, `Answer_j` outputs `Δ_{h_1, l_1} F(q)`: when `nz = 1`, read `t` lands in exact slot
   `slot_rev` or `slot_fwd`, returning `M_t(v_2, v_3)`; when `nz = 0`, `M_t(v_2, v_3) = 0^w` and `nz ∧ word_bit = 0`.
   Summing over all `(h_2 < h_3, ci_2, ci_3)` gives `Δ_{h_1, l_1} F(q)` identically. ∎

**Lemma 2 (Exact derivative cancellation).** For every `x`, `S = {c_1, c_2, c_3}`, and `z`,
`⊕_{k ∈ S} (Δ_k F(z) ⊕ Δ_k F(z ⊕ 1_S)) = x_S`.
*Proof.* By linearity over `F_2`, check a single monomial `g(y) = y_u y_v y_w` for any valid triple `T = {u, v, w}`:
`|S ∩ T| ∈ {0, 1, 2}` cancels to `0`, and `S = T` yields `(z_v ⊕ z_w ⊕ 1) ⊕ (z_u ⊕ z_w ⊕ 1) ⊕ (z_u ⊕ z_v ⊕ 1) = 1`. ∎

---

## 3. Perfect One-Server Privacy (`ε_p = 0`)

Each server `j` receives only `q_j ∈ {0, 1}^m` and runs a deterministic circuit on `(DS_j, q_j)`. Because `z` is
uniform on `{0, 1}^m`, `q_1 = z` and `q_2 = z ⊕ 1_{S(i)}` are each uniform on `{0, 1}^m` independently of `i`:
`ε_p = 0`.

---

## 4. Circuits and Exact Gate Counts

Every gate is a Boolean function of at most two input bits (cost 1); wires, fan-out, constants, and adding a hard-wired
integer constant base (which may be negative) to a read node's unsigned binary offset are free (`rules.md` §3).

### 4.1 Preprocessing Circuit (`G_P,1 = G_P,2 = 3 · C(K, 3) · B · U · (U − B)`)

The `n_0 = C(K, 3) · B^3` database bits partition into `C(K, 3)` disjoint block triples `0 ≤ h_a < h_b < h_c < K`, each
holding `B^3` independent inputs `X[l_a][l_b][l_c]`. Because all three blocks share the **identical** chunk partition
`C = (7^{c_7}, 6^{c_6})` with `U = Σ_{s ∈ C} (2^s − 1)` total nonempty chunk subsets and
`N_1 := Σ_{s ∈ C} (2^s − 1 − s) = U − B` multi-bit (`|v| ≥ 2`) chunk subsets (`build_preprocess_triple_sym` in
`costs.py`), the three bilinear roles of a block triple share all 1D subset sums symmetrically:
1. **Shared 1D sums (`3 · B^2 · (U − B)` XORs, computed once and fanned out to the two sharing roles):**
   - `Y_c(l_a, l_b, ci, v)` (`|v| ≥ 2`, shared by Roles 1 & 2): `B^2 · (U − B)` XORs.
   - `Y_b(l_a, ci, v, l_c)` (`|v| ≥ 2`, shared by Roles 1 & 3): `B^2 · (U − B)` XORs.
   - `Y_a(ci, v, l_b, l_c)` (`|v| ≥ 2`, shared by Roles 2 & 3): `B^2 · (U − B)` XORs.
   Each builds `v` in increasing order via `Y[v] = Y[v ⊕ 2^{lsb}] ⊕ X[lsb]` (`1` XOR per `|v| ≥ 2`, `0` gates for `|v| = 1`).
2. **Disjoint role-specific 2D sums (`3 · B · (U − B)^2` XORs):**
   - **Role 1 (`(1, ≥ 2, ≥ 2)`):** for each `l_a ∈ [B]`, `|v_c| ≥ 2` (`U − B` masks), and `|v_b| ≥ 2` (`U − B` masks),
     DP over `v_b` from `Y_c`: `B · (U − B)^2` XORs (when `|v_c| = 1`, wire `Y_b`; when `|v_b| = 1`, wire `Y_c`).
   - **Role 2 (`(≥ 2, 1, ≥ 2)`):** symmetrically `B · (U − B)^2` XORs.
   - **Role 3 (`(≥ 2, ≥ 2, 1)`):** symmetrically `B · (U − B)^2` XORs.

**Global optimality and zero ODCs.** Summing across one block triple:

    G_{P,triple} = 3 · B^2 · (U − B) + 3 · B · (U − B)^2 = 3 · B · U · (U − B).

The six non-input support classes `(1, 1, ≥ 2)`, `(1, ≥ 2, 1)`, `(≥ 2, 1, 1)`, `(1, ≥ 2, ≥ 2)`, `(≥ 2, 1, ≥ 2)`,
`(≥ 2, ≥ 2, 1)` are pairwise disjoint, every gate produces a unique weight-`≥ 2` linear combination of `X` that is
directly an output bit of `DS_j` (`0` intermediate non-output gates), and different block triples use pairwise-disjoint
inputs of `x`. Thus `G_P,j = 3 · C(K, 3) · B · U · (U − B)` is the **exact global minimum** over all possible Boolean
circuits computing `DS_j`, with zero cross-tile duplicates and zero ODCs possible.

### 4.2 Answer Circuit (`G_A,1 = G_A,2`)

Server `j` computes `a_j = Δ F(q_j)` in three stages (`build_chunk_or`, `build_pair_addr`, `build_answer_small`):

1. **Stage 1 — Clamp-free pure balanced OR-tree chunk preparation (`K · (6 c_7 + 5 c_6)` gates):**
   Because every block `h ∈ [K]` uses the identical chunk partition for both `h_2` and `h_3` roles, each block computes
   `c_7` 7-bit balanced OR trees (`6` gates each) and `c_6` 6-bit balanced OR trees (`5` gates each), shared across all
   `K − 1` pairs involving `h`. Stage 1 subtotal: `K · (6 c_7 + 5 c_6)` gates (zero clamp gates!).
2. **Stage 2 — Per-chunk-pair offset & mask (`C(K, 2) · (46 c_7^2 + 82 c_7 c_6 + 39 c_6^2)` gates):**
   For each `0 ≤ h_2 < h_3 < K` and chunk pair `(ci_2, ci_3) ∈ [N_c]^2`, put `t_a = max(s_{ci_2}, s_{ci_3})`,
   `t_b = min(s_{ci_2}, s_{ci_3})` (`(t_a, t_b) ∈ {(7, 7), (7, 6), (6, 6)}`), set `(u_a, u_b) = (v_a, v_b)` on
   the single last chunk pair `(K − 2, K − 1, N_c − 1, N_c − 1)` and `(¬v_a, ¬v_b)` on all earlier pairs, and compute:
   - `nz = nz_2 ∧ nz_3` (`1` AND gate),
   - `addr = ((u_b ≪ t_a) | u_a) − u_b = (2^{t_a} − 1) · u_b + u_a` (`(t_a + t_b)`-bit unsigned offset, no borrow out):
     bit `0` (`2` gates), bits `1 .. t_b − 1` (`5(t_b − 1)` full-subtractor gates), bits `t_b .. t_a + t_b − 2`
     (`2(t_a − 1)` half-subtractor gates), bit `t_a + t_b − 1` (`1` XOR gate) = `2 t_a + 5 t_b − 4` subtractor gates
     (`+1` AND for `nz` = `2 t_a + 5 t_b − 3` gates):
     - `(7, 7)` (`c_7^2` pairs/block-pair): `14 + 35 − 3 = 46` gates;
     - `(7, 6)` and `(6, 7)` (`2 c_7 c_6` pairs/block-pair): `14 + 30 − 3 = 41` gates (`2 · 41 = 82`);
     - `(6, 6)` (`c_6^2` pairs/block-pair): `12 + 30 − 3 = 39` gates.
   Every output bit is produced by a 2-input gate, absorbing all input negations with zero standalone NOT gates.
   Stage 2 subtotal: `C(K, 2) · (46 c_7^2 + 82 c_7 c_6 + 39 c_6^2)` gates.
3. **Stage 3 — `R` block reads and masked accumulation (`2 · w · R − m` gates):**
   Each chunk pair fans out `addr` and `nz` to all `G` group tables `grp ∈ [G]`. Read node `t ∈ [R]` uses hard-wired
   base `start_block(t)` (for `t < R − G`) or `start_block(t) − 64` (for `t ≥ R − G`, free per `rules.md` §3). By
   Lemma 1, every read lies in `[0, S_j / w)` on every execution, and all `R` reads are pairwise distinct whenever all
   chunks are nonzero (`R_j = B_j = R`, `U_j = w · R`). Masking each of the `w · R` read bits with `nz` (`w · R` ANDs)
   and XORing the `M_1 = C(K − 1, 2) · N_c^2` masked bits per output (`m · M_1 = w · R` -> `w · R − m` XORs) gives
   `2 · w · R − m` gates.

Summing Stages 1–3 yields the exact `G_A,j` formula, with zero NOT gates, zero dead gates, zero clamp gates, zero
semantic duplicates, and zero ODCs.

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

| `(K, b, c_7, c_6)` | `B` | `N_c` | `m = KB` | `n_0` | `R` | `Q_unrank(K)` | `G_Q` | `G_R` | `W` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| (6, 13, 1106, 75) | 8,192 | 1181 | 49,152 | 10,995,116,277,760 | 20,921,415 | 44 | 100,811 | 147,455 | 2,057,608,125,039 |
| (10, 12, 562, 27) | 4,096 | 589 | 40,960 | 8,246,337,208,320 | 15,611,445 | 154 | 84,946 | 122,879 | 1,535,378,551,925 |
| (18, 12, 562, 27) | 4,096 | 589 | 73,728 | 56,075,093,016,576 | 106,157,826 | 437 | 153,149 | 221,183 | 10,438,156,549,521 |
| (34, 12, 562, 27) | 4,096 | 589 | 139,264 | 411,217,348,788,224 | 778,490,724 | 1,159 | 289,711 | 417,791 | 76,537,616,766,473 |
| (66, 12, 562, 27) | 4,096 | 589 | 270,336 | 3,144,603,255,439,360 | 5,953,164,360 | 2,924 | 563,156 | 811,007 | 585,253,763,473,401 |
| (106, 12, 562, 27) | 4,096 | 589 | 434,176 | 13,257,361,451,909,120 | 25,097,999,745 | 5,475 | 905,307 | 1,302,527 | 2,467,321,702,345,541 |
| (210, 12, 562, 27) | 4,096 | 589 | 860,160 | 104,558,058,243,358,720 | 197,942,714,970 | 13,039 | 1,795,831 | 2,580,479 | 19,458,907,416,709,425 |
| (418, 11, 284, 10) | 2,048 | 294 | 856,064 | 103,811,214,970,191,872 | 195,862,074,408 | 30,351 | 1,838,520 | 2,568,191 | 19,254,369,351,537,408 |
| (834, 10, 142, 5) | 1,024 | 147 | 854,016 | 103,438,686,686,806,016 | 195,159,220,074 | 69,324 | 1,912,374 | 2,562,047 | 19,185,274,724,677,677 |
| (27, 15, 4586, 111) | 32,768 | 4697 | 884,736 | 102,914,288,359,833,600 | 193,592,373,975 | 823 | 1,792,354 | 2,654,207 | 19,031,259,124,055,538 |
| (112, 14, 2134, 241) | 16,384 | 2375 | 1,835,008 | 1,002,402,760,810,823,680 | 1,928,416,875,000 | 5,897 | 3,738,731 | 5,505,023 | 189,572,670,841,748,488 |
| (240, 14, 2134, 241) | 16,384 | 2375 | 3,932,160 | 10,006,787,265,784,709,120 | 19,251,001,875,000 | 15,420 | 8,014,494 | 11,796,479 | 1,892,457,770,723,319,240 |

### 4.4 Reconstruction Circuit (`G_R = 3m − 1`)

From `(v, a_1, a_2)`: compute `d_k = a_1[k] ⊕ a_2[k]` (`m` XORs), `t_k = v_k ∧ d_k` (`m` ANDs), and XOR all `m` terms
(`m − 1` XORs). Total: `G_R = 3m − 1` gates (`0` NOT gates, `0` dead gates).

---

## 5. No-Padding Verification (Rules §5, Kinds 1–5)

1. **Kind 1 (unused stored bits):** Every block of `DS_j` (`C(K, 2) · G · U^2` full 4 KiB blocks, `0` tail padding)
   holds a distinct nonzero bilinear XOR sum `M_t(v_2, v_3)`, read with `nz = 1` and used in output XOR trees on valid
   uniform queries `q_j ∈ {0, 1}^m`.
2. **Kind 2 (ignored/duplicate message bits):** `q_1, q_2` are `m` independent uniform bits, all used in `Answer_j`;
   the `m` partial derivatives `a_j[k] = Δ_k F(q_j)` are pairwise distinct quadratic polynomials in `q_j` with distinct
   monomial supports in `x`, and every `a_j[k]` feeds `Reconstruct`.
3. **Kind 3 (removable gates/reads):**
   - `Preprocess_j`: exact **global** minimum (`3 · C(K, 3) · B · U · (U − B)` gates; every gate is a globally unique
     weight-`≥ 2` output bit across Roles 1–3; `0` cross-tile duplicates, `0` intermediate gates, `0` ODCs possible).
   - `Query`: `0` NOTs, `0` dead gates, `0` ODCs on `checkers/odc_scan.py` (verified on `(6, 3)` and `K = 6..15`).
   - `Answer_j`: `0` NOTs, `0` dead gates, `0` clamp gates, `0` semantic duplicates, and `0` single-gate ODCs across
     all six `(t_a, t_b, mode)` subtractor circuits `{(7,7), (7,6), (6,6)} × {rev, fwd}` even under unconstrained
     don't-care relaxation allowing arbitrary `addr` whenever `nz = 0`.
   - `Reconstruct`: `0` NOTs, `0` dead gates, `0` true-protocol-output ODCs.
4. **Kind 4 (static duplicate reads):** Every read node `t ∈ [R]` has distinct table range
   `[start_block(t), start_block(t) + m_a m_b − 1]`, giving `B_j = R` when all chunks are nonzero.
5. **Kind 5 (error-only subcircuits):** `ε_c = ε_p = 0`.

---

## 6. Native Points and Verification Script (`costs.py`)

`costs.py` implements `build_unrank3`, `build_query`, `build_chunk_or`, `build_pair_addr`, `build_preprocess_triple_sym`,
`build_answer_small`, `build_reconstruct`, and `point(K, b, c7, c6)`, emits the 12 native points, and runs
`small_case_test()` verifying:
1. 100% branch coverage of `build_unrank3` across `SMALL_K = 6..15` vs `PARAMS` and exhaustive `(I1)–(I3)` invariants;
2. Exhaustive truth-table verification of `build_chunk_or(6)` (`5` gates), `build_chunk_or(7)` (`6` gates), and all six
   `build_pair_addr` circuits `{(7,7)→46, (7,6)→41, (6,6)→39} × {rev, fwd}` across all `2^{t_a + t_b}` inputs;
3. Exact global minimum-gate & uniqueness verification of `build_preprocess_triple_sym` on `(3, 2)` and `(6,)` (every
   gate a pairwise-distinct weight-`≥ 2` output bit across all three roles);
4. Full end-to-end 2-server PIR recovery at `(K = 6, b = 5, c_7 = 2, c_6 = 3, w_sim = 64)` using the actual built
   `Query`, `Answer_j` (exact `G_A_exact`, all reads globally in bounds including on `q = 0^m` with nonzero out-of-table
   sentinel proving `nz = 0` masking), and `Reconstruct` circuits.

---

## 7. Relation to Published Work and What Is New

- **Published foundations.** Two-server PIR with `O(n^{1/3})` communication builds on Chor–Goldreich–Kushilevitz–Sudan
  (FOCS 1995; JACM 1998) and Woodruff–Yekhanin (CCC 2005; IEEE Trans. Inf. Theory 2007), combined with Four-Russians
  subset-XOR preprocessing (Arlazarov–Dinic–Kronrod–Faradzev, 1970; Beimel–Ishai–Malkin, CRYPTO 2000 / J. Cryptology 2004).
- **Prior work in this benchmark.** Our earlier validated submissions established (1) verbatim block-partitioned degree-3
  Woodruff–Yekhanin (`pad(K207b12)`, `W = 500.6 × 10^{15}`, `C = 1,695,744`, `L = 4,313,745`,
  `W · C = 8.489 × 10^{23}`, `W · L = 2.159 × 10^{24}`) and (2) uniform `(8 × 4)` Bilinear Four-Russians
  (`pad(K418b11)`, `W = 29.20 × 10^{15}`, `S = 372.26 n`, `W · C = 4.999 × 10^{22}`, `W · L = 1.287 × 10^{23}`),
  which left `62.8%` of the `S ≤ 1000 n` storage budget unused because power-of-two chunk widths jump directly from
  `(8 × 4)` (`372 n`) to `(8 × 8)` (`3048 n > 1000 n`).
- **What is new here.**
  1. **Symmetric non-power-of-two `(7, 6)` Frobenius partition (`7 c_7 + 6 c_6 = 2^b`):** Decomposing every `2^b`-bit
     block identically into `c_7` chunks of width `7` and `c_6 ≥ 1` chunks of width `6` fills the `S ≤ 1000 n` storage
     envelope to `999.98 n` (at `K = 418, b = 11, c_7 = 284, c_6 = 10`), raising the effective monomials per read from
     `32` to `48.5` and cutting `W`, `W · C`, and `W · L` by an additional **`1.52×`** (`W = 19.25 × 10^{15}`,
     **`W · C = 3.297 × 10^{22}`**, **`W · L = 8.485 × 10^{22}`** — `25.8×` and `25.4×` lower than verbatim WY, and
     `606×` / `941×` lower than the starter!).
  2. **Symmetric cross-role globally minimum-gate preprocessing (`G_P = 3 · C(K, 3) · B · U · (U − B)`):** Because all
     three blocks of a triple use the identical `(7^{c_7}, 6^{c_6})` partition, all three 1D subset-sum families
     align cleanly across Roles 1–3 with a single symmetric closed-form formula matching the exact global lower bound.
  3. **Clamp-free `(7, 7) / (7, 6) / (6, 6)` reversed/forward addressing:** Ordering `c_6 ≥ 1` 6-bit chunks last
     guarantees the final chunk pair is always `(6, 6)` (`3969` blocks, `base = start − 64`), absorbing every earlier
     table's `≤ 128`-block `nz = 0` overshoot while keeping `0` clamp gates, `0` ODCs, and `0` duplicates.
