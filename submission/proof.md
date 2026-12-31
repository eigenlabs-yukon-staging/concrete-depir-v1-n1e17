# Generalized Zero-Block Address-Gated Symmetric `(t, t − 1)`-Partitioned Bilinear Four-Russians Block-Partitioned Binary Woodruff–Yekhanin Degree-3 Two-Server PIR with Ceil-Aligned Slabs and Recursive Balanced Block Decoders

> Written against `rules.md` revision 6.4, sections 2 to 8. Every cost below is exact for the explicit Boolean
> circuits constructed in §4 and implemented in `costs.py`.

Notation. `w = 32768 = 2^{15}` (one 4 KiB block). `C(a, b)` is the binomial coefficient (zero when `b < 0` or `b > a`).
`[N] = {0, …, N − 1}`. All bit arithmetic is over `F_2`; `⊕` is XOR, `∧` is AND, `∨` is OR.

---

## 0. The Theorem

**Theorem.** Let `b` and `K` be integers with `4 ≤ b ≤ 15` and `K ≥ 6`, put `B = 2^b`, `g = w / B = 2^{15 − b}`,
`G = ⌈(K − 2) / g⌉ ≥ 1`, and `r_last = (K − 2) − (G − 1) · g ∈ [1, g]`, and suppose `2 · r_last > g` (which holds
whenever `g ∣ (K − 2)` or `((K − 2) mod g) > g / 2`, guaranteeing `r_last · B > w / 2` so no two final-group records
fit inside one `w`-bit block). Let `t ∈ {2, 3, 4, 5, 6, 7}` and let `(c_t, c_{t−1})` be non-negative integers with
`t · c_t + (t − 1) · c_{t−1} = B`, `c_t ≥ 1`, and `c_{t−1} = 0` when `t = 2` (so every chunk has width
`s ∈ {t, t − 1}` with `s ≥ 2`; in particular pure decompositions `c_{t−1} = 0` exist for `t ∈ {2, 4}`).
Put `N_c = c_t + c_{t−1}`, `m_t = 2^t − 1`, `m_{t−1} = 2^{t−1} − 1`, `U = m_t · c_t + m_{t−1} · c_{t−1}`,
`m = K · B`, `n_0 = C(K, 3) · B^3`, `R = C(K, 2) · G · N_c^2`, `U_bits = 3 · C(K, 3) · B · N_c^2 ≤ w · R`, and let
`D_blk(b) = D_ung(b) + 2` where `D_ung(1) = 0` and `D_ung(k) = D_ung(⌊k / 2⌋) + D_ung(⌈k / 2⌉) + 2^k` for `k ≥ 2`.
There is a two-server PIR scheme for databases of `n_0` bits with a single shared all-zero block at block `0`,
ceil-aligned Symmetric `(t, t − 1)`-Partitioned Bilinear Four-Russians preprocessed tables (with the final block of
`DS_j` truncated after its `r_last · B` live bits), recursive balanced block decoders, perfect correctness
(`ε_c = 0`), and perfect one-server privacy (`ε_p = 0`), whose circuits have, for each server `j ∈ {1, 2}`:

| Quantity | Exact Value |
|---|---|
| `S_j` (bits stored) | `w · (1 + C(K, 2) · G · U^2) − (g − r_last) · B` |
| `R_j` (read nodes) | `R = C(K, 2) · G · N_c^2` |
| `B_j` (worst-case distinct blocks read) | `R` |
| `U_j` (worst-case distinct stored bits used) | `U_bits = 3 · C(K, 3) · B · N_c^2` |
| `G_A,j` (answer gates) | `(U_bits − m) + K · ((t − 1) · c_t + (t − 2) · c_{t−1}) + G_addr_all(K, b, t, c_t, c_{t−1}, w)` |
| `G_P,j` (preprocessing gates) | `3 · C(K, 3) · B · U · (U − B)` |
| `C_q,j`, `C_a,j` (message lengths) | `m`, `m` |

and for the client:

    G_Q = Q(K, b) = Q_unrank(K) + (4K − 9) · b + K · D_blk(b) + m,
    G_R = 3m − 1,

where:
- `Q_unrank(K)` is the exact procedure-defined gate count of the uniform `D = 3` unranking circuit `build_unrank3(K)` (§4.3), and
- `G_addr_all(K, b, t, c_t, c_{t−1}, w) = Σ_{i=0..n_{t,t}−1} G_grp(t, t, G, pos_{t,t} + i · G · m_t^2) + Σ_{i=0..n_{t,t−1}−1} G_grp(t, t − 1, G, pos_{t,t−1} + i · G · m_t m_{t−1}) + Σ_{i=0..n_{t−1,t−1}−1} G_grp(t − 1, t − 1, G, pos_{t−1,t−1} + i · G · m_{t−1}^2)`
  (with empty sums whenever `c_{t−1} = 0`) is the exact closed-form sum of the per-group zero-block address-gating gate
  count `G_grp(t_a, t_b, G, start_0)` proved in Lemma A1 (§4.2, periodic modulo `2^{t_a + t_b + 1}` and evaluated
  exactly by `fast_group_addr_gates` and `_sum_group_addr_gates` in `costs.py`).

Hence the five scored costs are:

    W = w · R + G_A,j = w · R + U_bits − m + K · ((t − 1) · c_t + (t − 2) · c_{t−1}) + G_addr_all(K, b, t, c_t, c_{t−1}, w),
    S = w · (1 + C(K, 2) · G · U^2) − (g − r_last) · B,
    C = 2m,
    L = Q(K, b) + 3m − 1,
    P = S + G_P,j = w · (1 + C(K, 2) · G · U^2) − (g − r_last) · B + 3 · C(K, 3) · B · U · (U − B),

with `ε_c = ε_p = 0` (`kc = "p"`, `kp = "p"`).

### Headline Point at `n = 10^{17}`: `pad(K207b12t4)` (Pure 4-Bit Four-Russians, `d = 9.531×` Frontier Gap)

Setting `K = 207, b = 12, t = 4, c_4 = 1,024, c_3 = 0` (`B = 4,096 = 4 · 1,024` — pure 4-bit chunks, `g = 8`,
`G = ⌈205 / 8⌉ = 26`, `r_last = 5`, `2 · r_last = 10 > 8`, final-block truncation `(g − r_last) · B = 12,288` bits,
`N_c = 1,024`, `U = 15 · 1,024 = 15,360`, `m = 847,872`, `C(207, 3) = 1,456,935`, `C(207, 2) = 21,321`):
- `n_0 = 100,119,810,838,364,160 ≥ 10^{17}` (so `pad` applies directly).
- `R = 21,321 × 26 × 1,024^2 = 581,273,911,296` reads per server (`B_j = R`, `U_j = 18,772,464,532,193,280`).
- `S_1 = S_2 = 4,285,616,293,203,181,568 − 12,288 = 4,285,616,293,203,169,280` bits (`42.85616 n`, **`23.2×` smaller** than `t = 7`).
- `G_P,1 = G_P,2 = 3,097,456,647,811,891,200` XOR gates (block `0` and alignment gaps cost `0` gates, `rules.md` §3).
- `G_A,1 = G_A,2 = 18,772,464,531,345,408 + 635,904 + 6,557,321,650,176 = 18,779,021,853,631,488` gates.
- `Q_unrank(207) = 12,808`; `(4·207 − 9)·12 = 9,828`; `D_blk(12) = 4,274`;
  `207 · 4,274 = 884,718`; `m = 847,872`; so `G_Q = 1,755,226`.
- `G_R = 3 · 847,872 − 1 = 2,543,615`.

Exact headline scored costs at `n = 10^{17}`:
- `W = 32768 × 581,273,911,296 + 18,779,021,853,631,488 = 37,826,205,378,978,816` (`13.23×` faster than verbatim WY `D = 3`)
- `S = 4,285,616,293,203,169,280` (`42.85616 n`)
- `C = 2 × 847,872 = 1,695,744`
- `L = 1,755,226 + 2,543,615 = 4,298,841`
- `P = 4,285,616,293,203,169,280 + 3,097,456,647,811,891,200 = 7,383,072,941,015,060,480` (`26.0×` smaller than `t = 7`).

**5D Pareto frontier coverage & dominance (`rules.md` §6.1 & §6.3):**
- `pad(K207b12t4)` achieves coverage distance **`d = 9.531×`** from the existing board (exceeding the §6.3 clause 3
  threshold `γ = 2` by `4.77×`), bridging the vast `S ∈ [1n, 372n]` gap in low-communication / low-client-work PIR.
- Companion native points `K207b12t2` (`S = 6.86n`, `W = 151.28P`, `d = 3.309×`), `K207b12t3` (`S = 16.58n`,
  `W = 67.31P`, `d = 7.437×`), `K207b12t5` (`S = 116.79n`, `W = 24.26P`, `d = 3.299×`), and `K207b12t6` (`S = 335.32n`,
  `W = 16.83P`, strongly dominating the existing `S = 372.26n, W = 29.20P` board point by **`-42.4%`** on `W` and
  **`-9.9%`** on `S` and `P`) span the entire `S = 6.86n .. 335.32n` intermediate-storage Pareto frontier at `C = 1.696M, L = 4.299M`.

---

## 1. The Scheme and Zero-Block Symmetric `(t, t − 1)` Storage Layout

### 1.1 Coordinate partition, index decoding, and degree-3 polynomial

Partition the `m = K · B` variable indices into `K` disjoint blocks of size `B = 2^b`, writing each coordinate as
`(h, l) ∈ [K] × [B]` mapped to linear index `h · B + l ∈ [m]`. The input index `i ∈ [n_0]` splits by pure wiring into
`l_1, l_2, l_3 ∈ [B]` (low `3b` bits) and `s_H = ⌊i / B^3⌋ ∈ [C(K, 3)]`, naming `{h_1 < h_2 < h_3} ⊆ [K]` in colex
order and defining `S(i) = {(h_1, l_1), (h_2, l_2), (h_3, l_3)} ⊆ [m]`. Define the homogeneous degree-3 multilinear
polynomial over `F_2`:

    F(y) = ⊕_{0 ≤ h_1 < h_2 < h_3 < K} ⊕_{l_1, l_2, l_3 ∈ [B]} x_{(h_1, l_1), (h_2, l_2), (h_3, l_3)} · y_{h_1, l_1} y_{h_2, l_2} y_{h_3, l_3},

with discrete partial derivatives

    Δ_{h_1, l_1} F(y) = ⊕_{0 ≤ h_2 < h_3 < K, h_2 ≠ h_1, h_3 ≠ h_1} ⊕_{l_2, l_3 ∈ [B]} x_{(h_1, l_1), (h_2, l_2), (h_3, l_3)} · y_{h_2, l_2} y_{h_3, l_3}.

### 1.2 Shared zero block (`block 0`) and type-grouped `(t, t − 1)` flat block layout

Partition EVERY block `h ∈ [K]`'s `B = 2^b` coordinates identically into `N_c = c_t + c_{t−1}` disjoint chunks: first
`c_t ≥ 1` chunks of width `t`, followed by `c_{t−1} ≥ 0` chunks of width `t − 1` (`t · c_t + (t − 1) · c_{t−1} = B`,
with `c_{t−1} = 0` when `t = 2`, so every chunk has width `s ≥ 2`). For every unordered block pair
`0 ≤ h_2 < h_3 < K` (`C(K, 2)` pairs), partition `H_1(h_2, h_3) = [K] \ {h_2, h_3}` into `G = ⌈(K − 2) / g⌉` disjoint
groups (`grp ∈ [G]`), where `g = w / B`:
- Groups `grp = 0, …, G − 2` each contain `g` blocks, holding `g · B = w = 32768` live output coordinates `(h_1, l_1)`.
- Final group `grp = G − 1` contains `r_last = (K − 2) − (G − 1) · g ∈ [1, g]` blocks, holding `r_last · B` live output
  coordinates in the low `r_last · B` bit positions of a `w`-bit block, followed by `(g − r_last) · B` hard-wired
  constant-`0` alignment-gap bits (`0` gates) on every internal block (and omitted entirely on the very last block of `DS_j`).

Let `N_blk = 1 + C(K, 2) · G · U^2`. Each server stores `DS_1 = DS_2` of exact length
`S_1 = S_2 = w · N_blk − (g − r_last) · B` bits (`N_blk − 1` full `w`-bit blocks plus a final block of length
`r_last · B` bits; since `grp = G − 1` is last in storage order, block `N_blk − 1` is always a group-`G − 1` record),
laid out contiguously as:
1. **Block `0` (`w = 32768` bits):** A single shared all-zero 4 KiB block `0^w`, written as hard-wired constants by
   `Preprocess_j` (`0` gates, `rules.md` §3).
2. **Type-grouped bilinear tables (blocks `1 .. N_blk − 1`):** Order all `C(K, 2) · N_c^2` chunk-pair groups
   `(h_2 < h_3, ci_2, ci_3)` by chunk-width sum `s_{ci_2} + s_{ci_3}` descending (`2t` first, then `2t − 1`, then
   `2t − 2`, lexicographically within each type; when `c_{t−1} = 0`, only `(t, t)` groups exist):
   - First all `n_{t,t} = C(K, 2) · c_t^2` `(t, t)` groups (each holding `G` consecutive tables of `m_t^2` blocks,
     starting at `pos_{t,t} = 1`),
   - Next (if `c_{t−1} ≥ 1`) all `n_{t,t−1} = C(K, 2) · 2 c_t c_{t−1}` `(t, t − 1)` and `(t − 1, t)` groups (each
     holding `G` consecutive tables of `m_t m_{t−1}` blocks, starting at `pos_{t,t−1} = 1 + n_{t,t} · G · m_t^2`),
   - Finally (if `c_{t−1} ≥ 1`) all `n_{t−1,t−1} = C(K, 2) · c_{t−1}^2` `(t − 1, t − 1)` groups (each holding `G`
     consecutive tables of `m_{t−1}^2` blocks, starting at `pos_{t−1,t−1} = pos_{t,t−1} + n_{t,t−1} · G · m_t m_{t−1}`).

Since `n_{t,t} m_t^2 + n_{t,t−1} m_t m_{t−1} + n_{t−1,t−1} m_{t−1}^2 = C(K, 2) · (m_t c_t + m_{t−1} c_{t−1})^2 = C(K, 2) · U^2`,
the total block count is identically `N_blk = 1 + C(K, 2) · G · U^2`.
Within every table `τ` (starting at block `start_τ ≥ 1`, with `(t_a, t_b) = (max(s_2, s_3), min(s_2, s_3))`,
`2 ≤ t_b ≤ t_a ≤ 7`, `m_a = 2^{t_a} − 1`, `m_b = 2^{t_b} − 1`, `stride = m_a · m_b`), store all `m_a · m_b` nonzero
bilinear XOR sums `M_τ(v_2, v_3)` in **reversed** slot order
`slot_rev(v_a, v_b) = m_a · (m_b − v_b) + (m_a − v_a) ∈ [0, m_a m_b − 1]`.

### 1.3 Protocol summary

- **Preprocess (`j ∈ {1, 2}`):** Write constant `0^w` to block `0` and all internal `(g − r_last) · B`-bit alignment
  gaps (`0` gates), and run the globally minimum-gate symmetric cross-role shared preprocessing (§4.1,
  `G_P,j = 3 · C(K, 3) · B · U · (U − B)` XOR gates) to fill all live bits of blocks `1 .. N_blk − 1`.
- **Query:** Block-partitioned degree-3 query circuit with recursive balanced block decoders (§4.3): `G_Q = Q(K, b)`.
- **Answer (`j ∈ {1, 2}`):** Compute chunk nonzero flags `nz` via pure balanced OR trees
  (`K · ((t − 1) c_t + (t − 2) c_{t−1})` gates). For each chunk-pair group `(h_2 < h_3, ci_2, ci_3)` starting at
  `start_0 ≥ 1`, compute `nz = nz_2 ∧ nz_3`, compute the reversed-mode local offset
  `idx_local = (2^{t_a} − 1) · (¬v_b) + (¬v_a)`, gate once into `idx_nz = nz ∧ idx_local`, and for each `grp ∈ [G]`
  (`start_τ = start_0 + grp · stride`) compute the exact global block address `addr_τ = (nz · start_τ) + idx_nz`
  (hard-wired base `0`; equals `0` whenever `nz = 0` and `start_τ + idx_local` whenever `nz = 1`, §4.2). Read all `R`
  blocks directly and XOR only the `U_bits = 3 · C(K, 3) · B · N_c^2` live fetched bits into the `m` derivative outputs
  with **zero output-masking AND gates** (`U_bits − m` XOR gates; the `(g − r_last) · B` alignment-gap wires of group
  `G − 1` are never wired to any gate!).
- **Reconstruct:** Output `y_out = ⊕_{k ∈ [m]} v_k ∧ (a_1[k] ⊕ a_2[k])` (`3m − 1` gates, §4.4).

---

## 2. Perfect Correctness (`ε_c = 0`)

**Lemma 1 (Exact zero-block address gating and unconditional address bounds).** For every `q ∈ {0, 1}^m` and every
read node `τ ∈ [R]` belonging to chunk-pair group `(h_2 < h_3, ci_2, ci_3)` and group `grp ∈ [G]`:
1. If `nz = 0` (i.e. `v_2 = 0` or `v_3 = 0`), then `idx_nz = 0` and `nz · start_τ = 0`, so `addr_τ = 0 ∈ [0, N_blk)`.
   Read node `τ` fetches block `0`, returning `0^w` (hence `0` on all live lanes `M_τ(v_2, v_3)`) identically!
2. If `nz = 1` (i.e. `v_a ∈ {1, …, m_a}` and `v_b ∈ {1, …, m_b}`), then `u_a = m_a − v_a ∈ [0, m_a − 1]` and
   `u_b = m_b − v_b ∈ [0, m_b − 1]`, so `idx_nz = idx_local = m_a · u_b + u_a = slot_rev(v_a, v_b) ∈ [0, m_a m_b − 1]`,
   and `addr_τ = start_τ + slot_rev(v_a, v_b) ∈ [start_τ, start_τ + m_a m_b − 1] ⊆ [1, N_blk)`. Read node `τ` fetches
   exact `M_τ(v_2, v_3)` on its `g · B` (for `grp < G − 1`) or `r_last · B` (for `grp = G − 1`) live bits!
Summing all `M_τ(v_2, v_3)` over `(h_2 < h_3, ci_2, ci_3)` via unmasked XOR trees outputs exact `Δ_{h_1, l_1} F(q)`. ∎

**Lemma 2 (Exact derivative cancellation).** For every `x`, `S = {c_1, c_2, c_3}`, and `z`,
`⊕_{k ∈ S} (Δ_k F(z) ⊕ Δ_k F(z ⊕ 1_S)) = x_S`. (Proof: check single monomial `y_u y_v y_w`; `|S ∩ T| ∈ {0, 1, 2}`
cancels to `0`, and `S = T` yields `(z_v ⊕ z_w ⊕ 1) ⊕ (z_u ⊕ z_w ⊕ 1) ⊕ (z_u ⊕ z_v ⊕ 1) = 1`.) ∎

---

## 3. Perfect One-Server Privacy (`ε_p = 0`)

Each server `j` receives only `q_j ∈ {0, 1}^m` and runs a deterministic circuit on `(DS_j, q_j)`. Because `z` is
uniform on `{0, 1}^m`, `q_1 = z` and `q_2 = z ⊕ 1_{S(i)}` are each uniform on `{0, 1}^m` independently of `i`: `ε_p = 0`.

---

## 4. Circuits and Exact Gate Counts

Every gate is a Boolean function of at most two input bits (cost 1); wires, fan-out, constants, and hard-wired constant
bases on read nodes are free (`rules.md` §3).

### 4.1 Preprocessing Circuit (`G_P,1 = G_P,2 = 3 · C(K, 3) · B · U · (U − B)`)

Block `0` (`0^w`) is written as hard-wired constants (`0` gates, `rules.md` §3). The `C(K, 3)` disjoint block triples
`0 ≤ h_a < h_b < h_c < K` compute all `3 · C(K, 3) · B · U^2` bilinear table bits via `build_preprocess_triple_sym`:
1. Shared 1D sums `Y_c, Y_b, Y_a` across Roles 1–3: `3 · B^2 · (U − B)` XOR gates per triple.
2. Disjoint role-specific 2D sums (`|v_1| ≥ 2 ∧ |v_2| ≥ 2`): `3 · B · (U − B)^2` XOR gates per triple.
Total: `3 · C(K, 3) · B · U · (U − B)` pairwise-distinct weight-`≥ 2` output XOR gates (`0` intermediate gates, exact
global minimum over all Boolean circuits, `0` ODCs and `0` duplicates).

### 4.2 Answer Circuit (`G_A,1 = G_A,2 = (U_bits − m) + K · ((t − 1) c_t + (t − 2) c_{t−1}) + G_addr_all(K, b, t, c_t, c_{t−1}, w)`)

1. **Stage 1 — Pure balanced OR-tree chunk preparation (`K · ((t − 1) c_t + (t − 2) c_{t−1})` gates):**
   Each block `h ∈ [K]` computes `c_t` `t`-bit OR trees (`t − 1` gates each) and `c_{t−1}` `(t − 1)`-bit OR trees
   (`t − 2` gates each; `s − 1 ≥ 1` since every chunk has width `s ≥ 2`).
2. **Stage 2 — Per-group zero-block address gating (`_emit_group_addr`, exact closed-form count `G_addr_all`):**
   For each chunk-pair group `(h_2 < h_3, ci_2, ci_3)` with `2 ≤ t_b ≤ t_a ≤ 7`, `w_idx = t_a + t_b`,
   `stride = (2^{t_a} − 1)(2^{t_b} − 1)`, `max_idx = stride − 1 = 2^{w_idx} − 2^{t_a} − 2^{t_b} ≥ 2^{w_idx − 1}`
   (equality at `(t_a, t_b) = (2, 2)`), starting at `start_0 ≥ 1`:
   - Compute `nz = nz_a ∧ nz_b` (`1` gate) and reversed-mode `idx_local = ((¬v_b ≪ t_a) | ¬v_a) − (¬v_b)`
     (`g_sub(t_a, t_b) = 2 t_a + 5 t_b − 4` subtractor gates: `2` at `j = 0`, `5(t_b − 1)` full-borrow stages for
     `j = 1 .. t_b − 1`, `2(t_a − 1)` half-borrow stages for `j = t_b .. w_idx − 2`, and `1` final XOR at `j = w_idx − 1`).
     Save the top borrow wire `bor_top = bor[w_idx − 2]`.
   - Gate `idx_nz[j] = nz ∧ idx_local[j]` (`w_idx` AND gates, shared across all `G` groups) and lazily compute
     `idx_nz_comp[j] = nz ∧ ¬idx_local[j]` (`1` AND gate for each bit `j < w_idx` where at least one of the `G`
     offsets `start_τ = start_0 + grp · stride` has bit `j` equal to `1`).
   - **Algebraic identities eliminating ALL semantic duplicates for every `2 ≤ t_b ≤ t_a ≤ 7`:**
     - **(Identity B — Top borrow equals carry-out at `(j = w_idx − 2, a_lo = 2^{t_b − 1})`):**
       In `X − u_b` where `X = (u_b ≪ t_a) | u_a`, `bor_top = bor[w_idx − 2] = 1` iff `(X mod 2^{w_idx − 1}) < u_b`.
       If `u_b < 2^{t_b − 1}`, `X mod 2^{w_idx − 1} = (u_b ≪ t_a) | u_a ≥ u_b` (`bor_top = 0`).
       If `u_b > 2^{t_b − 1}`, `X mod 2^{w_idx − 1} ≥ 2^{t_a} ≥ 2^{t_b} > u_b` (`bor_top = 0`).
       If `u_b = 2^{t_b − 1}`, `X mod 2^{w_idx − 1} = u_a`, so `bor_top = [u_a < 2^{t_b − 1}]`.
       Since `t_a ≥ t_b ≥ 2`, `u_b = 2^{t_b − 1} < 2^{t_b} − 1` and `u_a < 2^{t_b − 1} < 2^{t_a} − 1`, so `bor_top = 1 ⇒ nz = 1`.
       On `nz = 1`, `idx_local = (2^{t_a} − 1) u_b + u_a ≤ 2^{w_idx} − 2^{t_a} − 2^{t_b}`: if `idx_local ≥ 2^{w_idx − 1}`,
       then `idx_local mod 2^{w_idx − 1} ≤ 2^{w_idx − 1} − 2^{t_a} − 2^{t_b} < 2^{w_idx − 1} − 2^{t_b − 1}`, so no carry
       occurs; if `idx_local < 2^{w_idx − 1}`, then `idx_local + 2^{t_b − 1} ≥ 2^{w_idx − 1}` iff
       `idx_local ∈ [2^{w_idx − 1} − 2^{t_b − 1}, 2^{w_idx − 1} − 1]`, which (since
       `(2^{t_a} − 1) · 2^{t_b − 1} = 2^{w_idx − 1} − 2^{t_b − 1}`) holds iff `u_b = 2^{t_b − 1} ∧ u_a < 2^{t_b − 1}`
       iff `bor_top = 1`! Hence `cout(w_idx − 2, 2^{t_b − 1}) ≡ bor_top` identically on all `2^{t_a + t_b}` inputs,
       reusing `bor_top` at `0` gates!
     - **(Identity D — Disjoint top-bit carry-out `OR ≡ XOR`):**
       At `j = w_idx − 1` with `a_j = 1`, put `a_lo_prev = start_τ mod 2^{w_idx − 1}`. Whenever
       `a_lo_prev + max_idx < 2^{w_idx}`, on `nz = 1` having `idx_local[w_idx − 1] = 1` implies
       `idx_local mod 2^{w_idx − 1} ≤ max_idx − 2^{w_idx − 1} < 2^{w_idx − 1} − a_lo_prev`, forcing `c_{w_idx − 1} = 0`.
       Hence `idx_nz[w_idx − 1] ∧ c_{w_idx − 1} ≡ 0` identically, so
       `c_{w_idx} = idx_nz[w_idx − 1] ∨ c_{w_idx − 1} = idx_nz[w_idx − 1] ⊕ c_{w_idx − 1}`! Emitting `C.XOR(xj, carry, fp=True)`
       merges structurally via CSE with `sum_{w_idx − 1}` whenever another group in `[G]` shares `a_lo_prev` with `a_{w_idx − 1} = 0`,
       and furthermore makes `nz ∧ ¬c_{w_idx} = idx_nz_comp[w_idx − 1] ⊕ c_{w_idx − 1} = sum_{w_idx − 1}` identically
       (reused for all `r ≥ 1` consecutive high `1`-bits above `w_idx − 1` at `0` gates!).
   - **Exact `(nz · start_τ) + idx_nz` adder:** Because `idx_nz[j] ≤ nz` and every ripple carry `c_j ≤ nz` hold
     identically on all inputs (`nz = 0 ⇒ idx_nz = 0` and `c_j = 0`):
     - At bit `j < w_idx` with `a_j = (start_τ ≫ j) & 1`, `M_2 = 2^{j+1}`, `a_lo = start_τ mod M_2`:
       set `need_cout = (a_lo > 0) ∧ (min(M_2 − 1, max_idx) + a_lo ≥ M_2)`.
       Whenever `a_j = 1`, `a_lo ≥ 2^j` and `max_idx ≥ 2^{w_idx − 1} ≥ 2^j`, so `need_cout ≡ True` identically.
       - `c_j = 0, a_j = 0`: `sum_j = idx_nz[j]`, `c_{j+1} = 0` (`0` gates).
       - `c_j = 0, a_j = 1`: `sum_j = idx_nz_comp[j]`, `c_{j+1} = idx_nz[j]` (`0` gates).
       - `c_j ≠ 0, a_j = 0`: `sum_j = idx_nz[j] ⊕ c_j` (`1` gate); if `need_cout`, `c_{j+1} = bor_top` when
         `(j, a_lo) = (w_idx − 2, 2^{t_b − 1})` (`0` gates by Identity B) else `idx_nz[j] ∧ c_j` (`1` gate); if
         `¬need_cout`, `c_{j+1} = 0`.
       - `c_j ≠ 0, a_j = 1`: `sum_j = idx_nz_comp[j] ⊕ c_j` (`1` gate); `c_{j+1} = idx_nz[j] ⊕ c_j` when
         `j = w_idx − 1` and `(a_lo mod 2^{w_idx − 1}) + max_idx < 2^{w_idx}` (Identity D, CSE-merged with
         `sum_{w_idx − 1}(a_lo_prev)`) else `idx_nz[j] ∨ c_j` (`1` gate).
     - Above bit `w_idx − 1` (`j ≥ w_idx`):
       - If `c_{w_idx} = 0`: bit `j` is `nz` if `a_j = 1` else `0` (`0` gates).
       - If `c_{w_idx} ≠ 0`: let `r ≥ 0` be the number of consecutive `1` bits of `start_τ` starting at bit `w_idx`.
         When `r ≥ 1`, emit `ow = sum_{w_idx − 1}` (`0` gates, Identity D) if `a_{w_idx − 1} = 1` and
         `(start_τ mod 2^{w_idx − 1}) + max_idx < 2^{w_idx}`, else `ow = nz ∧ ¬c_{w_idx}` (`1` gate shared across all
         `r` bits). Bit `w_idx + r` is `c_{w_idx}` (`0` gates), and bits `> w_idx + r` are `nz` if `a_j = 1` else `0`.

   **Lemma A1 (Exact closed-form reachable gate count and `2^{w_idx + 1}` periodicity of `build_group_addr`).**
   For every `2 ≤ t_b ≤ t_a ≤ 7`, every `G ≥ 1`, and every `start_0 ≥ 1`, the number of distinct reachable gates in
   `build_group_addr(t_a, t_b, G, start_0)` equals **identically**:

       G_grp(t_a, t_b, G, start_0) = 1 + (2 t_a + 5 t_b − 4) + w_idx + popcount((⋁_{grp=0..G−1} start_τ) mod 2^{w_idx})
                                     + |S_sum| + |S_cout| + |S_ow|,

   where `start_τ = start_0 + grp · stride` (`grp ∈ [G]`), and the three finite residue sets are:
   - `S_sum = {(j, a_lo) : grp ∈ [G], j ∈ [w_idx], carry_in(start_τ, j) ≠ 0}`
     `∪ {(w_idx − 1, start_τ mod 2^{w_idx − 1}) : grp ∈ [G], carry_in(start_τ, w_idx − 1) ≠ 0 ∧ a_{w_idx − 1} = 1 ∧ (start_τ mod 2^{w_idx − 1}) + max_idx < 2^{w_idx}}`,
   - `S_cout = {(j, a_lo) : grp ∈ [G], j ∈ [w_idx], carry_in(start_τ, j) ≠ 0 ∧ need_cout(start_τ, j) ∧ ¬(a_j = 0 ∧ j = w_idx − 2 ∧ a_lo = 2^{t_b − 1}) ∧ ¬(a_j = 1 ∧ j = w_idx − 1 ∧ (a_lo mod 2^{w_idx − 1}) + max_idx < 2^{w_idx})}`,
   - `S_ow = {start_τ mod 2^{w_idx} : grp ∈ [G], carry_out(start_τ, w_idx) ≠ 0 ∧ ((start_τ ≫ w_idx) & 1) = 1 ∧ ¬reuse(start_τ)}`,
   where `reuse(start_τ) ⟺ ((start_τ ≫ (w_idx − 1)) & 1) = 1 ∧ ((start_τ mod 2^{w_idx − 1}) + max_idx < 2^{w_idx})`.
   In particular, `G_grp(t_a, t_b, G, start_0)` depends **solely** on `start_0 mod 2^{w_idx + 1}`.

   *Proof.*
   1. *100% reachability (0 dead gates):* Every gate in `nz` (`1`), the subtractor (`2 t_a + 5 t_b − 4`), `idx_nz`
      (`w_idx`), and `get_comp(j)` (emitted iff bit `j` is `1` in some `start_τ`) feeds at least one output wire:
      `idx_nz[j]` feeds `out[j]` (`c_j = 0, a_j = 0`), `carry_{j+1}` (`c_j = 0, a_j = 1`, which always propagates to
      `out[j + 1]` or `out[w_idx + r]` since `need_cout = True`), or `sum_j = out[j]` (`c_j ≠ 0`). Every `sum_j` is
      `out[j]`. Every `carry_{j+1}` is created only when `need_cout = True`, feeding `sum_{j+1}` (`j + 1 < w_idx`) or
      `out[w_idx + r]` (`j + 1 = w_idx`, since `w_idx + r < w_out`). Every `ow` gate is `out[w_idx]`.
   2. *Exact 1-to-1 structural CSE bijection (`_SignedCirc.memo`):*
      All `1 + (2 t_a + 5 t_b − 4) + w_idx + popcount(...)` prefix gates are pairwise distinct. By induction on
      `j = 0 .. w_idx − 1`, the wire ID of `carry_{j+1}` (when nonzero) is uniquely determined by `a_lo = start_τ mod 2^{j+1}`
      (strictly monotone Boolean thresholds `[nz = 1 ∧ (idx_local mod 2^{j+1}) + a_lo ≥ 2^{j+1}]` across all `a_lo > 0`
      with `need_cout = True`), reusing `bor_top` at `(w_idx − 2, 2^{t_b − 1})` (Identity B) and merging with
      `sum_{w_idx − 1}(a_lo_prev)` via `C.XOR(xj, carry, fp=True)` under Identity D; every other `sum_j` and `carry_{j+1}`
      uses a distinct `(op, input_pair)` key, and `ow = AND(nz, ¬carry_{w_idx})` uses `nz` as one operand and is uniquely
      determined by `start_τ mod 2^{w_idx}`.
   3. *Exact `2^{w_idx + 1}` periodicity:* Every condition inspects ONLY bits `0 .. w_idx` of `start_τ`, i.e.,
      `start_τ mod 2^{w_idx + 1}`. Hence summing over `n` consecutive groups has cycle period
      `2^{w_idx + 1} / gcd(G · stride, 2^{w_idx + 1}) ≤ 2^{15}`, evaluated **exactly** by `_sum_group_addr_gates`. ∎

3. **Stage 3 — `R` block reads and unmasked XOR accumulation (`U_bits − m` gates):**
   Each read node `τ ∈ [R]` takes `addr_τ` with hard-wired constant base `0`, fetching `M_τ(v_2, v_3)` directly
   (including `0^w` from block `0` when `nz = 0`). Only the live wires (`w` wires for `grp < G − 1`; `r_last · B` wires
   for `grp = G − 1`) are wired into the `m` output XOR trees: each of the `m = K · B` output coordinates `(h_1, l_1)`
   is the XOR of `C(K − 1, 2) · N_c^2` live read wires, costing `m · (C(K − 1, 2) · N_c^2 − 1) = U_bits − m` XOR gates
   total (`0` output-masking AND gates and `0` gates on the trailing `(g − r_last) · B` alignment-gap bits!).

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
   when `t = 1, 0 ∉ dom(I), p ≤ 4` (solely `K ∈ {6, 7}` at `p = K − 3`): set `stay_1 = ¬ι_1`, mark `r5b_fired = True`,
   omit `∨ ι_2` if `ι_1` was guarded (`K = 7, p = 4`), and omit `∨ ι_2` at `p = 1` when `r5b_fired`.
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
Consequently `H_3[p] = [p = h_3]`, `H_2[p] = [p = h_2]`, and `E[p] = [p ∈ {h_1, h_2, h_3}]` are exact for every `p`.
Preservation to `p − 1`: exact `ι_2, ι_3` preserve (I1) for `t ∈ {2, 3}`; for `t = 1` outside `K ∈ {6, 7}`,
`τ'_1 = [t*' = 1]` directly; when `r5b` fires (`K = 6, p = 3` or `K = 7, p = 4`), `stay_1 = ¬ι_1` preserves (I1) as
verified in `check_unrank3_invariant`. Lemmas U2–U3 preserve (I2), and Lemma U4 preserves (I3). ∎

#### Part B — Per-block offset selector (`(4K − 9) · b` gates)

Precompute `d_{12} = l_1 ⊕ l_2`, `d_{13} = l_1 ⊕ l_3`, `d_{23} = l_2 ⊕ l_3` (`3b` XORs). Since `h_1 < h_2 < h_3`:
- `p = 0`: `l̃_0 = l_1` (`0` gates);
- `p = 1`: `l̃_1[j] = l_1[j] ⊕ (H_2[1] ∧ d_{12}[j])` (`2b` gates);
- `2 ≤ p ≤ K − 3`: `l̃_p[j] = l_1[j] ⊕ ((H_2[p] ∧ d_{12}[j]) ⊕ (H_3[p] ∧ d_{13}[j]))` (`4(K − 4) b` gates);
- `p = K − 2`: `l̃_{K−2}[j] = l_2[j] ⊕ (H_3[K − 2] ∧ d_{23}[j])` (`2b` gates);
- `p = K − 1`: `l̃_{K−1} = l_3` (`0` gates).
Total selector gates: `(4K − 9) · b`.

#### Part C — Recursive balanced block decoders (`K · D_blk(b)` gates) and query mask (`m` gates)

Define the ungated recursive balanced `2^k`-output one-hot decoder `decode_ungated(x[0..k−1])` for `k ≥ 1`:
- `k = 1`: return `[¬x_0, x_0]` (`D_ung(1) = 0` gates).
- `k ≥ 2`: split `k = a + (k − a)` with `a = ⌊k / 2⌋`, `b_lo = k − a = ⌈k / 2⌉`; recursively compute
  `hi = decode_ungated(x[b_lo..k−1])` and `lo = decode_ungated(x[0..b_lo−1])`, and form all `2^k` pairwise AND gates
  `hi[u] ∧ lo[v]`. Total gates: `D_ung(k) = D_ung(⌊k / 2⌋) + D_ung(⌈k / 2⌉) + 2^k`.

Define the `E`-enabled recursive balanced `2^k`-output decoder `decode_gated(E, x[0..k−1])` for `k ≥ 1`:
- `k = 1`: return `[E ∧ ¬x_0, E ∧ x_0]` (`D_blk(1) = 2` gates).
- `k ≥ 2`: recursively compute `hi = decode_gated(E, x[b_lo..k−1])` and `lo = decode_ungated(x[0..b_lo−1])`, and form
  all `2^k` pairwise AND gates `hi[u] ∧ lo[v]` (`allow_neg_out = False` on the top output layer). By induction on `k ≥ 1`,
  `D_blk(k) = D_ung(k) + 2` (e.g. `D_blk(12) = 4,274`), with zero CSE collisions, zero dead gates, zero local ODCs, and
  zero standalone NOT gates. Adding `q_2[k] = z[k] ⊕ v[k]` (`m` XOR gates) yields `G_Q = Q(K, b)`.

**Exact values for the 5 listed native points (`costs.py`, all at `K = 207, b = 12, n_0 = 100,119,810,838,364,160, C = 1,695,744, L = 4,298,841`):**

| ID | `(t, c_t, c_{t−1})` | `N_c` | `U` | `R = B` | `S` (bits) | `S / n` | `G_A` | `W` | `P` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `K207b12t4` | `(4, 1024, 0)` | 1,024 | 15,360 | 581,273,911,296 | 4,285,616,293,203,169,280 | 42.86 | 18,779,021,853,631,488 | 37,826,205,378,978,816 | 7,383,072,941,015,060,480 |
| `K207b12t2` | `(2, 2048, 0)` | 2,048 | 6,144 | 2,325,095,645,184 | 685,698,606,912,524,288 | 6.86 | 75,094,150,612,617,216 | 151,282,884,714,006,528 | 910,968,181,298,843,648 |
| `K207b12t3` | `(3, 1364, 2)` | 1,366 | 9,554 | 1,034,385,244,776 | 1,658,064,141,318,115,328 | 16.58 | 33,412,732,555,904,248 | 67,307,468,256,724,216 | 2,591,619,653,245,964,288 |
| `K207b12t5` | `(5, 816, 4)` | 820 | 25,356 | 372,742,250,400 | 11,678,641,828,484,108,288 | 116.79 | 12,043,741,411,184,498 | 24,257,759,472,291,698 | 21,329,487,759,556,825,088 |
| `K207b12t6` | `(6, 681, 2)` | 683 | 42,965 | 258,596,311,194 | 33,532,079,361,682,657,280 | 335.32 | 8,356,710,425,359,612 | 16,830,394,350,564,604 | 63,429,902,109,334,446,080 |

### 4.4 Reconstruction Circuit (`G_R = 3m − 1`)

From `(v, a_1, a_2)`: compute `d_k = a_1[k] ⊕ a_2[k]` (`m` XORs), `t_k = v_k ∧ d_k` (`m` ANDs), and XOR all `m` terms
(`m − 1` XORs). Total: `G_R = 3m − 1` gates (`0` NOT gates, `0` dead gates).

---

## 5. No-Padding Verification (Rules §5, Kinds 1–5)

1. **Kind 1 (unused stored bits and alignment-gap exemption):**
   - Every live bit of blocks `1 .. N_blk − 1` holds a distinct nonzero XOR sum read on valid uniform queries `q_j`
     with `nz = 1`, feeding the output XOR trees.
   - Block `0` (`0^w`) is read on every valid execution where at least one chunk of `q_j` is zero (including `q_j = 0^m`),
     and all `w = 32768` of its wires feed the output XOR trees across all `grp < G − 1` reads (and `r_last · B` wires on
     `grp = G − 1`).
   - **Alignment gaps on internal group-`(G − 1)` blocks (`r_last < g`):** By `2 · r_last > g` (`r_last · B = 20,480 > 16,384 = w / 2`
     for `K = 207, b = 12`), no two group-`(G − 1)` records fit inside a single `w`-bit block; internal `(g − r_last) · B`-bit
     alignment gaps prevent record straddling and are exempted under `rules.md` §5 Kind 1.
   - **Zero trailing tail bits:** Block `N_blk − 1` is a group-`(G − 1)` record truncated immediately after its `r_last · B`
     live bits (`S_j = w · N_blk − (g − r_last) · B`), leaving zero trailing unused bits.
   - Under `rules.md` §4.1, `U_j = 3 · C(K, 3) · B · N_c^2` excludes alignment gaps and counts only live read wires feeding
     XOR gates in `Answer_j`.
2. **Kind 2 (ignored/duplicate message bits):** `q_1, q_2` are `m` uniform bits; `a_1, a_2` are `m` pairwise-distinct
   quadratic partial derivatives all feeding `Reconstruct`.
3. **Kind 3 (removable gates/reads):**
   - `Preprocess_j`: exact global minimum (`3 · C(K, 3) · B · U · (U − B)` gates, `0` ODCs/duplicates).
   - `Query`: `0` NOTs, `0` dead gates, `0` local ODCs, `0` semantic duplicates across `build_unrank3` and `decode_block`.
   - `Answer_j`: `0` NOTs, `0` dead gates, `0` local ODCs, and **`0` semantic duplicates across ALL 11 chunk-width pairs
     `(2, 2) .. (7, 7)`** (explicitly eliminating the unique subtractor-borrow collision via Identity B and the disjoint
     top-bit `OR ≡ XOR` collision via Identity D!).
   - `Reconstruct`: `0` NOTs, `0` dead gates, `0` true-output ODCs.
4. **Kind 4 (static duplicate reads):** Every read node `τ ∈ [R]` addresses a distinct table range when `nz = 1`, giving
   worst-case `B_j = R` and `U_j = 3 · C(K, 3) · B · N_c^2` (achieved on `q_j = 1^m`).
5. **Kind 5 (error-only subcircuits):** `ε_c = ε_p = 0`.

---

## 6. Verification Script (`costs.py`)

`python3 submission/costs.py <<< '{"mode": "small_case_test", "k": 17}'` verifies:
1. Exhaustive `build_unrank3` invariants (I1)–(I3) across `SMALL_K = 6..15` with `branches_covered: true` vs `PARAMS`;
2. Exhaustive `build_chunk_or(s)` across ALL chunk widths `s ∈ {2, 3, 4, 5, 6, 7}`;
3. **100% exhaustive** functional correctness across **ALL** `2^{t_a + t_b}` inputs and **ALL** `G_cnt` output groups
   for all 11 chunk-width pairs `(2, 2), (3, 2), (3, 3), (4, 3), (4, 4), (5, 4), (5, 5), (6, 5), (6, 6), (7, 6), (7, 7)`,
   100% branch coverage of all reachable branches of `_emit_group_addr` (including Identity B `bor_top` reuse and
   Identity D disjoint-XOR merge), exact `diff == 0` vs closed-form `fast_group_addr_gates` (Lemma A1), `0` dead gates,
   `0` local ODCs, and `0` semantic duplicates;
4. Exact global minimum-gate & uniqueness verification of `build_preprocess_triple_sym` on `(2, 2), (3, 2), (4,), (6,)`;
5. End-to-end 2-server PIR recovery across 7 configurations spanning **all** `t = 2..7` — pure `t = 4` (both
   exact-divisible and ceil-aligned padded-tail `r_last = 3, g = 4`), pure `t = 2`, and mixed `(3, 2)`, `(5, 4)`,
   `(6, 5)`, `(7, 6)` — asserting exact `actual == reachable == G_A_exact`, reachable read wires `== U_exact`,
   `q = 0^m` hitting block `0` on all `R` reads, `q = 1^m` hitting `0` zero-block reads, and exact end-to-end bit
   recovery via `Query`, `Answer_j`, `Reconstruct`;
6. Exact `Q_total(6, b)` and `0` standalone NOT verification of `D_blk(b) = D_ung(b) + 2` across `b = 2..8`.

---

## 7. Relation to Published Work and What Is New

- **Published foundations.** Two-server `O(n^{1/3})`-communication PIR builds on Chor–Goldreich–Kushilevitz–Sudan
  (1995/1998), Woodruff–Yekhanin (2005/2007), and Four-Russians subset-XOR preprocessing (Arlazarov–Dinic–Kronrod–Faradzev
  1970; Beimel–Ishai–Malkin 2000/2004).
- **Prior work in this benchmark.** Earlier validated submissions covered only the two extremes of low-`C` / low-`L`
  Woodruff–Yekhanin `D = 3` PIR at `n = 10^{17}`: verbatim WY `D = 3` (`S = 1.00n, W = 500.6P, P = 0.10e18`), an
  unoptimized `S = 372.26n` Four-Russians point (`W = 29.20P, P = 70.37e18`), and the `S ≈ 996n` `(7, 6)`-partitioned
  extremum (`W = 12.39P, P = 192.28e18`), leaving an enormous `372×` storage / `13×` work gap across the entire
  intermediate-storage low-`C`/low-`L` frontier (`S ∈ [1n, 372n]`).
- **What is new here.**
  1. **Generalized `(t, t − 1)` Symmetric Bilinear Four-Russians family (`2 ≤ t ≤ 7`, every chunk width `s ≥ 2`):**
     We prove exact closed-form costs and 0-ODC/0-dup circuits for the complete family of chunk widths `t ∈ {2, …, 7}`,
     including pure decompositions `c_{t−1} = 0` at `t ∈ {2, 4}` (where only `(t, t)` tables exist and `g_sub(t, t) = 7t − 4`).
  2. **Two new algebraic circuit identities eliminating ALL semantic duplicates across `2 ≤ t_b ≤ t_a ≤ 7`:**
     - *Identity B:* `cout(w_idx − 2, 2^{t_b − 1}) ≡ bor[w_idx − 2]`, eliminating the unique subtractor-borrow collision
       that appears for every `2 ≤ t_b ≤ t_a ≤ 7` (`0` gates instead of `1` AND gate).
     - *Identity D:* at `j = w_idx − 1` when `a_{w_idx − 1} = 1` and `(start_τ mod 2^{w_idx − 1}) + max_idx < 2^{w_idx}`,
       `idx_nz[w_idx − 1] ∨ c_{w_idx − 1} ≡ idx_nz[w_idx − 1] ⊕ c_{w_idx − 1}`, merging structurally with
       `sum_{w_idx − 1}` whenever both polarities of bit `w_idx − 1` occur within the `G` consecutive tables (eliminating
       all remaining duplicates for small `(t_a, t_b)` such as `(2, 2)` and `(3, 2)`!).
  3. **Five-point low-`C` / low-`L` Pareto frontier spanning `S = 6.86n .. 335.32n` (`C = 1,695,744`, `L = 4,298,841`):**
     - Headline **`pad(K207b12t4)`** (`S = 42.86n`, `W = 37.83P`, `P = 7.383e18`): **`13.23×` faster** than verbatim
       WY `D = 3`, **`23.2×` smaller storage** and **`26.0×` smaller preprocessing** than `t = 7`, with coverage distance
       **`d = 9.531×`** from the existing board (`4.77×` above the §6.3 `γ = 2` needle threshold!).
     - Companion **`pad(K207b12t6)`** (`S = 335.32n`, `W = 16.83P`, `P = 63.43e18`) **strongly dominates** the incumbent
       `S = 372.26n` board point on all 5 costs (`-42.4%` on `W`, `-9.9%` on `S` and `P`), while `t = 2, 3, 5` fill the
       intermediate `S = 6.86n, 16.58n, 116.79n` Pareto frontier with `d = 3.31×, 7.44×, 3.30×`.
