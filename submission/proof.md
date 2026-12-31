# Zero-Block Address-Gated Symmetric (7, 6)-Partitioned Bilinear Four-Russians Block-Partitioned Binary Woodruff–Yekhanin Degree-3 Two-Server PIR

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
There is a two-server PIR scheme for databases of `n_0` bits with a single shared all-zero block at block `0` and
Symmetric `(7, 6)`-Partitioned Bilinear Four-Russians preprocessed tables, perfect correctness (`ε_c = 0`), and
perfect one-server privacy (`ε_p = 0`), whose circuits have, for each server `j ∈ {1, 2}`:

| Quantity | Exact Value |
|---|---|
| `S_j` (bits stored) | `w + 3 · C(K, 3) · B · U^2 = (1 + C(K, 2) · G · U^2) · w` |
| `R_j` (read nodes) | `R = C(K, 2) · G · N_c^2` |
| `B_j` (worst-case distinct blocks read) | `R` |
| `U_j` (worst-case distinct stored bits used) | `w · R` |
| `G_A,j` (answer gates) | `(w · R − m) + K · (6 c_7 + 5 c_6) + G_addr_all(K, b, c_7, c_6, w)` |
| `G_P,j` (preprocessing gates) | `3 · C(K, 3) · B · U · (U − B)` |
| `C_q,j`, `C_a,j` (message lengths) | `m`, `m` |

and for the client:

    G_Q = Q(K, b) = Q_unrank(K) + (4K − 9) · b + K · D_blk(b) + m,
    G_R = 3m − 1,

where `Q_unrank(K)` is the exact procedure-defined gate count of the uniform `D = 3` unranking circuit
`build_unrank3(K)` (§4.3) and `G_addr_all(K, b, c_7, c_6, w)` is the exact procedure-defined gate count of the
zero-block address-gating subcircuits `_emit_group_addr` summed across all `C(K, 2) · N_c^2` chunk-pair groups (§4.2,
computed deterministically in `O(2^{15})` via modular cycle summation in `costs.py`). Hence the five scored costs are:

    W = w · R + G_A,j = 2 · w · R − m + K · (6 c_7 + 5 c_6) + G_addr_all(K, b, c_7, c_6, w),
    S = w + 3 · C(K, 3) · B · U^2,
    C = 2m,
    L = Q(K, b) + 3m − 1,
    P = S + G_P,j = w + 3 · C(K, 3) · B · U · (2U − B),

with `ε_c = ε_p = 0` (`kc = "p"`, `kp = "p"`).

### Headline Point at `n = 10^{17}`: `pad(K418b11)`

Setting `K = 418, b = 11, c_7 = 284, c_6 = 10` (`B = 2048 = 7·284 + 6·10`, `g = 16`, `G = 26`,
`N_c = 294`, `U = 36,698`, `m = 856,064`, `C(418, 3) = 12,085,216`, `C(418, 2) = 87,153`):
- `n_0 = 103,811,214,970,191,872 ≥ 10^{17}` (so `pad` applies directly).
- `R = 87,153 × 26 × 294^2 = 195,862,074,408` reads per server (`B_j = R`, `U_j = w · R = 6,418,008,454,201,344`).
- `S_1 = S_2 = 32,768 + 99,997,793,383,661,961,216 = 99,997,793,383,661,993,984` bits (`999.97793 n ≤ 1000 n`).
- `G_P,1 = G_P,2 = 94,417,230,932,036,812,800` XOR gates (constant zero block at block `0` costs `0` gates, `rules.md` §3).
- `G_A,1 = G_A,2 = 6,418,008,453,345,280 + 733,172 + 4,812,269,100,421 = 6,422,820,723,178,873` gates (`24.57`
  address/OR gates per read instead of `32,768` output-masking AND gates!).
- `Q_unrank(418) = 30,351`; `(4·418 − 9)·11 = 18,293`; `D_blk(11) = 2,234`;
  `418 · 2,234 = 933,812`; `m = 856,064`; so `G_Q = 1,838,520`.
- `G_R = 3 · 856,064 − 1 = 2,568,191`.

Exact headline scored costs at `n = 10^{17}`:
- `W = 32768 × 195,862,074,408 + 6,422,820,723,178,873 = 12,840,829,177,380,217`
- `S = 99,997,793,383,661,993,984` (`999.97793 n`)
- `C = 2 × 856,064 = 1,712,128`
- `L = 1,838,520 + 2,568,191 = 4,406,711`
- `P = 99,997,793,383,661,993,984 + 94,417,230,932,036,812,800 = 194,415,024,315,698,806,784`
- Products: `W · C = 21,985,143,176,455,392,970,176` (`2.1985e+22`), `W · L = 56,585,824,992,272,621,150,287` (`5.6586e+22`).

---

## 1. The Scheme and Zero-Block Symmetric `(7, 6)` Storage Layout

### 1.1 Coordinate partition, index decoding, and degree-3 polynomial

Partition the `m = K · B` variable indices into `K` disjoint blocks of size `B = 2^b`, writing each coordinate as
`(h, l) ∈ [K] × [B]` mapped to linear index `h · B + l ∈ [m]`. The input index `i ∈ [n_0]` splits by pure wiring into
`l_1, l_2, l_3 ∈ [B]` (low `3b` bits) and `s_H = ⌊i / B^3⌋ ∈ [C(K, 3)]`, naming `{h_1 < h_2 < h_3} ⊆ [K]` in colex
order and defining `S(i) = {(h_1, l_1), (h_2, l_2), (h_3, l_3)} ⊆ [m]`. Define the homogeneous degree-3 multilinear
polynomial over `F_2`:

    F(y) = ⊕_{0 ≤ h_1 < h_2 < h_3 < K} ⊕_{l_1, l_2, l_3 ∈ [B]} x_{(h_1, l_1), (h_2, l_2), (h_3, l_3)} · y_{h_1, l_1} y_{h_2, l_2} y_{h_3, l_3},

with discrete partial derivatives

    Δ_{h_1, l_1} F(y) = ⊕_{0 ≤ h_2 < h_3 < K, h_2 ≠ h_1, h_3 ≠ h_1} ⊕_{l_2, l_3 ∈ [B]} x_{(h_1, l_1), (h_2, l_2), (h_3, l_3)} · y_{h_2, l_2} y_{h_3, l_3}.

### 1.2 Shared zero block (`block 0`) and type-grouped `(7, 6)` flat block layout

Partition EVERY block `h ∈ [K]`'s `B = 2^b` coordinates identically into `N_c = c_7 + c_6` disjoint chunks: first `c_7`
chunks of width `7`, followed by `c_6 ≥ 1` chunks of width `6` (`7 c_7 + 6 c_6 = B`). For every unordered block pair
`0 ≤ h_2 < h_3 < K` (`C(K, 2)` pairs), partition `H_1(h_2, h_3) = [K] \ {h_2, h_3}` into `G = (K − 2) / g` disjoint
groups of `g = w / B` blocks (`grp ∈ [G]`), each holding exactly `g · B = w = 32768` output coordinates `(h_1, l_1)`.

Each server stores `DS_1 = DS_2` of exact length `S_1 = S_2 = w + 3 · C(K, 3) · B · U^2` bits (`1 + C(K, 2) · G · U^2`
full 4 KiB blocks, zero tail bits), laid out contiguously as:
1. **Block `0` (`w = 32768` bits):** A single shared all-zero 4 KiB block `0^w`, written as hard-wired constants by
   `Preprocess_j` (`0` gates, `rules.md` §3).
2. **Type-grouped bilinear tables (blocks `1 .. S_j / w − 1`):** Order all `C(K, 2) · N_c^2` chunk-pair groups
   `(h_2 < h_3, ci_2, ci_3)` by chunk-width sum `s_{ci_2} + s_{ci_3}` descending (`14` first, then `13`, then `12`,
   lexicographically within each type):
   - First all `n_{77} = C(K, 2) · c_7^2` `(7, 7)` groups (each holding `G` consecutive tables of `16,129` blocks,
     starting at `pos_{77} = 1`),
   - Next all `n_{76} = C(K, 2) · 2 c_7 c_6` `(7, 6)` and `(6, 7)` groups (each holding `G` consecutive tables of
     `8,001` blocks, starting at `pos_{76} = 1 + n_{77} · G · 16,129`),
   - Finally all `n_{66} = C(K, 2) · c_6^2` `(6, 6)` groups (each holding `G` consecutive tables of `3,969` blocks,
     starting at `pos_{66} = pos_{76} + n_{76} · G · 8,001`).

Within every table `t` (starting at block `start_t ≥ 1`, with `(t_a, t_b) = (max(s_2, s_3), min(s_2, s_3))`,
`m_a = 2^{t_a} − 1`, `m_b = 2^{t_b} − 1`, `stride = m_a · m_b`), store all `m_a · m_b` nonzero bilinear XOR sums
`M_t(v_2, v_3)` in **reversed** slot order `slot_rev(v_a, v_b) = m_a · (m_b − v_b) + (m_a − v_a) ∈ [0, m_a m_b − 1]`.

### 1.3 Protocol summary

- **Preprocess (`j ∈ {1, 2}`):** Write constant `0^w` to block `0` (`0` gates), and run the globally minimum-gate
  symmetric cross-role shared preprocessing (`§4.1`, `G_P,j = 3 · C(K, 3) · B · U · (U − B)` XOR gates) to fill blocks
  `1 .. S_j / w − 1`.
- **Query:** Identical to the block-partitioned degree-3 query circuit (§4.3): `G_Q = Q(K, b)`.
- **Answer (`j ∈ {1, 2}`):** Compute chunk nonzero flags `nz` via pure balanced OR trees (`K · (6 c_7 + 5 c_6)` gates).
  For each chunk-pair group `(h_2 < h_3, ci_2, ci_3)` starting at `start_0 ≥ 1`, compute `nz = nz_2 ∧ nz_3`, compute the
  reversed-mode local offset `idx_local = (2^{t_a} − 1) · (¬v_b) + (¬v_a)`, gate once into `idx_nz = nz ∧ idx_local`,
  and for each `grp ∈ [G]` (`start_t = start_0 + grp · stride`) compute the exact global block address
  `addr_t = (nz · start_t) + idx_nz` (hard-wired base `0`; equals `0` whenever `nz = 0` and `start_t + idx_local`
  whenever `nz = 1`, §4.2). Read all `R` blocks directly and XOR the `R` fetched blocks into the `m` derivative
  outputs with **zero output-masking AND gates** (`w · R − m` XOR gates!).
- **Reconstruct:** Output `y_out = ⊕_{k ∈ [m]} v_k ∧ (a_1[k] ⊕ a_2[k])` (`3m − 1` gates, §4.4).

---

## 2. Perfect Correctness (`ε_c = 0`)

**Lemma 1 (Exact zero-block address gating and unconditional address bounds).** For every `q ∈ {0, 1}^m` and every
read node `t ∈ [R]` belonging to chunk-pair group `(h_2 < h_3, ci_2, ci_3)` and group `grp ∈ [G]`:
1. If `nz = 0` (i.e. `v_2 = 0` or `v_3 = 0`), then `idx_nz = 0` and `nz · start_t = 0`, so `addr_t = 0 ∈ [0, S_j / w)`.
   Read node `t` fetches block `0`, returning `0^w = M_t(v_2, v_3)` identically!
2. If `nz = 1` (i.e. `v_a ∈ {1, …, m_a}` and `v_b ∈ {1, …, m_b}`), then `u_a = m_a − v_a ∈ [0, m_a − 1]` and
   `u_b = m_b − v_b ∈ [0, m_b − 1]`, so `idx_nz = idx_local = m_a · u_b + u_a = slot_rev(v_a, v_b) ∈ [0, m_a m_b − 1]`,
   and `addr_t = start_t + slot_rev(v_a, v_b) ∈ [start_t, start_t + m_a m_b − 1] ⊆ [1, S_j / w)`. Read node `t` fetches
   exact `M_t(v_2, v_3)`!
Summing all `M_t(v_2, v_3)` over `(h_2 < h_3, ci_2, ci_3)` via unmasked XOR trees outputs exact `Δ_{h_1, l_1} F(q)`. ∎

**Lemma 2 (Exact derivative cancellation).** For every `x`, `S = {c_1, c_2, c_3}`, and `z`,
`⊕_{k ∈ S} (Δ_k F(z) ⊕ Δ_k F(z ⊕ 1_S)) = x_S`. (Proof: check single monomial `y_u y_v y_w`; `|S ∩ T| ∈ {0, 1, 2}`
cancels to `0`, and `S = T` yields `(z_v ⊕ z_w ⊕ 1) ⊕ (z_u ⊕ z_w ⊕ 1) ⊕ (z_u ⊕ z_v ⊕ 1) = 1`.) ∎

---

## 3. Perfect One-Server Privacy (`ε_p = 0`)

Each server `j` receives only `q_j ∈ {0, 1}^m` and runs a deterministic circuit on `(DS_j, q_j)`. Because `z` is
uniform on `{0, 1}^m`, `q_1 = z` and `q_2 = z ⊕ 1_{S(i)}` are each uniform on `{0, 1}^m` independently of `i`: `ε_p = 0`.

---

## 4. Circuits and Exact Gate Counts

### 4.1 Preprocessing Circuit (`G_P,1 = G_P,2 = 3 · C(K, 3) · B · U · (U − B)`)

Block `0` (`0^w`) is written as hard-wired constants (`0` gates, `rules.md` §3). The `C(K, 3)` disjoint block triples
`0 ≤ h_a < h_b < h_c < K` compute all `3 · C(K, 3) · B · U^2` bilinear table bits via `build_preprocess_triple_sym`:
1. Shared 1D sums `Y_c, Y_b, Y_a` across Roles 1–3: `3 · B^2 · (U − B)` XOR gates per triple.
2. Disjoint role-specific 2D sums (`|v_1| ≥ 2 ∧ |v_2| ≥ 2`): `3 · B · (U − B)^2` XOR gates per triple.
Total: `3 · C(K, 3) · B · U · (U − B)` pairwise-distinct weight-`≥ 2` output XOR gates (`0` intermediate gates, exact
global minimum over all Boolean circuits, `0` ODCs and `0` duplicates).

### 4.2 Answer Circuit (`G_A,1 = G_A,2 = (w · R − m) + K · (6 c_7 + 5 c_6) + G_addr_all(K, b, c_7, c_6, w)`)

1. **Stage 1 — Pure balanced OR-tree chunk preparation (`K · (6 c_7 + 5 c_6)` gates):**
   Each block `h ∈ [K]` computes `c_7` 7-bit OR trees (`6` gates each) and `c_6` 6-bit OR trees (`5` gates each).
2. **Stage 2 — Per-group zero-block address gating (`_emit_group_addr`, `G_addr_all` gates):**
   For each chunk-pair group `(h_2 < h_3, ci_2, ci_3)` (`(t_a, t_b) ∈ {(7, 7), (7, 6), (6, 6)}`, `w_idx = t_a + t_b`,
   `stride = (2^{t_a} − 1)(2^{t_b} − 1)`, `max_idx = stride − 1`, starting at `start_0 ≥ 1`):
   - Compute `nz = nz_a ∧ nz_b` (`1` gate) and reversed-mode `idx_local = ((¬v_b ≪ t_a) | ¬v_a) − (¬v_b)`
     (`45`, `40`, or `38` subtractor gates).
   - Gate `idx_nz[j] = nz ∧ idx_local[j]` (`w_idx` AND gates, shared across all `G` groups) and lazily compute
     `idx_nz_comp[j] = nz ∧ ¬idx_local[j]` (`1` AND gate for each bit `j < w_idx` where at least one of the `G`
     offsets `start_t = start_0 + grp · stride` has bit `j` equal to `1`).
   - **Exact `(nz · start_t) + idx_nz` identity:** Because `idx_nz[j] ≤ nz` and every ripple carry `c_j ≤ nz` holds
     identically on all inputs (`nz = 0 ⇒ idx_nz = 0` and `c_j = 0`):
     - At bit `j < w_idx` with `a_j = (start_t ≫ j) & 1`:
       - `c_j = 0, a_j = 0`: `sum_j = idx_nz[j]`, `c_{j+1} = 0` (`0` gates).
       - `c_j = 0, a_j = 1`: `sum_j = nz ⊕ idx_nz[j] = idx_nz_comp[j]` (`0` gates), `c_{j+1} = nz ∧ idx_nz[j] = idx_nz[j]`
         (`0` gates; note `max_idx ≥ 2^{w_idx − 1}` guarantees `need_cout` is always true here, so `idx_nz[j]` is always consumed!).
       - `c_j ≠ 0, a_j = 0`: `sum_j = idx_nz[j] ⊕ c_j` (`1` gate), `c_{j+1} = idx_nz[j] ∧ c_j` (`1` gate iff `need_cout`).
       - `c_j ≠ 0, a_j = 1`: `sum_j = idx_nz_comp[j] ⊕ c_j` (`1` gate),
         `c_{j+1} = (nz ∧ idx_nz[j]) ∨ (nz ∧ c_j) ∨ (idx_nz[j] ∧ c_j) = idx_nz[j] ∨ c_j` (`1` gate iff `need_cout`).
       Here `need_cout = (j + 1 < w_out) ∧ (a_lo > 0) ∧ (min(2^{j+1} − 1, max_idx) + a_lo ≥ 2^{j+1})` with
       `a_lo = start_t mod 2^{j+1}` (`w_out = (start_t + max_idx).bit_length()`).
     - Above bit `w_idx − 1`:
       - If `c_{w_idx} = 0`: bit `j ≥ w_idx` is `nz` if `a_j = 1` else `0` (`0` gates).
       - If `c_{w_idx} ≠ 0`: let `r ≥ 0` be the number of consecutive `1` bits of `start_t` starting at bit `w_idx`.
         - All `r` bits `w_idx .. w_idx + r − 1` equal `nz ⊕ c_{w_idx} = nz ∧ ¬c_{w_idx}`: when `r ≥ 1`, if bit
           `w_idx − 1` of `start_t` is `1` and `(start_t mod 2^{w_idx − 1}) + max_idx < 2^{w_idx}`, then
           `idx_nz[w_idx − 1] ∧ c_{w_idx − 1} ≡ 0`, whence `c_{w_idx} = idx_nz[w_idx − 1] ⊕ c_{w_idx − 1}` and
           `nz ∧ ¬c_{w_idx} ≡ sum_{w_idx − 1}` identically — reusing `sum_{w_idx − 1}` at `0` gates (eliminating the
           only possible cross-bit duplicate!); otherwise emit `1` shared gate `ow = nz ∧ ¬c_{w_idx}` fanned out to all `r` bits.
         - Bit `w_idx + r` (first `0` bit above `w_idx − 1`) is `c_{w_idx}` directly (`0` gates!).
         - All bits `> w_idx + r` are `nz` if `a_j = 1` else `0` (`0` gates!).
   - **Exact modular period `2^{w_idx + 1}` (`fast_group_addr_gates`):** Because all gates inside `_emit_group_addr` depend
     solely on `start_t mod 2^{w_idx + 1}` (bits `> w_idx` emit `0` gates), the per-group gate count depends only on
     `start_0 mod 2^{w_idx + 1}`, with cycle period `2^{w_idx + 1} / gcd(G · stride, 2^{w_idx + 1}) ≤ 2^{15}`.
     Summing over all `n_{77}, n_{76}, n_{66}` groups yields exact `G_addr_all(K, b, c_7, c_6, w)` in seconds (`diff == 0`
     verified against `_emit_group_addr` across all `96` `(t_a, t_b, G, start_0)` tests and against full `build_answer_small`!).
3. **Stage 3 — `R` block reads and unmasked XOR accumulation (`w · R − m` gates):**
   Each read node `t ∈ [R]` takes `addr_t` with hard-wired constant base `0`, fetching `M_t(v_2, v_3)` directly (including
   `0^w` from block `0` when `nz = 0`). Each of the `m` output coordinates XORs its `w · R / m` read wires directly
   (`w · R − m` XOR gates total, saving `w · R` AND gates!).

### 4.3 Query Circuit (`G_Q = Q(K, b)`) and Self-Contained Whole-Range Unranking Proof

Identical to our validated block-partitioned degree-3 Query circuit (`build_query(K, b)`):
- **Part A (`build_unrank3`, `Q_unrank(K)` gates):** Uniform structural `D = 3` colex unranker for all `K ≥ 6` using
  signed literals, compile-time interval tracking (`IV_CAP = 8`, `BLOCK_CAP = 4`), Rule 3a (`msb_only`), Rule 3b
  (cap-prefix carry skip), Rule 4b (single-shift carry-delta fold, Lemmas U1–U4), and Rule 5 (sound guard omission &
  `r5b` stay folding on `K ∈ {6, 7}`), satisfying invariants (I1)–(I3) by downward induction on `p = K − 1..0` and
  emitting exact `E[p] = [p ∈ {h_1, h_2, h_3}]`, `H_2[p] = [p = h_2]`, `H_3[p] = [p = h_3]`.
- **Part B (Per-block offset selector, `(4K − 9) · b` gates):** Selects `l̃_p ∈ {l_1, l_2, l_3}` using `d_{12}, d_{13}, d_{23}`.
- **Part C (Enabled 2-level block decoders, `K · D_blk(b)` gates, plus `m` XORs for `q_2 = z ⊕ v`):**
  `D_blk(b) = B + 2^{⌊b/2⌋ + 1} + 2^{⌈b/2⌉ + 1} − 6`, giving `G_Q = Q_unrank(K) + (4K − 9) b + K · D_blk(b) + m`.

**Exact values for all 8 listed native points (`costs.py`):**

| `(K, b, c_7, c_6)` | `B` | `N_c` | `m = KB` | `n_0` | `R` | `Q_unrank(K)` | `G_Q` | `G_R` | `G_A` | `W` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| (6, 13, 1106, 75) | 8,192 | 1181 | 49,152 | 10,995,116,277,760 | 20,921,415 | 44 | 100,811 | 147,455 | 687,444,207,522 | 1,372,997,134,242 |
| (10, 12, 562, 27) | 4,096 | 589 | 40,960 | 8,246,337,208,320 | 15,611,445 | 154 | 84,946 | 122,879 | 512,971,698,625 | 1,024,527,528,385 |
| (18, 12, 562, 27) | 4,096 | 589 | 73,728 | 56,075,093,016,576 | 106,157,826 | 437 | 153,149 | 221,183 | 3,484,815,772,279 | 6,963,395,414,647 |
| (34, 12, 562, 27) | 4,096 | 589 | 139,264 | 411,217,348,788,224 | 778,490,724 | 1,159 | 289,711 | 417,791 | 25,542,143,655,858 | 51,051,727,699,890 |
| (66, 12, 562, 27) | 4,096 | 589 | 270,336 | 3,144,603,255,439,360 | 5,953,164,360 | 2,924 | 563,156 | 811,007 | 195,267,862,005,101 | 390,341,151,753,581 |
| (210, 12, 562, 27) | 4,096 | 589 | 860,160 | 104,558,058,243,358,720 | 197,942,714,970 | 13,039 | 1,795,831 | 2,580,479 | 6,491,039,736,281,874 | 12,977,226,620,418,834 |
| (418, 11, 284, 10) | 2,048 | 294 | 856,064 | 103,811,214,970,191,872 | 195,862,074,408 | 30,351 | 1,838,520 | 2,568,191 | 6,422,820,723,178,873 | 12,840,829,177,380,217 |
| (834, 10, 142, 5) | 1,024 | 147 | 854,016 | 103,438,686,686,806,016 | 195,159,220,074 | 69,324 | 1,912,374 | 2,562,047 | 6,399,772,323,454,414 | 12,794,749,646,839,246 |

### 4.4 Reconstruction Circuit (`G_R = 3m − 1`)

From `(v, a_1, a_2)`: compute `d_k = a_1[k] ⊕ a_2[k]` (`m` XORs), `t_k = v_k ∧ d_k` (`m` ANDs), and XOR all `m` terms
(`m − 1` XORs). Total: `G_R = 3m − 1` gates (`0` NOT gates, `0` dead gates).

---

## 5. No-Padding Verification (Rules §5, Kinds 1–5)

1. **Kind 1 (unused stored bits):** Every bilinear block `1 .. S_j / w − 1` holds a distinct nonzero XOR sum read on
   valid uniform queries `q_j` with `nz = 1`, feeding the output XOR trees. Block `0` (`0^w`) is read on every valid
   execution where at least one chunk of `q_j` is zero (including `q_j = 0^m`), and all `w = 32768` of its read wires
   feed the output XOR trees in `Answer_j`. Thus 100% of stored bits are used (`rules.md` §4.1, §5 Kind 1).
2. **Kind 2 (ignored/duplicate message bits):** `q_1, q_2` are `m` uniform bits; `a_1, a_2` are `m` pairwise-distinct
   quadratic partial derivatives all feeding `Reconstruct`.
3. **Kind 3 (removable gates/reads):**
   - `Preprocess_j`: exact global minimum (`3 · C(K, 3) · B · U · (U − B)` gates, `0` ODCs/duplicates).
   - `Query`: `0` NOTs, `0` dead gates, `0` ODCs on `checkers/odc_scan.py`.
   - `Answer_j`: `0` NOTs, `0` dead gates, `0` local ODCs, `0` semantic duplicates across all tested `(t_a, t_b, G, start_0)`
     (and `0` output-level ODCs on shipped `checkers/odc_scan.py` for `(6, 6, 4, 1)`, `(6, 6, 26, 1234567)`, `(7, 6, 4, 255)`).
   - `Reconstruct`: `0` NOTs, `0` dead gates, `0` true-output ODCs.
4. **Kind 4 (static duplicate reads):** Every read node `t ∈ [R]` addresses a distinct table range when `nz = 1`, giving
   worst-case `B_j = R` and `U_j = w · R` (e.g. on `q_j = 1^m`).
5. **Kind 5 (error-only subcircuits):** `ε_c = ε_p = 0`.

---

## 6. Verification Script (`costs.py`)

`python3 submission/costs.py <<< '{"mode": "small_case_test", "k": 17}'` verifies:
1. Exhaustive `build_unrank3` invariants (I1)–(I3) across `SMALL_K = 6..15` with `branches_covered: true` vs `PARAMS`;
2. Exhaustive `build_chunk_or(6)` and `build_chunk_or(7)`;
3. Exhaustive functional correctness, exact `diff == 0` vs `fast_group_addr_gates`, `0` dead gates, `0` local ODCs, and
   `0` existing-wire semantic duplicates of `build_group_addr` across `(6, 6), (7, 6), (7, 7)` and `G ∈ {1, 2, 4, 26}`;
4. Exact global minimum-gate & uniqueness verification of `build_preprocess_triple_sym`;
5. End-to-end 2-server PIR recovery at `(K = 6, b = 5, c_7 = 2, c_6 = 3, w_sim = 64)` using actual built `Query`,
   `build_answer_small` (`actual == reachable == G_A_exact`, verifying `q = 0^m` hits block `0` on all `R` reads and
   `q = 1^m` hits `0` zero-block reads), and `Reconstruct`.

---

## 7. Relation to Published Work and What Is New

- **Published foundations.** Two-server `O(n^{1/3})`-communication PIR builds on Chor–Goldreich–Kushilevitz–Sudan
  (1995/1998), Woodruff–Yekhanin (2005/2007), and Four-Russians subset-XOR preprocessing (Arlazarov–Dinic–Kronrod–Faradzev
  1970; Beimel–Ishai–Malkin 2000/2004).
- **Prior work in this benchmark.** Our validated submissions established (1) verbatim block-partitioned WY `D = 3`
  (`W = 500.6 × 10^{15}`, `W · C = 8.489 × 10^{23}`, `W · L = 2.159 × 10^{24}`), (2) uniform `(8 × 4)` Bilinear
  Four-Russians (`W = 29.20 × 10^{15}`, `W · C = 4.999 × 10^{22}`, `W · L = 1.287 × 10^{23}`), and (3) Symmetric `(7, 6)`
  Bilinear Four-Russians (`W = 19.25 × 10^{15}`, `S = 999.98 n`, `W · C = 3.297 × 10^{22}`, `W · L = 8.485 × 10^{22}`),
  where `G_A = 12.84 × 10^{15}` spent `6.42 × 10^{15}` AND gates masking read outputs by `nz`.
- **What is new here.**
  1. **Single shared zero block (`block 0`) + zero-block address gating `(nz · start_t) + (nz · idx_local)`:**
     Storing one shared all-zero 4 KiB block (`+32,768` bits total across `100` Exabits) and gating the `(t_a + t_b)`-bit
     read address instead of the `32,768`-bit read output eliminates ALL `w · R = 6.418 × 10^{15}` output-masking AND
     gates at a cost of only `24.57` address gates per read, cutting `G_A` by **`2.00×`** and total `W`, `W · C`, and
     `W · L` by a full **`1.50×`** (`W = 12.84 × 10^{15}`, **`W · C = 2.199 × 10^{22}`**, **`W · L = 5.659 × 10^{22}`**).
  2. **Zero-ODC / zero-duplicate `(nz · start_t) + idx_nz` constant-adder with cross-group CSE and top-bit carry reuse:**
     Exploiting `idx_nz[j] ≤ nz` and `c_j ≤ nz` eliminates all output-gating AND gates, simplifies full-adder carry
     logic to single `OR`/`AND` gates, shares `nz ∧ ¬c_{w_idx} ≡ sum_{w_idx − 1}` whenever `(start_t mod 2^{w_idx − 1}) + max_idx < 2^{w_idx}`,
     and admits an exact `O(2^{15})` modular cycle gate counter matching the circuit to the single gate (`0` dead, `0` ODCs, `0` duplicates).
