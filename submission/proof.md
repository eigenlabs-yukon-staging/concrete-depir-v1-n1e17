# Zero-Block Address-Gated Symmetric (7, 6)-Partitioned Bilinear Four-Russians Block-Partitioned Binary Woodruff–Yekhanin Degree-3 Two-Server PIR with Ceil-Aligned Slabs and Recursive Balanced Block Decoders

> Written against `rules.md` revision 6.4, sections 2 to 8. Every cost below is exact for the explicit Boolean
> circuits constructed in §4 and implemented in `costs.py`.

Notation. `w = 32768 = 2^{15}` (one 4 KiB block). `C(a, b)` is the binomial coefficient (zero when `b < 0` or `b > a`).
`[N] = {0, …, N − 1}`. All bit arithmetic is over `F_2`; `⊕` is XOR, `∧` is AND, `∨` is OR.

---

## 0. The Theorem

**Theorem.** Let `b` and `K` be integers with `5 ≤ b ≤ 15` and `K ≥ 6`, put `B = 2^b`, `g = w / B = 2^{15 − b}`,
`G = ⌈(K − 2) / g⌉ ≥ 1`, and `r_last = (K − 2) − (G − 1) · g ∈ [1, g]`, and suppose `2 · r_last > g` (which holds
whenever `g ∣ (K − 2)` or `((K − 2) mod g) > g / 2`, guaranteeing `r_last · B > w / 2` so no two final-group records
fit inside one `w`-bit block). Let `(c_7, c_6)` be non-negative integers with `7 c_7 + 6 c_6 = B`, `c_7 ≥ 0`, and
`c_6 ≥ 1` (such pairs exist for every `b ≥ 5`, and `c_6 ≥ 1` always holds since `7 ∤ 2^b`). Put `N_c = c_7 + c_6`,
`U = 127 c_7 + 63 c_6`, `m = K · B`, `n_0 = C(K, 3) · B^3`, `R = C(K, 2) · G · N_c^2`,
`U_bits = 3 · C(K, 3) · B · N_c^2 ≤ w · R`, and let `D_blk(b) = D_ung(b) + 2` where `D_ung(1) = 0` and
`D_ung(k) = D_ung(⌊k / 2⌋) + D_ung(⌈k / 2⌉) + 2^k` for `k ≥ 2`.
There is a two-server PIR scheme for databases of `n_0` bits with a single shared all-zero block at block `0`,
ceil-aligned Symmetric `(7, 6)`-Partitioned Bilinear Four-Russians preprocessed tables (with the final block of
`DS_j` truncated after its `r_last · B` live bits), recursive balanced block decoders, perfect correctness
(`ε_c = 0`), and perfect one-server privacy (`ε_p = 0`), whose circuits have, for each server `j ∈ {1, 2}`:

| Quantity | Exact Value |
|---|---|
| `S_j` (bits stored) | `w · (1 + C(K, 2) · G · U^2) − (g − r_last) · B` |
| `R_j` (read nodes) | `R = C(K, 2) · G · N_c^2` |
| `B_j` (worst-case distinct blocks read) | `R` |
| `U_j` (worst-case distinct stored bits used) | `U_bits = 3 · C(K, 3) · B · N_c^2` |
| `G_A,j` (answer gates) | `(U_bits − m) + K · (6 c_7 + 5 c_6) + G_addr_all(K, b, c_7, c_6, w)` |
| `G_P,j` (preprocessing gates) | `3 · C(K, 3) · B · U · (U − B)` |
| `C_q,j`, `C_a,j` (message lengths) | `m`, `m` |

and for the client:

    G_Q = Q(K, b) = Q_unrank(K) + (4K − 9) · b + K · D_blk(b) + m,
    G_R = 3m − 1,

where:
- `Q_unrank(K)` is the exact procedure-defined gate count of the uniform `D = 3` unranking circuit `build_unrank3(K)` (§4.3), and
- `G_addr_all(K, b, c_7, c_6, w) = Σ_{i=0..n_{77}−1} G_grp(7, 7, G, pos_{77} + i · G · 16129) + Σ_{i=0..n_{76}−1} G_grp(7, 6, G, pos_{76} + i · G · 8001) + Σ_{i=0..n_{66}−1} G_grp(6, 6, G, pos_{66} + i · G · 3969)`
  is the exact closed-form sum of the per-group zero-block address-gating gate count `G_grp(t_a, t_b, G, start_0)` proved
  in Lemma A1 (§4.2, periodic modulo `2^{t_a + t_b + 1}` and evaluated exactly by `fast_group_addr_gates` and
  `_sum_group_addr_gates` in `costs.py`).

Hence the five scored costs are:

    W = w · R + G_A,j = w · R + U_bits − m + K · (6 c_7 + 5 c_6) + G_addr_all(K, b, c_7, c_6, w),
    S = w · (1 + C(K, 2) · G · U^2) − (g − r_last) · B,
    C = 2m,
    L = Q(K, b) + 3m − 1,
    P = S + G_P,j = w · (1 + C(K, 2) · G · U^2) − (g − r_last) · B + 3 · C(K, 3) · B · U · (U − B),

with `ε_c = ε_p = 0` (`kc = "p"`, `kp = "p"`).

### Headline Point at `n = 10^{17}`: `pad(K207b12)`

Setting `K = 207, b = 12, c_7 = 580, c_6 = 6` (`B = 4,096 = 7·580 + 6·6`, `g = 8`, `G = ⌈205 / 8⌉ = 26`,
`r_last = 5`, `2 · r_last = 10 > 8`, final-block truncation `(g − r_last) · B = 12,288` bits,
`N_c = 586`, `U = 74,038`, `m = 847,872`, `C(207, 3) = 1,456,935`, `C(207, 2) = 21,321`):
- `n_0 = 100,119,810,838,364,160 ≥ 10^{17}` (so `pad` applies directly).
- `R = 21,321 × 26 × 586^2 = 190,360,199,016` reads per server (`B_j = R`, `U_j = 6,147,755,842,682,880`).
- `S_1 = S_2 = 99,572,683,190,423,552,000 − 12,288 = 99,572,683,190,423,539,712` bits (`995.72683 n ≤ 1000 n`).
- `G_P,1 = G_P,2 = 92,707,336,654,789,754,880` XOR gates (block `0` and alignment gaps cost `0` gates, `rules.md` §3).
- `G_A,1 = G_A,2 = 6,147,755,841,835,008 + 726,570 + 4,697,473,038,599 = 6,152,453,315,600,177` gates.
- `Q_unrank(207) = 12,808`; `(4·207 − 9)·12 = 9,828`; `D_blk(12) = 4,274`;
  `207 · 4,274 = 884,718`; `m = 847,872`; so `G_Q = 1,755,226`.
- `G_R = 3 · 847,872 − 1 = 2,543,615`.

Exact headline scored costs at `n = 10^{17}`:
- `W = 32768 × 190,360,199,016 + 6,152,453,315,600,177 = 12,390,176,316,956,465`
- `S = 99,572,683,190,423,539,712` (`995.72683 n`)
- `C = 2 × 847,872 = 1,695,744`
- `L = 1,755,226 + 2,543,615 = 4,298,841`
- `P = 99,572,683,190,423,539,712 + 92,707,336,654,789,754,880 = 192,280,019,845,213,294,592`
- Products:
  - `W · L = 53,263,397,948,561,446,957,065` (`5.3263e+22`, `-5.87%` below `5.6586e+22`)
  - `W · C = 21,010,567,148,421,023,784,960` (`2.1011e+22`, `-3.86%` below `2.1854e+22`)
  - `C · L = 7,289,733,832,704` (`7.2897e+12`, `-0.35%` below `7.3150e+12`)
  - `L = 4,298,841` (`-14,904` gates / `-0.35%` below `4,313,745`).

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

- **Preprocess (`j ∈ {1, 2}`):** Write constant `0^w` to block `0` and all internal `(g − r_last) · B`-bit alignment
  gaps (`0` gates), and run the globally minimum-gate symmetric cross-role shared preprocessing (`§4.1`,
  `G_P,j = 3 · C(K, 3) · B · U · (U − B)` XOR gates) to fill all live bits of blocks `1 .. N_blk − 1`.
- **Query:** Block-partitioned degree-3 query circuit with recursive balanced block decoders (§4.3): `G_Q = Q(K, b)`.
- **Answer (`j ∈ {1, 2}`):** Compute chunk nonzero flags `nz` via pure balanced OR trees (`K · (6 c_7 + 5 c_6)` gates).
  For each chunk-pair group `(h_2 < h_3, ci_2, ci_3)` starting at `start_0 ≥ 1`, compute `nz = nz_2 ∧ nz_3`, compute the
  reversed-mode local offset `idx_local = (2^{t_a} − 1) · (¬v_b) + (¬v_a)`, gate once into `idx_nz = nz ∧ idx_local`,
  and for each `grp ∈ [G]` (`start_t = start_0 + grp · stride`) compute the exact global block address
  `addr_t = (nz · start_t) + idx_nz` (hard-wired base `0`; equals `0` whenever `nz = 0` and `start_t + idx_local`
  whenever `nz = 1`, §4.2). Read all `R` blocks directly and XOR only the `U_bits = 3 · C(K, 3) · B · N_c^2` live
  fetched bits into the `m` derivative outputs with **zero output-masking AND gates** (`U_bits − m` XOR gates; the
  `(g − r_last) · B` alignment-gap wires of group `G − 1` are never wired to any gate!).
- **Reconstruct:** Output `y_out = ⊕_{k ∈ [m]} v_k ∧ (a_1[k] ⊕ a_2[k])` (`3m − 1` gates, §4.4).

---

## 2. Perfect Correctness (`ε_c = 0`)

**Lemma 1 (Exact zero-block address gating and unconditional address bounds).** For every `q ∈ {0, 1}^m` and every
read node `t ∈ [R]` belonging to chunk-pair group `(h_2 < h_3, ci_2, ci_3)` and group `grp ∈ [G]`:
1. If `nz = 0` (i.e. `v_2 = 0` or `v_3 = 0`), then `idx_nz = 0` and `nz · start_t = 0`, so `addr_t = 0 ∈ [0, N_blk)`.
   Read node `t` fetches block `0`, returning `0^w` (hence `0` on all live lanes `M_t(v_2, v_3)`) identically!
2. If `nz = 1` (i.e. `v_a ∈ {1, …, m_a}` and `v_b ∈ {1, …, m_b}`), then `u_a = m_a − v_a ∈ [0, m_a − 1]` and
   `u_b = m_b − v_b ∈ [0, m_b − 1]`, so `idx_nz = idx_local = m_a · u_b + u_a = slot_rev(v_a, v_b) ∈ [0, m_a m_b − 1]`,
   and `addr_t = start_t + slot_rev(v_a, v_b) ∈ [start_t, start_t + m_a m_b − 1] ⊆ [1, N_blk)`. Read node `t` fetches
   exact `M_t(v_2, v_3)` on its `g · B` (for `grp < G − 1`) or `r_last · B` (for `grp = G − 1`) live bits!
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

Every gate is a Boolean function of at most two input bits (cost 1); wires, fan-out, constants, and hard-wired constant
bases on read nodes are free (`rules.md` §3).

### 4.1 Preprocessing Circuit (`G_P,1 = G_P,2 = 3 · C(K, 3) · B · U · (U − B)`)

Block `0` (`0^w`) is written as hard-wired constants (`0` gates, `rules.md` §3). The `C(K, 3)` disjoint block triples
`0 ≤ h_a < h_b < h_c < K` compute all `3 · C(K, 3) · B · U^2` bilinear table bits via `build_preprocess_triple_sym`:
1. Shared 1D sums `Y_c, Y_b, Y_a` across Roles 1–3: `3 · B^2 · (U − B)` XOR gates per triple.
2. Disjoint role-specific 2D sums (`|v_1| ≥ 2 ∧ |v_2| ≥ 2`): `3 · B · (U − B)^2` XOR gates per triple.
Total: `3 · C(K, 3) · B · U · (U − B)` pairwise-distinct weight-`≥ 2` output XOR gates (`0` intermediate gates, exact
global minimum over all Boolean circuits, `0` ODCs and `0` duplicates).

### 4.2 Answer Circuit (`G_A,1 = G_A,2 = (U_bits − m) + K · (6 c_7 + 5 c_6) + G_addr_all(K, b, c_7, c_6, w)`)

1. **Stage 1 — Pure balanced OR-tree chunk preparation (`K · (6 c_7 + 5 c_6)` gates):**
   Each block `h ∈ [K]` computes `c_7` 7-bit OR trees (`6` gates each) and `c_6` 6-bit OR trees (`5` gates each).
2. **Stage 2 — Per-group zero-block address gating (`_emit_group_addr`, exact closed-form count `G_addr_all`):**
   For each chunk-pair group `(h_2 < h_3, ci_2, ci_3)` (`(t_a, t_b) ∈ {(7, 7), (7, 6), (6, 6)}`, `w_idx = t_a + t_b`,
   `stride = (2^{t_a} − 1)(2^{t_b} − 1)`, `max_idx = stride − 1 ≥ 2^{w_idx − 1}`, starting at `start_0 ≥ 1`):
   - Compute `nz = nz_a ∧ nz_b` (`1` gate) and reversed-mode `idx_local = ((¬v_b ≪ t_a) | ¬v_a) − (¬v_b)`
     (`g_sub = 2 t_a + 5 t_b − 4 ∈ {45, 40, 38}` subtractor gates: `2 + 5(t_b − 1) + 2(t_a − 1) + 1`).
   - Gate `idx_nz[j] = nz ∧ idx_local[j]` (`w_idx` AND gates, shared across all `G` groups) and lazily compute
     `idx_nz_comp[j] = nz ∧ ¬idx_local[j]` (`1` AND gate for each bit `j < w_idx` where at least one of the `G`
     offsets `start_t = start_0 + grp · stride` has bit `j` equal to `1`).
   - **Exact `(nz · start_t) + idx_nz` adder:** Because `idx_nz[j] ≤ nz` and every ripple carry `c_j ≤ nz` hold
     identically on all inputs (`nz = 0 ⇒ idx_nz = 0` and `c_j = 0`):
     - At bit `j < w_idx` with `a_j = (start_t ≫ j) & 1`, `M_2 = 2^{j+1}`, `a_lo = start_t mod M_2`:
       set `need_cout = (a_lo > 0) ∧ (min(M_2 − 1, max_idx) + a_lo ≥ M_2)`.
       - Note: whenever `a_j = 1`, we have `a_lo ≥ 2^j` and `max_idx ≥ 2^{w_idx − 1} ≥ 2^j`, so
         `min(M_2 − 1, max_idx) + a_lo ≥ 2^j + 2^j = M_2` holds **identically** (`need_cout ≡ True` whenever `a_j = 1`)!
         Moreover, for every `j < w_idx`, `need_cout ⇒ j + 1 < w_out = (start_t + max_idx).bit_length()` (for `j < w_idx − 1`,
         `w_out ≥ 12 > j + 1`; for `j = w_idx − 1`, `max_idx + a_lo ≥ 2^{w_idx} ⇒ start_t + max_idx ≥ 2^{w_idx} ⇒ w_out ≥ w_idx + 1`).
       - `c_j = 0, a_j = 0`: `sum_j = idx_nz[j]`, `c_{j+1} = 0` (`0` gates).
       - `c_j = 0, a_j = 1`: `sum_j = nz ⊕ idx_nz[j] = idx_nz_comp[j]`, `c_{j+1} = nz ∧ idx_nz[j] = idx_nz[j]` (`0` gates;
         and `c_{j+1}` is always needed since `a_j = 1 ⇒ need_cout = True`).
       - `c_j ≠ 0, a_j = 0`: `sum_j = idx_nz[j] ⊕ c_j` (`1` gate), `c_{j+1} = idx_nz[j] ∧ c_j` (`1` gate iff `need_cout`, else `0`).
       - `c_j ≠ 0, a_j = 1`: `sum_j = idx_nz_comp[j] ⊕ c_j` (`1` gate),
         `c_{j+1} = (nz ∧ idx_nz[j]) ∨ (nz ∧ c_j) ∨ (idx_nz[j] ∧ c_j) = idx_nz[j] ∨ c_j` (`1` gate; always needed since `a_j = 1`).
     - Above bit `w_idx − 1` (`j ≥ w_idx`):
       - If `c_{w_idx} = 0`: bit `j` is `nz` if `a_j = 1` else `0` (`0` gates).
       - If `c_{w_idx} ≠ 0`: let `r ≥ 0` be the number of consecutive `1` bits of `start_t` starting at bit `w_idx`.
         - All `r` bits `w_idx .. w_idx + r − 1` equal `nz ⊕ c_{w_idx} = nz ∧ ¬c_{w_idx}`. When `r ≥ 1`:
           if bit `w_idx − 1` of `start_t` is `1` and `(start_t mod 2^{w_idx − 1}) + max_idx < 2^{w_idx}`, then on
           `nz = 1`, `(idx_local mod 2^{w_idx − 1}) + (start_t mod 2^{w_idx − 1}) < 2^{w_idx − 1}` whenever
           `idx_local[w_idx − 1] = 1` (because `idx_local ≤ max_idx < 2^{w_idx} − (start_t mod 2^{w_idx − 1})`), whence
           `idx_nz[w_idx − 1] ∧ c_{w_idx − 1} ≡ 0`, so `c_{w_idx} = idx_nz[w_idx − 1] ∨ c_{w_idx − 1} = idx_nz[w_idx − 1] ⊕ c_{w_idx − 1}`
           and `nz ∧ ¬c_{w_idx} = idx_nz_comp[w_idx − 1] ⊕ c_{w_idx − 1} = sum_{w_idx − 1}` identically! Reusing
           `sum_{w_idx − 1}` costs `0` gates (and eliminates the unique possible duplicate!). Otherwise emit `1` shared
           gate `ow = nz ∧ ¬c_{w_idx}` fanned out to all `r` bits.
         - Bit `w_idx + r` (first `0` bit above `w_idx − 1`) is `c_{w_idx}` directly (`0` gates).
         - All bits `> w_idx + r` are `nz` if `a_j = 1` else `0` (`0` gates).

   **Lemma A1 (Exact closed-form reachable gate count and `2^{w_idx + 1}` periodicity of `build_group_addr`).**
   For every `(t_a, t_b) ∈ {(7, 7), (7, 6), (6, 6)}`, every `G ≥ 1`, and every `start_0 ≥ 1`, the number of distinct
   reachable gates in `build_group_addr(t_a, t_b, G, start_0)` equals **identically**:

       G_grp(t_a, t_b, G, start_0) = 1 + g_sub(t_a, t_b) + w_idx + popcount((⋁_{grp=0..G−1} start_t) mod 2^{w_idx})
                                     + |S_sum| + |S_cout| + |S_ow|,

   where `start_t = start_0 + grp · stride` (`grp ∈ [G]`), and the three finite residue sets are:
   - `S_sum = {(j, start_t mod 2^{j+1}) : grp ∈ [G], j ∈ [w_idx], carry_in(start_t, j) ≠ 0}`,
   - `S_cout = {(j, start_t mod 2^{j+1}) : grp ∈ [G], j ∈ [w_idx], carry_in(start_t, j) ≠ 0 ∧ need_cout(start_t, j)}`,
   - `S_ow = {start_t mod 2^{w_idx} : grp ∈ [G], carry_out(start_t, w_idx) ≠ 0 ∧ ((start_t ≫ w_idx) & 1) = 1 ∧ ¬reuse(start_t)}`,
   where `carry_in(start_t, j) ≠ 0 ⟺ ∃ i < j` with `((start_t ≫ i) & 1) = 1` and `need_cout` holds for every
   `i' ∈ [i, j − 1]` (equivalently `has_c` in `fast_group_addr_gates`), and
   `reuse(start_t) ⟺ ((start_t ≫ (w_idx − 1)) & 1) = 1 ∧ ((start_t mod 2^{w_idx − 1}) + max_idx < 2^{w_idx})`.
   In particular, `G_grp(t_a, t_b, G, start_0)` depends **solely** on `start_0 mod 2^{w_idx + 1}`.

   *Proof.*
   1. *100% reachability (0 dead gates):* Every gate in `nz` (`1`), the subtractor (`g_sub`), `idx_nz` (`w_idx`), and
      `get_comp(j)` (emitted iff bit `j` is `1` in some `start_t`) feeds at least one output wire: for `idx_nz[j]`,
      on `grp = 0` it feeds `out[j]` directly (`c_j = 0, a_j = 0`), or `carry_{j+1}` (`c_j = 0, a_j = 1`, which always
      propagates to `out[j+1]` or `out[w_idx + r]` since `need_cout = True`), or `sum_j = out[j]` (`c_j ≠ 0`). Every
      `sum_j` IS output wire `out[j]`. Every `carry_{j+1}` is created only when `need_cout = True`, feeding `sum_{j+1}`
      (if `j + 1 < w_idx`) or `out[w_idx + r]` (if `j + 1 = w_idx`, since `w_idx + r < w_out`). Every `ow` gate IS
      output wire `out[w_idx]`. Thus **every created gate is reachable from `outs`**.
   2. *Exact 1-to-1 structural CSE bijection (`_SignedCirc.memo`):*
      - All `1 + g_sub + w_idx + popcount(...)` prefix gates are pairwise distinct (disjoint input pairs: `(nz_a, nz_b)`,
        subtractor wires with no `nz`, and `(nz, idx_local[j])` with positive vs negated second literal).
      - No adder gate (`sum_j`, `carry_{j+1}`, `ow`) can collide with any prefix gate (prefix gates never take a carry
        wire, and `ow = nz ∧ ¬c_{w_idx}` takes `c_{w_idx}` which is never `idx_local[j]`).
      - By induction on `j = 0, …, w_idx − 1`, the wire ID of `carry_{j+1}` (when nonzero) is uniquely determined by
        `a_lo = start_t mod 2^{j+1}`: at the lowest `1`-bit `i` of `a_lo`, `carry_{i+1} = idx_nz[i]`; at each subsequent
        step `i' ∈ (i, j]`, `carry_{i'+1} = AND(idx_nz[i'], carry_{i'})` (`a_{i'} = 0`) or `OR(idx_nz[i'], carry_{i'})`
        (`a_{i'} = 1`), and since the Boolean function `[nz = 1 ∧ (idx_local mod 2^{i'+1}) + (start_t mod 2^{i'+1}) ≥ 2^{i'+1}]`
        is strictly monotone and pairwise distinct across all `start_t mod 2^{i'+1} > 0` with `need_cout = True`
        (because `idx_local` takes every integer in `[0, min(2^{i'+1} − 1, max_idx)]`!), distinct `a_lo` produce
        distinct wire IDs for `carry_{j+1}` (and distinct `(j, a_lo)` operate on distinct `idx_nz[j]` wires).
      - Likewise `sum_j` uses `(XOR, idx_nz[j] or idx_nz_comp[j], carry_j)` — distinct from `carry_{j+1}` (which uses
        `AND`/`OR`) and distinct across `(j, start_t mod 2^{j+1})` because `a_j` chooses `idx_nz[j]` vs `idx_nz_comp[j]`
        and `start_t mod 2^j` uniquely determines `carry_j`.
      - Finally, `ow = AND(nz, ~carry_{w_idx})` uses `nz` as one operand (unlike `sum_j` or `carry_{j+1}`), is emitted
        iff `carry_{w_idx} ≠ 0`, `r ≥ 1` (i.e. `((start_t ≫ w_idx) & 1) = 1`), and `¬reuse(start_t)`, and is uniquely
        determined by `start_t mod 2^{w_idx}`.
   3. *Exact `2^{w_idx + 1}` periodicity:* Every condition in `popcount`, `S_sum`, `S_cout`, and `S_ow` inspects ONLY
      bits `0 .. w_idx` of `start_t`, i.e., `start_t mod 2^{w_idx + 1}`. Hence `G_grp(t_a, t_b, G, start_0)` depends
      only on `start_0 mod 2^{w_idx + 1}`, so summing over `n` consecutive groups has cycle period
      `2^{w_idx + 1} / gcd(G · stride, 2^{w_idx + 1}) ≤ 2^{15}`, computed **exactly** by `_sum_group_addr_gates`. ∎

3. **Stage 3 — `R` block reads and unmasked XOR accumulation (`U_bits − m` gates):**
   Each read node `t ∈ [R]` takes `addr_t` with hard-wired constant base `0`, fetching `M_t(v_2, v_3)` directly (including
   `0^w` from block `0` when `nz = 0`). Only the live wires (`w` wires for `grp < G − 1`; `r_last · B` wires for
   `grp = G − 1`) are wired into the `m` output XOR trees: each of the `m = K · B` output coordinates `(h_1, l_1)` is
   the XOR of `C(K − 1, 2) · N_c^2` live read wires, costing `m · (C(K − 1, 2) · N_c^2 − 1) = U_bits − m` XOR gates
   total (with `0` output-masking AND gates and `0` gates on the trailing `(g − r_last) · B` alignment-gap bits!).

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

#### Part C — Recursive balanced block decoders (`K · D_blk(b)` gates) and query mask (`m` gates)

Define the ungated recursive balanced `2^k`-output one-hot decoder `decode_ungated(x[0..k−1])` for `k ≥ 1`:
- `k = 1`: return `[¬x_0, x_0]` (`D_ung(1) = 0` gates).
- `k ≥ 2`: split `k = a + (k − a)` with `a = ⌊k / 2⌋`, `b_lo = k − a = ⌈k / 2⌉`; recursively compute
  `hi = decode_ungated(x[b_lo..k−1])` (`2^a` literals) and `lo = decode_ungated(x[0..b_lo−1])` (`2^{b_lo}` literals),
  and form all `2^k` pairwise AND gates `hi[u] ∧ lo[v]`. Total gates:
  `D_ung(k) = D_ung(⌊k / 2⌋) + D_ung(⌈k / 2⌉) + 2^k`.

Define the `E`-enabled recursive balanced `2^k`-output decoder `decode_gated(E, x[0..k−1])` for `k ≥ 1`:
- `k = 1`: return `[E ∧ ¬x_0, E ∧ x_0]` (`D_blk(1) = 2` gates).
- `k ≥ 2`: recursively compute `hi = decode_gated(E, x[b_lo..k−1])` and `lo = decode_ungated(x[0..b_lo−1])`, and form
  all `2^k` pairwise AND gates `hi[u] ∧ lo[v]` (using `allow_neg_out = False` on the top output layer so every output
  wire has positive polarity with `0` standalone NOT gates). By induction on `k ≥ 1`,
  `D_blk(k) = D_blk(⌊k / 2⌋) + D_ung(⌈k / 2⌉) + 2^k = D_ung(k) + 2` (for example, `D_blk(10) = 1,122`,
  `D_blk(11) = 2,186`, `D_blk(12) = 4,274`, `D_blk(13) = 8,446`, saving `72` gates per block at `b = 12` over the flat
  2-level binary-tree decoder!).

*Irredundancy and exactness.* By induction on `k`, every gate in `decode_ungated` is a distinct minterm of its
sub-variables of support size `≥ 2`, every gate in `decode_gated` is `E` times a distinct minterm of its sub-variables
(disjoint from all ungated gates because `E` is independent of `l̃_p`), and across blocks `p ∈ [K]`, `p = 0` uses `l_1`
alone, `p = K − 1` uses `l_3` alone, and each `p ∈ [1, K − 2]` uses `l̃_p` depending on the distinct indicator
`(H_2[p], H_3[p])`; hence zero CSE collisions, zero dead gates, zero local ODCs, and zero standalone NOT gates occur.
Finally `q_2[k] = z[k] ⊕ v[k]` adds `m = K B` XOR gates, giving `G_Q = Q(K, b)`.

**Exact values for the 2 listed native points (`costs.py`):**

| `(K, b, c_7, c_6)` | `B` | `r_last/g` | `N_c` | `m = KB` | `n_0` | `R` | `Q_unrank(K)` | `D_blk(b)` | `G_Q` | `G_R` | `G_A` | `W` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| (207, 12, 580, 6) | 4,096 | 5/8 | 586 | 847,872 | 100,119,810,838,364,160 | 190,360,199,016 | 12,808 | 4,274 | 1,755,226 | 2,543,615 | 6,152,453,315,600,177 | 12,390,176,316,956,465 |
| (413, 11, 290, 3) | 2,048 | 11/16 | 293 | 845,824 | 100,121,580,364,890,112 | 189,900,391,772 | 29,919 | 2,186 | 1,796,634 | 2,537,471 | 6,152,550,625,035,966 | 12,375,206,662,620,862 |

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
   - **Alignment gaps on internal group-`(G − 1)` blocks (`r_last < g`):** Every internal group-`(G − 1)` record has
     live length `r_last · B > w / 2` (by the theorem hypothesis `2 · r_last > g`; e.g., `20,480 > 16,384` for `K207b12`
     and `22,528 > 16,384` for `K413b11`). Because `2 · (r_last · B) > w`, **no two** group-`(G − 1)` records can fit
     within a single `w`-bit block; packing them without the `(g − r_last) · B`-bit alignment gap forces subsequent
     records to straddle two `w`-bit blocks (doubling their block reads from `1` to `2`). Hence every internal
     `(g − r_last) · B`-bit alignment gap is explicitly exempted under `rules.md` §5 Kind 1 (*"nor are unused positions
     that the proof shows keep later records within their blocks"*).
   - **Zero trailing tail bits:** Because `grp = G − 1` is last in storage order, block `N_blk − 1` (the final block of
     `DS_j`) has NO later records; we therefore truncate `DS_j` immediately after its `r_last · B` live bits
     (`S_j = w · N_blk − (g − r_last) · B`), leaving **zero** unused bits at the end of `DS_j`.
   - Under `rules.md` §4.1, `U_j = 3 · C(K, 3) · B · N_c^2` excludes alignment gaps and counts only live read wires that
     feed XOR gates in `Answer_j`.
2. **Kind 2 (ignored/duplicate message bits):** `q_1, q_2` are `m` uniform bits; `a_1, a_2` are `m` pairwise-distinct
   quadratic partial derivatives all feeding `Reconstruct`.
3. **Kind 3 (removable gates/reads):**
   - `Preprocess_j`: exact global minimum (`3 · C(K, 3) · B · U · (U − B)` gates, `0` ODCs/duplicates).
   - `Query`: `0` NOTs, `0` dead gates, `0` local ODCs, `0` semantic duplicates across both `build_unrank3` and the
     recursive balanced block decoder `decode_block`.
   - `Answer_j`: `0` NOTs, `0` dead gates, `0` local ODCs, `0` semantic duplicates across ALL `2^{t_a + t_b}` inputs
     and ALL `G` output groups for `(6, 6)`, `(7, 6)`, and `(7, 7)`.
   - `Reconstruct`: `0` NOTs, `0` dead gates, `0` true-output ODCs.
4. **Kind 4 (static duplicate reads):** Every read node `t ∈ [R]` addresses a distinct table range when `nz = 1`, giving
   worst-case `B_j = R` and `U_j = 3 · C(K, 3) · B · N_c^2` (achieved on `q_j = 1^m`).
5. **Kind 5 (error-only subcircuits):** `ε_c = ε_p = 0`.

---

## 6. Verification Script (`costs.py`)

`python3 submission/costs.py <<< '{"mode": "small_case_test", "k": 17}'` verifies:
1. Exhaustive `build_unrank3` invariants (I1)–(I3) across `SMALL_K = 6..15` with `branches_covered: true` vs `PARAMS`;
2. Exhaustive `build_chunk_or(6)` and `build_chunk_or(7)`;
3. **100% exhaustive** functional correctness across **ALL** `2^{t_a + t_b}` inputs (`4,096` for `(6, 6)`, `8,192` for
   `(7, 6)`, `16,384` for `(7, 7)` — zero sampling!) and **ALL** `G_cnt` output groups (`0 .. G_cnt − 1`), 100% branch
   coverage of all 9 reachable branches of `_emit_group_addr`, exact `diff == 0` vs closed-form `fast_group_addr_gates`
   (Lemma A1), `0` dead gates, `0` local ODCs, and `0` existing-wire semantic duplicates;
4. Exact global minimum-gate & uniqueness verification of `build_preprocess_triple_sym`;
5. End-to-end 2-server PIR recovery at **both** an exact-divisible case `(K = 6, b = 5, c_7 = 2, c_6 = 3, w_sim = 64, g = 2, G = 2, r_last = 2)`
   and a **ceil-aligned padded-tail case** `(K = 9, b = 5, c_7 = 2, c_6 = 3, w_sim = 128, g = 4, G = 2, r_last = 3, 2 · r_last = 6 > 4)`
   using actual built `Query`, `build_answer_small` (asserting `actual == reachable == G_A_exact` and reachable read wires
   `== U_exact`, `q = 0^m` hits block `0` on all `R` reads, and `q = 1^m` hits `0` zero-block reads), and `Reconstruct`;
6. Exact `Q_total(6, b)` and `0` standalone NOT verification of the recursive balanced block decoder `D_blk(b) = D_ung(b) + 2`
   across `b = 2..8`.

---

## 7. Relation to Published Work and What Is New

- **Published foundations.** Two-server `O(n^{1/3})`-communication PIR builds on Chor–Goldreich–Kushilevitz–Sudan
  (1995/1998), Woodruff–Yekhanin (2005/2007), and Four-Russians subset-XOR preprocessing (Arlazarov–Dinic–Kronrod–Faradzev
  1970; Beimel–Ishai–Malkin 2000/2004).
- **Prior work in this benchmark.** Our validated submissions established (1) verbatim block-partitioned WY `D = 3`
  (`L = 4,313,745`, `C · L = 7.3150 × 10^{12}`, `W · L = 2.159 × 10^{24}`), and (2) Zero-Block Address-Gated Symmetric
  `(7, 6)` Bilinear Four-Russians requiring `g ∣ (K − 2)`: `pad(K418b11)` (`W · L = 5.6586 × 10^{22}`) and
  `pad(K834b10)` (`W · C = 2.1854 × 10^{22}`). Requiring `g ∣ (K − 2)` forced `K` to round up from `207` to `210` at
  `b = 12` (inflating `n_0`, `S`, and `W` by `+4.4%` and `C`, `L` by `+1.45%`), and the flat 2-level binary-tree decoder
  cost `D_blk(12) = 4,346` gates per block instead of `4,274`.
- **What is new here.**
  1. **Ceil-aligned slabs `G = ⌈(K − 2) / g⌉` with `2 · r_last > g` and final-block truncation:** Relaxing `g ∣ (K − 2)`
     to arbitrary `K ≥ 6` with `2 · r_last > g` unlocks the exact minimum `K = 207` at `b = 12` (`n_0 = 1.0012 × 10^{17}`
     vs `1.0456 × 10^{17}` at `K = 210`!), cutting `C(K, 2)` by `2.84%`, raising `c_7` from `562` to `580` (`N_c`: `589 → 586`),
     and skipping all `(g − r_last) · B` alignment-gap bits in `Answer_j` XOR trees (`G_A` uses `U_bits − m` instead of
     `w · R − m`). Simultaneously `2 · r_last > g` proves every internal alignment gap is necessary to avoid record
     straddling (`rules.md` §5 Kind 1), while truncating the final block of `DS_j` eliminates all trailing unused bits.
  2. **Recursive balanced one-hot block decoder (`D_blk(b) = D_ung(b) + 2`):** Replacing the flat binary-tree half-decoders
     with recursive midpoint-split product decoders (`D_ung(k) = D_ung(⌊k/2⌋) + D_ung(⌈k/2⌉) + 2^k`) saves `72` gates per
     block at `b = 12` (`14,904` gates across `K = 207` blocks!), driving `L` down to `4,298,841` and `C · L` down to
     `7.2897 × 10^{12}`.
  3. **Four simultaneous global records at `n = 10^{17}` (`pad(K207b12)`):**
     - `W · L = 53,263,397,948,561,446,957,065` (`5.3263e+22`, **`-5.87%`** below validated `5.6586e+22`),
     - `W · C = 21,010,567,148,421,023,784,960` (`2.1011e+22`, **`-3.86%`** below validated `2.1854e+22`),
     - `C · L = 7,289,733,832,704` (`7.2897e+12`, **`-0.35%`** below validated `7.3150e+12`),
     - `L = 4,298,841` (**`-14,904` gates / `-0.35%`** below validated `4,313,745`).
