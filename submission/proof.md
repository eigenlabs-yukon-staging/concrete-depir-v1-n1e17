# Weight-Trimmed Even-Degree Half-Storage Euler Finite-Difference Two-Server PIR with 3-Chunk Adaptive Table Ranking (`|y| ≥ D`, 4 KiB Records)

> Written against `rules.md` revision 6.4. Every circuit, correctness proof, privacy proof, no-padding argument, and
> exact integer cost below is completely self-contained over the entire declared parameter range.

Notation. `w = 2^{b_w}` (`b_w ≥ 6`, instantiated at `w = 2^{15} = 32768`, one 4 KiB block, for all benchmark native
points) is the power-of-two block size in bits. `C(a, b)` is a binomial coefficient (`0` if `b < 0` or `b > a`).
`V(m, r) = Σ_{s=0..r} C(m, s)` (`0` if `r < 0`). `T(p, c) = Σ_{j=max(0, c)..p} C(p, j)` (`2^p` if `c ≤ 0`, `0` if
`c > p`). For odd `L ≥ 5`, partition the canonical masks `{F ∈ {0, 1}^L : |F| ≤ r, (|¬F| > r ∨ F_0 = 0)}` into
singleton orbits (`C_sing(L, r) = Σ_{t=0..min(L, r), L − t > r} C(L, t)`) and paired orbits
(`C_pair(L, r) = Σ_{t=0..min(L, r), L − t ≤ r} C(L − 1, t)`), with `C_can(L, r) = C_sing(L, r) + C_pair(L, r)`.
`[m] = {0, …, m − 1}`. For `U ⊆ [m]`, `1_U ∈ {0, 1}^m` is its indicator vector, `e_p = 1_{p}`, and `|y| = Σ_{p=0..m−1} y_p`
is Hamming weight. All polynomial arithmetic is over `F_2` (`⊕` is XOR).

---

## 0. Theorem Statement

**Theorem (Weight-trimmed even-degree half-storage Euler FD two-server PIR with 3-chunk adaptive table ranking).**
Let `m, D, M_3, M_2, M_1, b_w` be integers with `w = 2^{b_w}` satisfying:
1. `b_w ≥ 6` (power-of-two block size `w = 2^{b_w} ≥ 64`, instantiated at `w = 2^{15} = 32768` for benchmark native
   points), `m ≥ 18`, even `D = 2r` with `10 ≤ D ≤ min(⌊2(m − 1)/3⌋, 2⌊(m − 8)/2⌋)` (hence `r ≥ 5`, `K = D − 1 ≥ 9`,
   `M = m − 1 ≥ 3r`, and `D_u = min(D, m − D) ≥ 8`);
2. `M_3 + M_2 + M_1 = M` with `M_3 ≥ 5` odd, `M_2 ≥ 5` odd, and `M_1 ≥ 5` (hence `M_1 ≡ M (mod 2)`);
3. `M_3 ≤ min(K − 4, M − K − 1)`, `M_3 + M_2 ≥ D + 2`, `M_1 ≤ K`, there exists `a_3 ∈ {0, …, M_3}` such that
   `T(M_2 + M_1, K − a_3)` is odd, and `N_store − T(M_2 + M_1, K) ≥ 2^{B_all − 1} + 2` (where `N_store = T(M, K)` and
   `B_all = ⌈log₂ N_store⌉`, hence `B_3 = B_all`);
4. **Non-degenerate tail packing at block size `w`**: with exact bit widths and exact consumed indicator sets (`§4.2.1`):
   - `B_3 = ⌊log₂(N_store − T(M_2 + M_1, K))⌋ + 1 = B_all`,
   - for `a_3 ∈ {0, …, M_3}` (`c_3 = K − a_3`): `w_2(c_3) = ⌊log₂(T(M_2 + M_1, c_3) − (1 if c_3 ≥ M_1 else T(M_1, c_3)))⌋ + 1`
     (note `w_2(c_3) ≥ 4` for all `a_3` since `M_3 ≤ M − K − 1`, and `w_{2,max} = max_{c_3} w_2(c_3) < B_all` by Lemma S1),
     `W_2 = Σ_{c_3} w_2(c_3)`,
   - for `c ∈ {0, …, M_1 − 1}`: `w_1(c) = ⌈log₂ T(M_1, c)⌉ ≥ 3`, `W_1 = Σ_{c=0..M_1−1} w_1(c)`,
   - `eq_dir = {a_2 ∈ [0, M_2] : max(0, K − (M_1 − 1) − M_3) ≤ a_2 ≤ min(M_2, K − 1)} ∪ ({M_2} if K − M_3 ≤ M_2 ≤ K else ∅)`,
     `ge_dir = {t ∈ [2, M_2 − 1] : K − M_3 ≤ t ≤ K}`,
     `eq_both = eq_dir ∪ {M_2 − a_2 : a_2 ∈ eq_dir}`, `ge_both = ge_dir ∪ {M_2 − t + 1 : t ∈ ge_dir}`,
   - `ind_3 = C_can(M_3, r) · (M_3 + 1)`, `L_3 = ind_3 + V(M_3, r) · B_3`,
   - `ind_2 = C_sing(M_2, r) · (|eq_dir| + |ge_dir|) + C_pair(M_2, r) · (|eq_both| + |ge_both|)`,
     `L_2 = ind_2 + V(M_2, r) · W_2`,
   - `L_1 = V(M_1, r) · W_1`,
   - for each `k ∈ {3, 2, 1}`: `q_k = ⌊L_k / w⌋`, `rem_k = L_k mod w`, and
     `s_k = max{s ∈ [0, M_k] : 2^s · rem_k ≤ w}` if `rem_k > 0` else `0`,
   we require `ind_3 ≤ q_3 · w`, `ind_2 ≤ q_2 · w`, and `M_k − s_k ≥ 5` whenever `rem_k > 0` (`k ∈ {3, 2, 1}`).

Put `n_0 = w · C(m, D)`, `R_main = V(M, r)`, and for each `k ∈ {3, 2, 1}`:
- `S_{idx,k} = q_k · 2^{M_k} + 1[rem_k > 0] · 2^{M_k − s_k}` blocks,
- `R_{idx,k} = q_k + 1[rem_k > 0]` read nodes,
- `U_{idx,k} = q_k · w + 1[rem_k > 0] · 2^{s_k} · rem_k` used bits,
- `G_{mux,k} = 1[rem_k > 0 ∧ s_k > 0] · 3 · (2^{s_k} − 1) · rem_k` mux gates.
Set `S_idx = S_{idx,3} + S_{idx,2} + S_{idx,1}`, `R_idx = R_{idx,3} + R_{idx,2} + R_{idx,1}`,
`U_idx = U_{idx,3} + U_{idx,2} + U_{idx,1}`, and `G_mux = G_{mux,3} + G_{mux,2} + G_{mux,1}`.

Then the symmetric two-server PIR protocol of Sections 1–4 below has **perfect correctness** (`ε_c = 0`, declared `"p"`)
and **perfect privacy** (`ε_p = 0`, declared `"p"`) for database size `n_0`, with identical per-server quantities (`j ∈ {1, 2}`):

| Quantity | Server `j ∈ {1, 2}` (layout `[IDX_3 | IDX_2 | IDX_1 | Main Table]`) |
|---|---|
| `S_j` (bits stored) | `w · (S_idx + T(M, K))` |
| `R_j` (read nodes) | `R_idx + R_main` |
| `B_j` (worst-case distinct blocks) | `R_idx + R_main` |
| `U_j` (worst-case stored bits used) | `U_idx + w · R_main` |
| `G_A,j` (answer gates) | `G_mux + G_layerA + G_layerB` (exact closed form, §4.2) |
| `G_P,j` (preprocessing gates) | `w · Z_even(m, D)` |
| `C_q,j`, `C_a,j` (message bits) | `M = m − 1`, `w · R_main` |

and exact client gate counts:
- `G_Q = Q(m, min(D, m − D))` (procedure-defined exact size of `build_query(m, D)`, §4.3),
- `G_R = G_pred(m, D) + w · (4 R_main − 1) + 3 · (w − 1)` (exact closed form, §4.4),

where:
- `G_layerA = V(M_3 + M_2, r) · ((2 W_2 − w_{2,max}) + 2 + 5(w_{2,max} − 1) + 2(B_all − 1 − w_{2,max}) + 1) + G_ind32(M_3, M_2, r, K, M_1)` (§4.2.3),
- `G_layerB = R_main · ((2 W_1 − M_1) + 2 + 5(M_1 − 1) + 2(B_all − 1 − M_1) + 1)` (§4.2.4),
- `Z_even(m, D) = Z(m, D) − Σ_{p=m−D..m−1} Σ_{a=D−(m−p)+1..p, a+m−p odd} C(p, a)`, with
  `Z(m, D) = Σ_{p=0..m−1} Σ_{t=1..min(D, m−p)} C(m − p − 1, t − 1) · (2^p − V(p, D − t))`,
- `G_pred(m, D) = g_base + 2 · (g_th + g_U + g_V) + 2 R_main` (exact closed form of §4.4):
  - `g_base = (6m − 3D − 4) + Σ_{s=2..r−1+1[r odd]} C(m, s) + m + (2r − 1 + 1[r odd]) · C(m, r) + Σ_{s ∈ {r−2, r−4, …}, s ≥ 1} (2m if s = 1 else (2s + 1) C(m, s))`,
  - `g_th = Σ_{i=1..M−1} Σ_{k=max(1, r−1−(M−1−i))..min(i+1, 3r−1)} 1[i < M − 1 ∨ k ≡ r − 1 (mod 2)] · (1 if k ∈ {1, i + 1} else 2)`,
  - `g_U = Σ_{s=2..r} (2s − 2) · (C(m, s) if s ≡ r (mod 2) else C(m − 1, s)) − C(D − 1, r) − r(r − 1) − 1[r even]`,
  - `g_V = Σ_{s ∈ {r, r−2, …}, s ≥ 1} 2s · C(m, s) − 2 C(D − 1, r) − 2 · 1[r even]`.

**Headline candidate at `n = 10^17` (`direct_sum(7 × m37D18 + 12 × m41D22)` at `w = 2^{15} = 32768`; listed in `costs.py` `direct_sums`):**
- Component `X = m37D18` (`m = 37, D = 18, r = 9, (M_3, M_2, M_1) = (13, 15, 8)`, `a = 7` copies):
  `n_0 = 579,096,802,099,200`, `N_store = T(36, 17) = 47,494,802,618`, `S_idx = 9,065,600` blocks (`R_idx = 287`),
  `S_j = 1,556,606,753,767,424`, `R_j = B_j = 135,143,083`, `U_j = 4,428,368,527,280`,
  `G_A,j = 37,559,820,708`, `G_P,j = 38,976,095,544,082,432`, `C_q,j = 36`, `C_a,j = 4,428,359,139,328`,
  `G_Q = 11,978`, `G_R = 17,726,179,066,949`.
- Component `Y = m41D22` (`m = 41, D = 22, r = 11, (M_3, M_2, M_1) = (17, 15, 8)`, `b = 12` copies):
  `n_0 = 8,017,106,377,113,600`, `N_store = T(40, 21) = 480,832,549,478`, `S_idx = 35,659,904` blocks (`R_idx = 547`),
  `S_j = 15,757,089,485,029,376`, `R_j = B_j = 3,533,048,119`, `U_j = 115,770,920,747,946`,
  `G_A,j = 970,857,393,922`, `G_P,j = 406,487,307,403,198,464`, `C_q,j = 40`, `C_a,j = 115,770,902,839,296`,
  `G_Q = 16,524`, `G_R = 463,495,101,334,113`.
- Combined `direct_sum` (`7 × m37D18 + 12 × m41D22`, total capacity `n_0 = 100,258,954,140,057,600 ≥ 10^17`):
  - `S_1 = S_2 = 199,981,321,096,724,480` (`1.99981 n ≤ 2n`)
  - `R_1 = R_2 = B_1 = B_2 = 43,342,579,009`, `U_1 = U_2 = 1,420,249,628,666,312`
  - `G_A,1 = G_A,2 = 11,913,207,472,020` (`0.84%` of `W`)
  - `G_P,1 = G_P,2 = 5,150,680,357,646,958,592`, `P_1 = P_2 = 5,350,661,678,743,683,072`
  - `C_q,j = 76`, `C_a,j = 1,420,249,348,046,848` (`C = 1,420,249,348,046,924`)
  - **Exact scored costs (matching `costs.py` `direct_sums` and `depir_point` checker):**
    - `W = 1,432,162,836,438,932`
    - `S = 199,981,321,096,724,480`
    - `C = 1,420,249,348,046,924`
    - `L = 5,686,024,469,507,926`
    - `P = 5,350,661,678,743,683,072`

---

## 1. Storage Layout and Protocol Overview

### 1.1 Index, Homogeneous Polynomials, and Even-Weight Tail Equivalence
Because `w = 2^{b_w}` is a power of two throughout the theorem domain (`b_w ≥ 6`; `b_w = 15` for 4 KiB blocks), the
query index `i ∈ [n_0]` splits by **pure wiring** (`0` Boolean gates) into copy index `c = i mod w ∈ [w]` (the low
`b_w` input wires) and rank `s = ⌊i / w⌋ ∈ [C(m, D)]` (the remaining `⌈log₂ C(m, D)⌉` wires). When `D ≤ m/2`, `s` is
the colex rank of `S ∈ C([m], D)`; when `D > m/2`, `s` is the colex rank of the complement `S̄ = [m] \ S ∈ C([m], m − D)`
(a bijection since `C(m, D) = C(m, m − D)`). For each copy `c ∈ [w]`, define the homogeneous degree-`D` multilinear
polynomial over `F_2`:

    f_c(y) = ⊕_{|T| = D} a^c_T · Π_{p ∈ T} y_p,     a^c_T = x_{w · idx(T) + c},     y ∈ {0, 1}^m.

Denote by `f(y) = (f_0(y), …, f_{w−1}(y)) ∈ {0, 1}^w` the `w`-bit block at `y ∈ {0, 1}^m`. Since every monomial has
degree `D`, `f(y) = 0^w` identically whenever `|y| < D`.

For any even-weight vector `y = (y_0, y_1, …, y_{m−1}) ∈ {0, 1}^m`, coordinate `y_0 = y_1 ⊕ … ⊕ y_{m−1}` is uniquely
determined by the `M = m − 1`-bit tail `u = (y_1, …, y_{m−1}) ∈ {0, 1}^M`. Because `D` is even:
- if `|u| ≥ D`, then `|y| ≥ |u| ≥ D`;
- if `|u| = D − 1` (odd), then `y_0 = 1`, so `|y| = D`;
- if `|u| ≤ D − 2`, then `|y| ≤ D − 2 < D`.

Hence **`|y| ≥ D ⟺ |u| ≥ K`** (where `K = D − 1`), and the number of nonzero even-weight blocks is
`N_store = T(M, K) = Σ_{j=K..M} C(M, j)`.

### 1.2 3-Chunk Adaptive Bijection and Storage Layout (`DS_1 = DS_2`)
Partition `u ∈ {0, 1}^M` into three contiguous chunks `u = (u_3, u_2, u_1)` of lengths `M_3, M_2, M_1` (`M_3 + M_2 + M_1 = M`).
Using the deterministic bucket orderings `ord_3` on `{0, 1}^{M_3}`, `ord_2[c_3]` on `{0, 1}^{M_2}` (for each
`c_3 ∈ {K − M_3, …, K}`), and `phi_1[c]` on `{0, 1}^{M_1}` (for each `c ∈ {0, …, M_1 − 1}`) constructed in §4.2.1,
define for every `u = (u_3, u_2, u_1) ∈ {0, 1}^M`:

    idx_3c(u_3, u_2, u_1) = base_3(u_3) + base_2[K − |u_3|](u_2) + phi_1_term(u_3, u_2, u_1),

where `phi_1_term(u_3, u_2, u_1) = phi_1[max(0, K − |u_3| − |u_2|)](u_1)` if `K − |u_3| − |u_2| ≤ M_1 − 1`, and `0` otherwise.

**Lemma 1 (3-chunk bijection on `|u| ≥ K` and unconditional in-bounds property on all `{0, 1}^M`).**
1. Restricted to `{u ∈ {0, 1}^M : |u| ≥ K}`, `idx_3c` is a bijection onto `[0, T(M, K))`.
2. For **every** `u ∈ {0, 1}^M` (including `|u| < K`), `0 ≤ idx_3c(u) < T(M, K)`.

*Proof.*
1. By construction (§4.2.1), `ord_3` partitions `[0, T(M, K))` into pairwise disjoint contiguous intervals
   `I_3(u_3) = [base_3(u_3), base_3(u_3) + T(M_2 + M_1, K − |u_3|))` across all `u_3 ∈ {0, 1}^{M_3}` (summing to
   `Σ_{u_3} T(M_2 + M_1, K − |u_3|) = T(M, K)`). For each `c_3 = K − |u_3|` (note `4 ≤ c_3 ≤ M_2 + M_1 − 1` since
   `M_3 ≤ min(K − 4, M − K − 1)`), `ord_2[c_3]` partitions `[0, T(M_2 + M_1, c_3))` into pairwise disjoint contiguous
   intervals `I_2(c_3, u_2) = [base_2[c_3](u_2), base_2[c_3](u_2) + T(M_1, c_3 − |u_2|))` across all `u_2` with
   `T(M_1, c_3 − |u_2|) > 0` (summing to `T(M_2 + M_1, c_3)`). Finally, for any `(u_3, u_2)` with `c_2 = c_3 − |u_2| ≤ M_1`:
   - if `c_2 = M_1`, `T(M_1, M_1) = 1` (uniquely `u_1 = 1^{M_1}` has `|u_1| ≥ M_1`) and `phi_1_term = 0 ∈ [0, 1)`;
   - if `c_2 ≤ M_1 − 1`, put `c = max(0, c_2) ∈ {0, …, M_1 − 1}`; then `phi_1[c]` bijects `{u_1 : |u_1| ≥ c}` onto
     `[0, T(M_1, c))`.
   Thus `(u_3, u_2, u_1) ↦ idx_3c(u)` maps `{|u| ≥ K}` bijectively onto `[0, T(M, K))`.
2. For any `u` with `|u| < K`, put `c_3 = K − |u_3|` and `c_2 = c_3 − |u_2|`.
   - If `c_2 ≥ M_1`, `phi_1_term = 0`, and by construction `0 ≤ base_2[c_3](u_2) ≤ max_b2(c_3) < T(M_2 + M_1, c_3)`
     (including for `u_2` with `T(M_1, c_2) = 0`, which receive deterministic pseudorandom values in `[0, max_b2(c_3)]`).
     Hence `idx_3c(u) = base_3(u_3) + base_2[c_3](u_2) < base_3(u_3) + T(M_2 + M_1, c_3) ≤ T(M, K)`.
   - If `c_2 ≤ M_1 − 1`, put `c = max(0, c_2)`; then `T(M_1, c_2) = T(M_1, c) > 0`, so `I_2(c_3, u_2)` is a valid
     interval of size `T(M_1, c)` inside `[0, T(M_2 + M_1, c_3))`, and by construction `phi_1[c](u_1) ∈ [0, T(M_1, c))`
     for **all** `u_1 ∈ {0, 1}^{M_1}` (including `|u_1| < c`). Hence `idx_3c(u) ∈ I_3(u_3) ⊆ [0, T(M, K))`. ∎

**Storage layout (`DS_1 = DS_2`, total `S_j = w · (S_idx + N_store)` bits):**
Each server stores four contiguous block-aligned regions:
1. `IDX_3` (`S_{idx,3}` blocks, base `0`): constant index table for `q_3 ∈ {0, 1}^{M_3}` (§4.2.1–§4.2.2),
2. `IDX_2` (`S_{idx,2}` blocks, base `S_{idx,3}`): constant index table for `q_2 ∈ {0, 1}^{M_2}`,
3. `IDX_1` (`S_{idx,1}` blocks, base `S_{idx,3} + S_{idx,2}`): constant index table for `q_1 ∈ {0, 1}^{M_1}`,
4. **Main Table** (`N_store = T(M, K)` full `w`-bit blocks, constant base `BASE_MAIN = S_idx`): block `BASE_MAIN + idx_3c(y_1, …, y_{m−1})` stores the `w`-bit evaluation `f(y)` for every even-weight `y` with `|y| ≥ D`.

Because `IDX_3, IDX_2, IDX_1` depend only on the public parameters `(m, D, M_3, M_2, M_1, w)` and not on the database `x`,
`Preprocess_j` writes them as hard-wired constants at `0` Boolean gates (`rules.md` §3), while charging `1` per bit in
`S_j` and `P_j`. Because the Main Table lies at the end and every main-table block is 100% full (`w` bits), `S_j` is an
exact multiple of `w` (`align_up(S_j) = S_j`).

### 1.3 Protocol
1. **`Query(s; z_tail)`:** Draw `M = m − 1` fair coins `z_tail = (z_1, …, z_M)`. Compute `v_raw` via
   `build_unrank(c, s, m, min(D, m − D))` (§4.3). Send `q_1 = z_tail` to Server 1 (pure wiring) and
   `q_2 = z_tail ⊕ v_tail` to Server 2 (`M` XOR/XNOR gates). Keep `(v_raw, z_tail, q_2, c)` in client state.
   Implicitly define `q^(1) = (z_0, z_1, …, z_M)` with `z_0 = (r mod 2) ⊕ z_1 ⊕ … ⊕ z_M` (`|q^(1)| ≡ r (mod 2)`) and
   `q^(2) = q^(1) ⊕ 1_S` (`|q^(2)| ≡ r (mod 2)` since `D = 2r` is even).
2. **`Answer_j(DS_j, q_j)` (`j ∈ {1, 2}`):** Split `q_j = (q_{j,3}, q_{j,2}, q_{j,1})`.
   - *Round-1 index reads (`R_idx` read nodes):* Read the `R_{idx,k}` blocks of `IDX_k` addressed directly by `q_{j,k}`
     (or its high `M_k − s_k` bits for a packed tail block, followed by a `2^{s_k}`-to-1 mux on `rem_k` bits; §4.2.2).
   - *Layer A + Layer B address computation (`G_layerA + G_layerB` gates):* Compute `addr(F_tail) = idx_3c(q_j ⊕ 1_{F_tail}) ∈ [0, N_store)`
     for all `R_main = V(M, r)` subsets `F_tail ⊆ [M]` with `|F_tail| ≤ r` (§4.2.3–§4.2.4).
   - *Round-2 adaptive main-table reads (`R_main` read nodes):* Read `b_j(F) = DS_j[BASE_MAIN + addr(F_tail)]` (adding the
     hard-wired constant `BASE_MAIN = S_idx` is free by `rules.md` §3) and return the `R_main` blocks (`C_a,j = w · R_main`).
3. **`Reconstruct(state, a_1, a_2)`:** Compute the `2 R_main` masked predicates `α'_j(F) = α_j(F) ∧ [|q^(j) ⊕ 1_F| ≥ D]`
   (§4.4), compute `⊕_F (α'_1(F) ∧ b_1(F) ⊕ α'_2(F) ∧ b_2(F))` bitwise across all `w` copies (`w · (4 R_main − 1)` gates),
   and select bit `c` via a `w`-to-1 multiplexer tree (`3(w − 1)` gates).

---

## 2. Correctness (Perfect, `ε_c = 0`)

**Lemma 2 (Even-degree Euler finite-difference identity over `F_2`).**
Let `D = 2r ≥ 4` be even, `S ∈ C([m], D)`, `q^(1) ∈ {0, 1}^m` with `|q^(1)| ≡ r (mod 2)`, and `q^(2) = q^(1) ⊕ 1_S`.
Put `a* = min(S)`, `h_a = q^(1)_a ⊕ [a = a*]` (`a ∈ [m]`), `β = ⊕_{p ∈ S} q^(1)_p`, and `g_p = [p ∉ S] ∧ q^(1)_p`.
For each `F ⊆ [m]` with `|F| ≤ r` and `|F| ≡ r (mod 2)`, define:
- For `|F| = r`: `α_1(F) = ([F \ {F_0} ⊆ S] ∧ h_{F_0}) ⊕ ⊕_{p ∈ F \ {F_0}} ([F \ {p} ⊆ S] ∧ q^(1)_p)`, and
  `α_2(F) = α_1(F) ⊕ 1[r odd] · [F ⊆ S]`.
- For `|F| = 0`: `α_1(∅) = α_2(∅) = ¬β`.
- For `1 ≤ |F| ≤ r − 2`: `α_1(F) = α_2(F) = ([F ⊆ S] ∧ (β ⊕ 1[r even])) ⊕ ⊕_{p ∈ F} ([F \ {p} ⊆ S] ∧ g_p)`.
Then for every homogeneous degree-`D` polynomial `f_c`:

    a^c_S = ⊕_{|F| ≤ r, |F| ≡ r (2)} (α_1(F) · f_c(q^(1) ⊕ 1_F) ⊕ α_2(F) · f_c(q^(2) ⊕ 1_F)).

*Proof.* By linearity it suffices to check one monomial `Π_{p ∈ T} y_p` (`|T| = D`), giving `⊕_{U ⊆ S} f_c(q^(1) ⊕ 1_U) = a^c_S`.
Partition `2^S` into `|U| < r` (assigned to Server 1 via `E = U`), `|U| > r` (assigned to Server 2 via `E = S \ U`),
and `|U| = r` (split by `a* ∈ U` to Server 1 via `E = U` and `a* ∉ U` to Server 2 via `E = S \ U`, which contains `a*`).
Thus `a^c_S = Σ_1 ⊕ Σ_2` where `Σ_j` sums `f_c(q^(j) ⊕ 1_E)` over all `E ⊆ S` with `|E| ≤ r − 1`, plus all `E ⊆ S` with
`|E| = r` and `a* ∈ E`. For every `|E| ≢ r (mod 2)` (`|E| ≤ r − 1`), `y = q^(j) ⊕ 1_E` has odd weight; by Euler's
homogeneous identity over `F_2` for even degree `D`, `⊕_{p ∈ supp(y)} f_c(y ⊕ e_p) = (|y| − D mod 2) f_c(y) = f_c(y)`.
Replacing each odd-weight term by its even-weight neighbors `q^(j) ⊕ 1_F` (`|F| ≤ r, |F| ≡ r (mod 2)`), collecting the
coefficients from `E = F \ {p}` (`q^(j)_p = 1`) and `E = F ∪ {p}` (`q^(j)_p = 0`, using `β_2 = β` since `D` is even),
and adding the direct `|E| = r, a* ∈ E` term yields the exact formulas `α_1(F), α_2(F)` for all even `D = 2r ≥ 4`. ∎

**Lemma 3 (Exact equivalence under weight-trimmed storage and `V_j(F)` masking).**
For every `S ∈ C([m], D)`, every `z_tail ∈ {0, 1}^M`, every server `j ∈ {1, 2}`, and every `F ⊆ [m]` with
`|F| ≤ r, |F| ≡ r (mod 2)`: let `y = q^(j) ⊕ 1_F` (even weight), `b_j(F) = DS_j[BASE_MAIN + idx_3c(y_1, …, y_M)]`, and
`V_j(F) = [|y| ≥ D]`. By Lemma 1(2), every read address lies strictly in `[BASE_MAIN, BASE_MAIN + N_store) ⊆ [0, S_j / w)`.
When `|y| ≥ D`, `|y_tail| ≥ K`, so Lemma 1(1) gives `b_j(F) = f(y)` and `V_j(F) = 1`; when `|y| < D`, `V_j(F) = 0` and
`f(y) = 0^w`, so `(α_j(F) ∧ V_j(F)) ∧ b_j(F) = 0^w = α_j(F) ∧ f(y)`. Thus `Reconstruct` outputs `a^c_S = x_i` with
probability `1` (`ε_c = 0`). ∎

**Lemma 4 (100% storage-bit utilization and exact worst-case `B_j, U_j`).**
1. *Every stored bit outside `< w / 2` tail alignment gaps is actively consumed by a gate in `Answer_j`:*
   As `q_j` ranges over `{0, 1}^M`, `q_{j,k}` ranges over all `{0, 1}^{M_k}`, reading every full and tail block of
   `IDX_k` (`k ∈ {3, 2, 1}`). Within each `L_k`-bit record:
   - In `IDX_3`: since `M_3 ≤ M − K − 1`, `c_3 = K − a_3 ≤ M_2 + M_1 − 1`, so `T(M_2 + M_1, c_3) ≥ M_2 + M_1 + 1 ≥ 11`
     and `w_2(c_3) ≥ 4 ≥ 1` for **every** `a_3 ∈ {0, …, M_3}`. Hence Layer A pair `(F_c, 0)` (`|F_c| ≤ r`) consumes
     all `M_3 + 1` indicator bits `ind_3(F_c)[0..M_3]` inside `b2_mux`, and pair `(F_3, 0)` consumes all `B_3` bits of
     `base_3(F_3)` inside `addA`.
   - In `IDX_2`: Layer A pair `(0, F_2)` (`|F_2| ≤ r`) consumes all `W_2` bits of `base_2[K − a_3](F_2)` inside `b2_mux`.
     For each canonical mask `F_c` (`|F_c| ≤ r`), direct access (`fl = 0`, always present via `(0, F_c)`) reads
     `ind2_eq(F_c)[a_2]` for every `a_2 ∈ eq_dir` (as `c ∈ [1, M_1 − 1]` and `a_3 ∈ [0, M_3]` cover every sum
     `c + a_3 ∈ [1, M_1 − 1 + M_3]`, plus `t = K − a_3 = M_2` when `K − M_3 ≤ M_2 ≤ K`) and reads `ind2_ge(F_c)[t]` for
     every `t ∈ ge_dir` (since `M_3 ≤ K − 4 ⇒ K − M_3 ≥ 4 ≥ 2` and `M_3 + M_2 ≥ D + 2 ⇒ K − M_3 ≤ M_2 − 3`).
     Complement access (`fl = 1`) occurs **if and only if** `|¬F_c| = M_2 − |F_c| ≤ r` (via `(0, ¬F_c)`), reading
     exactly `{M_2 − a_2 : a_2 ∈ eq_dir}` and `{M_2 − t + 1 : t ∈ ge_dir}`. Storing `(eq_dir, ge_dir)` on singleton
     orbits and `(eq_both, ge_both)` on paired orbits ensures **100.000% of stored `IDX_2` bits feed Layer A gates**
     (`0` unused bits!).
   - In `IDX_1`: Layer B leaf `(0, 0, F_1)` (`|F_1| ≤ r`) consumes all `W_1` bits of `phi_1[c](F_1)` (`w_1(c) ≥ 3 ≥ 1`).
   - In Main Table: on `F_tail = ∅`, `q_j ⊕ 1_{F_tail} = q_j` covers all `{u : |u| ≥ K}`, so by Lemma 1(1) every block
     of the Main Table is read and forwarded to `a_j`.
2. *Worst-case `B_j = R_idx + R_main` and `U_j = U_idx + w · R_main`:* The `R_idx` index reads target disjoint sub-tables,
   and on a maximum-weight valid query `q^(j)` (`|q^(j)| ∈ {m − 1, m}`), every `|F| ≤ r` satisfies
   `|q^(j) ⊕ 1_F| ≥ (m − 1) − r ≥ 2r = D` (since `M ≥ 3r`), hitting `R_main` pairwise distinct Main Table blocks by
   Lemma 1(1). Counting all active bits (excluding `< w / 2` tail alignment gaps) gives exact `U_j = U_idx + w · R_main`
   (`rules.md` §4.1). ∎

---

## 3. Privacy (Perfect, `ε_p = 0`)

`Query` draws `z_tail ∈ {0, 1}^M` uniformly at random (`M` fair coins). Server 1 receives `q_1 = z_tail` (uniform on
`{0, 1}^M`, independent of `i`). For every fixed `i` (hence fixed `v_tail`), `q_2 = z_tail ⊕ v_tail` is a bijection of
`z_tail` and therefore also uniform on `{0, 1}^M`, independent of `i`. Thus `ε_p = 0` (`kp = "p"`). ∎

---

## 4. Circuits and Exact Gate Counts

### 4.1 Preprocessing Circuit (`G_P,1 = G_P,2 = w · Z_even(m, D)`)
For each copy `c ∈ [w]` independently, `Preprocess_j` evaluates the `m`-dimensional Boolean Möbius transform on the
initial array `A[T] = a^c_T` (`|T| = D`, `0` elsewhere), updating `A[y] ← A[y] ⊕ A[y ⊕ e_p]` for `p = 0, …, m − 1` only
where both operands are structurally nonzero, and pruning backward from the stored even-weight outputs `{y : |y| ≥ D, |y| even}`.
The forward nonzero XOR count is `Z(m, D) = Σ_{p=0..m−1} Σ_{t=1..min(D, m−p)} C(m − p − 1, t − 1) · (2^p − V(p, D − t))`,
and subtracting the odd-weight dead gates at layers `p ≥ m − D` whose upper bits `y_{p+1..m−1}` are all `1` yields exact
`Z_even(m, D)` per copy (verified against explicit backward-DCE DAG simulation in `small_case_test()`). Each even-weight
output `y` (`|y| ≥ D`) is wired directly to bit `c` of Main Table block `BASE_MAIN + idx_3c(y_tail)`. The constant index
tables `IDX_3, IDX_2, IDX_1` require `0` Boolean gates (`rules.md` §3). Total: `G_P,1 = G_P,2 = w · Z_even(m, D)`.

### 4.2 Answer Circuit (`G_A,j = G_mux + G_layerA + G_layerB`) — 3-Chunk Adaptive Table Ranking

#### 4.2.1 Unconditional Bit-Width Bound, Constructive Straddling, and Index Tables `IDX_3, IDX_2, IDX_1`

**Lemma S1 (`w_{2,max} < B_all` unconditionally).** Across the entire theorem domain, `w_{2,max} ≤ B_all − 1 < B_all`.
*Proof.* Put `p = M_2 + M_1` and `c = K − M_3`. Because `M_3 ≥ 5` and `K = D − 1 < 2M / 3`, we have
`c + 1 = K − M_3 + 1 ≤ K − 4 < 2M / 3 < 2(M − K) = 2(p − c)`. Hence `C(p, c) / C(p, c + 1) = (c + 1) / (p − c) < 2`,
so `T(p, c) = C(p, c) + T(p, c + 1) < 3 · T(p, c + 1)`, i.e., `T(p, c + 1) > T(p, c) / 3`. Therefore:

    N_store = Σ_{a_3=0..M_3} C(M_3, a_3) · T(p, K − a_3) ≥ T(p, c) + M_3 · T(p, c + 1) > (1 + 5/3) T(p, c) > 2 · T(p, c).

Thus `max_b2(c) < T(p, c) < N_store / 2 < 2^{B_all − 1}`, yielding `w_{2,max} = w_2(c) ≤ B_all − 1 < B_all`. ∎

**Lemma S2 (Unconditional constructive straddling of `2^{B_all − 1}` in `ord_3` and `ord_2[c_3*]`).**
Using arbitrary-width BLAKE2b indexing (`idx.to_bytes(max(1, (idx.bit_length() + 7) // 8), "little")`, never overflowing
for any `M_k`), `build_3chunk_tables` deterministically constructs `ord_3`, `ord_2[c_3]`, and `phi_1[c]` such that:
1. `0^{M_3}` is last in `ord_3`, giving `max(base_3) = max_b3 = N_store − T(M_2 + M_1, K) ≥ 2^{B_all − 1} + 2` (Condition 3),
   hence exact bit width `B_3 = B_all`;
2. `last_u2` (`(1 ≪ (c_3 − M_1)) − 1` of size `1` if `c_3 ≥ M_1`, or `0^{M_2}` of size `T(M_1, c_3)` if `c_3 < M_1`) is
   last in `ord_2[c_3]` (`last_u2 ≠ 1^{M_2}` since `c_3 ≤ K ≤ M_2 + M_1 − 1`), giving exact `max(base_2[c_3]) = max_b2(c_3)`;
3. There exists `(u_3*, u_2*)` with `base_3(u_3*) < 2^{B_all − 1} < base_3(u_3*) + T(M_2 + M_1, c_3*)` AND
   `base_3(u_3*) + base_2[c_3*](u_2*) < 2^{B_all − 1} < base_3(u_3*) + base_2[c_3*](u_2*) + T(M_1, c_3* − |u_2*|)`
   (`c_3* = K − |u_3*|`), guaranteeing genuine carry propagation into bit `B_all − 1` in **both** Layer A and Layer B.

*Proof.* Put `H = 2^{B_all − 1}`, `big_3 = 1^{M_3}`, `B = T(p, K − M_3)`. Every element `u ≠ big_3` of `rest_3`
(a shuffle of `{0, 1}^{M_3} \ {0^{M_3}, big_3}`, length `L = 2^{M_3} − 2 ≥ 30`) has size
`sz(u) ≤ T(p, K − M_3 + 1) = B − C(p, K − M_3) ≤ B − C(10, 4) = B − 210`. Let `0 = P_0 < … < P_L = max_b3 − B` be the
prefix sums of `rest_3`, and let `k` be the largest index with `P_k < H` (exists since `P_0 = 0 < H`). Inserting `big_3`
at `k` (keeping `0^{M_3}` last) gives `base_3(big_3) = P_k < H` and `P_k + B ≥ H + 2` (since `P_{k+1} ≥ H` gives
`P_k + B ≥ H + 210` if `k < L`, and `P_L + B = max_b3 ≥ H + 2` if `k = L`). Thus `target = H − P_k ∈ [1, B − 2]`.
If `target = max_b2(K − M_3)` (possible only when `c_3* = K − M_3 < M_1`, since `c_3* ≥ M_1 ⇒ max_b2 = B − 1 > target`):
- If `k = L`, then `max_b3 − H = T(M_1, c_3*)`; placing `big_3` at index `0` and `u_3' = big_3 ⊕ 1` (weight `M_3 − 1`,
  size `B' = T(p, c_3* + 1) ≥ M_2 · T(M_1, c_3*) ≥ 5 T(M_1, c_3*)`) at index `L` (before `0^{M_3}`) gives
  `target' = B' − T(M_1, c_3*) ∈ [1, max_b2(c_3* + 1) − 1]` strictly (since `T(M_1, c_3*) > T(M_1, c_3* + 1)` and `T(M_1, c_3*) ≥ 6`).
- If `k < L`, note `k ≥ 1` (as `max_b2 < B < H` by Lemma S1). Let `v_k = rest_3[k]`. Because `rest_3` has `M_3 − 1 ≥ 4`
  distinct weights/sizes, one of four exhaustive cases holds:
  (i) some `u_a ∈ rest_3[:k]` has `sz(u_a) > sz(v_k)`: swap `u_a` with `v_k` (`P'_k < P_k < H ≤ P'_{k+1} = P_{k+1}`, so
  new largest `< H` is `P'_k < P_k`, and `P'_k + B ≥ H + 210`);
  (ii) some `u_a ∈ rest_3[:k]` has `sz(u_a) < sz(v_k)`: move `u_a` to the end of `rest_3` (`P'_{k−1} = P_k − sz(u_a) < P_k < P'_k = P_k + sz(v_k) − sz(u_a)`,
  so new largest `< H` is `≥ P'_k > P_k` if `P'_k < H`, else `P'_{k−1} < P_k` with `P'_{k−1} + B ≥ H + 210`);
  (iii) all `rest_3[:k]` have size `sz(v_k)` and some `u_b ∈ rest_3[k+1:]` has `sz(u_b) < sz(v_k)`: swap `rest_3[k−1]`
  with `u_b` (`P'_k < P_k < P'_{k+1} = P_k + sz(u_b)`, giving `≠ P_k` and `+ B ≥ H + 210`);
  (iv) all `rest_3[:k]` have size `sz(v_k)` and some `u_b ∈ rest_3[k+1:]` has `sz(u_b) > sz(v_k)`: swap `v_k` with `u_b`
  and move `rest_3[k−1]` to the end (identical to (ii) with `sz(u_b) > sz(v_k)`).
In every case, `u_3*` has `target = H − base_3(u_3*) ∈ [1, sz(u_3*) − 2] \ {max_b2(c_3*)}`.

Now in `ord_2[c_3*]` (keeping `last_u2` last):
- If `target > max_b2(c_3*)`, then `last_u2` itself strictly straddles `target` (`max_b2(c_3*) < target < sz(u_3*)`).
- If `target < max_b2(c_3*)`, put `big_2 = 1^{M_2}` (size `2^{M_1} ≥ 32`) and let `0 = Q_0 < … < Q_R = max_b2(c_3*) − 2^{M_1}`
  be the prefix sums of shuffled `rest_2 = pos_u2 \ {last_u2, big_2}`. Let `j` be the largest index with `Q_j < target`.
  If `Q_j + 2^{M_1} > target` (automatically true when `j = R`), inserting `big_2` at `j` straddles `target`.
  Otherwise `Q_{j+1} = target` and `sz(rest_2[j]) = 2^{M_1}` (`Q_j = target − 2^{M_1}`). Since `M_3 + M_2 ≥ D + 2 = K + 3`
  and `c_3* ≤ K − M_3 + 1 ≤ M_2 − 2`, there are `C(M_2, c_3* − 1) ≥ 10` elements `u_s ∈ rest_2` of weight `c_3* − 1`
  and size `2^{M_1} − 1`. Swapping `rest_2[idx_s]` with `rest_2[j]` gives `Q'_{j+1} = target − 1` (if `idx_s > j`,
  insert `big_2` at `j + 1`) or `Q'_j = target − 2^{M_1} + 1` (if `idx_s < j`, insert `big_2` at `j`); in both cases
  `big_2` strictly straddles `target`. ∎

Zero-size `u_2` receive deterministic BLAKE2b offsets in `[0, max_b2(c_3)]`, and each `phi_1[c]` (`c ∈ {0, …, M_1 − 1}`)
is a shuffled bijection `{|u_1| ≥ c} → [0, T(M_1, c))` with deterministic BLAKE2b fills on `{|u_1| < c}`.

**Exact record layouts (canonicalized indicators FIRST, offsets AFTER; `0` unused bits by Lemma 4):**
For odd `L ∈ {M_3, M_2}`, define `canon(F) = (F, 0)` if `|¬F| > r ∨ F_0 = 0`, else `(¬F, 1)`.
- **`IDX_3[q_3]` (`L_3 = ind_3 + V(M_3, r) · B_3` bits):**
  1. First `ind_3 = C_can(M_3, r) · (M_3 + 1)` bits: `ind_3(F_c)[a_3] = [|q_3 ⊕ F_c| = a_3]` (`a_3 = 0, …, M_3`).
  2. Remaining `V(M_3, r) · B_3` bits: `base_3(q_3 ⊕ F_3)` (`B_3 = B_all` bits) for all `|F_3| ≤ r`.
- **`IDX_2[q_2]` (`L_2 = ind_2 + V(M_2, r) · W_2` bits):**
  1. First `ind_2 = C_sing(M_2, r) · (|eq_dir| + |ge_dir|) + C_pair(M_2, r) · (|eq_both| + |ge_both|)` bits:
     for each canonical `F_c`, store ONLY `ind2_eq(F_c)[a_2] = [|q_2 ⊕ F_c| = a_2]` for `a_2 ∈ eq_s` and
     `ind2_ge(F_c)[t] = [|q_2 ⊕ F_c| ≥ t]` for `t ∈ ge_s`, where `(eq_s, ge_s) = (eq_both, ge_both)` if
     `M_2 − |F_c| ≤ r` else `(eq_dir, ge_dir)`. For any `F_2` (`canon(F_2) = (F_c, fl)`):
     `[|q_2 ⊕ F_2| = a_2] = ind2_eq(F_c)[M_2 − a_2 if fl else a_2]`; for `t ∈ [K − M_3, min(M_2, K)]` (note `t ≥ 4`),
     `[|q_2 ⊕ F_2| ≥ M_2] = ind2_eq(F_c)[0 if fl else M_2]`, and for `t ≤ M_2 − 1`,
     `[|q_2 ⊕ F_2| ≥ t] = ind2_ge(F_c)[t]` if `fl = 0` else `¬ind2_ge(F_c)[M_2 − t + 1]`.
  2. Remaining `V(M_2, r) · W_2` bits: `base_2[K − a_3](q_2 ⊕ F_2)` (`w_2(K − a_3)` bits) for all `|F_2| ≤ r`, `a_3 = 0..M_3`.
- **`IDX_1[q_1]` (`L_1 = V(M_1, r) · W_1` bits):** `phi_1[c](q_1 ⊕ F_1)` (`w_1(c)` bits) for all `|F_1| ≤ r`, `c = 0..M_1 − 1`.

#### 4.2.2 Tail-Block Packing and Exact Mux Charges (`S_idx, R_idx, U_idx, G_mux`)
For each `k ∈ {3, 2, 1}`, write `L_k = q_k · w + rem_k` (`0 ≤ rem_k < w`):
- Store `q_k` full-block sub-tables (`q_k · 2^{M_k}` blocks total, 100% active utilization), read directly by `q_{j,k}`
  at `0` address gates (`q_k` read nodes, `q_k · w` used bits).
- If `rem_k > 0`, let `s_k = max{s ∈ [0, M_k] : 2^s · rem_k ≤ w}` and pack `2^{s_k}` consecutive `q_{j,k}` tail records
  into each block of a `2^{M_k − s_k}`-block tail sub-table (addressed by the top `M_k − s_k` bits of `q_{j,k}` at `0`
  address gates, `1` read node, `2^{s_k} · rem_k` used bits). By Condition 4 (`s_k ≤ M_k − 5 < M_k`), `2^{s_k} · rem_k > w / 2`,
  so no two tail groups fit in one block (`rules.md` §5 Kind 1).
- When `s_k > 0`, extract the `rem_k` tail bits via a binary `2^{s_k}`-to-1 multiplexer tree controlled by the low `s_k`
  bits of `q_{j,k}` (`3 · (2^{s_k} − 1) · rem_k` gates, using `a ⊕ (sel ∧ (a ⊕ b))`). By Condition 4 (`ind_k ≤ q_k · w`),
  every wire entering a tail mux is an offset bit over `2^{M_k − s_k} ≥ 32` distinct blocks.

#### 4.2.3 Layer A: `(F_3, F_2) → (base_{32}, ind_{32})` (`G_layerA` gates)
For every pair `(F_3, F_2)` with `|F_3| + |F_2| ≤ r` (exact count `V(M_3 + M_2, r)`):
1. **Select `b_2 = base_2[K − |u_3|](u_2)` (`2 W_2 − w_{2,max}` gates per pair):**
   Because `{ind_3(F_3)[a_3]}_{a_3=0..M_3}` are one-hot, bit `j ∈ [0, w_{2,max})` of `b_2` is
   `⋁_{a_3 : j < w_2(K − a_3)} (ind_3(F_3)[a_3] ∧ base_2[K − a_3](F_2)[j])`, costing `W_2` ANDs + `W_2 − w_{2,max}` ORs.
2. **Add `base_{32} = base_3(F_3) + b_2` (`2 + 5(w_{2,max} − 1) + 2(B_all − 1 − w_{2,max}) + 1` gates per pair):**
   By Lemma S1 (`w_{2,max} < B_all`) and Condition 3 (`B_3 = B_all`), a `B_all`-bit ripple-carry adder with no carry-out:
   half adder at bit `0` (`2`), `w_{2,max} − 1` full adders at `1..w_{2,max} − 1` (`5` each), `B_all − 1 − w_{2,max}` half
   adders at `w_{2,max}..B_all − 2` (`2` each), and `1` XOR at bit `B_all − 1`.
3. **Canonical-shared remaining-weight indicators `ind_{32}[0..M_1 − 1]` (`G_ind32(M_3, M_2, r, K, M_1)` gates):**
   - For `c ∈ {1, …, M_1 − 1}`: `ind_{32}[c] = ⋁_{a_3 = max(0, K − c − M_2)..min(M_3, K − c)} (ind_3(F_3)[a_3] ∧ ind2_eq(F_2)[K − c − a_3])`.
   - For `c = 0`: `ind_{32}[0] = ⋁_{a_3 = max(0, K − M_2)..M_3} (ind_3(F_3)[a_3] ∧ ind2_ge(F_2)[K − a_3])` (`K − a_3 ≥ 4`).
   Identical canonical AND gates across complement variants `(f_3, f_2)` are merged via gate memoization;
   `shared_ind32_gates(M_3, M_2, r, K, M_1)` computes the exact deduplicated AND + OR count in `O(M_3 · M_2)` time.

#### 4.2.4 Layer B: `((F_3, F_2), F_1) → addr` (`G_layerB` gates)
For every leaf `F_tail = (F_3, F_2, F_1)` with `|F_3| + |F_2| + |F_1| ≤ r` (exact count `R_main = V(M, r)`):
1. **Select `p_1 = phi_1_term(u_3, u_2, u_1)` (`2 W_1 − M_1` gates per leaf):**
   Bit `j ∈ [0, M_1)` is `⋁_{c : j < w_1(c)} (ind_{32}[c] ∧ phi_1[c](F_1)[j])` (`W_1` ANDs + `W_1 − M_1` ORs).
2. **Add `addr = base_{32} + p_1` (`2 + 5(M_1 − 1) + 2(B_all − 1 − M_1) + 1 = 2 B_all + 3 M_1 − 4` gates per leaf):**
   `B_all`-bit ripple-carry adder (no carry-out since `addr < T(M, K) ≤ 2^{B_all}`), feeding the read node with hard-wired
   base `BASE_MAIN = S_idx` (`0` extra gates).

#### 4.2.5 Deterministic Indicator Distinctness and Table Irredundancy (`rules.md` §5)
1. **All indicator bits in `IDX_3` and `IDX_2` are deterministically distinct, non-constant, non-complementary, and non-input:**
   For odd `L ∈ {M_3, M_2}` (`L ≥ 5`), every `ind_eq(F_c)[a]` is a Hamming sphere of radius `a` centered at `F_c` (weight
   `C(L, a) ≤ C(L, (L − 1)/2) < 2^{L − 1}`), so it cannot be constant, an input wire (weight `2^{L − 1}`), or
   complementary to another sphere; distinct canonical `(F_c, a)` give distinct spheres since `F_c ≠ ¬F'_c`. Every
   `ind2_ge(F_c)[t]` (`2 ≤ t ≤ M_2 − 1`) is a Hamming ball of radius `M_2 − t` centered at `¬F_c` (depending nonlinearly
   on all `M_2 ≥ 5` coordinates, hence never an input wire or sphere, and never complementary to another canonical ball).
2. **Exact bit widths, non-constant LSBs, and carry propagation:** By Condition 3 (`∃ a_3` with `T(M_2 + M_1, K − a_3)`
   odd) and Lemma S2, `base_3` has exact width `B_3 = B_all` with non-constant LSB; every `base_2[c_3]` has exact width
   `w_2(c_3) ≥ 4` (with `C(M_2, c_3 − 1) ≥ 10` odd-sized buckets `2^{M_1} − 1` when `c_3 ≤ M_2 − 2`); every `phi_1[c]`
   has exact width `w_1(c) ≥ 3`; and both Layer A and Layer B propagate genuine carries into bit `B_all − 1`.
3. **Explicit verification on both small-case power-of-two `w` and actual headline points:** `small_case_test()` verifies
   (a) `0` constants, `0` input-dups, `0` intra-table dups, `0` ODCs, `0` semantic duplicates, and `100.000%` storage-bit
   consumer coverage across ALL `L_3 + L_2 + L_1` bits on `(20, 10, 5, 7, 7)` at power-of-two `w = 2^8 = 256` (`s = (0, 2, 0)`),
   AND (b) constructs the actual headline tables `(base_3, base_2, phi_1)` for BOTH `m37D18` (`(37, 18, 13, 15, 8)`) and
   `m41D22` (`(41, 22, 17, 15, 8)`), verifying Lemma S2 straddling, exact `B_3/w_2/w_1` widths, `0` constants/input-dups/duplicates
   across all unshifted `base_3` & `base_2` bits, and ALL `14,592` wires of `IDX_1` on both headline points!

### 4.3 Query Circuit (`G_Q = Q(m, min(D, m − D))`) and Whole-Range Unranking Proof

`build_query(m, D)` sets `D_u = min(D, m − D)` (`8 ≤ D_u ≤ m/2` throughout the theorem domain), takes rank `s`
(`b = ⌈log₂ C(m, D_u)⌉` wires, LSB first) and `M = m − 1` fair coins `z_tail = (z_1, …, z_M)`, runs
`build_unrank(c, s, m, D_u)` to produce `v_raw` (`1_S` if `D ≤ m/2`, or `1_{[m] \ S}` if `D > m/2`), and outputs
`q_2 = (z_1 ⊕ v_1, …, z_M ⊕ v_M)` (`M` XOR/XNOR gates absorbing both any negated literal of `v_raw` and complementation
when `D > m/2`, at `0` extra gates; `q_1 = z_tail` is pure wiring). Client state stores `(v_raw, z_tail, q_2, c)`; when
`D > m/2`, `Reconstruct` absorbs `v_p = ¬v_raw,p` directly into its consuming 2-input gates (`0` extra gates).

#### Uniform structural construction (`build_unrank`)

The builder maintains physical state flags `τ_1, …, τ_{D_u}` (`τ_{D_u} = 1` initially; `t = 0` emits no gate and is
tracked only at compile time) and residual bus `s` on `b` wires, representing every internal wire as a signed literal
`(wire, polarity)` so internal negations are absorbed into the 4-bit truth table of each consuming two-input gate.
At compile time, for each reachable true state `t* ∈ {0, 1, …, D_u}`, it maintains:
- a sorted list `I_{t*}` of disjoint closed integer intervals (`merge_iv_c` collapses to `[(res[0][0], res[-1][1])]`
  whenever `len(res) > 8`; `split_blocks_c` collapses to `[(k ≪ width, ((ke + 1) ≪ width) − 1)]` whenever `ke − k > 4`),
- a set `P_{t*}` of bit indices where a Rule-4b shift `+2^j` may currently be pending, and
- an optional marker `msb_only[t*] = (j_m, th_m)` stored only when `t*` was entered exclusively from `t* + 1` via a
  Rule-4b fold at bit `j_m` with `P_{t*+1} = ∅` and threshold `th_m = s_min − C(p + 1, t* + 1)`.

At each step `p = m − 1` down to `0`, `build_unrank` executes:
1. **Bus trim.** Truncate `s` to `b_p = ⌈log₂ max_{t ∈ T} C(p + 1, t)⌉` wires (`0` if max is `1`) and reduce every
   `I_{t*}` (`t* ∈ {0} ∪ T`) modulo `2^{b_p}` via `mod_iv_c`.
2. **Comparison and Rule 3.** For each active `t ∈ T` (`t ≥ 1`): if `C(p, t) = 0`, set `ι_t = τ_t`; if
   `C(p, t) ≥ C(p + 1, t)`, skip `t`. Otherwise let `cap_t = C(p + 1, t)`, `const_t = C(p, t)`,
   `w_t = min(b_p, ⌈log₂ cap_t⌉)`, `r_t = ⌈log₂ C(p, t − 1)⌉` (`0` if `C(p, t − 1) ≤ 1`), and
   `neg = 2^{w_t + 1} − const_t` with bit `j` denoted `k_j`. Compute carries `c_0 = 0`,
   `c_{j+1} = s_j ∨ c_j` (`k_j = 1`) or `s_j ∧ c_j` (`k_j = 0`):
   - *Rule 3a (`only_msb_ge`):* If `msb_only.get(t) == (w_t − 1, const_t)`, skip carry gates for `j ≥ r_t` and set `c_{w_t} = s_{w_t − 1}`.
   - *Rule 3b (cap-prefix carry skip):* Otherwise, if `P_t = ∅`, `j ≥ r_t`, `k_j = 1`, bit `j` of `const_t` is `0`, and
     `(const_t & ¬(2^{j+1} − 1)) | 2^j ≥ cap_t`, omit the OR gate (`c_{j+1} = c_j`) and set bit `j` in `M_skip`.
3. **Rule 5 (sound guard omission & `r5b` stay folding).** Set `ι_t = c_{w_t}` iff for every other
   `t' ∈ dom(I) \ {t}`, either (a) `max(I_{t'} mod 2^{w_t}) < 2^{w_t − 1}` (under `only_msb_ge`) or
   `max_{x ∈ I_{t'} mod 2^{w_t}} (x & ¬M_skip) < const_t` (otherwise), or (b) `t = 1, t' ≥ 1` and either
   `C(p, t') = 0` or (`C(p, t') ≤ C(p, 1)` and `w_{t'} ≥ w_1`); else set `ι_t = τ_t ∧ c_{w_t}`. Emit
   `v_p = ∨_{t ∈ T} ι_t`. Update each reachable `t ∈ {1, …, D_u}` by `τ'_t = stay_t ∨ ι_{t+1}` with
   `stay_t = τ_t ∧ ¬ι_t`, except when `t = 1, 0 ∉ dom(I), p ≤ 4` (which occurs solely at `(m, D_u) ∈ {(6, 3), (7, 3), (8, 4)}`
   at `p = m − D_u ∈ {3, 4}`): set `stay_1 = ¬ι_1`, mark `r5b_fired = True`, and omit `∨ ι_2` only when `ι_1` is guarded or at `p = 1`.
4. **Rules 1, 2, and 4 (carry-delta residual update).** Skip `t = 1` (Rule 1). For each `t ≥ 2` with `const_t > 0`,
   Rule 4b adds `(t, j)` to `r4_fold` for `j < min(w_t, r_t)` iff every `j_1 ∈ P_t` satisfies `(j_1 ≥ r_t ∧ j < j_1)` or
   `(j_1 = j ∧ k_j = 1)`, `c_j ≠ 0`, `low = const_t mod 2^j > 0`, `s_min = (const_t & ¬(2^j − 1)) + 2^j` satisfies
   `s_min + 2^j ≥ cap_t`, and `_check_multistep_r4b` verifies `y_min ≥ C(p − k, t − k)` and `y_max < 2^j` along takes
   until `t − k = 1` or `⌈log₂ C(p − k, t − k − 1)⌉ ≤ j`. When `(t, j) ∈ r4_fold` and `j = r_t − 1`, record
   `r4b_applied[t] = (j, s_min − const_t)`. After trimming `s` to `b_{p−1}`, update `s_j ← s_j ⊕ ι_t` (`k_j = 0`) or
   leave `s_j` unchanged (`k_j = 1`) when `(t, j) ∈ r4_fold`, else `s_j ← s_j ⊕ (ι_t ∧ (c_j ⊕ k_j))`.
5. **Compile-time metadata updates:** Update `I'_0, I'_t, P'_t, msb_only'[t]` conservatively over stays and takes.

#### Whole-range correctness theorem for `build_unrank` (`3 ≤ D_u ≤ m/2`)

For any valid rank `s_0 ∈ [0, C(m, D_u))` naming `S_u = {c_1 < … < c_{D_u}} ⊆ [m]`, let `(t*, r*)` be the exact greedy
state at the start of step `p`: `t* = |S_u ∩ {0, …, p}|` and `r* = Σ_{u=1..t*} C(c_u, u) ∈ [0, C(p + 1, t*))`, and let
`s_bus = int(s[:b_p])`.
- **Lemma U1 (Unique fold bit):** Any `(t, j) ∈ r4_fold` satisfies `j = r_t − 1`, because `2^{r_t − 1} < C(p, t − 1) = cap_t − const_t`
  implies any `j ≤ r_t − 2` has `s_min + 2^j ≤ const_t + 2^{j+1} < cap_t`. ∎
- **Lemma U2 (Single-shift arithmetic preservation):** Suppose at step `p`, `t* ≥ 2`, `const_{t*} > 0`, and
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
      `r*' ∈ [y_min, y_max]` with `y_max < 2^{j_f}` and Rule 4b adds `+2^{j_f}` (`j_f ∈ shifts_in`), with the
      forced-take chain verified by `_check_multistep_r4b`.
    - *Case 2 (`δ = 2^{j_1}`, `j_1 < r_{t*}`, `(t*, j_f) ∉ r4_fold`):* `0 < const_{t*} ≤ r* < 2^{j_1}` implies bit `l`
      of `r*` and `const_{t*}` is `0` (`k_l = 1`) for all `l ≥ j_1`, and `r* ≥ const_{t*}` gives no borrow into `j_1`
      (`c_{j_1} = 1`, hence `c_l = 1` for all `l ≥ j_1`). Thus bits `< j_1` receive exact `r*' < 2^{j_1}`, and for
      `l ∈ [j_1, r_{t*} − 1]` we have `flip_l = c_l ⊕ k_l = 0`, preserving `s'_{j_1} = 1` and `s'_l = 0` (`l > j_1`):
      `s'_bus mod 2^{r_{t*}} = r*' + 2^{j_1}`.
    - *Case 3 (`δ = 2^{j_1}`, `j_1 < r_{t*}`, `(t*, j_f) ∈ r4_fold`):* The pending-shift guard forces `j_1 = j_f` and
      `k_{j_f} = 1`. As in Case 2, `s_{j_f} = 1`, bits `< j_f` receive exact `r*' < 2^{j_f}`, and Rule 4b with
      `k_{j_f} = 1` leaves `s_{j_f} = 1` unchanged: `s'_bus mod 2^{r_{t*}} = r*' + 2^{j_f}` (never doubled). ∎
- **Lemma U3 (Exact stored `msb_only` invariant):** Whenever `msb_only[t] = (j_m, th_m)` is stored, `t` was entered
  solely from `t + 1` with `P_{t+1} = ∅` via Rule 4b at `j_m = r_{t+1} − 1`, `s_min + low − const = 2^{j_m}`, so across
  `[0, th_m)`, `[th_m, 2^{j_m})`, `[2^{j_m}, C(p + 1, t))`, bit `j_m` of `s_bus` equals `[r* ≥ th_m]` identically. ∎
- **Lemma U4 (Interval containment):** Every compile-time update (`mod_iv_c`, `split_blocks_c`, `_shift_blk`, `merge_iv_c`
  hull collapses) is a sound over-approximation of reachable bus values, preserving `s_bus ∈ I_{t*}` across stays,
  takes, folds, truncations, and `t* = 1 → 0` (where any active shift `j_1` satisfies `p < 2^{j_1} ⇒ w_1 ≤ j_1 ⇒ 2^{j_1} ≡ 0 (mod 2^{w_1})`). ∎

By downward induction on `p = m − 1, …, 0`, invariants **(I1)** (`τ_t = [t* = t]`, with `r5b` confined to `(6, 3), (7, 3), (8, 4)`),
**(I2)** (single-shift contract and `msb_only` invariant), and **(I3)** (`s_bus ∈ I_{t*}`) hold at every step, giving
exact `v_p = [p ∈ S_u]`. `Q(m, D)` is the exact procedure-defined gate count of `build_query(m, D)` reachable from
`(v_raw, q_2)` (`rules.md` §3, §8).

**Exact values for all 14 listed native points at `w = 32768` (`costs.py` `PARAMS`):**

| `(m, D)` | `(M_3, M_2, M_1)` | `Q(m, D)` | `G_A,j` | `R_j = B_j` | `R_idx` | `S_j` (bits) | `S_idx` (blocks) |
|---|---|---:|---:|---:|---:|---:|---:|
| (32, 16) | (11, 13, 7) | 7,702 | 2,678,264,456 | 11,461,006 | 57 | 45,046,650,994,688 | 432,672 |
| (34, 16) | (11, 15, 7) | 9,252 | 5,090,391,968 | 19,548,243 | 197 | 213,164,297,486,336 | 6,329,376 |
| (36, 16) | (11, 15, 9) | 11,047 | 9,492,480,681 | 32,267,885 | 217 | 951,329,143,390,208 | 6,952,512 |
| (37, 18) | (13, 15, 8) | 11,978 | 37,559,820,708 | 135,143,083 | 287 | 1,556,606,753,767,424 | 9,065,600 |
| (38, 18) | (11, 17, 9) | 13,050 | 51,412,489,529 | 176,143,215 | 903 | 3,355,937,617,281,024 | 117,611,072 |
| (38, 22) | (15, 15, 7) | 12,934 | 320,863,357,990 | 1,379,464,939 | 339 | 1,151,877,741,740,032 | 11,042,848 |
| (40, 16) | (11, 19, 9) | 14,783 | 27,456,921,468 | 80,837,117 | 1,881 | 17,072,679,933,313,024 | 983,308,864 |
| (40, 20) | (15, 17, 7) | 15,413 | 272,110,459,241 | 928,497,073 | 1,309 | 11,271,145,887,956,992 | 166,903,840 |
| (41, 20) | (15, 17, 8) | 16,384 | 370,970,580,768 | 1,221,247,502 | 1,370 | 24,580,465,876,074,496 | 174,801,024 |
| (41, 22) | (17, 15, 8) | 16,524 | 970,857,393,922 | 3,533,048,119 | 547 | 15,757,089,485,029,376 | 35,659,904 |
| (42, 20) | (13, 19, 9) | 17,733 | 501,399,321,599 | 1,594,836,148 | 4,412 | 52,940,272,125,739,008 | 2,305,655,360 |
| (43, 20) | (15, 19, 8) | 19,103 | 685,331,528,596 | 2,068,568,900 | 4,836 | 112,434,550,816,636,928 | 2,511,077,504 |
| (43, 24) | (17, 17, 8) | 19,007 | 4,790,097,357,346 | 17,407,244,070 | 1,742 | 46,410,329,025,937,408 | 228,130,944 |
| (45, 24) | (19, 17, 8) | 21,845 | 9,617,535,051,296 | 32,174,059,804 | 2,532 | 253,777,881,253,937,152 | 642,777,216 |

### 4.4 Reconstruction Circuit (`G_R = G_pred(m, D) + w · (4 R_main − 1) + 3 · (w − 1)`)

**Part I — Exact closed-form duplicate-free predicate subcircuit (`G_pred(m, D)` gates).**
From client state `(v_raw, z_tail, q_2)` (absorbing `v_p = ¬v_raw,p` into 2-input gates when `D > m/2`):
1. **Base Euler masks `α_1(F), α_2(F)` (`g_base` gates):**
   - `q^(1)_0 = (r mod 2) ⊕ z_1 ⊕ … ⊕ z_M` (`m − 2` gates); `q^(2)_0 = v_0 ⊕ q^(1)_0 = h_0` (`1` gate, shared).
   - Prefix ORs `u_1 = v_0`, `u_k = u_{k−1} ∨ v_{k−1}` (`2 ≤ k ≤ m − D`, `m − D − 1` gates); shifted masks
     `h_a = (v_a ∧ ¬u_a) ⊕ q^(1)_a` (`1 ≤ a ≤ m − D − 1`, `2(m − D − 1)` gates), `h_{m−D} = XNOR(u_{m−D}, q^(1)_{m−D})` (`1` gate),
     `h_a = q^(1)_a` (`a > m − D`, `0` gates); `β = ⊕_{p=0..m−1} (v_p ∧ q^(1)_p)` (`2m − 1` gates). Subtotal: `6m − 3D − 4` gates.
   - Monomial products `π_E` for `2 ≤ |E| ≤ r − 1 + 1[r odd]` (`Σ C(m, s)` gates); `g_p = (¬v_p) ∧ q^(1)_p` (`m` gates);
     `α_1(F), α_2(F)` for `|F| = r` (`(2r − 1 + 1[r odd]) C(m, r)` gates), `|F| = 0` (`0` gates, `¬β` absorbed),
     `|F| = 1` (`2m` gates), and `2 ≤ |F| ≤ r − 2` (`(2s + 1) C(m, s)` gates).
2. **Weight-threshold DP on `q^(j)_tail` (`2 · g_th` gates):**
   Since `|q^(j)| ≡ r (mod 2)`, for every `t ≡ r (mod 2)` we have `|q^(j)| ≥ t ⟺ |q^(j)_tail| ≥ t − 1`. Running the
   pruned threshold DP `dp[i][k] = dp[i−1][k] ∨ (q_tail[i] ∧ dp[i−1][k−1])` for `i = 0, …, M − 1`
   (`k ∈ [max(1, r − 1 − (M − 1 − i)), min(i + 1, 3r − 1)]`, omitting unused parity `k ≢ r − 1 (mod 2)` at `i = M − 1`)
   costs `g_th` gates per server and outputs `W_j[t] = [|q^(j)| ≥ t] = dp[M − 1][t − 1]`.
3. **Subset intersection thresholds `U_j(F, k) = [|F ∩ supp(q^(j))| ≤ k]` (`2 · g_U` gates):**
   For `sz = 1, …, r` (`F = F' ∪ {p}`, `p = max F`), `U_j(F, k)` uses `(2 sz − 2)` gates per subset `F` (`sz ≥ 2`), with
   four exact structural reductions that eliminate every dead gate and every cross-subcircuit duplicate wire:
   - Intermediate opposite-parity sizes (`sz ≢ r (mod 2)`) omit `max(F) = m − 1` (`C(m − 1, sz)` subsets).
   - **Full DP-prefix reuse (`−r(r − 1)` gates per server):** For every `sz ∈ {2, …, r}`, `F = (1, …, sz)` satisfies
     `U_j((1, …, sz), k) = [|q_tail[0..sz−1]| ≤ k] = ¬dp[sz − 1][k + 1]` for all `k ∈ {0, …, sz − 1}` (`M ≥ 3r`
     guarantees `{1, …, sz} ⊆ dom(dp[sz − 1])`). Reusing `¬dp[sz − 1][k + 1]` directly costs `0` gates (`−r(r − 1)`
     gates per server) and eliminates every duplicate between `U_j` and `dp`.
   - **Lemma 5 (Zero-intersection pruning for `|F| = r, F_0 > m − D`):** If `|F| = r` and `F_0 > m − D`, then
     `α_j(F) = 1 ⇒ |F ∩ supp(q^(j))| ≥ 1` on both `j = 1, 2` (since `min(S) ≤ m − D < F_0` forces `h_{F_0} = q^(1)_{F_0}`,
     making `α_1(F) = 0` when `q^(1)|_F = 0` and `α_2(F) = 0` when `q^(2)|_F = 0`). Hence `U_j(F, 0)` is omitted for all
     `C(D − 1, r)` such subsets (`−C(D − 1, r)` gates per server).
   - **Lemma 6 (`F = (0, m − 1)` parity-DP reuse when `r` is even):** When `r` is even, `F = (0, m − 1)` has `s = 2`
     (in `sets_F`), and `W_j[D + 2] ∨ (W_j[D] ∧ U_j((0, m − 1), 1)) = [|q^(j)_tail[0..M−2]| ≥ D − 1] = dp[M − 2][D − 1]`
     identically. Reusing `dp[M − 2][D − 1]` directly as the starting accumulator for `V_j((0, m − 1))` skips
     `U_j((0, m − 1), 1)` (`−1` gate in `g_U`) and the `k = 1` AND+OR in `V_j((0, m − 1))` (`−2` gates in `g_V`).
4. **Weight validity `V_j(F) = [|q^(j) ⊕ 1_F| ≥ D]` (`2 · g_V` gates) and final masking (`2 R_main` gates):**
   `V_j(F) = W_j[D + s] ∨ ⋁_{k = k_lo..s − 1} (W_j[D − s + 2k] ∧ U_j(F, k))` (with `k_lo = 1` when `s = r ∧ F_0 > m − D`,
   and starting from `dp[M − 2][D − 1]` at `k = 0` when `r` even and `F = (0, m − 1)`), costing `g_V` gates per server,
   followed by `α'_j(F) = α_j(F) ∧ V_j(F)` (`2 R_main` gates).

**Part II — Block masking, accumulation, and selection:**
Mask each of the `2 R_main` blocks (`2 w R_main` AND gates), XOR all `2 R_main` masked blocks bitwise (`w(2 R_main − 1)`
XOR gates; total `w(4 R_main − 1)` gates), and select copy `c ∈ [w]` via a `w`-to-1 multiplexer tree (`3(w − 1)` gates).

---

## 5. No-Padding & ODC Verification (`rules.md` §5)

Every subcircuit satisfies all five non-padding requirements of `rules.md` §5:
- **Kind 1 (Storage):** By Lemma 4, **100.000%** of stored bits in the Main Table and in every full `IDX_k` block feed
  gates or outputs (`0` unused bits!). Every tail block of `IDX_k` holds `2^{s_k} · rem_k > w / 2` active bits (all
  feeding mux/Layer A/Layer B gates), so no two tail groups fit in one block; the `< w / 2` alignment gap keeps later
  records within their blocks (`rules.md` §5 Kind 1) and is excluded from `U_j`.
- **Kind 2 (Messages):** All `M` query bits are uniform independent coins/masked coins; all `w · R_main` answer bits
  feed `Reconstruct`.
- **Kind 3 (0 ODCs and 0 existing-wire semantic duplicates):**
  - `Preprocess_j`: backward-DCE Möbius transform `Z_even(m, D)` (`0` dead/constant/duplicate gates); constant index
    tables require `0` gates.
  - `Query`: `checkers/odc_scan.py` reports `0` removable gates across small cases including complement `(10, 6)`.
  - `Answer_j`: `small_case_test()` exhaustively verifies on `(20, 10, 5, 7, 7)` at power-of-two `w = 2^8 = 256` (`s = (0, 2, 0)`):
    - `100.000%` storage-bit consumer coverage across ALL `L_3 + L_2 + L_1 = 16,280` stored bits (`0` unused bits!);
    - `0` constant, input-duplicate, or intra-table duplicate bits across all wires of `IDX_3, IDX_2, IDX_1`;
    - `0` ODCs and `0` semantic duplicates across all `360` gates of the `s_2 = 2` tail-packing muxes;
    - `0` ODCs and `0` semantic duplicates across all `461,786` gates of Layer A (`1,586` pairs, exact `diff = 0`);
    - `0` ODCs and `0` semantic duplicates across `8` diverse Layer B leaves (`524,288`-row full truth tables, exact `diff = 0`);
    - PLUS actual headline table construction and uniqueness audit on BOTH `m37D18` and `m41D22` (`base_3`, `base_2`, and
      all `14,592` `IDX_1` wires -> `0` constants, `0` input dups, `0` intra-table dups).
  - `Reconstruct`: `checkers/odc_scan.py` reports `0` removable gates on `(8, 4)` (all `8,960` valid `(S, z)` executions),
    and full truth-table deduplication confirms `0` existing-wire semantic duplicates across all `550` gates of `(8, 4)`
    and all `V_j` wires of `(10, 6)` and `(14, 8)`, with `G_pred(m, D) == created == reachable` verified up to `(18, 10)`.
- **Kind 4 (No static duplicate reads):** Index reads target distinct sub-tables; Main Table reads address pairwise
  distinct `q_j ⊕ 1_{F_tail}` vectors.
- **Kind 5 (Zero error/leakage):** Perfect correctness (`ε_c = 0`) and perfect privacy (`ε_p = 0`).

---

## 6. Small-Case Verification (`costs.py`)

`python3 submission/costs.py <<< '{"mode": "small_case_test", "k": 17}'` verifies:
1. Exhaustive `build_unrank` invariants (I1)–(I3) across all 15 `SMALL_CASES` (`(6, 3)` through `(16, 4)`), achieving
   `branches_covered: true` over all 14 `PARAMS`.
2. **Exhaustive** `build_query` verification of **both** retained `v_raw` **and** `q_2` across **ALL**
   `C(m, D_u) · 2^{m − 1}` `(rank, z)` pairs at `(8, 4)` (`8,960` pairs) and complement `(10, 6)` (`107,520` pairs).
3. Backward-DCE Möbius verification of `Z_even(m, D)`, exact `G_pred(m, D) == created == reachable`, and end-to-end
   2-server PIR recovery using actual `build_query` outputs (with sentinel `1` on trimmed entries to prove masking) at
   `(8, 4), (10, 4), (10, 6)`.
4. Complete 3-chunk adaptive table ranking audit at `(20, 10, 5, 7, 7)` with genuine power-of-two `w_test = 2^8 = 256`
   (`s = (0, 2, 0)`): exact `IDX_3/2/1` bit uniqueness, **100.000% consumer coverage assertion across all `L_3 + L_2 + L_1` bits**,
   exact `360`-gate tail-packing mux ODC/duplicate audit, exact all-`1,586`-pair Layer A ODC/duplicate audit, Layer B
   ODC/duplicate/bijection audit (`524,288`-row exact truth tables), and end-to-end 3-chunk 2-server PIR recovery.
5. Exact `G_pred(18, 10)` match AND actual headline table construction + Lemma S2 straddling + uniqueness audit for BOTH
   `m37D18` and `m41D22` (`base_3`, `base_2`, and all `14,592` `IDX_1` wires each).

---

## 7. Relation to Published Work and What Is New

- **Inherited ingredients (Published / Prior work):**
  - Homogeneous multilinear finite-difference two-server PIR over `F_2` with `w = 2^{15}` (4 KiB) block-packed records
    follows Beimel–Ishai–Malkin (2000), Woodruff–Yekhanin (2005), and the benchmark's finite-difference starter baseline.
  - Euler's homogeneous identity over `F_2` for even-degree half-storage (`R_main = V(m − 1, D/2)`) and the whole-range
    `build_unrank` structural colex unranking circuit (Lemmas U1–U4) are shared with our earlier validated even-degree
    half-storage submissions.
  - The `rules.md` §5.3 `direct_sum` conversion and reference routing circuits `D, E, M` are part of the benchmark
    specification.
- **New contributions in this submission:**
  1. **Weight-trimmed even-weight table `|y| ≥ D` (`10 ≤ D ≤ min(⌊2(m − 1)/3⌋, 2⌊(m − 8)/2⌋)`):** Dropping all
     even-weight evaluations with `|y| < D` (where `f(y) ≡ 0^w`) shrinks Main Table storage from `w · 2^{m−1}` to
     `w · T(m − 1, D − 1)` (a `2.3×–3.1×` storage cut for `D > m/2`), fitting high-rate finite-difference PIR cleanly
     inside the `S ≤ 2n` budget where untrimmed half-storage (`S / n_0 ≥ 3.8`) cannot fit.
  2. **3-Chunk Adaptive Table Ranking (`IDX_3, IDX_2, IDX_1` + Layer A + Layer B) with exact zero-waste indicator storage:**
     Replaces combinational ranking circuits with three tiny constant index tables (`0.007%–0.019%` of Main Table storage,
     `0` preprocessing gates, exact per-orbit consumed `IDX_2` indicator sets achieving 100.000% active storage-bit
     utilization) and a two-layer canonical-shared adder pipeline (`G_A,j = G_mux + G_layerA + G_layerB`), cutting
     amortized server answer gates to **`274.8–277.9` gates per read (`0.84%–0.85%` of `w = 32768`)** with `0` ODCs,
     `0` semantic duplicates, and an exact closed-form gate count.
  3. **Non-degenerate tail-block packing & unconditional constructive straddling (Lemmas S1–S2):** Packs `2^{s_k}` tail
     records per block (`> 50%` active utilization, `≥ 32` blocks, indicators confined to full blocks) and unconditionally
     straddles `2^{B_all − 1}` in both `ord_3` and `ord_2[c_3*]`, guaranteeing `w_{2,max} < B_all = B_3` and genuine
     carry propagation into bit `B_all − 1` across the entire theorem domain.
  4. **Zero-gate complement unranking for `D > m/2`:** Unranks `D_u = m − D` and absorbs complementation into `q_2` and
     `Reconstruct` at `0` extra gates.
  5. **Duplicate-free closed-form `Reconstruct` masking (`G_pred(m, D)`):** Extends tail-threshold parity masking with
     full DP-prefix reuse (`−r(r − 1)` gates per server), Lemma 5 zero-intersection pruning (`−C(D − 1, r)` / `−2 C(D − 1, r)`
     gates), and Lemma 6 `F = (0, m − 1)` even-`r` DP reuse (`−3` gates per server), achieving `0` ODCs and `0`
     existing-wire semantic duplicates with exact `G_pred(m, D) == created == reachable`.
