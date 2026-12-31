# Weight-Trimmed Even-Degree Half-Storage Euler Finite-Difference Two-Server PIR with 3-Chunk Adaptive Table Ranking (`|y| ≥ D`, 4 KiB Records)

> Written against `rules.md` revision 6.4. Every circuit, correctness proof, privacy proof, no-padding argument, and
> exact integer cost below is completely self-contained over the entire declared parameter range.

Notation. `w ≥ 64` is the block size in bits (instantiated at `w = 32768 = 2^15`, one 4 KiB block, for all benchmark
native points). `C(a, b)` is a binomial coefficient (`0` if `b < 0` or `b > a`). `V(m, r) = Σ_{s=0..r} C(m, s)`
(`0` if `r < 0`). `T(p, c) = Σ_{j=max(0, c)..p} C(p, j)` (`2^p` if `c ≤ 0`, `0` if `c > p`). For odd `L ≥ 5`,
`C_can(L, r) = Σ_{t=0..min(L, r)} (C(L, t) if L − t > r else C(L − 1, t))` is the number of canonical masks in
`{F ∈ {0, 1}^L : |F| ≤ r}` under complementation (`F_0 = 0` or `|¬F| > r`). `[m] = {0, …, m − 1}`. For `U ⊆ [m]`,
`1_U ∈ {0, 1}^m` is its indicator vector, `e_p = 1_{p}`, and `|y| = Σ_{p=0..m−1} y_p` is Hamming weight. All polynomial
arithmetic is over `F_2` (`⊕` is XOR).

---

## 0. Theorem Statement

**Theorem (Weight-trimmed even-degree half-storage Euler FD two-server PIR with 3-chunk adaptive table ranking).**
Let `m, D, M_3, M_2, M_1, w` be integers satisfying:
1. `w ≥ 64` (instantiated at `w = 32768` for benchmark native points), `m ≥ 18`, even `D = 2r` with
   `10 ≤ D ≤ min(⌊2(m − 1)/3⌋, 2⌊(m − 8)/2⌋)` (hence `r ≥ 5`, `K = D − 1 ≥ 9`, `M = m − 1 ≥ 3r`, and `D_u = min(D, m − D) ≥ 8`);
2. `M_3 + M_2 + M_1 = M` with `M_3 ≥ 5` odd, `M_2 ≥ 5` odd, and `M_1 ≥ 5` (hence `M_1 ≡ M (mod 2)`);
3. `M_3 ≤ min(K − 4, M − K)`, `M_3 + M_2 ≥ D + 2`, `M_1 ≤ K`, and there exists `a_3 ∈ {0, …, M_3}` such that
   `T(M_2 + M_1, K − a_3)` is odd;
4. **Non-degenerate tail packing at block size `w`**: with exact bit widths and record lengths (`§4.2.1`):
   - `N_store = T(M, K)`, `B_all = ⌈log₂ N_store⌉`, `B_3 = ⌊log₂(N_store − T(M_2 + M_1, K))⌋ + 1`,
   - for `a_3 ∈ {0, …, M_3}` (`c_3 = K − a_3`): `w_2(c_3) = ⌊log₂(T(M_2 + M_1, c_3) − (1 if c_3 ≥ M_1 else T(M_1, c_3)))⌋ + 1`,
     `w_{2,max} = max_{c_3} w_2(c_3)`, `W_2 = Σ_{c_3} w_2(c_3)`,
   - for `c ∈ {0, …, M_1 − 1}`: `w_1(c) = ⌈log₂ T(M_1, c)⌉`, `W_1 = Σ_{c=0..M_1−1} w_1(c)`,
   - `ind_3 = C_can(M_3, r) · (M_3 + 1)`, `L_3 = ind_3 + V(M_3, r) · B_3`,
   - `ind_2 = C_can(M_2, r) · (2 M_2 − 1)`, `L_2 = ind_2 + V(M_2, r) · W_2`,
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
- `G_layerA = V(M_3 + M_2, r) · ((2 W_2 − w_{2,max}) + 2 + 5(w_{2,max} − 1) + 2(B_all − 1 − w_{2,max}) + 1[B_3 = B_all]) + G_ind32(M_3, M_2, r, K, M_1)` (§4.2.3),
- `G_layerB = R_main · ((2 W_1 − M_1) + 2 + 5(M_1 − 1) + 2(B_all − 1 − M_1) + 1)` (§4.2.4),
- `Z_even(m, D) = Z(m, D) − Σ_{p=m−D..m−1} Σ_{a=D−(m−p)+1..p, a+m−p odd} C(p, a)`, with
  `Z(m, D) = Σ_{p=0..m−1} Σ_{t=1..min(D, m−p)} C(m − p − 1, t − 1) · (2^p − V(p, D − t))`,
- `G_pred(m, D) = g_base + 2 · (g_th + g_U + g_V) + 2 R_main` (exact closed form of §4.4):
  - `g_base = (6m − 3D − 4) + Σ_{s=2..r−1+1[r odd]} C(m, s) + m + (2r − 1 + 1[r odd]) · C(m, r) + Σ_{s ∈ {r−2, r−4, …}, s ≥ 1} (2m if s = 1 else (2s + 1) C(m, s))`,
  - `g_th = Σ_{i=1..M−1} Σ_{k=max(1, r−1−(M−1−i))..min(i+1, 3r−1)} 1[i < M − 1 ∨ k ≡ r − 1 (mod 2)] · (1 if k ∈ {1, i + 1} else 2)`,
  - `g_U = Σ_{s=2..r} (2s − 2) · (C(m, s) if s ≡ r (mod 2) else C(m − 1, s)) − C(D − 1, r) − r(r − 1) − 1[r even]`,
  - `g_V = Σ_{s ∈ {r, r−2, …}, s ≥ 1} 2s · C(m, s) − 2 C(D − 1, r) − 2 · 1[r even]`.

**Headline candidate at `n = 10^17` (`direct_sum(3 × m40D16 + 3 × m43D20)` at `w = 32768`; listed in `costs.py` `direct_sums`):**
- Component `X = m40D16` (`m = 40, D = 16, r = 8, (M_3, M_2, M_1) = (11, 19, 9)`, `a = 3` copies):
  `n_0 = 2,059,537,666,867,200`, `N_store = T(39, 15) = 520,033,534,804`, `S_idx = 1,010,571,840` blocks (`R_idx = 1,933`),
  `S_j = 17,073,573,286,510,592`, `R_j = B_j = 80,837,169`, `U_j = 2,648,872,325,635`,
  `G_A,j = 27,456,902,640`, `G_P,j = 482,120,856,062,263,296`, `C_q,j = 39`, `C_a,j = 2,648,809,013,248`,
  `G_Q = 14,783`, `G_R = 10,601,789,456,280`.
- Component `Y = m43D20` (`m = 43, D = 20, r = 10, (M_3, M_2, M_1) = (15, 19, 8)`, `b = 3` copies):
  `n_0 = 31,475,856,776,232,960`, `N_store = T(42, 19) = 3,428,719,111,012`, `S_idx = 2,516,582,528` blocks (`R_idx = 4,846`),
  `S_j = 112,434,731,205,263,360`, `R_j = B_j = 2,068,568,910`, `U_j = 67,782,866,015,694`,
  `G_A,j = 685,331,488,696`, `G_P,j = 3,459,422,779,558,854,656`, `C_q,j = 42`, `C_a,j = 67,782,707,249,152`,
  `G_Q = 19,103`, `G_R = 271,344,308,248,923`.
- Combined `direct_sum` (`3 × m40D16 + 3 × m43D20`, total capacity `n_0 = 100,606,183,329,300,480 ≥ 10^17`):
  - `S_1 = S_2 = 388,524,913,475,321,856` (`3.88525 n ≤ 4n`)
  - `R_1 = R_2 = B_1 = B_2 = 6,448,218,237`, `U_1 = U_2 = 211,295,215,023,987`
  - `G_A,1 = G_A,2 = 2,138,365,174,008` (`1.00%` of `W`)
  - `G_P,1 = G_P,2 = 11,824,630,906,863,353,856`, `P_1 = P_2 = 12,213,155,820,338,675,712`
  - `C_q,j = 81`, `C_a,j = 211,294,548,787,200` (`C = 211,294,548,787,281`)
  - **Exact scored costs (matching `costs.py` `direct_sums` and `depir_point` checker):**
    - `W = 213,433,580,364,024`
    - `S = 388,524,913,475,321,856`
    - `C = 211,294,548,787,281`
    - `L = 845,838,293,150,651`
    - `P = 12,213,155,820,338,675,712`

---

## 1. Storage Layout and Protocol Overview

### 1.1 Index, Homogeneous Polynomials, and Even-Weight Tail Equivalence
At `w = 2^15`, the query index `i ∈ [n_0]` splits by pure wiring into copy index `c = i mod w ∈ [w]` (low 15 wires)
and rank `s = ⌊i / w⌋ ∈ [C(m, D)]` (remaining wires). When `D ≤ m/2`, `s` is the colex rank of `S ∈ C([m], D)`; when
`D > m/2`, `s` is the colex rank of the complement `S̄ = [m] \ S ∈ C([m], m − D)` (a bijection since `C(m, D) = C(m, m − D)`).
For each copy `c ∈ [w]`, define the homogeneous degree-`D` multilinear polynomial over `F_2`:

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
Using the deterministic shuffled bucket orderings `ord_3` on `{0, 1}^{M_3}`, `ord_2[c_3]` on `{0, 1}^{M_2}` (for each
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
   `Σ_{u_3} T(M_2 + M_1, K − |u_3|) = T(M, K)`). For each `c_3 = K − |u_3|` (note `1 ≤ c_3 ≤ M_2 + M_1` since `M_3 < K`
   and `M_3 ≤ M − K`), `ord_2[c_3]` partitions `[0, T(M_2 + M_1, c_3))` into pairwise disjoint contiguous intervals
   `I_2(c_3, u_2) = [base_2[c_3](u_2), base_2[c_3](u_2) + T(M_1, c_3 − |u_2|))` across all `u_2` with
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

**Lemma 4 (Full storage utilization and worst-case `B_j, U_j`).**
1. *Every stored block is used:* As `q_j` ranges over `{0, 1}^M`, `q_{j,k}` ranges over all `{0, 1}^{M_k}`, reading
   every full and tail block of `IDX_k` (`k ∈ {3, 2, 1}`); and on `F_tail = ∅` (`F = ∅` if `r` even, `{0}` if `r` odd),
   `q_j ⊕ 1_{F_tail} = q_j` covers all `{u : |u| ≥ K}`, so by Lemma 1(1) every block of the Main Table is read.
2. *Worst-case `B_j = R_idx + R_main` and `U_j = U_idx + w · R_main`:* The `R_idx` index reads target distinct sub-tables
   (disjoint block ranges), and on a maximum-weight valid query `q^(j)` (`|q^(j)| ∈ {m − 1, m}`), every `|F| ≤ r`
   satisfies `|q^(j) ⊕ 1_F| ≥ (m − 1) − r ≥ 2r = D` (since `M ≥ 3r`), so all `R_main` tails `q_j ⊕ 1_{F_tail}` are
   pairwise distinct of weight `≥ K` and by Lemma 1(1) hit `R_main` pairwise distinct Main Table blocks. Thus
   `B_j = R_idx + R_main`. Counting all non-alignment-gap bits read by those `B_j` distinct blocks gives
   `U_j = U_idx + w · R_main` (`rules.md` §4.1). ∎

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

#### 4.2.1 Deterministic Constant Index Tables `IDX_3, IDX_2, IDX_1`
Given `(m, D, M_3, M_2, M_1)` satisfying Theorem conditions (1)–(3), `build_3chunk_tables` deterministically constructs
(via BLAKE2b-seeded Fisher–Yates shuffles):
1. **`ord_3` and `base_3(u_3)` (`u_3 ∈ {0, 1}^{M_3}`):** Shuffle `{0, 1}^{M_3} \ {0^{M_3}}` and place `0^{M_3}` (the
   minimum-size bucket `T(M_2 + M_1, K)`) **last**, assigning prefix-sum offsets `base_3(u_3) ∈ [0, max_b3]` where
   `max_b3 = N_store − T(M_2 + M_1, K)` (exact bit width `B_3 = max_b3.bit_length() ∈ {B_all − 1, B_all}`). If the
   bucket containing `2^{B_all − 1}` starts at `base_3 = 2^{B_all − 1}`, swap it with its predecessor so some `u_3*`
   bucket strictly straddles `2^{B_all − 1}` (guaranteeing carry propagation into bit `B_all − 1` in Layer A).
   Condition (3) guarantees at least one `a_3` has odd `T(M_2 + M_1, K − a_3)` so bit `0` of `base_3` is non-constant.
2. **`ord_2[c_3]` and `base_2[c_3](u_2)` (`c_3 ∈ {K − M_3, …, K}`, `u_2 ∈ {0, 1}^{M_2}`):** For each `c_3`, partition
   `{0, 1}^{M_2}` into positive-size elements (`T(M_1, c_3 − |u_2|) > 0`) and zero-size elements (`T(M_1, c_3 − |u_2|) = 0`).
   Place a minimum-positive-size element **last** (`(1 ≪ (c_3 − M_1)) − 1` of size `1` when `c_3 ≥ M_1`; `0^{M_2}` of size
   `T(M_1, c_3)` when `c_3 < M_1`, both guaranteed to exist by `M_3 ≤ M − K` and `M_1 ≤ K`), shuffle the remaining
   positive elements with a `c_3`-distinct seed, and assign prefix-sum offsets in `[0, max_b2(c_3)]` of exact bit width
   `w_2(c_3) = max_b2(c_3).bit_length()` (`max_b2(c_3) = T(M_2 + M_1, c_3) − (1 if c_3 ≥ M_1 else T(M_1, c_3))`). For
   `c_3* = K − |u_3*|`, if `target = 2^{B_all − 1} − base_3(u_3*)` falls on a bucket boundary or size-1 bucket, reposition
   `1^{M_2}` (size `2^{M_1} ≥ 32`) so `target` lies strictly inside a `(u_3*, u_2)` bucket (guaranteeing carry propagation
   into bit `B_all − 1` in Layer B). Assign zero-size `u_2` deterministic pseudorandom offsets in `[0, max_b2(c_3)]`.
   Because `M_3 ≤ K − 4`, every `c_3 ≥ 4` has `≥ 26` non-`2^{M_1}`-sized buckets wrapping `mod 2^{M_1}` multiple times,
   eliminating all low-bit correlations.
3. **`phi_1[c](u_1)` (`c ∈ {0, …, M_1 − 1}`, `u_1 ∈ {0, 1}^{M_1}`):** For each `c`, pick a `c`-distinct shuffled
   bijection from `{u_1 : |u_1| ≥ c}` onto `[0, T(M_1, c))`, and fill `{u_1 : |u_1| < c}` with deterministic pseudorandom
   values in `[0, T(M_1, c))` (exact bit width `w_1(c) = ⌈log₂ T(M_1, c)⌉ ≥ 3`).

**Exact record layouts (canonicalized indicators FIRST, offsets AFTER):**
For odd `L ∈ {M_3, M_2}`, define the canonical representative `canon(F)` of `F ∈ {0, 1}^L` (`|F| ≤ r`): if `|¬F| > r` or
`F_0 = 0`, `canon(F) = (F, 0)`; else `canon(F) = (¬F, 1)`. There are exactly `C_can(L, r)` canonical masks.
- **`IDX_3[q_3]` (`L_3 = ind_3 + V(M_3, r) · B_3` bits):**
  1. First `ind_3 = C_can(M_3, r) · (M_3 + 1)` bits: `ind_3(F_c)[a_3] = [|q_3 ⊕ F_c| = a_3]` (`a_3 = 0, …, M_3`) for each
     canonical `F_c`. For any `F_3` with `canon(F_3) = (F_c, fl)`, `[|q_3 ⊕ F_3| = a_3] = ind_3(F_c)[M_3 − a_3 if fl else a_3]`.
  2. Remaining `V(M_3, r) · B_3` bits: `base_3(q_3 ⊕ F_3)` (`B_3` bits) for all `V(M_3, r)` masks `F_3` (`|F_3| ≤ r`).
- **`IDX_2[q_2]` (`L_2 = ind_2 + V(M_2, r) · W_2` bits):**
  1. First `ind_2 = C_can(M_2, r) · (2 M_2 − 1)` bits: for each canonical `F_c`, `ind2_eq(F_c)[a_2] = [|q_2 ⊕ F_c| = a_2]`
     (`a_2 = 0, …, M_2`, `M_2 + 1` bits) and `ind2_ge(F_c)[t] = [|q_2 ⊕ F_c| ≥ t]` (`t = 2, …, M_2 − 1`, `M_2 − 2` bits).
     For any `F_2` with `canon(F_2) = (F_c, fl)`: `[|q_2 ⊕ F_2| = a_2] = ind2_eq(F_c)[M_2 − a_2 if fl else a_2]`,
     `[|q_2 ⊕ F_2| ≥ 1] = ¬ind2_eq(F_c)[M_2 if fl else 0]`, `[|q_2 ⊕ F_2| ≥ M_2] = ind2_eq(F_c)[0 if fl else M_2]`, and
     for `2 ≤ t ≤ M_2 − 1`, `[|q_2 ⊕ F_2| ≥ t] = ind2_ge(F_c)[t]` if `fl = 0` else `¬ind2_ge(F_c)[M_2 − t + 1]`.
  2. Remaining `V(M_2, r) · W_2` bits: `base_2[K − a_3](q_2 ⊕ F_2)` (`w_2(K − a_3)` bits) for all `F_2` (`|F_2| ≤ r`) and
     all `a_3 = 0, …, M_3`.
- **`IDX_1[q_1]` (`L_1 = V(M_1, r) · W_1` bits):** `phi_1[c](q_1 ⊕ F_1)` (`w_1(c)` bits) for all `F_1` (`|F_1| ≤ r`)
  and `c = 0, …, M_1 − 1`.

#### 4.2.2 Tail-Block Packing and Exact Mux Charges (`S_idx, R_idx, U_idx, G_mux`)
For each `k ∈ {3, 2, 1}`, write `L_k = q_k · w + rem_k` (`0 ≤ rem_k < w`):
- Store `q_k` full-block sub-tables (`q_k · 2^{M_k}` blocks total, 100% active utilization), read directly by `q_{j,k}`
  at `0` address gates (`q_k` read nodes, `q_k · w` used bits).
- If `rem_k > 0`, let `s_k = max{s ∈ [0, M_k] : 2^s · rem_k ≤ w}` and pack `2^{s_k}` consecutive `q_{j,k}` tail records
  into each block of a `2^{M_k − s_k}`-block tail sub-table (addressed directly by the top `M_k − s_k` bits of `q_{j,k}`
  at `0` address gates, `1` read node, `2^{s_k} · rem_k` used bits). By definition of `s_k` and `s_k ≤ M_k − 5 < M_k`
  (Condition 4), `2^{s_k} · rem_k > w / 2` (so NO two tail groups fit in one block; the `< w / 2` unused tail positions
  keep later records within their blocks, explicitly permitted by `rules.md` §5 Kind 1).
- When `s_k > 0`, extract the `rem_k` tail bits via a binary `2^{s_k}`-to-1 multiplexer tree controlled by the low `s_k`
  bits of `q_{j,k}` (`3 · (2^{s_k} − 1) · rem_k` gates, using `a ⊕ (sel ∧ (a ⊕ b))`). By Condition 4 (`ind_k ≤ q_k · w`
  for `k ∈ {3, 2}`, no indicators in `IDX_1`, and `2^{M_k − s_k} ≥ 32` distinct blocks), EVERY wire entering the tail
  mux is a distinct, non-constant, non-complementary pseudorandom offset bit over `≥ 32` blocks, giving `0` ODCs and
  `0` duplicates (exhaustively audited at `s_2 = 2, hi = 5, 513` gates in `small_case_test()`).

#### 4.2.3 Layer A: `(F_3, F_2) → (base_{32}, ind_{32})` (`G_layerA` gates)
For every pair `(F_3, F_2)` with `|F_3| + |F_2| ≤ r` (exact count `V(M_3 + M_2, r)`):
1. **Select `b_2 = base_2[K − |u_3|](u_2)` (`2 W_2 − w_{2,max}` gates per pair):**
   Because `{ind_3(F_3)[a_3]}_{a_3=0..M_3}` are one-hot, bit `j ∈ [0, w_{2,max})` of `b_2` is
   `⋁_{a_3 : j < w_2(K − a_3)} (ind_3(F_3)[a_3] ∧ base_2[K − a_3](F_2)[j])`. Summing over all `j` uses
   `Σ_j k_2(j) = W_2` AND gates and `Σ_j (k_2(j) − 1) = W_2 − w_{2,max}` OR gates (`2 W_2 − w_{2,max}` total). Since
   `M_3` is odd, `a_3 ≠ M_3 − a_3` for every `a_3`, so `(¬F_3, F_2)` never collides with `(F_3, F_2)` on any AND gate.
2. **Add `base_{32} = base_3(F_3) + b_2` (`2 + 5(w_{2,max} − 1) + 2(B_all − 1 − w_{2,max}) + 1[B_3 = B_all]` gates per pair):**
   Since `base_3 + b_2 < T(M, K) ≤ 2^{B_all}` and `w_{2,max} < B_all`, use a `B_all`-bit ripple-carry adder with no
   carry-out: half adder at bit `0` (`2` gates), `w_{2,max} − 1` full adders at bits `1..w_{2,max} − 1` (`5` gates each),
   `B_all − 1 − w_{2,max}` half adders at bits `w_{2,max}..B_all − 2` (`2` gates each), and at bit `B_all − 1` either
   `1` XOR gate (`base_3[B_all − 1] ⊕ carry`, when `B_3 = B_all`) or direct wire `carry` (`0` gates, when `B_3 = B_all − 1`).
3. **Canonical-shared remaining-weight indicators `ind_{32}[0..M_1 − 1]` (`G_ind32(M_3, M_2, r, K, M_1)` gates):**
   - For `c ∈ {1, …, M_1 − 1}`: `ind_{32}[c] = [K − |u_3| − |u_2| = c] = ⋁_{a_3 = max(0, K − c − M_2)..min(M_3, K − c)} (ind_3(F_3)[a_3] ∧ ind2_eq(F_2)[K − c − a_3])`.
   - For `c = 0`: `ind_{32}[0] = [|u_3| + |u_2| ≥ K] = ⋁_{a_3 = max(0, K − M_2)..M_3} (ind_3(F_3)[a_3] ∧ ind2_ge(F_2)[K − a_3])`.
   Because `M_3, M_2` are odd, every orbit `{F_3, ¬F_3} × {F_2, ¬F_2}` is uniquely indexed by its canonical weight pair
   `(w_3, w_2) ∈ {0, …, (M_3 − 1)/2} × {0, …, (M_2 − 1)/2}` with multiplicity `C(M_3, w_3) C(M_2, w_2)`, and because
   `M_3 + M_2 ≥ D + 2 > 2r`, at most two of the four complement variants `(f_3, f_2) ∈ {0, 1}^2` satisfy `|F_3| + |F_2| ≤ r`.
   Identical canonical AND gates `ind_3(F_{3,c})[a_{3,c}] ∧ ind2(F_{2,c})[a_{2,c}]` (including `t = M_2` reusing `ind2_eq[M_2]`)
   are merged via global gate memoization; `shared_ind32_gates(M_3, M_2, r, K, M_1)` computes the exact deduplicated
   AND + OR count in `O(M_3 · M_2)` time (verified `diff == 0` across all `1,586` pairs at `(18, 10)` in `small_case_test()`).

#### 4.2.4 Layer B: `((F_3, F_2), F_1) → addr` (`G_layerB` gates)
For every leaf `F_tail = (F_3, F_2, F_1)` with `|F_3| + |F_2| + |F_1| ≤ r` (exact count `R_main = V(M, r)`):
1. **Select `p_1 = phi_1_term(u_3, u_2, u_1)` (`2 W_1 − M_1` gates per leaf):**
   Because `{ind_{32}[c]}_{c=0..M_1−1}` are mutually exclusive (and all `0` when `K − |u_3| − |u_2| ≥ M_1`, yielding `p_1 = 0`),
   bit `j ∈ [0, M_1)` of `p_1` is `⋁_{c : j < w_1(c)} (ind_{32}[c] ∧ phi_1[c](F_1)[j])`, costing `W_1` AND gates and
   `W_1 − M_1` OR gates (`2 W_1 − M_1` gates).
2. **Add `addr = base_{32} + p_1` (`2 + 5(M_1 − 1) + 2(B_all − 1 − M_1) + 1 = 2 B_all + 3 M_1 − 4` gates per leaf):**
   A `B_all`-bit ripple-carry adder (half adder at bit `0`, `M_1 − 1` full adders at bits `1..M_1 − 1`, `B_all − 1 − M_1`
   half adders at bits `M_1..B_all − 2`, and `1` XOR gate at bit `B_all − 1`; no carry-out since `addr < T(M, K) ≤ 2^{B_all}`).
3. **Adaptive read:** Feed `addr` with hard-wired constant base `BASE_MAIN = S_idx` directly to the read node (`0` extra
   gates; `addr` polarity absorbed into final XOR gates).

Summing across all three stages gives the exact closed-form server answer gate count `G_A,j = G_mux + G_layerA + G_layerB`.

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
- a sorted list `I_{t*}` of disjoint closed integer intervals (`merge_iv_c` collapses to the enclosing hull
  `[(res[0][0], res[-1][1])]` whenever `len(res) > 8`; `split_blocks_c` over `width`-bit blocks collapses to the
  enclosing block hull `[(k ≪ width, ((ke + 1) ≪ width) − 1)]` whenever `ke − k > 4`),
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
   `s_min + 2^j ≥ cap_t`, and the forced-take loop (`_check_multistep_r4b`) verifies `y_min ≥ C(p − k, t − k)` and
   `y_max < 2^j` along takes until `t − k = 1` or `⌈log₂ C(p − k, t − k − 1)⌉ ≤ j`. When `(t, j) ∈ r4_fold` and
   `j = r_t − 1`, record `r4b_applied[t] = (j, s_min − const_t)`. After trimming `s` to `b_{p−1}`, update
   `s_j ← s_j ⊕ ι_t` (`k_j = 0`) or leave `s_j` unchanged (`k_j = 1`) when `(t, j) ∈ r4_fold`, else
   `s_j ← s_j ⊕ (ι_t ∧ (c_j ⊕ k_j))`.
5. **Compile-time metadata updates:** Update `I'_0, I'_t, P'_t, msb_only'[t]` conservatively over stays and takes (taking
   interval hulls whenever `len > 8` or `ke − k > 4`).

#### Whole-range correctness theorem for `build_unrank` (`3 ≤ D_u ≤ m/2`)

For any valid rank `s_0 ∈ [0, C(m, D_u))` naming `S_u = {c_1 < … < c_{D_u}} ⊆ [m]`, let `(t*, r*)` be the exact greedy
state at the start of step `p`: `t* = |S_u ∩ {0, …, p}|` and `r* = Σ_{u=1..t*} C(c_u, u) ∈ [0, C(p + 1, t*))`, and let
`s_bus = int(s[:b_p])`.
- **Lemma U1 (Unique fold bit):** Any `(t, j) ∈ r4_fold` satisfies `j = r_t − 1`, because `2^{r_t − 1} < C(p, t − 1) = cap_t − const_t`
  implies any `j ≤ r_t − 2` has `s_min + 2^j ≤ const_t + 2^{j+1} < cap_t`. ∎
- **Lemma U2 (Single-shift arithmetic preservation):** If `t* ≥ 2`, `const_{t*} > 0`, and `s_bus mod 2^{w_{t*}} = r* + δ`
  with either `δ = 0` or `δ = 2^{j_1}` (`j_1 ∈ P_{t*}`, active forced-take chain `const_{t*} ≤ r* < 2^{j_1}`), then
  `c_{w_{t*}} = [r* ≥ const_{t*}]`, staying requires `δ = 0`, and on a take `s'_bus mod 2^{r_{t*}} = (r* − const_{t*}) + δ'`
  with either `δ' = 0` or a single shift `δ' = 2^{j'}` (`j' ∈ shifts_in, j' < r_{t*}`) whose forced-take chain holds
  (in Case 3 where `j_1 < r_{t*}` and `(t*, j_f) ∈ r4_fold`, the pending-shift guard forces `j_1 = j_f` and `k_{j_f} = 1`,
  leaving bit `j_f` equal to `1` so the shift is never doubled). ∎
- **Lemma U3 (Exact stored `msb_only` invariant):** Whenever `msb_only[t] = (j_m, th_m)` is stored, `t` was entered solely
  from `t + 1` with `P_{t+1} = ∅` via Rule 4b at `j_m = r_{t+1} − 1`, and across the three ranges
  `[0, th_m)`, `[th_m, 2^{j_m})`, `[2^{j_m}, C(p + 1, t))` (noting `s_min + low − const = 2^{j_m}`), bit `j_m` of `s_bus`
  equals `[r* ≥ th_m]` identically. ∎
- **Lemma U4 (Interval containment):** Every compile-time update (`mod_iv_c`, `split_blocks_c`, `_shift_blk`, `merge_iv_c`
  hull collapses) is a sound over-approximation of the reachable bus values, preserving `s_bus ∈ I_{t*}` across stays,
  takes, folds, truncations, and `t* = 1 → 0` (where any active shift `j_1` satisfies `p < 2^{j_1} ⇒ w_1 ≤ j_1 ⇒ 2^{j_1} ≡ 0 (mod 2^{w_1})`). ∎

By downward induction on `p = m − 1, …, 0`, invariants **(I1)** (`τ_t = [t* = t]`, with the documented `r5b` relaxation
confined to `(6, 3), (7, 3), (8, 4)`), **(I2)** (single-shift contract and `msb_only` invariant), and **(I3)**
(`s_bus ∈ I_{t*}`) hold at every step, giving exact `v_p = [p ∈ S_u]`. `Q(m, D)` is the exact procedure-defined gate
count of `build_query(m, D)` reachable from `(v_raw, q_2)` (`rules.md` §3, §8).

**Exact values for all 14 listed native points at `w = 32768` (`costs.py` `PARAMS`):**

| `(m, D)` | `(M_3, M_2, M_1)` | `Q(m, D)` | `G_A,j` | `R_j = B_j` | `R_idx` | `S_j` (bits) | `S_idx` (blocks) |
|---|---|---:|---:|---:|---:|---:|---:|
| (32, 16) | (11, 13, 7) | 7,702 | 2,678,224,508 | 11,461,006 | 57 | 45,046,718,103,552 | 434,720 |
| (34, 16) | (11, 15, 7) | 9,252 | 5,090,438,153 | 19,548,244 | 198 | 213,164,834,357,248 | 6,345,760 |
| (36, 16) | (11, 15, 9) | 11,047 | 9,492,507,429 | 32,267,886 | 218 | 951,329,680,261,120 | 6,968,896 |
| (37, 18) | (13, 15, 8) | 11,978 | 37,559,763,972 | 135,143,083 | 287 | 1,556,607,257,083,904 | 9,080,960 |
| (38, 18) | (11, 17, 9) | 13,050 | 51,412,445,213 | 176,143,220 | 908 | 3,355,960,165,859,328 | 118,299,200 |
| (38, 22) | (15, 15, 7) | 12,934 | 320,863,314,982 | 1,379,464,939 | 339 | 1,151,878,278,610,944 | 11,059,232 |
| (40, 16) | (11, 19, 9) | 14,783 | 27,456,902,640 | 80,837,169 | 1,933 | 17,073,573,286,510,592 | 1,010,571,840 |
| (40, 20) | (15, 17, 7) | 15,413 | 272,110,447,289 | 928,497,074 | 1,310 | 11,271,151,793,537,024 | 167,084,064 |
| (41, 20) | (15, 17, 8) | 16,384 | 370,970,547,000 | 1,221,247,503 | 1,371 | 24,580,471,781,654,528 | 174,981,248 |
| (41, 22) | (17, 15, 8) | 16,524 | 970,857,404,290 | 3,533,048,119 | 547 | 15,757,089,485,029,376 | 35,659,904 |
| (42, 20) | (13, 19, 9) | 17,733 | 501,399,351,755 | 1,594,836,169 | 4,433 | 52,940,626,460,540,928 | 2,316,468,800 |
| (43, 20) | (15, 19, 8) | 19,103 | 685,331,488,696 | 2,068,568,910 | 4,846 | 112,434,731,205,263,360 | 2,516,582,528 |
| (43, 24) | (19, 15, 8) | 19,007 | 4,739,919,651,019 | 17,407,243,466 | 1,138 | 46,416,333,658,652,672 | 411,377,792 |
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
     `U_j((1, …, sz), k) = [|q_tail[0..sz−1]| ≤ k] = ¬dp[sz − 1][k + 1]` for **all** `k ∈ {0, …, sz − 1}` (since
     `M ≥ 3r` guarantees `{1, …, sz} ⊆ dom(dp[sz − 1])`). Reusing `¬dp[sz − 1][k + 1]` directly costs `0` gates for all
     prefix subsets `F = (1, …, sz)` (`−Σ_{sz=2..r} (2 sz − 2) = −r(r − 1)` gates per server) and eliminates every
     duplicate between `U_j` and `dp`.
   - **Lemma 5 (Zero-intersection pruning for `|F| = r, F_0 > m − D`):** If `|F| = r` and `F_0 > m − D`, then
     `α_j(F) = 1 ⇒ |F ∩ supp(q^(j))| ≥ 1` on both `j = 1, 2` (since `min(S) ≤ m − D < F_0` forces `h_{F_0} = q^(1)_{F_0}`,
     making `α_1(F) = 0` when `q^(1)|_F = 0` and `α_2(F) = 0` when `q^(2)|_F = 0`). Hence `U_j(F, 0)` is omitted for all
     `C(D − 1, r)` such subsets (`−C(D − 1, r)` gates per server).
   - **Lemma 6 (`F = (0, m − 1)` parity-DP reuse when `r` is even):** When `r` is even, `F = (0, m − 1)` has `s = 2`
     (in `sets_F`), and `W_j[D + 2] ∨ (W_j[D] ∧ U_j((0, m − 1), 1)) = [|q^(j)_tail[0..M−2]| ≥ D − 1] = dp[M − 2][D − 1]`
     identically (because `|q^(j)| = q^(j)_0 + q^(j)_{m−1} + |q^(j)_tail[0..M−2]|` is even). Reusing `dp[M − 2][D − 1]`
     directly as the starting accumulator for `V_j((0, m − 1))` skips `U_j((0, m − 1), 1)` (`−1` gate in `g_U`) and the
     `k = 1` AND+OR in `V_j((0, m − 1))` (`−2` gates in `g_V`), eliminating the unique `V_j` vs `dp` duplicate.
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
- **Kind 1 (Storage):** Every Main Table block and every full `IDX_k` block is 100% active. Every tail block of `IDX_k`
  holds `2^{s_k} · rem_k > w / 2` active bits (all feeding mux/Layer A/Layer B gates), so no two tail groups fit in one
  block; the `< w / 2` alignment gap keeps later records within their blocks (`rules.md` §5 Kind 1) and is excluded
  from `U_j`.
- **Kind 2 (Messages):** All `M` query bits are uniform independent coins/masked coins; all `w · R_main` answer bits
  feed `Reconstruct`.
- **Kind 3 (0 ODCs and 0 existing-wire semantic duplicates):**
  - `Preprocess_j`: backward-DCE Möbius transform `Z_even(m, D)` (`0` dead/constant/duplicate gates); constant index
    tables require `0` gates.
  - `Query`: `checkers/odc_scan.py` reports `0` removable gates across small cases including complement `(10, 6)`.
  - `Answer_j`: `small_case_test()` exhaustively verifies on `(18, 10, 5, 7, 5)` at `w = 235` (`s = (0, 2, 0)`):
    - `0` constant, input-duplicate, or intra-table duplicate bits across all wires of `IDX_3, IDX_2, IDX_1`;
    - `0` ODCs and `0` semantic duplicates across all `513` gates of the `s_2 = 2` tail-packing muxes;
    - `0` ODCs and `0` semantic duplicates across all `365,042` gates of Layer A (`1,586` pairs, exact `diff = 0`);
    - `0` ODCs and `0` semantic duplicates across `12` diverse Layer B leaves (`131,072`-row full truth tables, exact `diff = 0`).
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
2. Exhaustive `build_query` verification of **both** retained `v_raw` **and** `q_2` across all `C(m, D_u)` valid indices
   at `(8, 4), (10, 4)` and complement `(10, 6)`.
3. Backward-DCE Möbius verification of `Z_even(m, D)`, exact `G_pred(m, D) == created == reachable`, and end-to-end
   2-server PIR recovery using actual `build_query` outputs (with sentinel `1` on trimmed entries to prove masking) at
   `(8, 4), (10, 4), (10, 6)`.
4. Complete 3-chunk adaptive table ranking audit at `(18, 10, 5, 7, 5)` (`w_test = 235`, `s = (0, 2, 0)`): exact `IDX_3/2/1`
   bit uniqueness, exact `513`-gate tail-packing mux ODC/duplicate audit, exact all-`1,586`-pair (`365,042`-gate) Layer A
   ODC/duplicate audit, Layer B ODC/duplicate/bijection audit (`131,072`-row exact truth tables), exact `G_pred(18, 10)`,
   and end-to-end 3-chunk 2-server PIR recovery using actual complement `build_query(18, 10)`.

---

## 7. Relation to Published Work and What Is New

- **Inherited ingredients (Published / Prior work):**
  - Homogeneous multilinear finite-difference two-server PIR over `F_2` with `w = 2^15` (4 KiB) block-packed records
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
     inside tight storage budgets (`S ≤ 4n` and `S ≤ 2n`) at far lower server work than untrimmed half-storage.
  2. **3-Chunk Adaptive Table Ranking (`IDX_3, IDX_2, IDX_1` + Layer A + Layer B):** Replaces combinational ranking
     circuits (which suffer cross-prefix carry-bit collisions and `5%–8%` gate overhead) with three tiny constant index
     tables (`0.007%–0.019%` of Main Table storage, `0` preprocessing gates) and a two-layer canonical-shared adder
     pipeline (`G_A,j = G_mux + G_layerA + G_layerB`), cutting amortized server answer gates to **`331.3–339.7` gates per
     read (`1.01%–1.04%` of `w = 32768`)** with `0` ODCs, `0` semantic duplicates, and an exact closed-form gate count.
  3. **Non-degenerate tail-block packing & deterministic straddling:** Packs `2^{s_k}` tail records per block (`> 50%`
     active utilization, `≥ 32` blocks, indicators confined to full blocks) and deterministically straddles `2^{B_all − 1}`
     in both `ord_3` and `ord_2[c_3*]`, eliminating every constant-input mux and MSB carry ODC across the entire domain.
  4. **Zero-gate complement unranking for `D > m/2`:** Unranks `D_u = m − D` and absorbs complementation into `q_2` and
     `Reconstruct` at `0` extra gates.
  5. **Duplicate-free closed-form `Reconstruct` masking (`G_pred(m, D)`):** Extends tail-threshold parity masking with
     full DP-prefix reuse (`−r(r − 1)` gates per server), Lemma 5 zero-intersection pruning (`−C(D − 1, r)` / `−2 C(D − 1, r)`
     gates), and Lemma 6 `F = (0, m − 1)` even-`r` DP reuse (`−3` gates per server), achieving `0` ODCs and `0`
     existing-wire semantic duplicates with exact `G_pred(m, D) == created == reachable`.
