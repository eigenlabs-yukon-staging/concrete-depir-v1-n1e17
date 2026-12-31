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
   `T(M_2 + M_1, K − a_3)` is odd, and letting `c_3* = K − M_3` and `tail_min = 1` if `c_3* ≥ M_1` else `T(M_1, c_3*)`:
   - `N_store − T(M_2 + M_1, K) ≥ 2^{B_all − 1} + tail_min + 1`, and
   - `C(M_2 + M_1, c_3*) ≥ tail_min + 1`
   (where `N_store = T(M, K)` and `B_all = ⌈log₂ N_store⌉`, hence `B_3 = B_all` and Lemma S2 guarantees carry
   propagation into bit `B_all − 1` in **both** Layer A and Layer B unconditionally);
4. **Non-degenerate collision-free tail packing at block size `w`**: with exact bit widths and exact consumed indicator
   sets (`§4.2.1`):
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
   - put per-mask offset bit counts `(B_{rec,3}, B_{rec,2}, B_{rec,1}) = (B_3, W_2, W_1)`, and for each `k ∈ {3, 2, 1}`:
     `q_k = ⌊L_k / w⌋`, `rem_k = L_k mod w`, and `s_k = max{s ∈ [0, M_k] : 2^s · rem_k ≤ w}` if `rem_k > 0` else `0`,
   we require `ind_3 ≤ q_3 · w`, `ind_2 ≤ q_2 · w`, and whenever `rem_k > 0`: `M_k − s_k ≥ 5`, and if `s_k ≥ 1` then
   `V(M_k − s_k, r) · B_{rec,k} ≥ rem_k` (Condition 4c: ordering all masks with `F_k mod 2^{s_k} = 0` last in `IDX_k`
   confines every tail bit to masks with `F_k mod 2^{s_k} = 0`, eliminating all `{F_k, F_k ⊕ d}` tail-mux collisions).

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
- `G_Q = Q_unrank(m, D) + (m − 1)`, where `Q_unrank(m, D)` is the procedure-defined exact reachable gate count of the
  coin-free subset unranking circuit `build_unrank(c, s, m, min(D, m − D))` (`0` standalone NOT gates, `0` dead gates,
  `s ∈ [0, C(m, min(D, m − D)))`, §4.3), and `+(m − 1)` is the explicit closed-form count of the `m − 1` independent
  per-coordinate masking gates `q_2[j] = z_j ⊕ v_{j+1}` (or `z_j ⊙ v_{j+1}` when `D > m/2`),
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

**Headline candidate at `n = 10^17` (`direct_sum(1 × m44D24 + 1 × ds2_2xm42D22_8xm38D20)` at `w = 2^{15} = 32768`; listed in `costs.py` `direct_sums`):**
- Component `X = m44D24` (`m = 44, D = 24, r = 12, (M_3, M_2, M_1) = (15, 15, 13)`, `s = (0, 0, 1)`, `a = 1`):
  `n_0 = 57,705,737,423,093,760`, `N_store = T(43, 23) = 3,345,997,029,244`, `S_idx = 15,634,432` blocks (`R_idx = 505`),
  `S_j = 109,642,142,963,335,168`, `R_j = B_j = 23,756,368,273`, `U_j = 778,448,675,563,711`,
  `G_A,j = 9,696,754,566,059` (`G_mux = 48,714` in `IDX_1` only, `0` mux gates in `IDX_3` and `IDX_2`),
  `G_P,j = 3,012,798,397,146,595,328`, `C_q,j = 43`, `C_a,j = 778,448,659,021,824`,
  `G_Q = Q_unrank(44, 24) + 43 = 20,404 + 43 = 20,447`, `G_R = 3,116,782,303,435,614`.
- Component `Y = ds2_2xm42D22_8xm38D20` (Native Shared-Index Two-Component Direct Sum `DS2_shared(m42D22, 2; m38D20, 8)`, §0.1, `b = 1`):
  - Base `A = m42D22` (`m = 42, D = 22, r = 11, (M_3, M_2, M_1) = (15, 13, 13)`, `s = (1, 0, 1)`, `2` shared-index copies):
    `n_A = 16,835,923,391,938,560`, `N_store = T(41, 21) = 1,099,511,627,776`, `S_idx = 2,666,496` blocks (`R_idx = 184`),
    `G_A,j = 1,927,442,344,417` (`G_mux = 72,204`), `G_P,j = 984,834,000,046,522,368`, `G_Q = 17,692 + 41 = 17,733`,
    `G_R = 623,708,146,044,384`.
  - Base `B = m38D20` (`m = 38, D = 20, r = 10, (M_3, M_2, M_1) = (13, 13, 11)`, `s = (0, 0, 0)`, `8` shared-index copies):
    `n_B = 1,100,283,923,988,480`, `N_store = T(37, 19) = 68,719,476,736`, `S_idx = 759,808` blocks (`R_idx = 98`),
    `G_A,j = 167,938,074,256` (`G_mux = 0`), `G_P,j = 54,232,582,506,938,368`, `G_Q = 13,013 + 37 = 13,050`,
    `G_R = 68,797,999,465,073`.
  - Combined native point `ds2_2xm42D22_8xm38D20`:
    `n_Z = 2 n_A + 8 n_B = 42,474,118,175,784,960`, `S_Z,j = 90,072,104,820,539,392`,
    `R_Z,j = B_Z,j = 13,704,367,274`, `U_Z,j = 449,064,706,781,265`, `G_A,Z,j = 2,095,380,418,673`,
    `G_P,Z,j = 2,403,528,660,148,551,680`, `C_q,Z,j = 78`, `C_a,Z,j = 449,064,697,593,856`,
    `G_Q,Z = 31,885`, `G_R,Z = 1,796,866,499,334,228`.
- Combined `direct_sum` (`1 × m44D24 + 1 × ds2_2xm42D22_8xm38D20`, total capacity `n_0 = 100,179,855,598,878,720 ≥ 10^17`):
  - `S_1 = S_2 = 199,714,247,783,874,560` (`1.99714 n ≤ 2n`)
  - `R_1 = R_2 = B_1 = B_2 = 37,460,735,547`, `U_1 = U_2 = 1,227,513,382,344,976`
  - `G_A,1 = G_A,2 = 11,792,134,984,732` (`0.95%` of `W`)
  - `G_P,1 = G_P,2 = 5,416,327,057,295,147,008`, `P_1 = P_2 = 5,616,041,305,079,021,568`
  - `C_q,j = 121`, `C_a,j = 1,227,513,356,615,680` (`C = 1,227,513,356,615,801`)
  - **Exact scored costs (matching `costs.py` `direct_sums` and `depir_point` checker):**
    - `W = 1,239,305,517,388,828`
    - `S = 199,714,247,783,874,560`
    - `C = 1,227,513,356,615,801`
    - `L = 4,913,648,802,822,717`
    - `P = 5,616,041,305,079,021,568`

### 0.1 Native Shared-Index Two-Component Direct Sum `DS2_shared(X, a; Y, b)` (`a ≥ 2, b ≥ 2`)

**Proposition (Native shared-index composition).** Let `X` and `Y` be any two admissible native points of the Theorem
above at the same block size `w = 2^{b_w}`, and let `a ≥ 2`, `b ≥ 2` be integers. Put `n_Z = a · n_X + b · n_Y`.
Define the native scheme `Z = DS2_shared(X, a; Y, b)` on databases `x ∈ {0, 1}^{n_Z}` (partitioned into `a` blocks of
size `n_X` followed by `b` blocks of size `n_Y`) as follows:
1. **Shared-index storage (`DS_1 = DS_2`):** Store `X`'s constant index tables `(IDX_3, IDX_2, IDX_1)` **once**
   (`S_{idx,X}` blocks) followed by `a` contiguous Main Tables (`a · N_{store,X}` blocks, zero alignment gaps since
   `w ∣ S_{X,j}`), followed by `Y`'s constant index tables **once** (`S_{idx,Y}` blocks) and `b` contiguous Main Tables
   (`b · N_{store,Y}` blocks). Total per-server storage:
   `S_{Z,j} = w · (S_{idx,X} + a · N_{store,X} + S_{idx,Y} + b · N_{store,Y})`.
   Preprocessing evaluates `Preprocess_X` independently on each of the `a` copies of `X` and `Preprocess_Y` on each of
   the `b` copies of `Y`, writing the constant index tables at `0` gates: `G_{P,Z,j} = a · G_{P,X,j} + b · G_{P,Y,j}`.
2. **`Query_Z(i; z_X, z_Y)`:** Using the benchmark's exact reference routing circuits (`rules.md` §5,
   `checker/reference_circuits.py`, explicitly exempt from §5 Kind 3 ODC scan): feed `i` (`⌈log₂ n_Z⌉` bits) into
   `D(n_Z, n_X)` to obtain `(t_X, o_X)` (`o_X ∈ [0, n_X)`), feed `i` into `E(n_Z, a · n_X)` to obtain `(i_Y, flag)`
   (`flag = [i ≥ a · n_X]`), and feed `i_Y` into `D(n_Z, n_Y)` to obtain `(t_Y, o_Y)` (`o_Y ∈ [0, n_Y)`). Run
   `Query_X(o_X; z_X)` and `Query_Y(o_Y; z_Y)` with **independent uniform coins** `(z_X, z_Y)`, sending
   `(q_{X,j}, q_{Y,j})` to Server `j` (`C_{q,Z,j} = C_{q,X,j} + C_{q,Y,j}`). Because `a ≥ 2` and `b ≥ 2`, **every**
   output wire `(t_X, o_X, flag, t_Y, o_Y)` of `D, E, D` is live and consumed. Exact gate count:
   `G_{Q,Z} = G_{Q,X} + G_{Q,Y} + D(n_Z, n_X) + E(n_Z, a · n_X) + D(n_Z, n_Y)`.
3. **`Answer_{Z,j}(DS_j, (q_{X,j}, q_{Y,j}))` (shared address evaluation, zero duplicate gates):**
   - On `q_{X,j}`: read `X`'s constant index tables **once** (`R_{idx,X}` reads, `U_{idx,X}` used bits), evaluate `X`'s
     address circuit `Answer_{X,j}` **once** (`G_{A,X,j}` gates, producing `addr_X(F_tail)` for all `R_{main,X}` masks),
     and read all `a · R_{main,X}` Main Table blocks across copies `t ∈ [a]` using constant copy bases
     `BASE_{X,t} = S_{idx,X} + t · N_{store,X}` (free by `rules.md` §3).
   - On `q_{Y,j}`: likewise read `Y`'s constant index tables **once** (`R_{idx,Y}` reads, `U_{idx,Y}` used bits),
     evaluate `Y`'s address circuit **once** (`G_{A,Y,j}` gates), and read all `b · R_{main,Y}` Main Table blocks using
     constant copy bases `BASE_{Y,t}` (`0` extra gates).
   - Exact per-server quantities:
     `R_{Z,j} = B_{Z,j} = (R_{idx,X} + a · R_{main,X}) + (R_{idx,Y} + b · R_{main,Y})`,
     `U_{Z,j} = (U_{idx,X} + a · w · R_{main,X}) + (U_{idx,Y} + b · w · R_{main,Y})`,
     `G_{A,Z,j} = G_{A,X,j} + G_{A,Y,j}`, `C_{a,Z,j} = a · C_{a,X,j} + b · C_{a,Y,j}`.
   - Sharing `IDX` and `Answer` across the `a` copies of `X` (and `b` copies of `Y`) eliminates all duplicate index reads
     and duplicate address gates across copies (`rules.md` §5 Kind 3 & Kind 4), while `q_{X,j}` and `q_{Y,j}` are
     independent disjoint inputs so `Answer_{X,j}` and `Answer_{Y,j}` share zero duplicate wires.
4. **`Reconstruct_Z` (shared predicate evaluation, zero duplicate gates):**
   - Compute `X`'s masked predicates `α'_{X,j}(F)` **once** (`G_{pred}(m_X, D_X)` gates). For each copy `t ∈ [a]`,
     accumulate `⊕_F (α'_{X,1}(F) ∧ b^{(t)}_{X,1}(F) ⊕ α'_{X,2}(F) ∧ b^{(t)}_{X,2}(F))` (`w · (4 R_{main,X} − 1)` gates
     per copy, consuming disjoint answer wires `b^{(t)}_j(F)`) and select bit `c_X` via `M(w, 1)` (`3(w − 1)` gates per
     copy), then select copy `t_X ∈ [a]` via `M(a, 1)` (`3(a − 1)` gates; subtotal `a · 3(w − 1) + 3(a − 1) = 3(a w − 1)`).
   - Likewise for `Y`: `G_{pred}(m_Y, D_Y) + b · w · (4 R_{main,Y} − 1) + 3(b w − 1)` gates.
   - Select between `out_X` and `out_Y` using `flag` via `M(2, 1)` (`3` gates).
   - Exact total: `G_{R,Z} = G_{pred}(X) + a w (4 R_{main,X} − 1) + 3(a w − 1) + G_{pred}(Y) + b w (4 R_{main,Y} − 1) + 3(b w − 1) + 3`.
5. **Perfect correctness (`ε_c = 0`) and perfect privacy (`ε_p = 0`):** If `i < a · n_X`, then `flag = 0`, `t_X = ⌊i / n_X⌋ < a`,
   `o_X = i mod n_X`, `out_X = x_i`, and `M(2, 1)` outputs `out_X = x_i`. If `i ≥ a · n_X`, then `flag = 1`,
   `i_Y = i − a · n_X < b · n_Y`, `t_Y = ⌊i_Y / n_Y⌋ < b`, `o_Y = i_Y mod n_Y`, `out_Y = x_i`, and `M(2, 1)` outputs
   `out_Y = x_i`. For every fixed `i`, `(q_{X,j}, q_{Y,j})` is a product of two independent uniform distributions on
   `{0, 1}^{M_X} × {0, 1}^{M_Y}` independent of `i` (`ε_p = 0`). ∎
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
   `T(M, K)`). For each `c_3 = K − |u_3|` (`4 ≤ c_3 ≤ M_2 + M_1 − 1` since `M_3 ≤ min(K − 4, M − K − 1)`),
   `ord_2[c_3]` partitions `[0, T(M_2 + M_1, c_3))` into pairwise disjoint contiguous intervals
   `I_2(c_3, u_2) = [base_2[c_3](u_2), base_2[c_3](u_2) + T(M_1, c_3 − |u_2|))` across all `u_2` with
   `T(M_1, c_3 − |u_2|) > 0`. Finally, for any `(u_3, u_2)` with `c_2 = c_3 − |u_2| ≤ M_1`:
   - if `c_2 = M_1`, `T(M_1, M_1) = 1` (uniquely `u_1 = 1^{M_1}`) and `phi_1_term = 0 ∈ [0, 1)`;
   - if `c_2 ≤ M_1 − 1`, put `c = max(0, c_2) ∈ {0, …, M_1 − 1}`; then `phi_1[c]` bijects `{u_1 : |u_1| ≥ c}` onto
     `[0, T(M_1, c))`.
   Thus `(u_3, u_2, u_1) ↦ idx_3c(u)` bijects `{|u| ≥ K}` onto `[0, T(M, K))`.
2. For any `u` with `|u| < K`, put `c_3 = K − |u_3|` and `c_2 = c_3 − |u_2|`.
   - If `c_2 ≥ M_1`, `phi_1_term = 0`, and `0 ≤ base_2[c_3](u_2) ≤ max_b2(c_3) < T(M_2 + M_1, c_3)` (including for
     zero-size `u_2`), so `idx_3c(u) = base_3(u_3) + base_2[c_3](u_2) < T(M, K)`.
   - If `c_2 ≤ M_1 − 1`, put `c = max(0, c_2)`; then `T(M_1, c_2) = T(M_1, c) > 0`, `I_2(c_3, u_2)` has size
     `T(M_1, c)` inside `[0, T(M_2 + M_1, c_3))`, and `phi_1[c](u_1) ∈ [0, T(M_1, c))` for all `u_1`, so `idx_3c(u) < T(M, K)`. ∎

**Storage layout (`DS_1 = DS_2`, total `S_j = w · (S_idx + N_store)` bits):**
Each server stores four contiguous block-aligned regions:
1. `IDX_3` (`S_{idx,3}` blocks, base `0`): constant index table for `q_3 ∈ {0, 1}^{M_3}` (§4.2.1–§4.2.2),
2. `IDX_2` (`S_{idx,2}` blocks, base `S_{idx,3}`): constant index table for `q_2 ∈ {0, 1}^{M_2}`,
3. `IDX_1` (`S_{idx,1}` blocks, base `S_{idx,3} + S_{idx,2}`): constant index table for `q_1 ∈ {0, 1}^{M_1}`,
4. **Main Table** (`N_store = T(M, K)` full `w`-bit blocks, constant base `BASE_MAIN = S_idx`): block
   `BASE_MAIN + idx_3c(y_1, …, y_{m−1})` stores `f(y)` for every even-weight `y` with `|y| ≥ D`.

Because `IDX_3, IDX_2, IDX_1` depend only on the public parameters `(m, D, M_3, M_2, M_1, w)`, `Preprocess_j` writes
them as hard-wired constants at `0` Boolean gates (`rules.md` §3), while charging `1` per bit in `S_j` and `P_j`.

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
   - *Round-2 adaptive main-table reads (`R_main` read nodes):* Read `b_j(F) = DS_j[BASE_MAIN + addr(F_tail)]` (constant
     base `BASE_MAIN = S_idx` free by `rules.md` §3) and return the `R_main` blocks (`C_a,j = w · R_main`).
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

*Proof.* By linearity check one monomial `Π_{p ∈ T} y_p` (`|T| = D`), giving `⊕_{U ⊆ S} f_c(q^(1) ⊕ 1_U) = a^c_S`.
Partition `2^S` into `|U| < r` (Server 1 via `E = U`), `|U| > r` (Server 2 via `E = S \ U`), and `|U| = r` (split by
`a* ∈ U` to Server 1 and `a* ∉ U` to Server 2 via `E = S \ U`). For every `|E| ≢ r (mod 2)` (`|E| ≤ r − 1`),
`y = q^(j) ⊕ 1_E` has odd weight; by Euler's homogeneous identity over `F_2` for even degree `D`,
`⊕_{p ∈ supp(y)} f_c(y ⊕ e_p) = (|y| − D mod 2) f_c(y) = f_c(y)`. Collecting coefficients of the resulting even-weight
neighbors `q^(j) ⊕ 1_F` (`|F| ≤ r, |F| ≡ r (mod 2)`, noting `β_2 = β` since `D` is even) yields `α_1(F), α_2(F)`. ∎

**Lemma 3 (Exact equivalence under weight-trimmed storage and `V_j(F)` masking).**
For every `S ∈ C([m], D)`, `z_tail ∈ {0, 1}^M`, `j ∈ {1, 2}`, and `F` (`|F| ≤ r, |F| ≡ r (mod 2)`): let
`y = q^(j) ⊕ 1_F` (even weight), `b_j(F) = DS_j[BASE_MAIN + idx_3c(y_1, …, y_M)]`, and `V_j(F) = [|y| ≥ D]`.
By Lemma 1(2), every read address lies in `[BASE_MAIN, BASE_MAIN + N_store) ⊆ [0, S_j / w)`. When `|y| ≥ D`,
`|y_tail| ≥ K`, so Lemma 1(1) gives `b_j(F) = f(y)` and `V_j(F) = 1`; when `|y| < D`, `V_j(F) = 0` and `f(y) = 0^w`,
so `(α_j(F) ∧ V_j(F)) ∧ b_j(F) = 0^w = α_j(F) ∧ f(y)`. Thus `Reconstruct` outputs `a^c_S = x_i` with `ε_c = 0`. ∎

**Lemma 4 (100% storage-bit utilization and exact worst-case `B_j, U_j`).**
1. *Every stored bit outside `< w / 2` tail alignment gaps feeds at least one gate or output in `Answer_j`:*
   - In `IDX_3`: since `M_3 ≤ M − K − 1`, `c_3 = K − a_3 ≤ M_2 + M_1 − 1`, so `T(M_2 + M_1, c_3) ≥ M_2 + M_1 + 1 ≥ 11`
     and `w_2(c_3) ≥ 4 ≥ 1` for every `a_3 ∈ {0, …, M_3}`. Layer A pair `(F_c, 0)` consumes all `M_3 + 1` bits of
     `ind_3(F_c)`, and pair `(F_3, 0)` consumes all `B_3` bits of `base_3(F_3)`.
   - In `IDX_2`: Layer A pair `(0, F_2)` consumes all `W_2` bits of `base_2[K − a_3](F_2)`. For each canonical `F_c`,
     direct access `(0, F_c)` reads exactly `(eq_dir, ge_dir)`, and complement access `(0, ¬F_c)` occurs iff
     `M_2 − |F_c| ≤ r`, reading `{M_2 − a_2 : a_2 ∈ eq_dir}` and `{M_2 − t + 1 : t ∈ ge_dir}`. Storing `(eq_dir, ge_dir)`
     on singleton orbits and `(eq_both, ge_both)` on paired orbits ensures **100.000%** of stored `IDX_2` bits feed
     Layer A gates (`0` unused bits).
   - In `IDX_1`: Layer B leaf `(0, 0, F_1)` consumes all `W_1` bits of `phi_1[c](F_1)` (`w_1(c) ≥ 3 ≥ 1`).
   - In Main Table: on `F_tail = ∅`, `q_j ⊕ 1_{F_tail} = q_j` covers all `{|u| ≥ K}`, hitting every block by Lemma 1(1).
2. *Worst-case `B_j = R_idx + R_main` and `U_j = U_idx + w · R_main`:* Index reads target disjoint sub-tables, and on a
   maximum-weight valid query `q^(j)` (`|q^(j)| ∈ {m − 1, m}`), every `|F| ≤ r` satisfies `|q^(j) ⊕ 1_F| ≥ (m − 1) − r ≥ D`,
   hitting `R_main` pairwise distinct Main Table blocks. Counting all active bits (excluding `< w / 2` tail alignment
   gaps) gives exact `U_j = U_idx + w · R_main` (`rules.md` §4.1). ∎

---

## 3. Privacy (Perfect, `ε_p = 0`)

`Query` draws `z_tail ∈ {0, 1}^M` uniformly at random. Server 1 receives `q_1 = z_tail` (uniform on `{0, 1}^M`,
independent of `i`); for every fixed `i`, `q_2 = z_tail ⊕ v_tail` is a bijection of `z_tail` and hence also uniform
on `{0, 1}^M`, independent of `i`. Thus `ε_p = 0` (`kp = "p"`). ∎

---

## 4. Circuits and Exact Gate Counts

### 4.1 Preprocessing Circuit (`G_P,1 = G_P,2 = w · Z_even(m, D)`)
For each copy `c ∈ [w]` independently, `Preprocess_j` evaluates the `m`-dimensional Boolean Möbius transform from the
degree-`D` layer, updating `A[y] ← A[y] ⊕ A[y ⊕ e_p]` only where both operands are structurally nonzero and pruning
backward from the stored even-weight outputs `{|y| ≥ D, |y| even}`, costing exact `Z_even(m, D)` XOR gates per copy
(verified against explicit backward-DCE DAG simulation in `small_case_test()`). The constant index tables `IDX_3, IDX_2, IDX_1`
require `0` Boolean gates (`rules.md` §3). Total: `G_P,1 = G_P,2 = w · Z_even(m, D)`.

### 4.2 Answer Circuit (`G_A,j = G_mux + G_layerA + G_layerB`) — 3-Chunk Adaptive Table Ranking

#### 4.2.1 Unconditional Bit-Width Bound, Layer-A & Layer-B Carry Straddling, and Index Tables

**Lemma S1 (`w_{2,max} < B_all` unconditionally).** Across the entire theorem domain, `w_{2,max} ≤ B_all − 1 < B_all`.
*Proof.* Put `p = M_2 + M_1` and `c = K − M_3`. Because `M_3 ≥ 5` and `K = D − 1 < 2M / 3`, we have
`c + 1 = K − M_3 + 1 ≤ K − 4 < 2M / 3 < 2(M − K) = 2(p − c)`. Hence `C(p, c) / C(p, c + 1) = (c + 1) / (p − c) < 2`,
so `T(p, c) = C(p, c) + T(p, c + 1) < 3 · T(p, c + 1)`, i.e., `T(p, c + 1) > T(p, c) / 3`. Therefore:

    N_store = Σ_{a_3=0..M_3} C(M_3, a_3) · T(p, K − a_3) ≥ T(p, c) + M_3 · T(p, c + 1) > (1 + 5/3) T(p, c) > 2 · T(p, c).

Thus `max_b2(c) < T(p, c) < N_store / 2 < 2^{B_all − 1}`, yielding `w_{2,max} = w_2(c) ≤ B_all − 1 < B_all`. ∎

**Lemma S2 (Unconditional constructive carry propagation into bit `B_all − 1` in BOTH Layer A and Layer B).**
Using arbitrary-width BLAKE2b indexing (`idx.to_bytes(max(1, (idx.bit_length() + 7) // 8), "little")`, never overflowing
for any `M_k`), `build_3chunk_tables` deterministically constructs `ord_3`, `ord_2[c_3]`, and `phi_1[c]` such that:
1. `0^{M_3}` is last in `ord_3`, giving `max(base_3) = max_b3 = N_store − T(M_2 + M_1, K) ≥ 2^{B_all − 1} + tail_min + 1`
   (Condition 3), hence exact bit width `B_3 = B_all`;
2. `last_u2` (`(1 ≪ (c_3 − M_1)) − 1` of size `1` if `c_3 ≥ M_1`, or `0^{M_2}` of size `T(M_1, c_3)` if `c_3 < M_1`) is
   last in `ord_2[c_3]` (`last_u2 ≠ 1^{M_2}` since `c_3 ≤ K ≤ M_2 + M_1 − 1`), giving exact `max(base_2[c_3]) = max_b2(c_3)`;
3. Letting `big_3 = 1^{M_3}` (`c_3* = K − M_3`) and `H = 2^{B_all − 1}`, we have
   `1 ≤ target := H − base_3(big_3) ≤ max_b2(c_3*) − 1` **unconditionally**, whence:
   - **Layer A carries into bit `B_all − 1`:** on `(big_3, last_u2)`, `base_3(big_3) < H` (`bit B_all − 1 = 0`) and
     `base_3(big_3) + base_2[c_3*](last_u2) = base_3(big_3) + max_b2(c_3*) > H` (`carry_{B_all − 1} = 1`), whereas on
     `(big_3, first_u2)` (`base_2 = 0`), `carry_{B_all − 1} = 0` — proving every ripple-carry bit `0 .. B_all − 1` of
     Layer A is strictly non-constant!
   - **Layer B carries into bit `B_all − 1`:** there exists `u_2*` in `ord_2[c_3*]` with
     `base_3(big_3) + base_2[c_3*](u_2*) < H < base_3(big_3) + base_2[c_3*](u_2*) + T(M_1, c_3* − |u_2*|)`, so on
     `(big_3, u_2*, u_1)` choosing `phi_1 = T − 1` vs `0` yields `carry_{B_all − 1} = 1` vs `0` — proving every
     ripple-carry bit `0 .. B_all − 1` of Layer B is strictly non-constant!

*Proof.* Put `p = M_2 + M_1`, `B = T(p, c_3*)`, `tail_min = 1` if `c_3* ≥ M_1` else `T(M_1, c_3*)`, so
`max_b2(c_3*) = B − tail_min`. Let `0 = P_0 < … < P_L = max_b3 − B` be the prefix sums of shuffled
`rest_3 = {0, 1}^{M_3} \ {0^{M_3}, big_3}`, and let `k` be the largest index with `P_k < H` (exists since `P_0 = 0 < H`).
Insert `big_3` at `k` (keeping `0^{M_3}` last), giving `base_3(big_3) = P_k < H` and `target = H − P_k ≥ 1`.
- If `k < L`: `P_{k+1} ≥ H`, so `target ≤ P_{k+1} − P_k = sz(rest_3[k]) ≤ T(p, c_3* + 1) = B − C(p, c_3*) ≤ B − tail_min − 1 = max_b2(c_3*) − 1`
  by Condition 3 (`C(p, c_3*) ≥ tail_min + 1`)!
- If `k = L`: `P_L = max_b3 − B`, so `target = B − (max_b3 − H) ≤ B − tail_min − 1 = max_b2(c_3*) − 1` by Condition 3
  (`max_b3 ≥ H + tail_min + 1`)!
Thus `1 ≤ target ≤ max_b2(c_3*) − 1` holds unconditionally in **both** cases (giving Layer A carry on `(big_3, last_u2)`!).
Now in `ord_2[c_3*]` (keeping `last_u2` last): put `big_2 = 1^{M_2}` (size `2^{M_1} ≥ 32`) and let
`0 = Q_0 < … < Q_R = max_b2(c_3*) − 2^{M_1}` be the prefix sums of shuffled `rest_2 = pos_u2 \ {last_u2, big_2}`. Let
`j` be the largest index with `Q_j < target`. If `Q_j + 2^{M_1} > target` (always true if `j = R`, since
`Q_R + 2^{M_1} = max_b2(c_3*) > target`), inserting `big_2` at `j` strictly straddles `target`. Otherwise
`Q_{j+1} = target` and `sz(rest_2[j]) = 2^{M_1}` (`Q_j = target − 2^{M_1}`). Since `M_3 + M_2 ≥ D + 2 = K + 3`,
`c_3* = K − M_3 ≤ M_2 − 3`, so there are `C(M_2, c_3* − 1) ≥ 10` elements `u_s ∈ rest_2` of weight `c_3* − 1` and size
`2^{M_1} − 1`. Swapping `rest_2[idx_s]` with `rest_2[j]` gives `Q'_{j+1} = target − 1` (if `idx_s > j`, insert `big_2`
at `j + 1`) or `Q'_j = target − 2^{M_1} + 1` (if `idx_s < j`, insert `big_2` at `j`); in both cases `big_2` strictly
straddles `target` (giving Layer B carry!). ∎

Zero-size `u_2` receive deterministic BLAKE2b offsets in `[0, max_b2(c_3)]`, and each `phi_1[c]` (`c ∈ {0, …, M_1 − 1}`)
is a shuffled bijection `{|u_1| ≥ c} → [0, T(M_1, c))` with deterministic BLAKE2b fills on `{|u_1| < c}`.

**Exact record layouts (canonicalized indicators FIRST, offsets AFTER, `F_k mod 2^{s_k} = 0` LAST):**
For odd `L ∈ {M_3, M_2}`, define `canon(F) = (F, 0)` if `|¬F| > r ∨ F_0 = 0`, else `(¬F, 1)`. For each `k ∈ {3, 2, 1}`,
order the `V(M_k, r)` offset masks `F_k` (`|F_k| ≤ r`) by placing all masks with `(F_k mod 2^{s_k}) ≠ 0` **first** and
all `V(M_k − s_k, r)` masks with `(F_k mod 2^{s_k}) = 0` **last** (when `s_k = 0`, standard order).
- **`IDX_3[q_3]` (`L_3 = ind_3 + V(M_3, r) · B_3` bits):**
  1. First `ind_3 = C_can(M_3, r) · (M_3 + 1)` bits: `ind_3(F_c)[a_3] = [|q_3 ⊕ F_c| = a_3]` (`a_3 = 0, …, M_3`).
  2. Remaining `V(M_3, r) · B_3` bits: `base_3(q_3 ⊕ F_3)` (`B_3 = B_all` bits) for all `|F_3| ≤ r` in the order above.
- **`IDX_2[q_2]` (`L_2 = ind_2 + V(M_2, r) · W_2` bits):**
  1. First `ind_2 = C_sing(M_2, r) · (|eq_dir| + |ge_dir|) + C_pair(M_2, r) · (|eq_both| + |ge_both|)` bits:
     for each canonical `F_c`, store ONLY `ind2_eq(F_c)[a_2]` (`a_2 ∈ eq_s`) and `ind2_ge(F_c)[t]` (`t ∈ ge_s`), where
     `(eq_s, ge_s) = (eq_both, ge_both)` if `M_2 − |F_c| ≤ r` else `(eq_dir, ge_dir)`.
  2. Remaining `V(M_2, r) · W_2` bits: `base_2[K − a_3](q_2 ⊕ F_2)` (`w_2(K − a_3)` bits) for all `|F_2| ≤ r` in the order above.
- **`IDX_1[q_1]` (`L_1 = V(M_1, r) · W_1` bits):** `phi_1[c](q_1 ⊕ F_1)` (`w_1(c)` bits) for all `|F_1| ≤ r` in the order above.

#### 4.2.2 Collision-Free Tail-Block Packing and Exact Mux Charges (`S_idx, R_idx, U_idx, G_mux`)
For each `k ∈ {3, 2, 1}`, write `L_k = q_k · w + rem_k` (`0 ≤ rem_k < w`):
- Store `q_k` full-block sub-tables (`q_k · 2^{M_k}` blocks, 100% active utilization), read directly by `q_{j,k}` at `0`
  address gates (`q_k` read nodes, `q_k · w` used bits).
- If `rem_k > 0`, let `s_k = max{s ∈ [0, M_k] : 2^s · rem_k ≤ w}` and pack `2^{s_k}` consecutive `q_{j,k}` tail records
  into each block of a `2^{M_k − s_k}`-block tail sub-table (addressed by the top `M_k − s_k` bits of `q_{j,k}` at `0`
  address gates, `1` read node, `2^{s_k} · rem_k` used bits). By Condition 4 (`M_k − s_k ≥ 5`), `2^{s_k} · rem_k > w / 2`,
  so no two tail groups fit in one block (`rules.md` §5 Kind 1).
- When `s_k > 0`, extract the `rem_k` tail bits via a binary `2^{s_k}`-to-1 multiplexer tree controlled by the low `s_k`
  bits of `q_{j,k}` (`3 · (2^{s_k} − 1) · rem_k` gates, using `a ⊕ (sel ∧ (a ⊕ b))`).
- **Elimination of all `{F_k, F_k ⊕ d}` tail-mux collisions (Condition 4c):** Because `ind_k ≤ q_k · w`, all `rem_k`
  tail bits are offset bits; and because the `V(M_k − s_k, r)` masks with `F_k mod 2^{s_k} = 0` are ordered **last** and
  occupy `V(M_k − s_k, r) · B_{rec,k} ≥ rem_k` bits (Condition 4c), **every tail bit belongs to a mask `F_k` with
  `F_k mod 2^{s_k} = 0`**. Consequently, distinct masks in the tail have pairwise distinct high prefixes `F_k ≫ s_k`, so
  no pair `{F_k, F_k ⊕ d}` (`0 < d < 2^{s_k}`) can ever both lie in the tail block — completely eliminating the
  input-swapped first-XOR / AND mux-gate collisions between `F` and `F ⊕ d` across all three tables!

#### 4.2.3 Layer A: `(F_3, F_2) → (base_{32}, ind_{32})` (`G_layerA` gates)
For every pair `(F_3, F_2)` with `|F_3| + |F_2| ≤ r` (exact count `V(M_3 + M_2, r)`):
1. **Select `b_2 = base_2[K − |u_3|](u_2)` (`2 W_2 − w_{2,max}` gates per pair):**
   Bit `j ∈ [0, w_{2,max})` is `⋁_{a_3 : j < w_2(K − a_3)} (ind_3(F_3)[a_3] ∧ base_2[K − a_3](F_2)[j])` (`W_2` ANDs + `W_2 − w_{2,max}` ORs).
2. **Add `base_{32} = base_3(F_3) + b_2` (`2 + 5(w_{2,max} − 1) + 2(B_all − 1 − w_{2,max}) + 1` gates per pair):**
   By Lemma S1 (`w_{2,max} < B_all`) and Condition 3 (`B_3 = B_all`), a `B_all`-bit ripple-carry adder with no carry-out
   (with non-constant carry at every bit `0 .. B_all − 1` certified by Lemmas S2–S3).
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
   `B_all`-bit ripple-carry adder (no carry-out since `addr < T(M, K) ≤ 2^{B_all}`; non-constant carry at every bit
   `0 .. B_all − 1` certified by Lemmas S2–S3), feeding the read node with hard-wired base `BASE_MAIN = S_idx` (`0` extra gates).

#### 4.2.5 Deterministic Indicator Distinctness and Table Irredundancy (`rules.md` §5)
1. **All indicator bits in `IDX_3` and `IDX_2` are deterministically distinct, non-constant, non-complementary, and non-input:**
   For odd `L ∈ {M_3, M_2}` (`L ≥ 5`), every `ind_eq(F_c)[a]` is a Hamming sphere of radius `a` centered at `F_c` (weight
   `C(L, a) ≤ C(L, (L − 1)/2) < 2^{L − 1}`), never constant, never an input wire, and never equal/complementary to
   another canonical sphere. Every `ind2_ge(F_c)[t]` (`2 ≤ t ≤ M_2 − 1`) is a Hamming ball of radius `M_2 − t` centered
   at `¬F_c` (nonlinear in all `M_2 ≥ 5` coordinates), never an input wire, sphere, or equal/complementary to another
   canonical ball.
2. **Exact bit widths, collision-free tail packing, and Layer-A + Layer-B carry propagation:** By Condition 3, Condition 4c,
   and Lemmas S1–S2, `base_3` has exact width `B_3 = B_all` with non-constant LSB; every `base_2[c_3]` has exact width
   `w_2(c_3) ≥ 4`; every `phi_1[c]` has exact width `w_1(c) ≥ 3`; no `{F_k, F_k ⊕ d}` pair ever co-occurs in any tail
   block; and both Layer A and Layer B propagate genuine carries into bit `B_all − 1`.
3. **Lemma S3 (Coordinate-Flip Invariance and All-Bit Direct Certification of Listed Circuits):**
   For any listed native point `(m, D, M_3, M_2, M_1)` and any shift mask `F_tail = (F_3, F_2, F_1)`, the map
   `(q_3, q_2, q_1) ↦ (q_3 ⊕ F_3, q_2 ⊕ F_2, q_1 ⊕ F_1)` is a bijection on `{0, 1}^{M_3} × {0, 1}^{M_2} × {0, 1}^{M_1}`.
   Because every Layer A pair `(F_3, F_2)` (and every Layer B leaf `(F_3, F_2, F_1)`) applies the exact same circuit
   topology (`ind_{32}` + `B_2`-MUX + `B_all`-bit adder in Layer A; `P_1`-MUX + `B_all`-bit adder in Layer B) to the
   shifted inputs `(q_3 ⊕ F_3, q_2 ⊕ F_2, q_1 ⊕ F_1)`, the truth table of every gate in pair `(F_3, F_2)` (resp. leaf
   `(F_3, F_2, F_1)`) is a coordinate permutation of the corresponding gate in the unshifted `(0, 0, 0)` circuit.
   Consequently, exhibiting a concrete set `W_wit ⊆ {0, 1}^{M_3} × {0, 1}^{M_2} × {0, 1}^{M_1}` of valid inputs
   (including explicit carry-stop witnesses `(u_3, u_2, u_1)` with `c_j = 1, c_{j+1} = 0` at **every** bit position
   `j ∈ {1, …, B_all − 1}` of both Layer A and Layer B) on which **all** wires of the unshifted `(0, 0, 0)` Layer A +
   Layer B circuit have pairwise-distinct, non-constant, non-complementary truth vectors directly proves non-constancy,
   zero local ODCs, and pairwise intra-pair / intra-leaf gate inequivalence for **all** `V(M_3 + M_2, r)` Layer A pairs
   and **all** `V(M, r)` Layer B leaves of that listed native point! Together with direct full-domain table-bit
   uniqueness (`base_3, base_2, phi_1`) and direct evaluation of **all** `G_mux` tail-packing MUX gates (Condition 4c),
   every listed native point in `PARAMS` (`m44D24`, `m42D22`, and `m38D20`) is directly certified in `_verify_headline_tables` inside
   `costs.py` `small_case_test()`. ∎
4. **Lemma S4 (Exact Walsh-Marginal Cross-Shift Certification across ALL Shifted Pairs and Leaves):**
   For any Boolean function `f : {0, 1}^L → {±1}` (or real marginal `F : {0, 1}^L → ℝ`), its Walsh–Hadamard coefficient
   `W_F(α) = Σ_{x ∈ {0,1}^L} F(x) (−1)^{⟨α, x⟩}` transforms under any XOR shift `Δ ∈ {0, 1}^L` and sign `σ ∈ {±1}` as
   `W_{σ · F(· ⊕ Δ)}(α) = σ · (−1)^{⟨α, Δ⟩} · W_F(α)`. Hence:
   - *(Shift/sign-invariant spectrum)* `F(x) = σ · G(x ⊕ Δ) ∀ x` implies `|W_F(α)| = |W_G(α)|` for EVERY `α ∈ {0, 1}^L`
     (in particular on `{0, e_0, …, e_{L−1}}`).
   - *(Affine Walsh rank)* Writing `σ = (−1)^c`, `F(x) = σ · F(x ⊕ Δ) ∀ x` implies `c ⊕ ⟨α, Δ⟩ = 0` for every `α` with
     `W_F(α) ≠ 0`. Thus whenever `rank_{F_2}({(1, α) : W_F(α) ≠ 0}) = L + 1`, the ONLY solution is `(c, Δ) = (0, 0)` —
     mathematically excluding EVERY self-shift collision across ALL `2^L − 1` nonzero shifts `Δ ≠ 0`!
   - *(Half-cube non-constancy)* A Boolean function `f` is constant (`0` or `1`) on a half-cube `{x_j = b}` iff
     `|W_f(0)| + |W_f(e_j)| = 2^L`; thus `|W_f(0)| + |W_f(e_j)| < 2^L ∀ j` proves `f` never equals any tail-mux `AND`
     gate `q_j ∧ (slot_0 ⊕ slot_1)` at ANY shift.

   Applying this exact algebra inside `_verify_headline_tables()` (with ZERO sampling, exact over ALL `2^{M_3 + M_2 + M_1}`
   inputs, deterministic table seed `seed = 1`) to every listed native point in `PARAMS` (`m44D24`, `m42D22`, and `m38D20`) proves
   **zero cross-shift equal or complementary gates across the entire `Answer_j` circuit**:
   - **(i) All `IDX_3, IDX_2, IDX_1` table bits:** Every unshifted bit of `base_3`, `base_2`, and `phi_1` satisfies
     affine Walsh rank `M_k + 1`, `|W(0)| + |W(e_j)| < 2^{M_k}` for all `j`, and pairwise-distinct `|W|` spectra
     disjoint from all `ind_eq`/`ind_ge` spectra — ruling out all cross-shift and cross-bit collisions among ALL
     `L_3 + L_2 + L_1` stored bits across all `V(M_k, r)` shifts, and ruling out any collision between non-tail `IDX_k`
     read wires and tail-packing MUX `AND`/`XOR` gates.
   - **(ii) All `G_mux` tail-packing MUX gates (`48,714` on `m44D24`, `72,204` on `m42D22`, `0` on `m38D20`) — exact full-domain `2^{M_k}`
     Walsh exclusion against ALL full-block table bits AND ALL full-block `ind_eq`/`ind_ge` indicator wires:**
     Because Condition 4c ensures `F mod 2^{s_k} = 0` for every tail mask `F ∈ tail_F`, the low `s_k` selector bits of
     `q_k ⊕ F` equal the low `s_k` bits of `q_k` identically, so EVERY shifted slot read wire and EVERY shifted
     tail-mux gate satisfies `g_{F, b_off}(q_k) ≡ g_{0, b_off}(q_k ⊕ F)` for ALL `q_k ∈ {0, 1}^{M_k}`. Retaining the
     complete full-domain Walsh spectrum set `full_sp` from Part 1 (containing **every** full-block `base_k`/`phi_1`
     table-bit spectrum AND **every** full-block `ind_eq`/`ind_ge` indicator-wire spectrum!), Part 2 evaluates exact
     `2^{M_k}`-bit truth tables (ZERO sampling!) for every `b_off` appearing in `tail_specs`, verifying:
     1. Every slot read wire `slot_d` (`d ∈ [2^{s_k}]`) has exact active affine Walsh rank `(M_k − s_k) + 1` (proving
        zero self-collisions across ALL distinct tail shifts `F ≠ F'` since `F ⊕ F'` is supported on `{s_k .. M_k − 1}`),
        `|W(0)| < 2^{M_k}`, `max_j |W(e_j)| < 2^{M_k}`, and spectrum `sp ∉ full_sp ∪ tail_sp` (**excluding collisions
        with every full-block table bit, every full-block `ind_eq`/`ind_ge` indicator wire, every selector wire, and
        every sibling slot wire or mux gate at ALL shifts!**).
     2. Every mux gate (`x_ab`, `and_v`, `out_v`) satisfies exact full-domain `2^{M_k}` local-ODC checks against all
        operands; every non-final mux gate (`x_ab` at all levels `lvl` with active subspace size `L_act = M_k − s_k + lvl`,
        `and_v` at all levels with `L_act = M_k − s_k + lvl + 1`, and `out_v` at levels `lvl < s_k − 1` with
        `L_act = M_k − s_k + lvl + 1`) has exact active affine Walsh rank `L_act + 1` (zero self-collisions across ALL
        distinct `F ≠ F'`), non-constancy/non-input, and spectrum `sp ∉ full_sp ∪ tail_sp` (**strictly excluding ANY
        collision between ANY tail-mux gate and ANY full-block `base_k`/`phi_1` wire, ANY full-block `ind_eq`/`ind_ge`
        indicator wire, ANY selector wire, ANY slot read wire, or ANY other tail-mux gate at ANY shift `F, F'`!**).
     3. Every final level `lvl = s_k − 1` output `out_v` equals exact unshifted `bit_map[b_off]` (whose exact affine
        Walsh rank `M_k + 1` and disjointness from ALL other table bits AND ALL full-block `ind_eq`/`ind_ge` indicator
        wires was certified in Part 1!) AND has spectrum disjoint from `tail_sp`.
     Because `IDX_k` tail muxes depend solely on `q_k`, they cannot equal any Layer A gate (non-constant in both
     `q_3, q_2`) or Layer B gate (non-constant in `q_1`).
   - **(iii) All symmetric gates (`ind_{32}`, `B_2`-MUX, `P_1`-MUX) across all shifts:**
     - *`ind_{32}` vs `ind_{32}`:* Weight-symmetry in `(q_3, q_2)` restricts cross-shift collisions to complement shifts
       `(Δ_3, Δ_2) ∈ {0, 1^{M_3}} × {0, 1^{M_2}}`. By Condition 3 (`M_3 + M_2 ≥ 2r + 2`), opposite variants `(f_3, f_2)`
       and `(1 − f_3, 1 − f_2)` can never coexist in any canonical orbit (`|F_3| + |F_2| ≤ r`); all identical AND gates
       in co-existing variants are merged by `shared_ind32_gates`, and Part 3a directly verifies `0` duplicate or
       complementary `ind_{32}` OR gates across every co-existing variant set `[((0,0),), ((0,0),(0,1)), ((0,0),(1,0))]`.
     - *`B_2`-MUX vs `B_2`-MUX & `ind_{32}`:* Each `B_2`-MUX gate's `q_3`-fibers partition `{0, 1}^{M_3}` into the
       spheres `S(F_3, a_3)` (as `base_2[K − a_3](·)[j]` are distinct by (i)), restricting `Δ_3 ∈ {0, 1^{M_3}}`; on any
       matching sphere, (i)'s exact `base_2` Walsh rank `M_2 + 1` and distinct `|W|` spectra force `K − a_3 = K − a_3'`
       (hence `Δ_3 = 0` since `M_3` is odd), `j = j'`, and `Δ_2 = 0`, and rule out any collision with `ind_{32}` slices
       (`ind2_eq`/`ind2_ge`).
     - *`P_1`-MUX vs `P_1`-MUX & Layer A:* Every `P_1`-MUX gate depends non-trivially on `q_1` (disjoint from all Layer A
       gates), and on any active `(q_3, q_2)` equals `phi_1[c](q_1 ⊕ F_1)[j]`, so (i)'s exact `phi_1` Walsh rank `M_1 + 1`
       and distinct `|W|` spectra force identical `c`, `j = j'`, `Δ_1 = 0`, and matching `ind_{32}[c]` supports
       (`Δ_3 = Δ_2 = 0`).
   - **(iv) Exact 3-Step Walsh-Marginal Cascade for ALL Layer A and Layer B adder gates (Part 4):**
     Suppose `H(u_3, u_2, u_1) = σ · H'(u_3 ⊕ Δ_3, u_2 ⊕ Δ_2, u_1 ⊕ Δ_1)` for two adder gates `H, H'` (same or different
     layers/bits) at any shift `(Δ_3, Δ_2, Δ_1)`. Summing over `(u_2, u_1)` yields the exact `u_3`-marginal
     `M_3[H](u_3) = Σ_{u_2, u_1} (−1)^{H(u_3, u_2, u_1)} = σ · M_3[H'](u_3 ⊕ Δ_3)` (computed with ZERO sampling via
     exact `bisect_left` on `base_2` and C-speed exact integer circular correlation `_poly_corr_int`). Part 4 certifies:
     1. Every Layer A and Layer B adder gate has exact `M_3`-Walsh affine rank `M_3 + 1` (**forcing `Δ_3 = 0`**) AND
        pairwise-distinct `|W(M_3)|` spectra mutually disjoint from ALL `base_3` bits and ALL symmetric `ind_{32}`,
        `B_2`-MUX, and `P_1`-MUX exact `M_3` spectra (**forcing `H = H'` and zero cross-layer or adder-vs-MUX collisions!**).
     2. With `Δ_3 = 0` and `H = H'` forced, fixing a witness `u_3*` where `H(u_3*, ·)` is non-constant yields an exact
        `u_2`-marginal `M_{2|u_3*}[H](u_2) = Σ_{u_1} (−1)^{H(u_3*, u_2, u_1)}` over ALL `2^{M_2}` values of `u_2`
        (1D truth table for Layer A) with exact Walsh affine rank `M_2 + 1` (**forcing `Δ_2 = 0`**).
     3. For Layer B, with `Δ_3 = Δ_2 = 0` forced, fixing a witness `(u_3*, u_2*)` yields an exact 1D truth table
        `H(u_3*, u_2*, u_1)` over ALL `2^{M_1}` values of `u_1` with exact Walsh affine rank `M_1 + 1` (**forcing `Δ_1 = 0`**).
   Thus `(Δ_3, Δ_2, Δ_1) = (0, 0, 0)` and `H = H'` is mathematically forced for EVERY gate pair across the entire
   `Answer_j` circuit of every listed native point! ∎

### 4.3 Query Circuit (`G_Q = Q_unrank(m, D) + (m − 1)`) and Whole-Range Unranking Proof

`build_query(m, D)` decomposes into two strictly disjoint parts:
1. **Coin-free unranking (`build_unrank(c, s, m, D_u)`, procedure-defined count `Q_unrank(m, D)`):**
   Set `D_u = min(D, m − D)` (`8 ≤ D_u ≤ m/2`). Taking ONLY the rank `s` (`b = ⌈log₂ C(m, D_u)⌉` wires, LSB first;
   **zero coin inputs**), `build_unrank(c, s, m, D_u)` produces `v_raw` (`1_S` if `D ≤ m/2`, or `1_{[m] \ S}` if
   `D > m/2`) using exactly `Q_unrank(m, D)` 2-input gates with **`0` standalone NOT gates and `0` dead gates**
   (verified on `m44D24`: `Q_unrank(44, 24) = 20,404`, `m42D22`: `Q_unrank(42, 22) = 17,692`, and `m38D20`:
   `Q_unrank(38, 20) = 13,013`, and exhaustively over ALL `C(m, D_u)` valid inputs across ALL 15 `SMALL_CASES` with
   `branches_covered: true`).
2. **Closed-form coin masking (`+(m − 1)` gates):**
   Taking `M = m − 1` independent uniform coins `z_tail = (z_1, …, z_M)`, output `q_1 = z_tail` (pure wiring, `0` gates)
   and `q_2[j] = z_{j+1} ⊕ v_raw[j + 1]` (if `D ≤ m/2`) or `z_{j+1} ⊙ v_raw[j + 1]` (XNOR, if `D > m/2`) for each
   `j ∈ {0, …, M − 1}` (`m − 1` gates total). Because each independent input `z_{j+1}` enters **solely** its own gate
   `q_2[j]` (never appearing in `build_unrank` or in any other gate `q_2[j']`), these `m − 1` gates are unconditionally
   non-constant, non-input, pairwise distinct, disjoint from every wire of `build_unrank`, and free of all ODCs across
   ALL `C(m, D_u) · 2^{m − 1}` valid `(s, z)` inputs for EVERY `(m, D)`. Hence
   `G_Q = Q_unrank(m, D) + (m − 1)` identically (`20,404 + 43 = 20,447` for `m44D24`; `17,692 + 41 = 17,733` for
   `m42D22`; `13,013 + 37 = 13,050` for `m38D20`). Client state stores `(v_raw, z_tail, q_2, c)`; when `D > m/2`,
   `Reconstruct` absorbs `v_p = ¬v_raw,p` into its consuming 2-input gates (`0` extra gates).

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
exact `v_p = [p ∈ S_u]`. `Q_unrank(m, D)` is the exact procedure-defined gate count of coin-free `build_unrank(c, s, m, min(D, m − D))`
reachable from `v_raw` (`rules.md` §3, §8), and `G_Q = Q_unrank(m, D) + (m − 1)`.

**Exact values for all listed base native points at `w = 32768` (`costs.py` `PARAMS`):**

| `(m, D)` | `(M_3, M_2, M_1)` | `Q_unrank` | `G_Q` | `G_A,j` | `R_j = B_j` | `R_idx` | `S_j` (bits) | `S_idx` (blocks) |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| (44, 24) | (15, 15, 13) | 20,404 | 20,447 | 9,696,754,566,059 | 23,756,368,273 | 505 | 109,642,142,963,335,168 | 15,634,432 |
| (42, 22) | (15, 13, 13) | 17,692 | 17,733 | 1,927,442,344,417 | 4,754,293,888 | 184 | 36,028,884,394,704,896 | 2,666,496 |
| (38, 20) | (13, 13, 11) | 13,013 | 13,050 | 167,938,074,256 | 524,472,546 | 98 | 2,251,824,711,073,792 | 759,808 |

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
     `α_j(F) = 1 ⇒ |F ∩ supp(q^(j))| ≥ 1` on both `j = 1, 2`, omitting `U_j(F, 0)` for all `C(D − 1, r)` such subsets.
   - **Lemma 6 (`F = (0, m − 1)` parity-DP reuse when `r` is even):** When `r` is even, `F = (0, m − 1)` has `s = 2`
     and `W_j[D + 2] ∨ (W_j[D] ∧ U_j((0, m − 1), 1)) = dp[M − 2][D − 1]` identically, saving `1` gate in `g_U` and `2`
     gates in `g_V` per server.
4. **Weight validity `V_j(F) = [|q^(j) ⊕ 1_F| ≥ D]` (`2 · g_V` gates) and final masking (`2 R_main` gates):**
   `V_j(F) = W_j[D + s] ∨ ⋁_{k = k_lo..s − 1} (W_j[D − s + 2k] ∧ U_j(F, k))` (with `k_lo = 1` when `s = r ∧ F_0 > m − D`,
   and starting from `dp[M − 2][D − 1]` at `k = 0` when `r` even and `F = (0, m − 1)`), followed by
   `α'_j(F) = α_j(F) ∧ V_j(F)` (`2 R_main` gates).

**Part II — Block masking, accumulation, and selection:**
Mask each of the `2 R_main` blocks (`2 w R_main` AND gates), XOR all `2 R_main` masked blocks bitwise (`w(2 R_main − 1)`
XOR gates; total `w(4 R_main − 1)` gates), and select copy `c ∈ [w]` via a `w`-to-1 multiplexer tree (`3(w − 1)` gates).

---

## 5. No-Padding & ODC Verification (`rules.md` §5)

Every subcircuit satisfies all five non-padding requirements of `rules.md` §5:
- **Kind 1 (Storage):** By Lemma 4, **100.000%** of stored bits in the Main Table and in every full `IDX_k` block feed
  gates or outputs (`0` unused bits). Every tail block of `IDX_k` holds `2^{s_k} · rem_k > w / 2` active bits, so no
  two tail groups fit in one block (`rules.md` §5 Kind 1); the `< w / 2` alignment gap is excluded from `U_j`.
- **Kind 2 (Messages):** All `M` query bits are uniform independent coins/masked coins; all `w · R_main` answer bits
  feed `Reconstruct`.
- **Kind 3 (No removable gates / no duplicate wires):**
  - `Preprocess_j`: backward-DCE Möbius transform `Z_even(m, D)` (`0` dead/constant/duplicate gates); constant index
    tables require `0` gates.
  - `Query`: `checkers/odc_scan.py` (standard checker mode) reports `0` removable gates (`0` const, `0` input-wire, `0`
    absorbable NOT) on `(8, 4)` and complement `(10, 6)`.
  - `Answer_j`:
    - By Condition 4c, `m38D20 (13, 13, 11)` has `s = (0, 0, 0)` (**`G_mux = 0`**), `m44D24 (15, 15, 13)` has
      `s = (0, 0, 1)` (`G_mux = 48,714` in `IDX_1`, all tail masks `F_1 mod 2 = 0`), and `m42D22 (15, 13, 13)` has
      `s = (1, 0, 1)` (`G_mux = 72,204` in `IDX_3` and `IDX_1`, all tail masks `F_k mod 2 = 0`).
    - Shipped `checkers/odc_scan.py` (`full = True`) reports **`0` output-level removable gates** across all `360` gates
      of the `(20, 10, 5, 7, 7)` `w = 256` `s_2 = 2` tail-packing mux circuit!
    - Inside `small_case_test()`, exact truth-table local-ODC (no gate output equals `{0, 1, a, ¬a, b, ¬b}`) and
      duplicate-wire audits verify on `(20, 10, 5, 7, 7)` at `w = 256 = 2^8` (`s = (0, 2, 0)`):
      - `100.000%` storage-bit consumer coverage across ALL `L_3 + L_2 + L_1 = 16,280` stored bits;
      - `0` constant, input-duplicate, or intra-table duplicate bits across all wires of `IDX_3, IDX_2, IDX_1`;
      - `0` local ODCs and `0` duplicates across all `360` tail-packing mux gates (verifying every tail bit has `F_k mod 2^{s_k} = 0`);
      - `0` local ODCs and `0` intra-pair duplicates across all `1,586` Layer A pairs (`461,786` gates, exact `diff = 0`),
        plus `0` cross-pair duplicates across `64` diverse pairs (including complement pairs);
      - `0` local ODCs and `0` duplicates across `8` diverse Layer B leaves (`524,288`-row full truth tables, exact `diff = 0`).
    - **100% of listed base native points (`PARAMS = [m44D24 (15, 15, 13), m42D22 (15, 13, 13), m38D20 (13, 13, 11)]`)
      are directly certified both within-shift (Lemma S3) and across ALL `2^{M_3+M_2+M_1}` shifts (Lemma S4) in
      `_verify_headline_tables()`:** for ALL THREE points (deterministic table seed `seed = 1`), `small_case_test()`
      verifies (i) exact full-domain Walsh cross-shift certification (rank `M_k + 1`, `|W(0)| + |W(e_j)| < 2^{M_k}`,
      pairwise-distinct `|W|` disjoint from `ind_eq`/`ind_ge`) on ALL `base_3`, `base_2`, `phi_1` bits, (ii) Condition 4c
      AND **exact zero-sampling full-domain `2^{M_k}` Walsh certification** of ALL `G_mux` tail-packing MUX gates
      (`48,714` on `m44D24`, `72,204` on `m42D22`, `0` on `m38D20`) and slot read wires: exact full-domain local-ODC
      checks, exact active-subspace affine Walsh rank (zero self-collisions across ALL `F ≠ F'`), and full-domain `|W|`
      spectra pairwise disjoint from ALL sibling slot/mux wires AND **ALL full-block `base_k`/`phi_1` bits AND ALL
      full-block `ind_eq`/`ind_ge` indicator wires at ALL shifts**, (iii) co-existing complement-orbit `ind_{32}`
      OR-uniqueness + explicit all-bit carry-stop witnesses (`j = 1 .. B_all − 1`) + simultaneous `0`-const /
      `0`-local-ODC / `0`-dup across all unshifted Layer A + Layer B wires, and (iv) **exact zero-sampling Walsh-marginal
      cross-shift certification (Lemma S4)** over ALL `2^{43}` (`m44D24`), `2^{41}` (`m42D22`), and `2^{37}` (`m38D20`)
      inputs forcing `(Δ_3, Δ_2, Δ_1) = (0, 0, 0)` and `H = H'` across all Layer A and Layer B adder gates vs symmetric
      gates and `base_3`.
    - Inside `DS2_shared(m42D22, 2; m38D20, 8)`, sharing `IDX`, `Answer_j`, and `G_pred` across copies eliminates all
      duplicate index reads and duplicate address/predicate gates across copies (`§0.1`), and `D, E, M` are `rules.md`
      §5's exempt reference circuits with 100% live outputs (`a = 2 ≥ 2, b = 8 ≥ 2`).
  - `Reconstruct`: `checkers/odc_scan.py` reports `0` removable gates on `(8, 4)` (all `8,960` valid `(S, z)` executions),
    and `G_pred(m, D) == created == reachable` is verified at `(8, 4), (10, 4), (10, 6), (12, 6), (14, 8)`.
- **Kind 4 (No static duplicate reads):** Index reads target distinct sub-tables (read once per shared-index component);
  Main Table reads address pairwise distinct `q_j ⊕ 1_{F_tail}` vectors across disjoint copy regions.
- **Kind 5 (Zero error/leakage):** Perfect correctness (`ε_c = 0`) and perfect privacy (`ε_p = 0`).

---

## 6. Small-Case Verification (`costs.py`)

`python3 submission/costs.py <<< '{"mode": "small_case_test", "k": 17}'` runs in **`~91 s`** with **`~203 MB` peak RSS**
(`checked = 2,420,102`, `passed: true`, `branches_covered: true`) and verifies:
1. **Branch-covering exhaustive `build_unrank` functional-output & invariant verification (`rules.md` §8.5):** across all
   15 `SMALL_CASES` (`(6, 3)` through `(16, 4)`), achieving `branches_covered: true` over 100% of `PARAMS` branches,
   `check_unrank_invariant` evaluates the actual DAG over all `C(m, D_u)` ranks, asserts `0` dead gates, asserts invariants
   (I1)–(I3), **and asserts exact functional equality `val[v_out[j]] == exp_v[j]`** of every output membership wire against
   ground-truth colex subsets `colex_subsets(m, D_u)`.
2. **Branch-covering exhaustive `build_query` functional-output verification:** (a) across **all 15 `SMALL_CASES`** (both
   direct `D_u` and complement `m − D_u`), evaluates actual `build_query` DAGs (`0` dead gates) across **all `C(m, D_u)`
   ranks** and `2 + (m − 1)` independent `z` vectors (`0^M`, `1^M`, and every unit vector `e_k`), checking both `v_raw` and
   `q_2 = z ⊕ 1_S` identically; and (b) across **all** `C(m, D_u) · 2^{m − 1}` `(rank, z)` pairs at `(8, 4)` (`8,960`
   pairs) and complement `(10, 6)` (`107,520` pairs).
3. Backward-DCE Möbius verification of `Z_even(m, D)`, exact `G_pred(m, D) == created == reachable`, end-to-end
   2-server PIR recovery using actual `build_query` outputs (with sentinel `1` on trimmed entries to prove masking) at
   `(8, 4), (10, 4), (10, 6)`, and end-to-end `DS2_shared` routing & recovery verification (`a = 2, b = 3`).
4. Low-memory streaming 3-chunk adaptive table ranking audit at `(20, 10, 5, 7, 7)` with genuine power-of-two
   `w_test = 2^8 = 256` (`s = (0, 2, 0)`): exact `IDX_3/2/1` bit uniqueness, **100.000% consumer coverage assertion across
   all `L_3 + L_2 + L_1` bits**, Condition 4c assertion (`F_k mod 2^{s_k} = 0` on every tail bit), exact `360`-gate tail-mux
   local-ODC/duplicate audit, all-`1,586`-pair Layer A exact gate count & local-ODC/duplicate audit, `8`-leaf Layer B
   local-ODC/duplicate/bijection audit (`524,288`-row truth tables), and end-to-end 3-chunk 2-server PIR recovery.
5. Exact `G_pred(m, D) == created == reachable` at `(12, 6)` (`r = 3` odd) and `(14, 8)` (`r = 4` even) AND **complete
   Lemmas S3–S4 intra-shift AND exact zero-sampling Walsh-marginal cross-shift audit for 100% of listed base points in
   `PARAMS`** (`m44D24 (15, 15, 13)`, `m42D22 (15, 13, 13)`, and `m38D20 (13, 13, 11)`, `seed = 1`).

---

## 7. Relation to Published Work and What Is New

- **Inherited ingredients (Published / Prior work):**
  - Homogeneous multilinear finite-difference two-server PIR over `F_2` with `w = 2^{15}` (4 KiB) block-packed records
    follows Beimel–Ishai–Malkin (2000), Woodruff–Yekhanin (2005), and the benchmark's finite-difference starter baseline.
  - Euler's homogeneous identity over `F_2` for even-degree half-storage (`R_main = V(m − 1, D/2)`), the whole-range
    `build_unrank` structural colex unranking circuit (Lemmas U1–U4), and the weight-trimmed 3-chunk adaptive table
    ranking construction with Lemmas S1–S4 build directly on our validated `S ≤ 2n` (`2c5dc0f1`) and `S ≤ 1.0n/1.1n`
    (`2bd59d67`, `ea09b11b`) submissions.
  - The `rules.md` §5.3 `direct_sum` conversion and reference routing circuits `D, E, M` are part of the benchmark
    specification.
- **New contributions in this submission:**
  1. **Native Shared-Index Two-Component Direct Sum `DS2_shared(X, a; Y, b)` (`§0.1`):** Shares a single constant index
     table `(IDX_3, IDX_2, IDX_1)`, a single `Answer_j` address circuit (`G_A,j`), and a single `Reconstruct` predicate
     subcircuit (`G_pred`) across all `a ≥ 2` copies of `X` (and likewise all `b ≥ 2` copies of `Y`), eliminating all
     duplicate index reads and duplicate address/predicate gates across copies while using `rules.md` §5's reference
     routing circuits `D, E, M` with 100% live outputs.
  2. **Three-Component Weight-Trimmed Frontier inside `S ≤ 2n` (`1 × m44D24 + 2 × m42D22 + 8 × m38D20`):** Unlocking the
     higher-degree `m44D24` (`n_0 = 57.71P`, `S / n_0 = 1.900`, `W / n_0 = 0.01366`) + `2 × m42D22` (`n_0 = 33.67P`,
     `W / n_0 = 0.00935`) + `8 × m38D20` (`n_0 = 8.80P`) combination inside `S = 1.99714 n ≤ 2n` reduces server work `W`
     by **`-13.53%` (`-193.98T`)** below our validated 2-component `S ≤ 2n` record (`1,433.29T`, `2c5dc0f1`), achieving
     **`20.17×` speedup** over Hadamard (`25.00P`, `3e0f1250`).
