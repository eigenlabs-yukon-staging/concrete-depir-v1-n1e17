# Weight-Trimmed Even-Degree Half-Storage Euler Finite-Difference Two-Server PIR (`|y| ≥ D`, Prefix-Trie Rank DP, 4 KiB Records)

> Written against `rules.md` revision 6.4. Every circuit, correctness proof, privacy proof, no-padding argument, and
> exact integer cost below is completely self-contained over the entire declared parameter range.

Notation. `w = 32768 = 2^15` (one 4 KiB block). `C(a, b)` is a binomial coefficient (`0` if `b < 0` or `b > a`).
`V(m, r) = Σ_{s=0..r} C(m, s)` (`0` if `r < 0`). `T(p, c) = Σ_{j=max(0, c)..p} C(p, j)` (`2^p` if `c ≤ 0`, `0` if
`c > p`). `[m] = {0, …, m − 1}`. For `U ⊆ [m]`, `1_U ∈ {0, 1}^m` is its indicator vector, `e_p = 1_{p}`, and
`|y| = Σ_{p=0..m−1} y_p` is Hamming weight. All polynomial arithmetic is over `F_2` (`⊕` is XOR).

---

## 0. Theorem Statement

**Theorem (Weight-trimmed even-degree half-storage Euler finite-difference two-server PIR, 4 KiB records).**
Let `m` and `D` be integers with `m ≥ 8`, `D` even, and `4 ≤ D ≤ ⌊2(m − 1)/3⌋` (equivalently `r = D/2 ≥ 2` and
`3r ≤ m − 1`, which also implies `D_u = min(D, m − D) ≥ 4`). Put `w = 32768`, `n_0 = w · C(m, D)`,
`N_store(m, D) = T(m − 1, D − 1) = Σ_{k=D, D+2, …} C(m, k)`, and `R = V(m − 1, r)`. The symmetric two-server PIR
protocol of Sections 1–4 below has **perfect correctness** (`ε_c = 0`, declared `"p"`) and **perfect privacy**
(`ε_p = 0`, declared `"p"`) for database size `n_0`, with identical per-server quantities (`j ∈ {1, 2}`):

| Quantity | Server `j ∈ {1, 2}` (weight-trimmed even-weight table `|y| ≥ D`) |
|---|---|
| `S_j` (bits stored) | `w · T(m − 1, D − 1)` |
| `R_j` (read nodes) | `R = V(m − 1, r)` |
| `B_j` (worst-case distinct blocks) | `R` |
| `U_j` (worst-case stored bits used) | `w · R` |
| `G_A,j` (answer gates) | `GA_trie(m, D)` (procedure-defined exact prefix-trie count, §4.2) |
| `G_P,j` (preprocessing gates) | `w · Z_even(m, D)` |
| `C_q,j`, `C_a,j` (message bits) | `m − 1`, `w · R` |

and exact client gate counts:
- `G_Q = Q(m, min(D, m − D))` (procedure-defined exact size of `build_query(m, D)`, §4.3),
- `G_R = G_pred(m, D) + w · (4R − 1) + 3 · (w − 1)` (exact closed form, §4.4),

where:
- `Z_even(m, D) = Z(m, D) − Σ_{p=m−D..m−1} Σ_{a=D−(m−p)+1..p, a+m−p odd} C(p, a)`, with
  `Z(m, D) = Σ_{p=0..m−1} Σ_{t=1..min(D, m−p)} C(m − p − 1, t − 1) · (2^p − V(p, D − t))`,
- `G_pred(m, D) = g_base + 2 · (g_th + g_U + g_V) + 2R` (exact closed form of §4.4):
  - `g_base = (6m − 3D − 4) + Σ_{s=2..r−1+1[r odd]} C(m, s) + 1[r ≥ 3] · m + (2r − 1 + 1[r odd]) · C(m, r) + Σ_{s ∈ {r−2, r−4, …}, s ≥ 1} (2m if s = 1 else (2s + 1) C(m, s))`,
  - `g_th = Σ_{i=1..m−2} Σ_{k=max(1, r−1−(m−2−i))..min(i+1, 3r−1)} 1[i < m − 2 ∨ k ≡ r − 1 (mod 2)] · (1 if k ∈ {1, i + 1} else 2)`,
  - `g_U = Σ_{s=2..r} (2s − 2) · (C(m, s) if s ≡ r (mod 2) else C(m − 1, s)) − C(D − 1, r) − 2(r − 1)`,
  - `g_V = Σ_{s ∈ {r, r−2, …}, s ≥ 1} 2s · C(m, s) − 2 C(D − 1, r)`.

**Headline candidate at `n = 10^17` (`direct_sum(7 × m37D18 + 12 × m41D22)`, new S <= 2n champion (16.78x faster than 4-chunk Hadamard); listed in `costs.py` `direct_sums`):**
- Component `X = m37D18` (`m = 37, D = 18, r = 9`, `a = 7` copies):
  `n_0 = 579,096,802,099,200`, `N_store = T(36, 17) = 47,494,802,618`,
  `S_j = 1,556,309,692,186,624`, `R_j = B_j = V(36, 9) = 135,142,796`, `U_j = C_a,j = 4,428,359,139,328`,
  `G_A,j = 226,340,827,208`, `G_P,j = 38,976,095,544,082,432`, `C_q,j = 36`,
  `G_Q = 11,978`, `G_R = 17,726,179,067,061`.
- Component `Y = m41D22` (`m = 41, D = 22, r = 11`, `b = 12` copies):
  `n_0 = 8,017,106,377,113,600`, `N_store = T(40, 21) = 480,832,549,478`,
  `S_j = 15,755,920,981,295,104`, `R_j = B_j = V(40, 11) = 3,533,047,572`, `U_j = C_a,j = 115,770,902,839,296`,
  `G_A,j = 5,644,964,776,568`, `G_P,j = 406,487,307,403,198,464`, `C_q,j = 40`,
  `G_Q = 16,524`, `G_R = 463,495,101,334,293`.
- Combined `direct_sum` (`7 × m37D18 + 12 × m41D22`, total capacity `n_0 = 100,258,954,140,057,600 ≥ 10^17`, zero padding):
  - `S_1 = S_2 = 199,965,219,620,847,616` (`1.9997 n`)
  - `R_1 = R_2 = 43,342,570,436`, `G_A,1 = G_A,2 = 69,323,963,109,272`
  - `G_P,1 = G_P,2 = 5,150,680,357,646,958,592`, `P_1 = P_2 = 5,350,645,577,267,806,208`
  - `C_q,j = 76`, `C_a,j = 1,420,249,348,046,848` (`C = 1,420,249,348,046,924`)
  - **Exact scored costs (matching `costs.py` `direct_sums` and `depir_point` checker):**
    - `W = 1,489,573,311,156,120`
    - `S = 199,965,219,620,847,616`
    - `C = 1,420,249,348,046,924`
    - `L = 5,686,024,469,510,870`
    - `P = 5,350,645,577,267,806,208`

---

## 1. Storage Layout and Protocol Overview

### 1.1 Index, Homogeneous Polynomials, and Even-Weight Tail Equivalence
The query index `i ∈ [n_0]` arrives as `⌈log₂ n_0⌉` unsigned binary wires (LSB first): its low 15 wires are the copy
index `c = i mod w ∈ [w]`, and its remaining wires are the rank `s = ⌊i / w⌋ ∈ [C(m, D)]` (pure wiring since `w = 2^15`).
When `D ≤ m/2`, `s` is the colex rank of `S ∈ C([m], D)`; when `D > m/2`, `s` is the colex rank of the complement
`S̄ = [m] \ S ∈ C([m], m − D)` (a bijection between `[C(m, D)]` and `C([m], D)` since `C(m, D) = C(m, m − D)`).
For each copy `c ∈ [w]`, define the homogeneous degree-`D` multilinear polynomial over `F_2`:

    f_c(y) = ⊕_{|T| = D} a^c_T · Π_{p ∈ T} y_p,     a^c_T = x_{w · idx(T) + c},     y ∈ {0, 1}^m.

Denote by `f(y) = (f_0(y), …, f_{w−1}(y)) ∈ {0, 1}^w` the 4 KiB block at `y ∈ {0, 1}^m`. Since every monomial has
degree `D`, `f(y) = 0^w` identically whenever `|y| < D`.

For any even-weight vector `y = (y_0, y_1, …, y_{m−1}) ∈ {0, 1}^m`, coordinate `y_0 = y_1 ⊕ … ⊕ y_{m−1}` is uniquely
determined by the `(m − 1)`-bit tail `u = (y_1, …, y_{m−1}) ∈ {0, 1}^{m−1}`. Because `D` is even:
- if `|u| ≥ D`, then `|y| ≥ |u| ≥ D`;
- if `|u| = D − 1` (odd), then `y_0 = 1`, so `|y| = D`;
- if `|u| = D − 2` (even), then `y_0 = 0`, so `|y| = D − 2 < D`;
- if `|u| ≤ D − 3`, then `|y| ≤ |u| + 1 ≤ D − 2 < D`.

Hence **`|y| ≥ D ⟺ |u| ≥ D − 1`** for every even-weight `y`, and the number of stored blocks is
`N_store(m, D) = Σ_{j=D−1..m−1} C(m − 1, j) = T(m − 1, D − 1)`.

### 1.2 Weight-Trimmed Table (`DS_1 = DS_2`) and Unclamped Ranking Bijection
Put `M = m − 1` and `K = D − 1`. For any `u = (u_0, …, u_{M−1}) ∈ {0, 1}^M` (indexing `u_p = y_{p+1}`), define:

    rank_{M, K}(u) = Σ_{p=0..M−1} u_p · T(p, K − |u_{p+1..M−1}|).

**Lemma 1 (Bijection on `|u| ≥ K` and unconditional in-bounds property on all `{0, 1}^M`).**
For all integers `M ≥ 0` and `0 ≤ K ≤ M`:
1. Restricted to `{u ∈ {0, 1}^M : |u| ≥ K}`, `rank_{M, K}` is a bijection onto `[0, T(M, K))`.
2. For **every** `u ∈ {0, 1}^M` (including `|u| < K`), `0 ≤ rank_{M, K}(u) < T(M, K)`.

*Proof.* By induction on `M`. For `M = 0`, `K = 0`, `T(0, 0) = 1`, and `rank_{0, 0}() = 0 ∈ [0, 1)`. For `M ≥ 1`:
- If `K = 0`, `T(p, −c) = 2^p` for all `p, c ≥ 0`, so `rank_{M, 0}(u) = Σ u_p 2^p` is standard binary onto `[0, 2^M)`.
- If `K = M`, `T(M, M) = 1` and for every `p ≤ M − 1`, `K − |u_{p+1..M−1}| = M − |u_{p+1..M−1}| ≥ M − (M − 1 − p) = p + 1 > p`,
  so `T(p, K − |u_{p+1..M−1}|) = 0` for all `p`, giving `rank_{M, M}(u) = 0 ∈ [0, 1)` for all `u` (and uniquely `u = 1^M` has `|u| ≥ M`).
- If `1 ≤ K < M`, split on `u_{M−1}`:
  - When `u_{M−1} = 0`, `rank_{M, K}(u) = rank_{M−1, K}(u_{0..M−2})`. By induction, this is in `[0, T(M − 1, K))`
    for ALL `u_{0..M−2}`, and bijects `{|u_{0..M−2}| ≥ K}` onto `[0, T(M − 1, K))`.
  - When `u_{M−1} = 1`, `rank_{M, K}(u) = T(M − 1, K) + rank_{M−1, K−1}(u_{0..M−2})`. By induction, this lies in
    `[T(M − 1, K), T(M − 1, K) + T(M − 1, K − 1)) = [T(M − 1, K), T(M, K))` for ALL `u_{0..M−2}`, and bijects
    `{|u_{0..M−2}| ≥ K − 1}` onto `[T(M − 1, K), T(M, K))`.
Since `T(M − 1, K) + T(M − 1, K − 1) = T(M, K)` (Pascal's identity), both claims hold. ∎

**Storage layout (`DS_1 = DS_2`):** Both servers store `N_store(m, D) = T(m − 1, D − 1)` aligned 4 KiB blocks (`S_1 = S_2 = w · T(m − 1, D − 1)` bits), placing `f(y)` for every even-weight `y` with `|y| ≥ D` at block index `rank_{m−1, D−1}(y_1, …, y_{m−1}) ∈ [0, N_store(m, D))`.

### 1.3 Protocol
1. **`Query(s; z_tail)`:** Draw `m − 1` fair coins `z_tail = (z_1, …, z_{m−1})`. Compute `v` (or its complement `v_comp` when `D > m/2`) via `build_unrank(c, s, m, min(D, m − D))` (§4.3). Send `q_1 = z_tail` to Server 1 (pure wiring) and `q_2 = z_tail ⊕ v_tail` to Server 2 (`m − 1` XOR/XNOR gates, absorbing both internal negations and complementation). Keep `(v_state, z_tail, q_2, c)` in client state. Implicitly define `q^(1) = (z_0, z_1, …, z_{m−1})` with `z_0 = (r mod 2) ⊕ z_1 ⊕ … ⊕ z_{m−1}` (so `|q^(1)| ≡ r (mod 2)`) and `q^(2) = q^(1) ⊕ 1_S` (also `|q^(2)| ≡ r (mod 2)` since `|S| = D = 2r` is even).
2. **`Answer_j(DS_j, q_j)` (`j ∈ {1, 2}`):** Every subset `F ⊆ [m]` with `|F| ≤ r` and `|F| ≡ r (mod 2)` is uniquely named by its tail `F_tail = F \ {0} ⊆ {1, …, m − 1}` of size `|F_tail| ≤ r` (bit `0 ∈ F` iff `|F_tail| ≢ r (mod 2)`), giving exactly `R = V(m − 1, r)` subsets. For each `F_tail`, `y = q^(j) ⊕ 1_F` has even weight with tail `u = q_j ⊕ 1_{F_tail}`. Server `j` evaluates all `R` addresses `addr(F_tail) = rank_{m−1, D−1}(q_j ⊕ 1_{F_tail}) ∈ [0, N_store(m, D))` via the prefix-trie circuit of §4.2, reads the `R` blocks `b_j(F) = DS_j[addr(F_tail)]`, and returns them (`C_a,j = w · R`).
3. **`Reconstruct(state, a_1, a_2)`:** Compute the `2R` masked predicates `α'_j(F) = α_j(F) ∧ [|q^(j) ⊕ 1_F| ≥ D]` (§4.4), compute `⊕_F (α'_1(F) ∧ b_1(F) ⊕ α'_2(F) ∧ b_2(F))` bitwise across all `w` copies (`w · (4R − 1)` gates), and select bit `c` via a `w`-to-1 multiplexer tree (`3(w − 1)` gates).

---

## 2. Correctness (Perfect, `ε_c = 0`)

**Lemma 2 (Even-degree Euler finite-difference identity over `F_2`).**
Let `D = 2r ≥ 4` be even, `S ∈ C([m], D)`, `q^(1) ∈ {0, 1}^m` with `|q^(1)| ≡ r (mod 2)`, and `q^(2) = q^(1) ⊕ 1_S`.
Put `a* = min(S)` and let `h_a = q^(1)_a ⊕ [a = a*]` (`a ∈ [m]`), `β = ⊕_{p ∈ S} q^(1)_p`, and `g_p = [p ∉ S] ∧ q^(1)_p`.
For each `F ⊆ [m]` with `|F| ≤ r` and `|F| ≡ r (mod 2)`, define:
- For `|F| = r`: `α_1(F) = ([F \ {F_0} ⊆ S] ∧ h_{F_0}) ⊕ ⊕_{p ∈ F \ {F_0}} ([F \ {p} ⊆ S] ∧ q^(1)_p)`, and
  `α_2(F) = α_1(F) ⊕ 1[r odd] · [F ⊆ S]`.
- For `|F| = 0`: `α_1(∅) = α_2(∅) = ¬β`.
- For `1 ≤ |F| ≤ r − 2`: `α_1(F) = α_2(F) = ([F ⊆ S] ∧ (β ⊕ 1[r even])) ⊕ ⊕_{p ∈ F} ([F \ {p} ⊆ S] ∧ g_p)`.
Then for every homogeneous degree-`D` polynomial `f_c`:

    a^c_S = ⊕_{|F| ≤ r, |F| ≡ r (2)} (α_1(F) · f_c(q^(1) ⊕ 1_F) ⊕ α_2(F) · f_c(q^(2) ⊕ 1_F)).

*Proof.* By linearity it suffices to check one monomial `Π_{p ∈ T} y_p` (`|T| = D`), giving `⊕_{U ⊆ S} f_c(q^(1) ⊕ 1_U) = a^c_S`. Partition `2^S` into:
- `|U| < r`: paired with `q^(1) ⊕ 1_U` (`E = U`, `|E| ≤ r − 1`),
- `|U| > r`: paired with `q^(2) ⊕ 1_{S \ U}` (`E = S \ U`, `|E| ≤ r − 1`),
- `|U| = r`: split into `a* ∈ U` (assigned to Server 1 via `E = U`) and `a* ∉ U` (assigned to Server 2 via `E = S \ U`, which contains `a*`!).
Thus `a^c_S = Σ_1 ⊕ Σ_2` where `Σ_j` sums `f_c(q^(j) ⊕ 1_E)` over all `E ⊆ S` with `|E| ≤ r − 1`, plus all `E ⊆ S` with `|E| = r` and `a* ∈ E`.
For every term with `|E| ≢ r (mod 2)` (`|E| ≤ r − 1`), `y = q^(j) ⊕ 1_E` has **odd** weight (`|y| ≡ r + (r − 1) ≡ 1 (mod 2)`). By Euler's homogeneous identity over `F_2` for even degree `D`, `⊕_{p ∈ supp(y)} f_c(y ⊕ e_p) = (|y| − D mod 2) f_c(y) = f_c(y)`. Expanding each odd-weight `y = q^(j) ⊕ 1_E` via Euler's identity replaces it by even-weight points `q^(j) ⊕ 1_F` with `|F| ∈ {|E| − 1, |E| + 1}` (hence `|F| ≤ r` and `|F| ≡ r (mod 2)`!). Collecting the exact coefficient of each `f_c(q^(j) ⊕ 1_F)` over `E = F \ {p}` (when `p ∈ F`, `q^(j)_p = 1`) and `E = F ∪ {p}` (when `p ∈ S \ F`, `q^(j)_p = 0` — summed via `⊕_{p ∈ S \ F} (1 ⊕ q^(j)_p) = (D − |F| mod 2) ⊕ β ⊕ ⊕_{p ∈ F} q^(j)_p`, noting `β_2 = ⊕_{p ∈ S} (q^(1)_p ⊕ 1) = β` since `D` is even!) and incorporating the direct `|E| = r, a* ∈ E` term (`[F ⊆ S ∧ a* ∈ F]` on both servers, absorbed into `h_{F_0}` on Server 1 and differing by `1[r odd] · [F ⊆ S]` on Server 2 because `q^(2)_p = q^(1)_p ⊕ 1` on `p ∈ S`) yields the exact closed formulas `α_1(F), α_2(F)` above. Note this proof holds for **all** even `D = 2r ≥ 4` (both `D ≤ m/2` and `D > m/2`). ∎

**Lemma 3 (Exact equivalence under weight-trimmed storage and `V_j(F)` masking).**
For every `S ∈ C([m], D)`, every `z_tail ∈ {0, 1}^{m−1}`, every server `j ∈ {1, 2}`, and every `F ⊆ [m]` with `|F| ≤ r, |F| ≡ r (mod 2)`:
let `y = q^(j) ⊕ 1_F` (even weight), `b_j(F) = DS_j[rank_{m−1, D−1}(y_1, …, y_{m−1})]`, and `V_j(F) = [|y| ≥ D]`. Then:
1. By Lemma 1(2), `rank_{m−1, D−1}(y_1, …, y_{m−1}) ∈ [0, N_store(m, D))`, so every read is strictly in bounds.
2. If `|y| ≥ D`, then `|y_tail| ≥ D − 1`, so by Lemma 1(1) `b_j(F) = f(y)` and `V_j(F) = 1`, giving `(α_j(F) ∧ V_j(F)) ∧ b_j(F) = α_j(F) ∧ f(y)`.
3. If `|y| < D`, then `V_j(F) = 0` and `f(y) = 0^w`, so `(α_j(F) ∧ V_j(F)) ∧ b_j(F) = 0^w = α_j(F) ∧ f(y)`.
Therefore `Reconstruct` outputs the exact bit `a^c_S = x_i` with probability `1` (`ε_c = 0`). ∎

**Lemma 4 (Full table coverage and worst-case distinct blocks `B_1 = B_2 = R`).**
1. *Full table coverage:* Taking `F = ∅` (if `r` is even) or `F = {0}` (if `r` is odd), the read tail is `u = q_j`, which ranges over all `{0, 1}^{m−1}` as `z_tail` varies; by Lemma 1(1), every stored block `0, …, N_store(m, D) − 1` is read on valid executions.
2. *Worst-case distinct blocks `B_j = R`, `U_j = w · R`:* Let `q^(j)` be a valid query of maximum weight `w_max ∈ {m − 1, m}` with `w_max ≡ r (mod 2)`. For every `F ⊆ [m]` with `|F| ≤ r` and `|F| ≡ r (mod 2)`, we have `|q^(j) ⊕ 1_F| ≥ w_max − |F| ≥ (m − 1) − r ≥ 2r = D` (using the theorem hypothesis `3r ≤ m − 1`). Because the `R = V(m − 1, r)` subsets `F` have pairwise distinct tails `F_tail = F \ {0}`, the `R` vectors `q_j ⊕ 1_{F_tail}` are pairwise distinct and ALL have weight `≥ D − 1`. By Lemma 1(1), their `R` block addresses are pairwise distinct in `[0, N_store(m, D))`, so `B_1 = B_2 = R` and `U_1 = U_2 = w · R`. ∎

---

## 3. Privacy (Perfect, `ε_p = 0`)

`Query` draws `z_tail ∈ {0, 1}^{m−1}` uniformly at random (`m − 1` fair coins). Server 1 receives `q_1 = z_tail`, which is uniform on `{0, 1}^{m−1}` independent of `i`. Server 2 receives `q_2 = z_tail ⊕ v_tail`, which for every fixed `i` (and hence fixed `v_tail`) is a bijection of `z_tail` and therefore also uniform on `{0, 1}^{m−1}` independent of `i`. Thus `ε_p = 0` (`kp = "p"`). ∎

---

## 4. Circuits and Exact Gate Counts

### 4.1 Preprocessing Circuit (`G_P,1 = G_P,2 = w · Z_even(m, D)`)
For each copy `c ∈ [w]` independently, `Preprocess_j` evaluates the `m`-dimensional Boolean Möbius transform on the initial array `A[T] = a^c_T` (`|T| = D`, `0` elsewhere): for `p = 0, …, m − 1`, update `A[y] ← A[y] ⊕ A[y ⊕ e_p]` for all `y` with `y_p = 1`, skipping any entry where `A[y]` or `A[y ⊕ e_p]` is structurally zero (`|y| < D`), and pruning backward from the stored even-weight outputs `{y : |y| ≥ D, |y| even}`.
- Forward non-trivial XOR count over all `2^m` outputs is exactly
  `Z(m, D) = Σ_{p=0..m−1} Σ_{t=1..min(D, m−p)} C(m − p − 1, t − 1) · (2^p − V(p, D − t))`:
  at layer `p`, an update at `y` adds two nonzero values iff `|y_{p+1..m−1}| = t − 1` (`1 ≤ t ≤ min(D, m − p)`) and
  `|y_{0..p−1}| ≥ D − t + 1` (so both `y` and `y ⊕ e_p` already had weight `≥ D` or received contributions from weight-`D` subsets).
- Backward pruning of odd-weight outputs: a gate at layer `p ≥ m − D` whose upper bits `y_{p+1..m−1}` are all `1` (so no later layer `q > p` ever reads it from `y ⊕ e_q`) and whose total weight `|y|` is odd (`a + (m − p)` odd where `a = |y_{0..p−1}| ∈ [D − (m − p) + 1, p]`) is never read by any even-weight output; subtracting these `Σ_{p=m−D..m−1} Σ_{a=D−(m−p)+1..p, a+m−p odd} C(p, a)` gates yields exact `Z_even(m, D)` per copy (valid for all `4 ≤ D ≤ m − 4`, both `D ≤ m/2` and `D > m/2`, verified against explicit backward-DCE DAG simulation in `small_case_test()`).
- Finally, each even-weight output `y` with `|y| ≥ D` is routed by fixed wiring to `DS_j[rank_{m−1, D−1}(y_tail)]`. Total: `G_P,1 = G_P,2 = w · Z_even(m, D)`.

### 4.2 Answer Circuit (`G_A,j = GA_trie(m, D)`) — Bottom-Up Constant-Adder DP & Exact Prefix-Trie Sharing
Server `j` receives `q_j = (q_0, …, q_{M−1}) ∈ {0, 1}^M` (`M = m − 1`, `K = D − 1`) and computes `rank_{M, K}(q_j ⊕ 1_{F_tail})` for all `R = V(M, r)` subsets `F_tail ⊆ [M]` of size `|F_tail| ≤ r`.

**Bottom-up constant-adder DP (`build_rank_dp`):** For any input `u ∈ {0, 1}^M`, define for each `p = 0, …, M` and each reachable weight count `c ∈ [max(0, K − p), min(K, M − p)]` (where `c = K` represents `≥ K`) the suffix rank:

    R(p, c) = rank_{p, K − c}(u_{0..p−1}) ∈ [0, T(p, K − c)).

- *Base (`p = 0`):* `T(0, K − c) ≤ 1` for all `c`, so `R(0, c) = 0` (0 bits, 0 gates).
- *Recurrence (`p → p + 1`, for `c ∈ [max(0, K − (p + 1)), min(K, M − 1 − p)]` with `T(p + 1, K − c) > 1`):*
  Put `w_out = ⌈log₂ T(p + 1, K − c)⌉`.
  - If `c = K` (saturated): `T(p, 0) = 2^p`, so `R(p + 1, K) = u_p · 2^p + R(p, K)` is literally pure binary `(u_0, …, u_p)` (0 gates!).
  - If `c < K`: `R(p + 1, c) = MUX(u_p, R(p, c), T(p, K − c) + R(p, c + 1))`.
    - **Exact constant-adder (`r_1 = A + x` with `A = T(p, K − c)`, `x = R(p, c + 1) ∈ [0, cap_1)`):**
      For `j = 0, …, w_out − 1`, add bit `a_j = (A ≫ j) & 1` and `x_j` with ripple carry `carry` (`carry = 0` initially).
      Let `M_2 = 2^{j+1}`, `a_lo = A mod M_2`, and `max_x_rem = min(M_2 − 1, cap_1 − 1)`. A carry out of bit `j` is
      possible iff `a_lo > 0` and `max_x_rem + a_lo ≥ M_2`; emit the carry gate iff `j + 1 < w_out` and this condition
      holds (otherwise set `carry = 0`, which is exact because every `x ∈ [0, cap_1)` has `(x mod M_2) + a_lo < M_2`!).
    - **Pre-branch / post-branch split for prefix-trie sharing:**
      1. `_rank_step_pre` (depends ONLY on `u_0, …, u_{p−1}`, plus shared `XOR(q_p, b_0)` when `b_0 = ¬b_1` and `p < M − 1`):
         computes all constant-adders `r_1`, simplifies degenerate bit-MUX cases (`b_0 = b_1`, `b_0 ∈ {0, 1}`, `b_1 ∈ {0, 1}`, `b_0 = ¬b_1`), and computes `d_j = b_0 ⊕ b_1` for general MUX bits.
      2. `_rank_step_post` (depends on `u_p ∈ {q_p, ¬q_p}`): emits the `u_p`-dependent gate(s) (`AND`, `OR`, `XOR`, or `b_0 ⊕ (u_p ∧ d_j)`), with `force_pos = True` at the final layer `p = M − 1` so output polarity is absorbed directly into each final 2-input gate (`0` extra output NOT gates).
- *Correctness:* By Lemma 1, `R(p, c) = rank_{p, K − c}(u_{0..p−1})` by induction on `p`, so `R(M, 0) = rank_{M, K}(u)`!
- **Exact prefix-trie gate count `GA_trie(m, D)`:**
  Organize the `R = V(M, r)` flip masks `F_tail ⊆ [M]` (`|F_tail| ≤ r`) as a binary prefix trie over `p = 0, …, M − 1`:
  each node at depth `p` corresponds to a distinct prefix `F_tail ∩ {0, …, p − 1}` of size `≤ r` (exact count `V(p, r)`),
  executes `_rank_step_pre` once (creating `g_pre(m, D, p)` reachable gates with a per-node local CSE cache), and spawns
  child `p ∉ F_tail` (`u_p = q_p`) and (if `|F_tail ∩ {0, …, p − 1}| < r`) child `p ∈ F_tail` (`u_p = ¬q_p`), yielding
  exactly `V(p + 1, r)` depth-`(p + 1)` nodes each executing `_rank_step_post` (`g_post(m, D, p)` reachable gates, invariant
  under `q_p ↔ ¬q_p` because `q_p` does not appear in layers `< p` and negations are absorbed into 2-input truth tables).
  Therefore the exact total gate count of `Answer_j` is:

      GA_trie(m, D) = Σ_{p=0..m−2} (V(p, r) · g_pre(m, D, p) + V(p + 1, r) · g_post(m, D, p)).

  In `small_case_test()`, `build_answer_trie(m, D)` builds the complete multi-output trie at `(8, 4), (10, 4), (10, 6)`,
  confirming exact single-gate equality `actual_gates == GA_trie(m, D)`, `created == reachable`, exact functional agreement
  on all `R` outputs, and `0` single-gate ODCs (`checkers/odc_scan.py`).

### 4.3 Query Circuit (`G_Q = Q(m, min(D, m − D))`) and Self-Contained Whole-Range Unranking Proof

`build_query(m, D)` sets `D_u = min(D, m − D)` (`4 ≤ D_u ≤ m/2` throughout the theorem domain `4 ≤ D ≤ ⌊2(m − 1)/3⌋`),
takes rank `s` (`b = ⌈log₂ C(m, D_u)⌉` wires, LSB first) and `m − 1` fair coins `z_tail = (z_1, …, z_{m−1})`, runs
`build_unrank(c, s, m, D_u)` to produce `v_raw` (`v = 1_S` if `D ≤ m/2`, or `v_comp = 1_{[m] \ S}` if `D > m/2`),
and outputs `q_2 = (z_1 ⊕ v_1, …, z_{m−1} ⊕ v_{m−1})` (`m − 1` XOR/XNOR gates absorbing both any negated literal of
`v_raw` and the complementation `v_j = ¬v_comp,j` when `D > m/2`, at `0` extra gates; `q_1 = z_tail` is pure wiring).
Client state stores `(v_raw, z_tail, q_2, c)` (`0` NOT gates); when `D > m/2`, `Reconstruct` absorbs `v_p = ¬v_comp,p`
into every consuming 2-input gate (`0` extra gates).

#### Uniform structural construction (`build_unrank`)

The builder maintains physical state flags `τ_1, …, τ_D` (`τ_D = 1` initially; the absorbing done state `t = 0` emits no
gate and is tracked only at compile time) and a residual bus `s` on `b` wires, representing every internal wire as a
signed literal `(wire, polarity)` so internal negations are absorbed into the 4-bit truth table of each consuming
two-input gate. At compile time, for each reachable true state `t* ∈ {0, 1, …, D}`, it maintains:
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
   - *Rule 3a (`only_msb_ge`):* If `msb_only.get(t) == (w_t − 1, const_t)` (exact tuple equality), skip carry gates
     for `j ≥ r_t` and set `c_{w_t} = s_{w_t − 1}`.
   - *Rule 3b (cap-prefix carry skip):* Otherwise, if `P_t = ∅`, `j ≥ r_t`, `k_j = 1`, bit `j` of `const_t` is `0`, and
     `(const_t & ¬(2^{j+1} − 1)) | 2^j ≥ cap_t`, omit the OR gate (`c_{j+1} = c_j`) and set bit `j` in `M_skip`.
3. **Rule 5 (sound guard omission & `r5b` stay folding).** Set `ι_t = c_{w_t}` iff for every other
   `t' ∈ dom(I) \ {t}`, either (a) `max(I_{t'} mod 2^{w_t}) < 2^{w_t − 1}` (under `only_msb_ge`) or
   `max_{x ∈ I_{t'} mod 2^{w_t}} (x & ¬M_skip) < const_t` (otherwise), or (b) `t = 1, t' ≥ 1` and either
   `C(p, t') = 0` or (`C(p, t') ≤ C(p, 1)` and `w_{t'} ≥ w_1`); else set `ι_t = τ_t ∧ c_{w_t}`. Emit
   `v_p = ∨_{t ∈ T} ι_t`. Update each reachable `t ∈ {1, …, D}` by `τ'_t = stay_t ∨ ι_{t+1}` with
   `stay_t = τ_t ∧ ¬ι_t`, except when `t = 1, 0 ∉ dom(I), p ≤ 4` (for any `D_u ≥ 3, m ≥ 2 D_u`, since state `1` is first
   reachable at `p = m − D_u ≥ D_u`, this holds **solely** at `(m, D_u) ∈ {(6, 3), (7, 3), (8, 4)}` at
   `p = m − D_u ∈ {3, 4}`): set `stay_1 = ¬ι_1`, mark `r5b_fired = True`, and omit `∨ ι_2` ONLY when `ι_1` is
   guarded (`(7, 3)` or `(8, 4)` at `p = 4`) or at `p = 1` (at `(6, 3), p = 3`, `ι_1` is unguarded so
   `τ'_1 = stay_1 ∨ ι_2` retains `∨ ι_2`, matching `costs.py`).
4. **Rules 1, 2, and 4 (carry-delta residual update).** Skip `t = 1` (Rule 1). For each `t ≥ 2` with `const_t > 0`,
   Rule 4b adds `(t, j)` to `r4_fold` for `j < min(w_t, r_t)` iff:
   - every `j_1 ∈ P_t` satisfies `(j_1 ≥ r_t ∧ j < j_1)` or `(j_1 = j ∧ k_j = 1)`,
   - `c_j` is not constant `0`, `low = const_t mod 2^j > 0`, and `s_min = (const_t & ¬(2^j − 1)) + 2^j` satisfies
     `s_min + 2^j ≥ cap_t`, and
   - with `y_min = s_min − const_t` and `y_max = min(cap_t − 1, s_min + low − 1) − const_t`, we have `y_max < 2^j` and
     the forced-take loop (`_check_multistep_r4b`) holds at every `k = 1, 2, …`: as long as `t − k ≥ 1` and
     `(t − k = 1 ∨ ⌈log₂ C(p − k, t − k − 1)⌉ > j)`, we have `y_min ≥ C(p − k, t − k)` and `y_max < 2^j`, updating
     `(y_min, y_max) ← (y_min − C(p − k, t − k), y_max − C(p − k, t − k))` (terminating when `t − k = 1` after
     checking `y_min ≥ C(p − k, 1)` and `y_max < 2^j`, or when `⌈log₂ C(p − k, t − k − 1)⌉ ≤ j`).
   When `(t, j) ∈ r4_fold` and `j = r_t − 1`, record `r4b_applied[t] = (j, s_min − const_t)`.
   After trimming `s` to `b_{p−1} = ⌈log₂ max_{t ∈ T'} C(p, t)⌉`, for each `t ≥ 2` and each `j < min(b_{p−1}, w_t, r_t)`:
   if `(t, j) ∈ r4_fold`, update `s_j ← s_j ⊕ ι_t` (`k_j = 0`) or leave `s_j` unchanged (`k_j = 1`); otherwise update
   `s_j ← s_j ⊕ (ι_t ∧ (c_j ⊕ k_j))`.
5. **Compile-time metadata updates.**
   - `I'_0`: keep `I_0`, and if `1 ∈ incs` and `1 ∈ dom(I)`, add all `off + p` where `off` is a `w_1`-bit block of `I_1`
     whose local range contains `p`.
   - For `t ∈ T'`: `I'_t` merges (i) all `stay` values from `I_t` with `r mod 2^{w_t} < C(p, t)` (via `split_blocks_c`),
     and (ii) all `enter` values from `I_{t+1}` with `const_{t+1} ≤ r mod 2^{w_{t+1}} ≤ hi_cap` (where `hi_cap = cap_{t+1} − 1`
     if `P_{t+1} = ∅`, else `2^{w_{t+1}} − 1`), mapped on each `r_{t+1}`-bit block (`sr = 2^{r_{t+1}}`) by `_shift_blk`
     to `(r − const_{t+1}) mod sr` together with `+2^{sj}` (clamped at `sr − 1`) for every
     `sj ∈ shifts_in := {j < r_{t+1} : (t + 1, j) ∈ r4_fold ∨ j ∈ P_{t+1}}`.
   - `P'_t = shifts_in` if `enter` is reachable, else `∅` (`stay` contributes no shifts).
   - `msb_only'[t] = r4b_applied[t + 1]` iff `enter` is reachable, `stay` is unreachable (`not has_true_stay`),
     `(t + 1) ∈ r4b_applied`, and `P_{t+1} = ∅`.

#### Whole-range correctness theorem for `build_unrank` (all integers `D_u` with `3 ≤ D_u ≤ m/2`; in the Wave 7 theorem domain, `D_u = min(D, m − D) ≥ 4`)

For any valid rank `s_0 ∈ [0, C(m, D))` naming `S = {c_1 < … < c_D} ⊆ [m]`, let `(t*, r*)` be the exact greedy state
at the start of step `p`: `t* = |S ∩ {0, …, p}|` and `r* = Σ_{u=1..t*} C(c_u, u) ∈ [0, C(p + 1, t*))`, and let
`s_bus = int(s[:b_p])` be the integer on the trimmed bus. We first establish four structural lemmas, then prove
invariants (I1)–(I3) by downward induction on `p = m − 1, …, 0`.

- **Lemma U1 (Unique fold bit).** Whenever `(t, j) ∈ r4_fold` at step `p`, necessarily `j = r_t − 1`.
  *Proof.* By definition `rem_cap = C(p, t − 1) = cap_t − const_t` and `r_t = ⌈log₂ rem_cap⌉`, so `2^{r_t − 1} < rem_cap`.
  Since `s_min = (const_t & ¬(2^j − 1)) + 2^j ≤ const_t + 2^j`, any `j ≤ r_t − 2` satisfies
  `s_min + 2^j ≤ const_t + 2^{j+1} ≤ const_t + 2^{r_t − 1} < const_t + rem_cap = cap_t`, contradicting `s_min + 2^j ≥ cap_t`.
  As `j < r_t`, `j = r_t − 1`. ∎

- **Lemma U2 (Single-shift arithmetic preservation).** Suppose at step `p` we have `t* ≥ 2`, `const_{t*} > 0`, and
  `s_bus mod 2^{w_{t*}} = r* + δ` where either (i) `δ = 0`, or (ii) `δ = 2^{j_1}` with `j_1 ∈ P_{t*}` such that
  `(p, t*, r*, j_1)` satisfies the active forced-take chain (`const_{t*} ≤ r* < 2^{j_1}`, continuing along takes until
  reaching `t = 1` or a step with `r_t ≤ j_1`). Then:
  1. `c_{w_{t*}} = [r* ≥ const_{t*}]`, and if `r* ≥ const_{t*}`, then on the `r_{t*}`-bit window (`mod 2^{r_{t*}}`) the
     new bus `s'_bus` satisfies `s'_bus mod 2^{r_{t*}} = r*' + δ'` (where `r*' = r* − const_{t*}`), with either
     `δ' = 0` or a **single** shift `δ' = 2^{j'}` (`j' ∈ shifts_in`, `j' < r_{t*}`) whose forced-take chain holds at
     `(p − 1, t* − 1, r*', j')`.
  2. In particular, whenever `δ ≠ 0`, necessarily `r* ≥ const_{t*}` (the execution **must** take `p` and cannot stay in `t*`).
  *Proof.*
  - *Comparison bit `c_{w_{t*}}`:* If `δ = 0`, `s_bus mod 2^{w_{t*}} = r* < cap_{t*}`. Without Rule 3, ripple addition of
    `2^{w_{t*}+1} − const_{t*}` sets `c_{w_{t*}} = [r* ≥ const_{t*}]`. Under Rule 3b (`P_{t*} = ∅`), skipping bit `j`
    where `k_j = 1, (const_{t*})_j = 0` and `(const_{t*} & ¬(2^{j+1} − 1)) | 2^j ≥ cap_{t*}` is exact because `r* < cap_{t*}`
    makes it impossible to have `r* ≥ const_{t*}` on bits above `j` while `r*_j = 1` (that would imply `r* ≥ cap_{t*}`).
    Under Rule 3a (`msb_only[t*] == (w_{t*} − 1, const_{t*})`), Lemma U3 below gives `s_{w_{t*}−1} = [r* ≥ const_{t*}]`.
    If `δ = 2^{j_1}` (`P_{t*} ≠ ∅`), Rule 3a and 3b are both disabled (`M_skip = 0`); if `j_1 ≥ w_{t*}`, then
    `2^{j_1} ≡ 0 (mod 2^{w_{t*}})` so `s_bus mod 2^{w_{t*}} = r*`; if `j_1 < w_{t*}`, then `const_{t*} ≤ r* < 2^{j_1}`
    implies `const_{t*} ≤ r* + 2^{j_1} < 2^{j_1+1} ≤ 2^{w_{t*}}` (no wrap modulo `2^{w_{t*}}`), so `c_{w_{t*}} = 1 = [r* ≥ const_{t*}]`
    while bits `< j_1` of `r* + 2^{j_1}` equal those of `r*`.
  - *Residual update on a take (`r* ≥ const_{t*}`, bits `0 .. r_{t*} − 1`):* Let `j_f = r_{t*} − 1` be the unique candidate
    fold bit (Lemma U1).
    - *Case 1 (`δ = 0`, or `δ = 2^{j_1}` with `j_1 ≥ r_{t*}`):* Since `2^{j_1} ≡ 0 (mod 2^{r_{t*}})`, the low `r_{t*}` bits
      of `s_bus` equal `r* mod 2^{r_{t*}}`, so all carries `c_0, …, c_{r_{t*}−1}` equal the exact unshifted carries of `r*`.
      If `(t*, j_f) ∉ r4_fold`, every bit `j < r_{t*}` receives the exact bit of `r*' = r* − const_{t*}`, giving `δ' = 0`.
      If `(t*, j_f) ∈ r4_fold`, bits `< j_f` are exact. At bit `j_f`: because `low = const_{t*} mod 2^{j_f} > 0`,
      `k_{j_f} = 1 − (const_{t*})_{j_f}`; exact subtraction flips `s_{j_f}` by `c_{j_f} ⊕ k_{j_f}`, whereas Rule 4b fixes
      `c_{j_f}` to `1` (flipping by `1 ⊕ k_{j_f}`). When `c_{j_f} = 1`, the update is exact (`δ' = 0`). When `c_{j_f} = 0`,
      since `const_{t*} ≤ r* < cap_{t*}` and `s_min + 2^{j_f} ≥ cap_{t*}`, `r*` must lie in `[s_min, min(cap_{t*} − 1, s_min + low − 1)]`,
      hence `y_min ≤ r*' ≤ y_max < 2^{j_f}`: bit `j_f` of `r*'` is `0`, and flipping it adds exactly `δ' = +2^{j_f}`
      (`j_f ∈ shifts_in`), with the forced-take chain verified by `_check_multistep_r4b` on `[y_min, y_max]`.
    - *Case 2 (`δ = 2^{j_1}` with `j_1 < r_{t*}`, and `(t*, j_f) ∉ r4_fold`):* From `0 < const_{t*} ≤ r* < 2^{j_1}`:
      bit `l` of both `r*` and `const_{t*}` is `0` for all `l ≥ j_1`, hence `k_l = 1` for all `l ≥ j_1`; bit `j_1` of `s_bus`
      is `1` and bits `l > j_1` of `s_bus` (below `w_{t*}`) are `0`. Since `r* mod 2^{j_1} = r* ≥ const_{t*} = const_{t*} mod 2^{j_1}`,
      adding `2^{j_1} − const_{t*}` on bits `< j_1` produces no borrow (`c_{j_1} = 1`), and by induction `c_l = 1` for all
      `l ≥ j_1`. Thus bits `< j_1` receive exact `r*' = r* − const_{t*} < 2^{j_1}`, while for every `l ∈ [j_1, r_{t*} − 1]`
      the normal update has `flip_l = c_l ⊕ k_l = 1 ⊕ 1 = 0`, leaving `s'_{j_1} = 1` and `s'_l = 0` (`l > j_1`). Hence
      `s'_bus mod 2^{r_{t*}} = r*' + 2^{j_1}` (the same single shift `j_1 ∈ shifts_in`, continuing its forced-take chain).
    - *Case 3 (`δ = 2^{j_1}` with `j_1 < r_{t*}`, and `(t*, j_f) ∈ r4_fold`):* By the pending-shift guard in Rule 4,
      `j_1 < r_{t*}` forces `j_1 = j_f = r_{t*} − 1` and `k_{j_f} = 1`. Just as in Case 2, `0 < const_{t*} ≤ r* < 2^{j_f}`
      gives `s_{j_f} = 1`, exact subtraction on bits `< j_f` yielding `r*' < 2^{j_f}`, and Rule 4b with `k_{j_f} = 1` leaves
      `s_{j_f} = 1` unchanged. Thus `s'_bus mod 2^{r_{t*}} = r*' + 2^{j_f}` (still a single shift, NEVER doubled!). ∎

- **Lemma U3 (Exact stored `msb_only` invariant).** Whenever `msb_only[t] = (j_m, th_m)` is stored at the start of step
  `p`, every execution with `t* = t` satisfies `s_{j_m} = [r* ≥ th_m]` (whenever `j_m < b_p`). Consequently, whenever
  the code's tuple-equality test `msb_only.get(t) == (w_t − 1, C(p, t))` passes, `s_{w_t − 1} = [r* ≥ C(p, t)]`.
  *Proof.* `msb_only[t] = (j_m, th_m)` is stored only when step `p + 1` entered `t` exclusively from `t + 1`
  (`not has_true_stay`) with `P_{t+1} = ∅` (so `δ = 0` on entry to step `p + 1`), `(t + 1, j_m) ∈ r4_fold`,
  `j_m = r_{t+1} − 1`, and `th_m = s_min − const` (where `const = C(p + 1, t + 1)`, `low = const mod 2^{j_m} > 0`, and
  `s_min = const − low + 2^{j_m}`). Let `r_{prev}* ∈ [const, C(p + 2, t + 1))` be the residual at step `p + 1` that
  took `p + 1`, so `r* = r_{prev}* − const ∈ [0, C(p + 1, t))` and `C(p + 1, t) ≤ 2^{j_m + 1}`. Notice that
  `s_min + low − const = 2^{j_m}` identically. Partition `[0, C(p + 1, t))` into three ranges:
  1. `0 ≤ r* < th_m` (`const ≤ r_{prev}* < s_min`): `r_{prev}* mod 2^{j_m} ≥ low`, so `c_{j_m} = 1`, exact subtraction
     applies at bit `j_m`, and as `r* < th_m = 2^{j_m} − low < 2^{j_m}`, bit `j_m` of `s_bus` is `0`.
  2. `th_m ≤ r* < 2^{j_m}` (`s_min ≤ r_{prev}* < s_min + low`): `r_{prev}* mod 2^{j_m} < low`, so `c_{j_m} = 0`; Rule 4b
     flips bit `j_m` from `0` to `1`, so bit `j_m` of `s_bus` is `1`.
  3. `2^{j_m} ≤ r* < C(p + 1, t) ≤ 2^{j_m + 1}` (`r_{prev}* ≥ s_min + low`): since `r_{prev}* < cap ≤ s_min + 2^{j_m}`,
     `r_{prev}* mod 2^{j_m} ≥ low`, so `c_{j_m} = 1`, exact subtraction applies, and bit `j_m` of `r*` (hence of `s_bus`) is `1`.
  In all three ranges, `s_{j_m} = [r* ≥ th_m]`. ∎

- **Lemma U4 (Interval containment under folds, truncations, and state updates).** If `s_bus ∈ I_{t*}` at the start of
  step `p` and Lemma U2 holds, then after step `p`'s update and `b_{p−1}`-bit trim, `s'_bus ∈ I'_{t*'}`.
  *Proof.*
  - *Step `p` trim:* `mod_iv_c` computes `{x mod 2^{b_p} : x ∈ I_{t*}}` and merges via `merge_iv_c` (whose hull collapse
    for `len > 8` is a superset).
  - *`stay` (`t*' = t* ≥ 1`):* By Lemma U2(2), staying requires `δ = 0`, so `s_bus mod 2^{w_{t*}} = r* < C(p, t*)` and
    `s_bus` is unchanged on all bits. `split_blocks_c` intersects each `w_{t*}`-bit block with `[0, C(p, t*) − 1]` (or
    collapses to the full enclosing block hull when `ke − k > 4`, a superset), so `s_bus` lies in the `stay` list.
  - *`enter` (`t*' = t* − 1 ≥ 1`):* Write `s_bus = off + r_mod` (`r_mod = s_bus mod 2^{w_{t*}}`). By Lemma U2,
    `const_{t*} ≤ r_mod ≤ hi_cap` (`cap_{t*} − 1` if `P_{t*} = ∅`, else `2^{w_{t*}} − 1`). Only bits `< r_{t*}` of `s_bus`
    change, preserving the `r_{t*}`-bit block offset `off_r`. Within `off_r` (size `sr = 2^{r_{t*}}`), let
    `r_rem = s_bus mod sr`. In every case of Lemma U2, `s'_bus mod sr` equals either `(r_rem − const_{t*}) mod sr`
    (exact subtraction, dropped shift `j_1 ≥ r_{t*}`, or preserved shift `j_1 < r_{t*}`, since
    `((r* + 2^{j_1}) − const_{t*}) mod sr = r*' + 2^{j_1}`), or `((r_rem − const_{t*}) mod sr) + 2^{j_f} < sr` (new
    Rule-4b fold with `j_f ∈ shifts_in`). `_shift_blk` emits both intervals (or `[off_r, off_r + sr − 1]` on wrap), so
    `s'_bus` before trimming lies in the `enter` list.
  - *`t* = 1 → t*' = 0`:* Here `r* = C(p, 1) = p`, `s_bus` is unchanged (Rule 1). If `δ = 0`, `s_bus mod 2^{w_1} = p`.
    If `δ = 2^{j_1}` is active, the forced-take chain at `t = 1` guarantees `p = r* < 2^{j_1}`, hence `p + 1 ≤ 2^{j_1}`,
    so `w_1 = ⌈log₂(p + 1)⌉ ≤ j_1`, whence `2^{j_1} ≡ 0 (mod 2^{w_1})` and **still** `s_bus mod 2^{w_1} = p`! Thus
    `s_bus = off + p` lies in `I'_0`.
  - *`t* = 0 → t*' = 0`:* `s_bus` is unchanged and `I_0 ⊆ I'_0`.
  Finally, `merge_iv_c` and the next step's `mod_iv_c(·, 2^{b_{p−1}})` preserve membership. ∎

**Induction invariants at the start of step `p` (`p = m − 1, …, 0`):**
- **(I1)** For all `t ≥ 2` in `T`, `τ_t = [t* = t]`. For `t = 1 ∈ T`: if `r5b_fired = False`, `τ_1 = [t* = 1]`; if
  `r5b_fired = True` (which occurs solely at `(m, D_u) ∈ {(6, 3), (7, 3), (8, 4)}` for `p < m − D_u`), `τ_1 = 1` on `t* = 1`, `τ_1 = 0` on
  `t* = 0`, and `τ_1 = 1` whenever `t* ≥ 2` and `r* < p`.
- **(I2)** If `t* ≥ 1`, `s_bus mod 2^{w_{t*}} = r* + δ` where either `δ = 0`, or `δ = 2^{j_1}` (`j_1 ∈ P_{t*}`) with
  the forced-take chain active at `(p, t*, r*, j_1)`. Whenever `msb_only[t*] = (j_m, th_m)` is stored and `j_m < b_p`,
  `s_{j_m} = [r* ≥ th_m]`.
- **(I3)** `t* ∈ dom(I)` and `s_bus ∈ I_{t*}`.

*Proof of induction.*
- *Base (`p = m − 1`):* `t* = D`, `r* = s_0 ∈ [0, C(m, D))`, `τ_D = 1`, `s_bus = s_0 ∈ I_D`, `δ = 0`, `P_D = ∅`,
  `msb_only = ∅`, `r5b_fired = False`. Thus (I1)–(I3) hold.
- *Step `p` outputs:* By (I2) and Lemmas U2–U3, when `t* ≥ 2`, `c_{w_{t*}} = [r* ≥ C(p, t*)]`. When `t* = 1`, if
  `δ = 0` then `s_bus mod 2^{w_1} = r*` gives `c_{w_1} = [r* ≥ p]` (with Rule 3 exact as above), and if `δ = 2^{j_1}`
  is active then the forced-take chain gives `p = C(p, 1) ≤ r* < 2^{j_1}`, whence `w_1 = ⌈log₂(p + 1)⌉ ≤ j_1` and
  `s_bus mod 2^{w_1} = r* = p`, again giving `c_{w_1} = 1 = [r* ≥ p]`. For any active
  `t ≠ t*`, (I3) gives `s_bus ∈ I_{t*}`: under Rule 5 clause (a), `c_{w_t} = 0` (so `ι_t = 0` even unguarded); under
  clause (b) (`t = 1, t* ≥ 1`), `c_{w_1} = 1 ⇒ s_bus mod 2^{w_{t*}} ≥ s_bus mod 2^{w_1} ≥ C(p, 1) ≥ C(p, t*) ⇒ ι_{t*} = 1`
  (so `v_p = 1` already, and Rule 1 ensures `ι_1` never modifies `s`); and when `r5b_fired` (`(m, D_u) ∈ {(6, 3), (7, 3), (8, 4)}, p < m − D_u`),
  `C(p, t') ≤ C(p, 1)` for all `t' ≥ 2`, so `ι_1 = 1` on `t* ≥ 2` again implies `ι_{t*} = 1`. Therefore
  `v_p = [t* ≥ 1 ∧ r* ≥ C(p, t*)] = [p ∈ S]`, and `ι_t = [t* = t ∧ r* ≥ C(p, t)]` is exact for every `t ≥ 2`.
- *Preservation to `p − 1`:*
  - *(I1):* Exact `ι_t` (`t ≥ 2`) preserves `τ'_t = [t*' = t]` for all `t ≥ 2`. For `t = 1`: when `r5b_fired = False`
    and `r5b` does not fire, `τ'_1 = [t*' = 1]` directly. When `r5b` fires (`(m, D_u) ∈ {(6, 3), (7, 3), (8, 4)}` at `p = m − D_u`), `stay_1 = ¬ι_1` gives `τ'_1 = [t*' = 1]` on
    `t* = 1`. On `t* ≥ 2`: at `(7, 3)` and `(8, 4)` (`p = 4`), `ι_1` is guarded so `τ_1 = 0 ⇒ ι_1 = 0 ⇒ stay_1 = 1`
    (making `∨ ι_2` redundant and giving `τ'_1 = 1`); at `(6, 3), p = 3`, `ι_1` is unguarded so `τ'_1 = (¬ι_1) ∨ ι_2`
    retains `∨ ι_2`, giving `τ'_1 = 1` on takes (`ι_2 = 1`) and on stays with `r*' < 2` (`r* < 3 = C(3, 1) ⇒ ι_1 = 0`).
    At subsequent `p < m − D_u` with `r5b_fired = True`, any `t*' ≥ 2` with `r*' < p − 1` came from `t* ≥ 2` with
    `r* < p`, hence by (I1) `τ_1 = 1` and `s_bus mod 2^{w_1} = r* < p` gives `ι_1 = 0`, so `stay_1 = 1` and `τ'_1 = 1`;
    at `p = 1`, `t* = 2 ⇒ r* = 0 < 1 ⇒ τ_1 = 1, ι_1 = 0 ⇒ stay_1 = 1`, making `∨ ι_2` redundant.
  - *(I2):* By Lemma U2, exact `ι_{t*}` (`t* ≥ 2`) preserves the single-shift residual contract on `s'_bus mod 2^{w'_{t*'}}`
    (since `w'_{t*'} ≤ r_{t*}` on takes, and `s` is untouched on stays and `t* ≤ 1`); Lemma U3 establishes the stored
    `msb_only` invariant whenever `msb_only'[t*']` is set.
  - *(I3):* Immediate by Lemma U4. ∎

`Q(m, D)` is the exact number of gates of `build_query(m, D)` reachable from `(v, q_2)` (deterministic procedure-defined
count, rules §3, §8). `small_case_test()` exhaustively verifies (I1)–(I3) — including the unconditional stored
`msb_only` invariant `s_{j_m} = [r* ≥ th_m]` and the single-shift contract — at every step `p` and every rank
`s_0 ∈ [0, C(m, D))` across all 15 `SMALL_CASES` (`(6, 3)` through `(16, 4)`, covering both even and odd `D_u`).



**Exact procedure-defined `Q(m, D)` and `GA_trie(m, D)` for all 21 listed native points:**

| `(m, D)` | `Q(m, D)` | `GA_trie(m, D)` | `R = V(m−1, r)` | `S_j = w·T(m−1, D−1)` |
|---|---:|---:|---:|---:|
| (16, 6) | 875 | 311,882 | 576 | 1,010,139,136 |
| (18, 8) | 1,347 | 1,908,291 | 3,214 | 3,581,345,792 |
| (20, 8) | 1,769 | 4,114,241 | 5,036 | 15,744,761,856 |
| (22, 10) | 2,463 | 23,238,438 | 27,896 | 55,549,034,496 |
| (24, 12) | 3,276 | 118,595,104 | 145,499 | 181,743,845,376 |
| (26, 12) | 4,072 | 263,349,944 | 245,506 | 866,219,327,488 |
| (28, 14) | 5,160 | 1,334,232,640 | 1,285,624 | 2,856,293,629,952 |
| (30, 14) | 6,192 | 2,859,041,649 | 2,182,396 | 13,561,303,236,608 |
| (32, 16) | 7,702 | 14,406,991,187 | 11,460,949 | 45,032,473,198,592 |
| (34, 16) | 9,252 | 30,824,525,107 | 19,548,046 | 212,956,896,493,568 |
| (36, 16) | 11,047 | 61,424,168,615 | 32,267,668 | 951,101,323,476,992 |
| (37, 18) | 11,978 | 226,340,827,208 | 135,142,796 | 1,556,309,692,186,624 |
| (38, 18) | 13,050 | 323,080,537,168 | 176,142,312 | 3,352,083,737,673,728 |
| (40, 16) | 14,783 | 211,364,999,243 | 80,835,236 | 17,040,458,868,457,472 |
| (40, 20) | 15,413 | 1,625,621,981,756 | 928,495,764 | 11,265,676,782,927,872 |
| (41, 20) | 16,384 | 2,344,431,151,390 | 1,221,246,132 | 24,574,737,996,120,064 |
| (41, 22) | 16,524 | 5,644,964,776,568 | 3,533,047,572 | 15,755,920,981,295,104 |
| (42, 20) | 17,733 | 3,324,764,040,000 | 1,594,831,736 | 52,864,720,410,902,528 |
| (43, 20) | 19,103 | 4,657,875,442,488 | 2,068,564,064 | 112,352,267,828,985,856 |
| (43, 24) | 19,007 | 27,720,065,431,704 | 17,407,242,328 | 46,402,853,631,164,416 |
| (45, 24) | 21,845 | 58,566,124,926,524 | 32,174,057,272 | 253,756,818,730,123,264 |

### 4.4 Reconstruction Circuit (`G_R = G_pred(m, D) + w · (4R − 1) + 3 · (w − 1)`)

**Part I — Exact closed-form predicate subcircuit (`G_pred(m, D)` gates).**
From client state `(v, z_tail, q_2)` (absorbing `v_p = ¬v_comp,p` into 2-input gates when `D > m/2`):
1. **Base Euler masks `α_1(F), α_2(F)` (`g_base` gates):**
   - `q^(1)_0 = (r mod 2) ⊕ z_1 ⊕ … ⊕ z_{m−1}` (`m − 2` gates); `q^(2)_0 = v_0 ⊕ q^(1)_0 = h_0` (`1` gate, shared!).
   - Prefix ORs `u_1 = v_0`, `u_k = u_{k−1} ∨ v_{k−1}` (`2 ≤ k ≤ m − D`, `m − D − 1` gates); shifted masks
     `h_a = (v_a ∧ ¬u_a) ⊕ q^(1)_a` (`1 ≤ a ≤ m − D − 1`, `2(m − D − 1)` gates), `h_{m−D} = XNOR(u_{m−D}, q^(1)_{m−D})` (`1` gate),
     `h_a = q^(1)_a` (`a > m − D`, `0` gates); `β = ⊕_{p=0..m−1} (v_p ∧ q^(1)_p)` (`2m − 1` gates). Subtotal: `6m − 3D − 4` gates.
   - Monomial products `π_E` for `2 ≤ |E| ≤ r − 1 + 1[r odd]` (`Σ C(m, s)` gates); `g_p = (¬v_p) ∧ q^(1)_p` for `r ≥ 3` (`m` gates);
     `α_1(F), α_2(F)` for `|F| = r` (`(2r − 1 + 1[r odd]) C(m, r)` gates), `|F| = 0` (`0` gates, `¬β` absorbed),
     `|F| = 1` (`2m` gates), and `2 ≤ |F| ≤ r − 2` (`(2s + 1) C(m, s)` gates).
2. **Weight-threshold DP on `q^(j)_tail` (`2 · g_th` gates):**
   Because `q^(j)_0 = (r mod 2) ⊕ q^(j)_1 ⊕ … ⊕ q^(j)_{m−1}`, for every `t ≡ r (mod 2)` we have the exact equivalence:

       |q^(j)| ≥ t   ⟺   |q^(j)_tail| ≥ t − 1.

   (Proof: if `|q_tail| = t − 1 ≢ r (mod 2)`, then `q_0 = 1` gives `|q| = t`; if `|q_tail| = t − 2 ≡ r (mod 2)`, then
   `q_0 = 0` gives `|q| = t − 2 < t`.) Because `3r ≤ m − 1`, every needed threshold `t ∈ {r, r + 2, …, 3r}` has
   `t − 1 ∈ [r − 1, 3r − 1] ⊆ [1, m − 2]`. Running the pruned threshold DP `dp[i][k] = dp[i−1][k] ∨ (q_tail[i] ∧ dp[i−1][k−1])`
   for `i = 0, …, m − 2` (`k ∈ [max(1, r − 1 − (m − 2 − i)), min(i + 1, 3r − 1)]`, omitting unused parity `k ≢ r − 1 (mod 2)`
   at the final step `i = m − 2`) costs `g_th` gates per server and outputs `W_j[t] = [|q^(j)| ≥ t] = dp[m − 2][t − 1]`.
3. **Subset intersection thresholds `U_j(F, k) = [|F ∩ supp(q^(j))| ≤ k]` (`2 · g_U` gates):**
   For `sz = 1, …, r`: compute `U_j(F, k)` (`0 ≤ k ≤ sz − 1`) via `F = F' ∪ {p}` (`p = max F`):
   `U_j(F, 0) = U_j(F', 0) ∧ ¬q_p` (`0` gates at `sz = 1`, `1` gate for `sz ≥ 2`), `U_j(F, sz − 1) = U_j(F', sz − 2) ∨ ¬q_p`
   (`1` gate), and `U_j(F, k) = U_j(F', k − 1) ∨ (U_j(F', k) ∧ ¬q_p)` (`2` gates for `1 ≤ k ≤ sz − 2`), totaling
   `(2 sz − 2)` gates per subset `F` (`sz ≥ 2`). Three exact structural reductions apply:
   - Intermediate opposite-parity sizes (`sz ≢ r (mod 2)`) are only consumed as proper prefixes of larger subsets, so
     subsets with `max(F) = m − 1` are omitted (`C(m − 1, sz)` subsets instead of `C(m, sz)`).
   - For `sz = 2, …, r`, `U_j((1, …, sz), 0) = ¬(q_1 ∨ … ∨ q_sz) = ¬dp[sz − 1][1]` and
     `U_j((1, …, sz), sz − 1) = ¬(q_1 ∧ … ∧ q_sz) = ¬dp[sz − 1][sz]` are shared with the threshold DP (`−2(r − 1)` gates per server).
   - **Lemma 5 (Zero-intersection pruning for `|F| = r, F_0 > m − D`):** If `|F| = r` and `F_0 = min(F) > m − D`, then
     `α_j(F) = 1 ⇒ |F ∩ supp(q^(j))| ≥ 1` on **both** `j = 1` and `j = 2`.
     *Proof.* Since `|S| = D`, `min(S) ≤ m − D < F_0`, so `F_0 ≠ min(S)` and `h_{F_0} = q^(1)_{F_0}`.
     On `j = 1`, if `q^(1)_p = 0` for all `p ∈ F`, then every term in `α_1(F)` vanishes (`α_1(F) = 0`).
     On `j = 2`, if `q^(2)_p = 0` for all `p ∈ F`, then `q^(1)_p = v_p` for all `p ∈ F`: if `|F \ S| ≥ 2`, all `π_{F \ {p}} = 0`;
     if `F \ S = {p*}`, only `π_{F \ {p*}} = 1` survives, multiplied by `q^(1)_{p*} = v_{p*} = 0`; if `F ⊆ S`, all
     `r` terms give `1` so `α_1(F) = r mod 2` and `α_2(F) = (r mod 2) ⊕ (r mod 2) = 0`. ∎
     Consequently, for `|F| = r` with `F_0 > m − D` (count `C(D − 1, r)`), `U_j(F, 0)` is omitted (`−C(D − 1, r)` gates per server).
4. **Weight validity `V_j(F) = [|q^(j) ⊕ 1_F| ≥ D]` (`2 · g_V` gates) and final masking (`2R` gates):**
   Since `|q^(j) ⊕ 1_F| = |q^(j)| + s − 2|F ∩ supp(q^(j))|` (`s = |F|`), we have `|q^(j) ⊕ 1_F| ≥ D` iff there exists
   `k ∈ {0, …, s}` with `|q^(j)| ≥ D − s + 2k` and `|F ∩ supp(q^(j))| ≤ k`. Because `W_j[t]` is non-increasing in `t`
   and `U_j(F, k)` is non-decreasing in `k`,

       V_j(F) = W_j[D + s] ∨ ⋁_{k = k_lo..s − 1} (W_j[D − s + 2k] ∧ U_j(F, k)),

   where `k_lo = 1` if `s = r ∧ F_0 > m − D` (by Lemma 5) and `k_lo = 0` otherwise (`V_j(∅) = W_j[D]`, `0` gates).
   This costs `2s` gates per `|F| = s ≥ 1` minus `2 C(D − 1, r)` omitted `k = 0` terms (`g_V` per server).
   Finally, `α'_j(F) = α_j(F) ∧ V_j(F)` costs `2R` gates. All created gates are pairwise distinct and reachable
   (`G_pred(m, D) == created == reachable`, verified across `(8, 4), (10, 4), (10, 6), (12, 4), (12, 6), (14, 8), (16, 6)`).

**Part II — Block masking, accumulation, and selection:**
Mask each of the `2R` blocks (`2wR` AND gates), XOR all `2R` masked blocks bitwise (`w(2R − 1)` XOR gates; total
`w(4R − 1)` gates), and select copy `c ∈ [w]` via a `w`-to-1 multiplexer tree (`3(w − 1)` gates).

---

## 5. No-Padding & ODC Verification

Every circuit is ODC-free under `rules.md` §5:
- `Preprocess_j`: backward-DCE Möbius transform over nonzero degree-`D` inputs; zero dead or constant gates.
- `Query`: verified `0` single-gate ODCs (`checkers/odc_scan.py`) across all small cases including complement `(10, 6)`.
- `Answer_j`: verified `0` single-gate ODCs (`checkers/odc_scan.py`) on both single-path `rank_dp` (`(6,4)..(12,10)`) and the complete multi-output prefix trie `build_answer_trie` (`(6, 4), (8, 4), (8, 6)`), and `created == reachable` across all 25 tested pairs up to `(45, 24)`.
- `Reconstruct`: verified `0` single-gate ODCs (`checkers/odc_scan.py`) across all valid `(S, z_tail)` executions at `(8, 4), (10, 4), (10, 6)`, and `formula == created == reachable` across all tested pairs.

---

## 6. Small-Case Verification (`costs.py`)

`python3 submission/costs.py <<< '{"mode": "small_case_test"}'` verifies:
1. Exhaustive `build_unrank` invariants (I1)–(I3) (including unconditional `msb_only` and single-shift contract) across all 15 `SMALL_CASES` (`(6, 3)` through `(16, 4)`), achieving `branches_covered: true` over all 21 `PARAMS` (both even and odd `D_u = min(D, m − D)`), plus complement `build_query(10, 6)`.
2. Exhaustive `rank_dp` bijection on `{|u| ≥ D − 1}`, unconditional `< N_store` on all `2^{m−1}` inputs, and `created == reachable` at `(8, 4), (10, 4), (10, 6)`.
3. Complete prefix-trie `build_answer_trie` exact gate-count equality (`actual == GA_trie(m, D)`) and functional correctness at `(8, 4), (10, 4), (10, 6)`.
4. Backward-DCE Möbius simulation confirming `Z_even(m, D)` at `(8, 4), (10, 4), (10, 6)` (including `D > m/2`).
5. Exact `G_pred(m, D) == created == reachable` and end-to-end PIR recovery from trimmed `|y| ≥ D` tables at `(8, 4), (10, 4), (10, 6)`.

---

## 7. Relation to Published Work and What Is New

- **Inherited ingredients (Published / Prior work):**
  - Homogeneous multilinear finite-difference two-server PIR over `F_2` with `w = 2^15` (4 KiB) block-packed records follows Beimel–Ishai–Malkin (2000), Woodruff–Yekhanin (2005), and the benchmark's finite-difference starter baseline.
  - Euler's homogeneous identity over `F_2` for even-degree half-storage (`S_1 = S_2 = w · 2^{m−1}`, `R = V(m − 1, D/2)`) and the whole-range `build_unrank` structural colex unranking circuit (Lemmas U1–U4) are shared with our earlier even-degree half-storage submission.
  - The `rules.md` §5.3 `direct_sum` conversion and reference routing circuits `D, E, M` are part of the benchmark specification.
- **New contributions in this submission:**
  1. **Weight-trimmed even-weight table `|y| ≥ D` extending beyond `D > m/2` (`4 ≤ D ≤ ⌊2(m − 1)/3⌋`):** Dropping all even-weight evaluations with `|y| < D` (where `f(y) ≡ 0^w`) shrinks per-server storage from `w · 2^{m−1}` to `w · T(m − 1, D − 1)` (a `2.3×–3.1×` storage cut for `D > m/2`), unlocking sub-linear finite-difference PIR inside tight storage budgets (`S ≤ 2n` and `S ≤ 4n`) where untrimmed half-storage (`S/n_0 ≥ 3.8`) cannot fit.
  2. **Unclamped lexicographic ranking bijection (Lemma 1) & 0-ODC bottom-up constant-adder DP (`build_rank_dp`):** Proves `rank_{m−1, D−1}(u) < N_store` unconditionally on all `2^{m−1}` inputs without clamping, and constructs an ODC-free bottom-up constant-adder DP circuit where every constant-adder input ranges surjectively over `[0, cap_1)`.
  3. **Exact prefix-trie sharing across all `R = V(m − 1, r)` server reads (`GA_trie(m, D)`):** Splits each DP layer `p` into a `u_p`-independent pre-branch subcircuit (shared across `V(p, r)` trie prefixes) and a `u_p`-dependent post-branch subcircuit (`V(p + 1, r)` nodes), reducing amortized server answer gates by `15×–20×` down to `4.9%–8.0%` of `w = 32768` with exact single-gate equality and `0` ODCs.
  4. **Zero-gate complement unranking for `D > m/2`:** Unranks `D_u = m − D` and absorbs complementation into `q_2 = z_tail ⊕ v_tail` and `Reconstruct`'s 2-input gates at `0` extra gates.
  5. **Closed-form ODC-free weight-validity masking in `Reconstruct` (`G_pred(m, D)`):** Proves the tail-threshold parity equivalence `|q^(j)| ≥ t ⟺ |q^(j)_tail| ≥ t − 1`, shares `2(r − 1)` gates between the threshold DP and subset intersection indicators `U_j(F, k)`, and proves Lemma 5 (`α_j(F) = 1 ⇒ |F ∩ supp(q^(j))| ≥ 1` whenever `|F| = r, F_0 > m − D`) to eliminate all dead terms and ODCs while achieving `formula == created == reachable`.
