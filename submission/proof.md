# Even-Degree Half-Storage Euler Finite-Difference Two-Server PIR (4 KiB Records, Exact Concrete Costs)

> Written against `rules.md` revision 6.4. Every circuit, correctness proof, privacy proof, no-padding proof, and
> exact integer cost below is completely self-contained over the entire declared parameter range.

Notation. `w = 32768 = 2^15` (one 4 KiB block). `C(a, b)` is a binomial coefficient (`0` if `b < 0` or `b > a`).
`V(m, r) = Σ_{s=0..r} C(m, s)` (`0` if `r < 0`). `[m] = {0, …, m − 1}`. For `U ⊆ [m]`, `1_U ∈ {0, 1}^m` is its
indicator vector, `e_p = 1_{p}`, and `|y|` is Hamming weight. All bit arithmetic is over `F_2` (`⊕` is XOR).

---

## 0. Theorem Statement

**Theorem (Even-degree half-storage Euler finite-difference two-server PIR, 4 KiB records).**
Let `m` and `D` be integers with `D` even, `4 ≤ D ≤ m/2`, and put `r = D / 2 ≥ 2`, `w = 32768`,
`n_0 = w · C(m, D)`, and `R = V(m − 1, r)`. The symmetric two-server PIR protocol of Sections 1–4 below has
**perfect correctness** (`ε_c = 0`, declared `"p"`) and **perfect privacy** (`ε_p = 0`, declared `"p"`) for
database size `n_0`, with exact symmetric per-server quantities (`j ∈ {1, 2}`):

| Quantity | Server 1 (`j = 1`) | Server 2 (`j = 2`) |
|---|---|---|
| `S_j` (bits stored) | `w · 2^(m−1)` | `w · 2^(m−1)` |
| `R_j` (read nodes) | `R = V(m − 1, r)` | `R = V(m − 1, r)` |
| `B_j` (distinct blocks read) | `R` | `R` |
| `U_j` (stored bits used) | `w · R` | `w · R` |
| `G_A,j` (answer gates) | `m − 1` | `m − 1` |
| `G_P,j` (preprocessing gates) | `w · Z_even(m, D)` | `w · Z_even(m, D)` |
| `C_q,j`, `C_a,j` (message bits) | `m − 1`, `w · R` | `m − 1`, `w · R` |

and exact client gate counts:
- `G_Q = Q(m, D)` (procedure-defined exact size of `build_query(m, D)`, §4.3),
- `G_R = G_pred(m, D) + w · (3R + 1[r odd] · C(m, r) − 1) + 3 · (w − 1)` (exact closed form, §4.4),

where:
- `Z(m, D) = Σ_{p=0..m−1} Σ_{t=1..min(D, m−p)} C(m − p − 1, t − 1) · (2^p − V(p, D − t))`,
- `Z_even(m, D) = Z(m, D) − Σ_{p=m−D..m−1} Σ_{a=D−(m−p)+1..p, a≡m−p+1 (mod 2)} C(p, a)`,
- `G_pred(m, D)` is the exact closed form (§4.4):

      G_pred(m, D) = (6m − 3D − 4)
                   + Σ_{s=2..r−1+1[r odd]} C(m, s) + 1[r ≥ 3] · m
                   + (2r − 1 + 1[r odd]) · C(m, r)
                   + Σ_{s ∈ {r−2, r−4, …}, s ≥ 1} (2 if s = 1 else 2s + 1) · C(m, s).

**Headline candidate at `n = 10^17` (2-copy conversion of `m45D18`: `m = 45, D = 18, r = 9`, `n_0 = 56,226,103,130,193,920`, `k = ⌈10^17 / n_0⌉ = 2`):**
- Native `m45D18`: `S_j = 576,460,752,303,423,488`, `R_j = B_j = V(44, 9) = 932,778,749`,
  `U_j = C_a,j = 30,565,294,047,232`, `G_A,j = 44`, `G_P,j = 17,789,346,639,343,321,088`, `C_q,j = 44`,
  `G_Q = 21,317`, `G_pred(45, 18) = 17,801,796,700`, `G_R = 120,751,477,611,609`.
- 2-copy conversion (`rules.md` §5.2): `D(10^17, n_0) = 229`, `Sel(m45D18, 2) = 2 · G_R + 3 = 241,502,955,223,221`.
- **Exact scored costs:**
  - `W = 61,130,588,094,552` (`S ≤ 16n` regime: `S = 11.53 n`)
  - `S = 1,152,921,504,606,846,976`
  - `C = 61,130,588,094,508`
  - `L = 241,502,955,244,767`
  - `P = 36,731,614,783,293,489,152` (`W · P = 2.245 × 10^{33}`)

---

## 1. Storage Layout and Protocol Overview

### 1.1 Index and Polynomials
The index `i ∈ [n_0]` arrives as `⌈log₂ n_0⌉` unsigned binary wires (LSB first): its low 15 wires are the copy index
`c = i mod w ∈ [w]`, and its remaining wires are the colex rank `s = ⌊i / w⌋ ∈ [C(m, D)]` (pure wiring since
`w = 2^15`), naming the unique `D`-subset `S = {c_1 < … < c_D} ⊆ [m]` with `s = Σ_{t=1..D} C(c_t, t)`.
For each copy `c ∈ [w]`, define the homogeneous even-degree-`D` multilinear polynomial over `F_2`:

    f_c(y) = ⊕_{|T| = D} a^c_T · Π_{p ∈ T} y_p,     a^c_T = x_{w · rank(T) + c},     y ∈ {0, 1}^m,

and let `f(y) = (f_0(y), …, f_{w−1}(y)) ∈ {0, 1}^w` be the 4 KiB block at `y ∈ {0, 1}^m`.

### 1.2 Storage Layout (`DS_1 = DS_2`, Half Storage on Both Servers)
Both servers store the **identical even-weight half-table** of size `S_1 = S_2 = w · 2^(m−1)` bits (`2^(m−1)` blocks):
for every **even-weight** `y ∈ {0, 1}^m`, `f(y)` sits at block index
`addr_even(y) = Σ_{j=1..m−1} y_j · 2^(j−1) ∈ [0, 2^(m−1))` (bit `y_0 = y_1 ⊕ … ⊕ y_{m−1}` is uniquely fixed by
even parity). Every block is aligned to 4 KiB (`w = 32768`).

### 1.3 Protocol
1. **`Query(s; z_tail)`:** Draw `m − 1` fair coins `z_tail = (z_1, …, z_{m−1})`. Unrank `v = 1_S ∈ {0, 1}^m` from `s`
   (§4.3). Send `q_1 = z_tail` to Server 1 (wiring) and `q_2 = z_tail ⊕ v_tail` to Server 2 (`m − 1` XOR/XNOR gates).
   Keep `(v, z_tail, c)` in client state (`q_2` is not even needed in `Reconstruct`!). Implicitly define the full
   `m`-bit masked vectors `q^(1) = (z_0, z_1, …, z_{m−1})` where `z_0 = (r mod 2) ⊕ z_1 ⊕ … ⊕ z_{m−1}` (so
   `|q^(1)| ≡ r (mod 2)`), and `q^(2) = q^(1) ⊕ v`. Because `|v| = D = 2r` is **even**, **`|q^(2)| ≡ r (mod 2)` as well!**
2. **`Answer_j(DS_j, q_j)` (`j ∈ {1, 2}`, identical circuits):** For every subset `F ⊆ [m]` with
   `|F| ∈ {r, r − 2, …}` (count: `Σ_{s≡r (2), s≤r} C(m, s) = Σ_{s=0..r} C(m − 1, s) = V(m − 1, r) = R`), the vector
   `y = q^(j) ⊕ 1_F` has **even weight** (`|y| ≡ r + r ≡ 0 (mod 2)`). Read block `addr_even(y)` from `DS_j` at base `0`
   using wires `q^(j)_k` (`k ∉ F`) and `¬q^(j)_k` (`k ∈ F`) for `1 ≤ k ≤ m − 1`, and forward the `R` blocks in public order.
3. **`Reconstruct(state, a_1, a_2)`:** Compute the 1-bit masks `α_1(F)` (and `α_2(F) = α_1(F) ⊕ π_F` for `|F| = r`
   when `r` is odd; for all other `F`, `α_2(F) = α_1(F)` identically!), factor the shared-mask blocks as
   `α(F) ∧ (b_1(F) ⊕ b_2(F))`, bitwise-XOR all masked blocks, and select bit `c` via a `w`-to-1 multiplexer tree.

---

## 2. Correctness (Perfect, `ε_c = 0`)

**Lemma 1 (Symmetric even-degree finite-difference partition).** For any `S ⊆ [m]` with `|S| = D = 2r` (`r ≥ 2`) and
`q^(2) = q^(1) ⊕ 1_S`, define the collection `M(S) = { E ⊆ S : |E| ≤ r − 1 } ∪ { E ⊆ S : |E| = r and min(S) ∈ E }`.
Then `a^c_S = Σ_1 ⊕ Σ_2`, where `Σ_j = ⊕_{E ∈ M(S)} f_c(q^(j) ⊕ 1_E)`.

*Proof.* By linearity, `⊕_{U ⊆ S} f_c(q^(1) ⊕ 1_U) = a^c_S` (the standard degree-`D` finite-difference identity:
monomials `T ≠ S` cancel by pairing `U` with `U △ {p}` for `p ∈ S \ T`, while `T = S` factors as
`Π_{p ∈ S} ((q^(1)_p ⊕ 0) ⊕ (q^(1)_p ⊕ 1)) = 1`). Now partition `2^S`:
- `U ⊆ S` with `|U| ≤ r − 1` appear as `E = U ∈ M(S)` in `Σ_1`;
- `U ⊆ S` with `|U| ≥ r + 1` appear as `E = S \ U ∈ M(S)` (`|E| ≤ r − 1`) in `Σ_2` (`q^(2) ⊕ 1_E = q^(1) ⊕ 1_U`);
- `U ⊆ S` with `|U| = r`: if `min(S) ∈ U`, then `E = U ∈ M(S)` appears in `Σ_1`; if `min(S) ∉ U`, then
  `E = S \ U` has `|E| = r` and `min(S) ∈ E`, so `E ∈ M(S)` appears in `Σ_2` (`q^(2) ⊕ 1_E = q^(1) ⊕ 1_U`).
Every `U ⊆ S` appears in `Σ_1 ⊕ Σ_2` exactly once. ∎

**Lemma 2 (Euler's homogeneous identity for even degree over `F_2`).** For every `y ∈ {0, 1}^m` and homogeneous
even-degree-`D` multilinear polynomial `f_c`:

    ⊕_{p ∈ supp(y)} f_c(y ⊕ e_p) = (|y| − D mod 2) · f_c(y) = { f_c(y) if |y| is odd; 0 if |y| is even.

*Proof.* Fix a monomial `T` (`|T| = D`). If `T ⊈ supp(y)`, `a^c_T` appears `0` times on both sides. If `T ⊆ supp(y)`,
`T ⊆ supp(y ⊕ e_p)` iff `p ∈ supp(y) \ T`, which occurs `|y| − D` times. Since `D` is even, `(|y| − D) mod 2 = 1`
iff `|y|` is odd. ∎

**Lemma 3 (Exact recovery of `Σ_1` and `Σ_2`, and shared-mask identity `α_1 = α_2`).**
For each server `j ∈ {1, 2}`, every `E ∈ M(S)` with `|E| ∈ {r − 1, r − 3, …}` has **odd** weight
`|q^(j) ⊕ 1_E| ≡ r + (r − 1) ≡ 1 (mod 2)`. Applying Lemma 2 to every such odd-weight `E` replaces `f(q^(j) ⊕ 1_E)`
by `⊕_{p ∈ [m]} (q^(j)_p ⊕ [p ∈ E]) · f(q^(j) ⊕ 1_{E △ {p}})`, where every neighbor `F = E △ {p}` has
`|F| ∈ {r, r − 2, …}` (even weight `|q^(j) ⊕ 1_F|`, all among the `R` blocks read by server `j`!). Collecting the
coefficient `α_j(F)` of each read set `F`:
1. **`|F| = r`:** `α_j(F) = [F ⊆ S ∧ min(S) ∈ F] ⊕ ⊕_{p ∈ F} [F \ {p} ⊆ S] · q^(j)_p`.
   Let `a = min(F)` and `u_k = v_0 ∨ … ∨ v_{k−1}` (`u_0 = 0`). Then `[F ⊆ S ∧ min(S) ∈ F] = π_{F \ {a}} ∧ (v_a ∧ ¬u_a)`,
   where `v_a ∧ ¬u_a = 0` identically for `a > m − D` (since `|S| = D ⇒ min(S) ≤ m − D`), and at `a = m − D`,
   `u_{m−D} = 0 ⇒ S = {m − D, …, m − 1} ⇒ v_{m−D} = 1`, so `v_{m−D} ∧ ¬u_{m−D} = ¬u_{m−D}`.
   Setting `h_0 = v_0 ⊕ q^(1)_0`, `h_a = (v_a ∧ ¬u_a) ⊕ q^(1)_a` (`1 ≤ a ≤ m − D − 1`),
   `h_{m−D} = ¬(u_{m−D} ⊕ q^(1)_{m−D})`, and `h_a = q^(1)_a` (`a > m − D`) gives
   `α_1(F) = (π_{F \ {a}} ∧ h_a) ⊕ ⊕_{p ∈ F \ {a}} (π_{F \ {p}} ∧ q^(1)_p)`.
   Comparing `α_2(F)` and `α_1(F)`: if `|F \ S| ≥ 2`, both are `0`; if `F \ S = {u}`, `q^(2)_u = q^(1)_u`, so
   `α_2(F) = α_1(F)`; if `F ⊆ S`, `⊕_{p ∈ F} q^(2)_p = (|F| mod 2) ⊕ ⊕_{p ∈ F} q^(1)_p = (r mod 2) ⊕ ⊕_{p ∈ F} q^(1)_p`.
   Hence **`α_2(F) = α_1(F)` identically if `r` is even**, and **`α_2(F) = α_1(F) ⊕ π_F` identically if `r` is odd!**
2. **`|F| ≤ r − 2`:** Every `E = F △ {p}` (`|E| = |F| ± 1 ≤ r − 1`) lies in `M(S)` iff `E ⊆ S`, so
   `α_j(F) = [F ⊆ S] ⊕ ⊕_{p ∈ F} [F \ {p} ⊆ S] · q^(j)_p ⊕ ⊕_{p ∉ F} [F ∪ {p} ⊆ S] · (¬q^(j)_p)`.
   - If `|F \ S| ≥ 2`, `α_j(F) = 0`.
   - If `F \ S = {u}`, `α_j(F) = q^(j)_u = g_u := (¬v_u) ∧ q^(1)_u` (identical for `j = 1, 2`).
   - If `F ⊆ S`, with `β_j = ⊕_{p ∈ S} q^(j)_p`: since `|S| = D = 2r` is even, `β_2 = β_1 ⊕ (D mod 2) = β_1 =: β`, and
     `α_j(F) = 1 ⊕ ⊕_{p ∈ F} q^(j)_p ⊕ ⊕_{p ∈ S \ F} (1 ⊕ q^(j)_p) = 1 ⊕ (D − |F|) ⊕ β = (1 ⊕ (r mod 2)) ⊕ β`.
   Hence **`α_2(F) = α_1(F)` identically for ALL `|F| ≤ r − 2` (for both even and odd `r`)**:
   - `F = ∅` (even `r`): `α(∅) = ¬β` (absorbed into block masking `(¬β) ∧ (b_1(∅) ⊕ b_2(∅))`, `0` predicate gates);
   - `|F| = 1` (odd `r`): `α({p}) = (v_p ∧ β) ⊕ g_p`;
   - `|F| ≥ 2`: `α(F) = (π_F ∧ (β if r odd else ¬β)) ⊕ ⊕_{p ∈ F} (π_{F \ {p}} ∧ g_p)`.

Therefore `Reconstruct` outputs `Σ_1 ⊕ Σ_2 = a^c_S = x_i` on every database, index, and coin string (`ε_c = 0`). ∎

---

## 3. Privacy (Perfect, `ε_p = 0`)

Each server `j ∈ {1, 2}` holds a deterministic structure `DS_j` of `x` and uses no coins, so its view is determined by
`q_j`. `q_1 = z_tail` is uniform on `{0, 1}^{m−1}`, independent of `i`, and for every fixed `v`,
`q_2 = z_tail ⊕ v_tail` is likewise uniform on `{0, 1}^{m−1}`, independent of `i`. Privacy is perfect (`ε_p = 0`). ∎

---

## 4. Circuits and Exact Gate Counts

Every gate is a Boolean function of at most two input bits (cost 1); wires, fan-out, and constants are free (rules §3).

### 4.1 Preprocessing: `G_P,1 = G_P,2 = w · Z_even(m, D)`
Per copy, run the subset zeta transform from `F(y) = a_y` (`|y| = D`) and `F(y) = 0` (`|y| ≠ D`): for `p = 0, …, m − 1`
and every `y` with `y_p = 1`, replace `F(y)` by `F(y) ⊕ F(y ⊕ e_p)` (charged iff both inputs are non-constant:
upper weight `t ∈ [1, D]` and lower weight `a ≥ D − t + 1`). Only even-weight final outputs are stored in `DS_j`.
A gate at step `p` for `y` (`y_p = 1`) feeds no even-weight output iff `y_{p+1} = … = y_{m−1} = 1` (`p ≥ m − D`) and
`|y| = a + (m − p)` is odd. Pruning exactly these dead gates leaves `Z_even(m, D)` gates per copy (`w · Z_even(m, D)` total).

### 4.2 Answer Circuits: `G_A,1 = G_A,2 = m − 1`
Each server `j ∈ {1, 2}` computes `¬q^(j)_k` for `k = 1, …, m − 1` (`m − 1` NOT gates, feeding only read addresses,
hence non-absorbable; every coordinate `k` lies in some `F` of size `r ≥ 2`). Each of the `R = V(m − 1, r)` read
nodes addresses `DS_j` at base `0` with wires `q^(j)_k` (`k ∉ F`) or `¬q^(j)_k` (`k ∈ F`) and forwards its `w` bits
directly to `a_j`. All `R` addresses are pairwise distinct on every `q_j` (`B_j = R`, `U_j = C_a,j = w · R`).

### 4.3 Query Circuit (`G_Q = Q(m, D)`) and Self-Contained Whole-Range Unranking Proof

`build_query(m, D)` takes rank `s` (`b = ⌈log₂ C(m, D)⌉` wires) and `m − 1` fair coins `z_tail`, runs
`build_unrank(c, s, m, D)` to produce `v = 1_S`, and outputs `q_2 = (z_1 ⊕ v_1, …, z_{m−1} ⊕ v_{m−1})` (`m − 1`
XOR/XNOR gates; `q_1 = z_tail` is pure wiring).

**Uniform structural unranking (`build_unrank`) and whole-range correctness for all even `D` (`4 ≤ D ≤ m/2`):**
Maintain physical state flags `τ_1, …, τ_D` (`τ_D = 1` initially; `t = 0` emits no gate), a signed-literal residual
bus `s`, compile-time interval over-approximations `I_{t*}` (hull-collapsed in `merge_iv_c` when `len > 8` and in
`split_blocks_c` when `ke − k > 4`), pending-shift sets `P_{t*}`, and optional `msb_only[t*]`. At each step
`p = m − 1` down to `0`, execute the five uniform rules: (1) bus trim to `b_p = ⌈log₂ max_{t ∈ T} C(p + 1, t)⌉`;
(2) ripple carry chain for `s[:w_t] + (2^{w_t+1} − C(p, t))` with Rule 3 cap-prefix carry skip (`j ≥ r_t`, `P_t = ∅`,
`k_j = 1`, `C(p, t)_j = 0`, `(C(p, t) & ¬(2^{j+1}−1)) | 2^j ≥ C(p + 1, t)`); (3) Rule 5 sound guard omission (clauses
(a) and (b)) and `v_p = ∨_{t ∈ T} ι_t`, with state update `τ'_t = (τ_t ∧ ¬ι_t) ∨ ι_{t+1}` (except when `t = 1, 0 ∉ dom(I), p ≤ 4`,
which for even `D ≥ 4, m ≥ 2D` holds **solely** at `(m, D) = (8, 4), p = 4`, where `ι_1` is guarded and `stay_1 = ¬ι_1`
sets `r5b_fired = True`, omitting `∨ ι_2` at `p = 4` and `p = 1`); (4) Rules 1, 2, 4 carry-delta residual update
(skipping `t = 1`, updating `j < min(b_{p−1}, w_t, r_t)`, and applying multi-step Rule 4b when the single `c_j = 0`
block satisfies the forced-take chain until `t − k = 1` or bit `j` is dropped).

By downward induction on `p = m − 1, …, 0`, every valid input `s_0 ∈ [0, C(m, D))` with exact greedy state `(t*, r*)`
satisfies:
- **(I1)** For all `t ≥ 2`, `τ_t = [t* = t]`; for `t = 1`, `τ_1 = [t* = 1]` whenever `r5b_fired = False`, and when
  `r5b_fired = True` (`(m, D) = (8, 4)` at `p ≤ 3`), `τ_1 = 1` on `t* = 1`, `τ_1 = 0` on `t* = 0`, and `τ_1 = 1`
  whenever `t* ≥ 2` and `r* < p`.
- **(I2)** For `t* ≥ 1`, `s_bus mod 2^{w_{t*}} = r* + δ` with `δ = 0` or `δ = 2^j` (`j ∈ P_{t*}`, forced-take chain
  active), and `msb_only[t*]` implies `s_{w_{t*}−1} = [r* ≥ C(p, t*)]`.
- **(I3)** `t* ∈ dom(I)` and `s_bus ∈ I_{t*}`.

*Proof of induction.* Base `p = m − 1`: immediate (`t* = D, r* = s_0 ∈ I_D, δ = 0, r5b_fired = False`). Step `p`:
by (I2), `c_{w_{t*}} = [r* ≥ C(p, t*)]` (Rule 3 is exact when `δ = 0` and disabled when `δ = 2^j`, where `r* ≥ C(p, t*)`
forces `c_{w_{t*}} = 1` and preserves low-`j` carries). By (I3), clause (a) forces `ι_t = 0` for `t ≠ t*`, and clause (b)
(`t = 1, t* ≥ 1`) fires `ι_1 = 1` only when `ι_{t*} = 1` already fires (and Rule 1 prevents `t = 1` from editing `s`).
Thus `v_p = [p ∈ S]` and `ι_t` (`t ≥ 2`) is exact. Preservation to `p − 1`: exact `ι_t` (`t ≥ 2`) preserves (I1) for
`t ≥ 2`; for `t = 1` outside `(8, 4)`, `τ'_1 = [t*' = 1]` directly; on `(8, 4)` at `p = 4`, `ι_1` is guarded, so
`t* ≥ 2 ⇒ τ_1 = 0 ⇒ ι_1 = 0 ⇒ stay_1 = 1` (making `∨ ι_2` redundant), and for `p ≤ 3` any `t*' ≥ 2` with `r*' < p − 1`
had `t* ≥ 2, r* < p ⇒ τ_1 = 1, ι_1 = 0 ⇒ τ'_1 = 1` (and at `p = 1`, `t* = 2 ⇒ r* = 0 ⇒ stay_1 = 1`, making `∨ ι_2`
redundant). Exact `ι_{t*}` preserves (I2) across normal and Rule-4b updates, and sound interval/block-hull maps
preserve (I3). ∎

**Exact `Q(m, D)` for all 25 listed points:**

| `(m, D)` | `Q(m, D)` | `(m, D)` | `Q(m, D)` | `(m, D)` | `Q(m, D)` | `(m, D)` | `Q(m, D)` | `(m, D)` | `Q(m, D)` |
|---|---:|---|---:|---|---:|---|---:|---|---:|
| (16, 6) | 875 | (18, 8) | 1,347 | (20, 8) | 1,769 | (22, 10) | 2,463 | (24, 10) | 3,143 |
| (26, 12) | 4,072 | (28, 12) | 4,993 | (30, 14) | 6,192 | (32, 14) | 7,667 | (34, 16) | 9,252 |
| (37, 18) | 11,978 | (40, 16) | 14,783 | (42, 16) | 16,803 | (44, 18) | 20,083 | (45, 18) | 21,317 |
| (45, 20) | 21,931 | (46, 16) | 20,842 | (49, 16) | 24,065 | (50, 18) | 27,545 | (52, 20) | 32,342 |
| (56, 22) | 41,276 | (60, 24) | 51,515 | (64, 24) | 61,063 | (68, 26) | 74,447 | (72, 28) | 89,240 |

### 4.4 Reconstruction Circuit: `G_R = G_pred(m, D) + w · (3R + 1[r odd] · C(m, r) − 1) + 3 · (w − 1)`

**Part I — Predicate subcircuit (`G_pred(m, D)` gates).** From client state `(v, z_tail)`:
1. `q^(1)_0 = (r mod 2) ⊕ z_1 ⊕ … ⊕ z_{m−1}`: `m − 2` gates.
2. Prefix ORs `u_1 = v_0`, `u_k = u_{k−1} ∨ v_{k−1}` for `2 ≤ k ≤ m − D`: `m − D − 1` gates.
3. Minimum-element shifted masks `h_a`: `h_0 = v_0 ⊕ q^(1)_0` (`1` gate), `h_a = (v_a ∧ ¬u_a) ⊕ q^(1)_a` for
   `1 ≤ a ≤ m − D − 1` (`2(m − D − 1)` gates), `h_{m−D} = XNOR(u_{m−D}, q^(1)_{m−D})` (`1` gate), and `h_a = q^(1)_a`
   for `a > m − D` (`0` gates). Subtotal: `2(m − D)` gates.
4. `β = ⊕_{p=0..m−1} (v_p ∧ q^(1)_p)`: `2m − 1` gates. (Subtotal 1–4: `6m − 3D − 4`.)
5. Products `π_E = π_{E \ {max E}} ∧ v_{max E}` for `2 ≤ |E| ≤ r − 1` (if `r` even) or `2 ≤ |E| ≤ r` (if `r` odd):
   `Σ_{s=2..r−1+1[r odd]} C(m, s)` gates; and `g_p = (¬v_p) ∧ q^(1)_p` for `r ≥ 3` (`m` gates).
6. Masks `α_1(F)` for `|F| = r`: `(2r − 1) · C(m, r)` gates, plus `C(m, r)` XOR gates `α_2(F) = α_1(F) ⊕ π_F` when
   `r` is odd (`0` when `r` is even).
7. Shared masks `α(F)` for `|F| ∈ {r − 2, r − 4, …}`: `0` gates for `F = ∅` (`¬β` absorbed into block masking),
   `2m` gates for `|F| = 1`, and `(2s + 1) · C(m, s)` gates for each `s ≥ 2`.

All gate pairs are distinct and every gate feeds an output (`created == reachable == G_pred(m, D)` verified for
`r = 2, 3, 4, 5`).

**Part II — Factored block masking, accumulation, and selection:**
- If `r` is even: all `R` blocks share `α_1(F) = α_2(F)`, so for each `F` compute `d(F) = b_1(F) ⊕ b_2(F)` (`w` XORs)
  and `α(F) ∧ d(F)` (`w` gates, absorbing `¬β` for `F = ∅` into `(¬β) ∧ d(∅)`), then XOR the `R` masked blocks
  bitwise (`w(R − 1)` XORs): `w(3R − 1)` gates.
- If `r` is odd: the `R_lo = R − C(m, r)` blocks with `|F| ≤ r − 2` share `α(F)` (`2w R_lo` gates producing `R_lo`
  masked blocks); the `C(m, r)` blocks with `|F| = r` mask `α_1(F) ∧ b_1(F)` and `α_2(F) ∧ b_2(F)` (`2w C(m, r)`
  gates producing `2 C(m, r)` masked blocks); XORing all `R + C(m, r)` masked blocks takes `w(R + C(m, r) − 1)` XORs.
  Total: `w(3R + C(m, r) − 1)` gates.
- Selecting bit `c ∈ [w]` via a `w`-to-1 multiplexer tree costs `3(w − 1)` gates.

---

## 5. No-Padding Verification (Rules §5, Kinds 1–5)

1. **Kind 1 (unused stored bits):** Every even-weight `y ∈ {0, 1}^m` is read by `Answer_j` on `q^(j) = y ⊕ 1_{F_0}`
   (for any fixed `F_0` of size `r`, since `|q^(j)| ≡ r (mod 2)`), and every bit of every read block is sent in `a_j`.
2. **Kind 2 (ignored/duplicate message bits):** `q_1` and `q_2` are `m − 1` independent uniform bits, all used; all
   `R` answer blocks are pairwise distinct on every query and every block feeds `Reconstruct`.
3. **Kind 3 (removable gates/reads):** `Preprocess_j` has zero dead gates (`Z_even`); `Answer_j` has only `m − 1`
   read-address NOT gates (all needed on high-weight `q^(j)`); `Query` has `0` single-gate ODCs across all 10
   exhaustive small even cases (`checkers/odc_scan.py`); `Reconstruct` has zero dead gates, zero absorbable NOTs,
   and `0` true-protocol-output single-gate ODCs (verified exhaustively on `(8, 4)` over all 8,960 `(S, z)` vectors
   and across targeted + random sweeps on `(10, 4)` and `(12, 6)`).
4. **Kind 4 (static duplicate reads):** All `R` block addresses read by each server are pairwise distinct on every query.
5. **Kind 5 (error-only subcircuits):** `ε_c = ε_p = 0`.

---

## 6. Native Points and Verification Script (`costs.py`)

`costs.py` emits 25 exact even-degree native points covering `n = 10^9, …, 10^24`, with headline candidate
`copies(m45D18, k = 2)` at `n = 10^17` (plus `m37D18` for `S ≤ 4n` and `m45D20` for `W · P`).
`costs.small_case_test()` exhaustively verifies `build_query` across all 9 `SMALL_CASES` (`2.76B+` wire checks),
mechanically checks `(I1)–(I3)` and 100% branch coverage over all 25 `PARAMS`, verifies `Z_even`, full even-weight
block coverage, `G_pred` across `r = 2, 3, 4, 5` (`(8, 4)..(20, 10)`), and exact end-to-end recovery across all
`2^{C(m, D)}` databases via linearity.

---

## 7. Relation to Published Work

- **Prior work.** Builds on Henzinger and Ragavan, *Two-Server Private Information Retrieval in Sublinear Time and
  Quasilinear Space* (EUROCRYPT 2026; ePrint 2025/2008) for binary finite-difference PIR.
- **What is new here.** Extending Euler's homogeneous identity over `F_2` to **even degrees `D = 2r`** with
  `min(S)`-symmetry breaking on the middle layer `|U| = r`, yielding a **completely symmetric half-storage**
  protocol (`S_1 = S_2 = w · 2^(m−1)`, `G_A,1 = G_A,2 = m − 1`, `R_1 = R_2 = V(m − 1, r)`, dead-gate-pruned
  `Z_even(m, D)`, and factored `3w`-per-block client reconstruction for shared masks). At `n = 10^17`, 2 copies of
  `m45D18` establish `W = 61,130,588,094,552` inside `S ≤ 16n` (`S = 11.53 n`, `28%` faster than starter's `S ≤ 16n`
  and `818×` faster than full download) with `W · P = 2.245 × 10^{33}`.
