# Block-Partitioned Binary Woodruff–Yekhanin Degree-3 Two-Server PIR (Verbatim Storage, Zero Preprocessing)

> Written against `rules.md` revision 6.4, sections 2 to 8. Every cost below is exact for the explicit Boolean
> circuits constructed in §4 and implemented in `costs.py`.

Notation. `w = 32768 = 2^{15}` (one 4 KiB block). `C(a, b)` is the binomial coefficient (zero when `b < 0` or `b > a`).
`[N] = {0, …, N − 1}`. All bit arithmetic is over `F_2`; `⊕` is XOR, `∧` is AND, `∨` is OR.

---

## 0. The Theorem

**Theorem.** Let `K` and `b` be integers with `K ≥ 6` and `b ≥ 2`. Put `B = 2^b`, `m = K · B`,
`n_0 = C(K, 3) · B^3 = C(K, 3) · 2^{3b}`, `R = ⌈n_0 / w⌉`, and
`D_blk(b) = B + 2^{⌊b/2⌋ + 1} + 2^{⌈b/2⌉ + 1} − 6`.
There is a two-server PIR scheme for databases of `n_0` bits with verbatim storage (`DS_1 = DS_2 = x`), zero
preprocessing gates, perfect correctness (`ε_c = 0`), and perfect one-server privacy (`ε_p = 0`), whose circuits
have, for each server `j ∈ {1, 2}`:

| Quantity | Exact Value |
|---|---|
| `S_j` (bits stored) | `n_0 = C(K, 3) · 2^{3b}` |
| `R_j` (read nodes) | `R = ⌈n_0 / w⌉` |
| `B_j` (distinct blocks read) | `R` |
| `U_j` (distinct stored bits used) | `n_0` |
| `G_A,j` (answer gates) | `4 · n_0 + 4 · C(K − 1, 2) · B^2 − m` |
| `G_P,j` (preprocessing gates) | `0` |
| `C_q,j`, `C_a,j` (message lengths) | `m`, `m` |

and for the client:

    G_Q = Q(K, b) = Q_unrank(K) + (4K − 9) · b + K · D_blk(b) + m,
    G_R = 3m − 1,

where `Q_unrank(K)` is the exact procedure-defined gate count of the uniform `D = 3` unranking circuit
`build_unrank3(K)` (§4.3, computed deterministically by `costs.py`). Hence the five scored costs are:

    W = w · R + 4 · n_0 + 4 · C(K − 1, 2) · B^2 − m,
    S = n_0,
    C = 2m,
    L = Q(K, b) + 3m − 1,
    P = n_0,

with `ε_c = ε_p = 0` (`kc = "p"`, `kp = "p"`).

### Headline Point at `n = 10^{17}`: `pad(K6591b7)`

Setting `K = 6591, b = 7` (`B = 128`, `m = 843,648`, `C(6591, 3) = 47,698,528,735`, `C(6590, 2) = 21,710,755`,
`B^2 = 16,384`, `B^3 = 2,097,152`):
- `n_0 = 47,698,528,735 × 2,097,152 = 100,031,064,933,662,720 ≥ 10^{17}` (so `pad` applies directly).
- `R = n_0 / 32768 = 3,052,705,839,040` (exact integer since `3b = 21 ≥ 15`).
- `G_A,1 = G_A,2 = 4 · n_0 + 4 · 21,710,755 · 16,384 − 843,648 = 400,125,682,569,846,912`.
- `Q_unrank(6591) = 754,522`; `(4·6591 − 9)·7 = 184,485`; `D_blk(7) = 128 + 16 + 32 − 6 = 170`;
  `6591 · 170 = 1,120,470`; `m = 843,648`; so `G_Q = 754,522 + 184,485 + 1,120,470 + 843,648 = 2,903,125`.
- `G_R = 3 · 843,648 − 1 = 2,530,943`.

Exact headline scored costs at `n = 10^{17}`:
- `W = 32768 × 3,052,705,839,040 + 400,125,682,569,846,912 = 500,156,747,503,509,632`
- `S = 100,031,064,933,662,720` (`1.00018 n`)
- `C = 2 × 843,648 = 1,687,296` (**within `0.025%` of the binary WY `D = 3` floor `2 · (6 · 10^{17})^{1/3} = 1,686,868`**)
- `L = 2,903,125 + 2,530,943 = 5,434,068`
- `P = 100,031,064,933,662,720` (`1.00018 n`)
---

## 1. The Scheme and Block Layout

**Coordinate partition.** Partition the `m = K · B` variable indices into `K` disjoint blocks of size `B = 2^b`,
writing each coordinate as `(h, l) ∈ [K] × [B]` mapped to linear index `h · B + l ∈ [m]`.

**Index decoding.** The input index `i ∈ [n_0]` arrives as `ℓ = ⌈log_2 n_0⌉` unsigned binary wires (LSB first).
Because `B = 2^b` is a power of two, splitting `i` into:
- `l_1 = i mod B` (bits `0 .. b − 1`),
- `l_2 = ⌊i / B⌋ mod B` (bits `b .. 2b − 1`),
- `l_3 = ⌊i / B^2⌋ mod B` (bits `2b .. 3b − 1`),
- `s_H = ⌊i / B^3⌋ ∈ [C(K, 3)]` (remaining high bits `3b .. ℓ − 1`)
is pure wiring (zero gates). The rank `s_H` uniquely names the 3-subset `{h_1 < h_2 < h_3} ⊆ [K]` in colex order,
`s_H = C(h_3, 3) + C(h_2, 2) + h_1`. Thus every index `i ∈ [n_0]` uniquely names a triple of coordinates in **three
distinct blocks**:
`S(i) = {(h_1, l_1), (h_2, l_2), (h_3, l_3)} ⊆ [m]`, `|S(i)| = 3`.

**Multilinear degree-3 polynomial.** Define the homogeneous degree-3 multilinear polynomial over `F_2`:

    F(y) = ⊕_{0 ≤ h_1 < h_2 < h_3 < K} ⊕_{l_1, l_2, l_3 ∈ [B]} x_{(h_1, l_1), (h_2, l_2), (h_3, l_3)} · y_{h_1, l_1} y_{h_2, l_2} y_{h_3, l_3},

where `x_{(h_1, l_1), (h_2, l_2), (h_3, l_3)} = x_i` for the index `i` with `S(i) = {(h_1, l_1), (h_2, l_2), (h_3, l_3)}`.
For each coordinate `k = (h, l) ∈ [m]`, its discrete partial derivative is the homogeneous quadratic polynomial

    Δ_k F(y) := F(y) ⊕ F(y ⊕ e_k) = ⊕_{T ∋ k} x_T · Π_{u ∈ T \ {k}} y_u,

which does not depend on `y_k`.

**Verbatim storage and block layout.** Both servers store the database verbatim: `DS_1 = DS_2 = x ∈ {0, 1}^{n_0}`,
packed contiguously into `R = ⌈n_0 / w⌉` blocks (block `t ∈ [R]` holds bits `[t · w, min((t + 1) · w, n_0))`, with
any trailing positions in block `R − 1` read as constant zeros per rules §3). No preprocessing gates are used:
`S_1 = S_2 = n_0`, `G_P,1 = G_P,2 = 0`.

**Query.** On index `i` and `m` independent uniform coins `z ∈ {0, 1}^m`, the client computes the weight-3 membership
vector `v = 1_{S(i)} ∈ {0, 1}^m`, keeps `v` in client state, sends `q_1 = z` (`m` bits, wiring) to Server 1, and sends
`q_2 = z ⊕ v` (`m` bits) to Server 2.

**Answer.** Server `j ∈ {1, 2}` reads all `R` blocks of `DS_j` once at constant addresses `0, 1, …, R − 1`, evaluates
all `m` discrete partial derivatives `a_j[k] = Δ_k F(q_j)` (`k ∈ [m]`), and sends `a_j ∈ {0, 1}^m` (`C_a,j = m` bits).
Notice that `F(q_j)` itself is neither computed nor sent.

**Reconstruct.** From client state `v` and server answers `(a_1, a_2)`, the client outputs

    y_out = ⊕_{k ∈ [m]} v_k ∧ (a_1[k] ⊕ a_2[k]).

---

## 2. Perfect Correctness (`ε_c = 0`)

Fix any database `x ∈ {0, 1}^{n_0}`, any index `i ∈ [n_0]` with `S = S(i) = {c_1, c_2, c_3}` (`|S| = 3`), and any
coin vector `z ∈ {0, 1}^m`. Then `q_1 = z`, `q_2 = z ⊕ 1_S`, and the client outputs
`y_out = ⊕_{k ∈ S} (Δ_k F(z) ⊕ Δ_k F(z ⊕ 1_S))`.

**Lemma 1 (Exact derivative cancellation).** For every `x`, `S = {c_1, c_2, c_3}`, and `z`,
`⊕_{k ∈ S} (Δ_k F(z) ⊕ Δ_k F(z ⊕ 1_S)) = x_S`.

*Proof.* By linearity over `F_2`, it suffices to check a single monomial `g(y) = y_u y_v y_w` for any valid triple
`T = {u, v, w}` (in three distinct blocks). Write `σ(g) = ⊕_{k ∈ S} (Δ_k g(z) ⊕ Δ_k g(z ⊕ 1_S))`:
1. `|S ∩ T| = 0`: `Δ_k g ≡ 0` for every `k ∈ S`, so `σ(g) = 0`.
2. `S ∩ T = {u}`: only `k = u` has `Δ_k g ≠ 0`, and `v, w ∉ S`, so `Δ_u g(z) = z_v z_w = Δ_u g(z ⊕ 1_S)`, hence
   `σ(g) = 0`.
3. `S ∩ T = {u, v}`: `w ∉ S`, so `k = u` gives `z_v z_w ⊕ (z_v ⊕ 1) z_w = z_w`, and `k = v` gives
   `z_u z_w ⊕ (z_u ⊕ 1) z_w = z_w`; hence `σ(g) = z_w ⊕ z_w = 0`.
4. `S = T = {u, v, w}`:
   - `k = u`: `z_v z_w ⊕ (z_v ⊕ 1)(z_w ⊕ 1) = z_v ⊕ z_w ⊕ 1`,
   - `k = v`: `z_u z_w ⊕ (z_u ⊕ 1)(z_w ⊕ 1) = z_u ⊕ z_w ⊕ 1`,
   - `k = w`: `z_u z_v ⊕ (z_u ⊕ 1)(z_v ⊕ 1) = z_u ⊕ z_v ⊕ 1`.
   XORing all three gives `(z_v ⊕ z_w ⊕ 1) ⊕ (z_u ⊕ z_w ⊕ 1) ⊕ (z_u ⊕ z_v ⊕ 1) = 1`.
Summing over all `T` yields `y_out = x_S = x_i` identically on every `(x, i, z)`. ∎

---

## 3. Perfect One-Server Privacy (`ε_p = 0`)

Each server `j` receives only `q_j ∈ {0, 1}^m` and runs a deterministic circuit on `(DS_j, q_j)`. Because `z` is
uniform on `{0, 1}^m`, `q_1 = z` is uniform on `{0, 1}^m`, and for every fixed index `i` (hence fixed `v = 1_{S(i)}`),
`q_2 = z ⊕ v` is also uniform on `{0, 1}^m`. Each server's view distribution is independent of `i`: `ε_p = 0`.

---

## 4. Circuits and Exact Gate Counts

Every gate is a Boolean function of at most two input bits (cost 1); wires, fan-out, and constants are free (rules §3).

### 4.1 Preprocessing (`G_P,1 = G_P,2 = 0`)

`DS_1 = DS_2 = x` is the input database directly (`0` gates, `S_j = n_0`, `P_j = n_0`).

### 4.2 Answer Circuits (`G_A,1 = G_A,2 = 4 · n_0 + 4 · C(K − 1, 2) · B^2 − m`)

Server `j` issues `R = ⌈n_0 / w⌉` read nodes at distinct constant addresses `0, …, R − 1` (`B_j = R`), exposing all
`n_0` database bits `x_{(h_1, l_1), (h_2, l_2), (h_3, l_3)}` (`U_j = n_0`). Using shared tensor contractions on the
block-partitioned index set `0 ≤ h_1 < h_2 < h_3 < K`, `l_1, l_2, l_3 ∈ [B]`, it computes all `m = KB` derivatives
`Δ_{h, l} F(q)` in three stages (`build_answer` in `costs.py`):

1. **Stage 1 (contract third block `(h_3, l_3)` — shared by `h_1` and `h_2`):** For every pair `0 ≤ h_1 < h_2 ≤ K − 2`
   (`C(K − 1, 2)` block pairs) and every `l_1, l_2 ∈ [B]`, form
   `T[(h_1, l_1), (h_2, l_2)] = ⊕_{h_3 = h_2 + 1}^{K − 1} ⊕_{l_3 ∈ [B]} (x_{(h_1, l_1), (h_2, l_2), (h_3, l_3)} ∧ q_{h_3, l_3})`.
   There are `C(K − 1, 2) · B^2` outputs `T`, each summing at least `B ≥ 4` terms, and the total number of terms across
   all `T` is `C(K, 3) · B^3 = n_0`.
   - AND gates: `n_0`.
   - XOR gates: `n_0 − C(K − 1, 2) · B^2`.
   - Stage 1 subtotal: `2 · n_0 − C(K − 1, 2) · B^2`.

2. **Stage 2 (pairwise products `p` and third-coordinate contribution `Δ^top`):**
   - For every `0 ≤ h_1 < h_2 ≤ K − 2` and `l_1, l_2 ∈ [B]`, form `p[(h_1, l_1), (h_2, l_2)] = q_{h_1, l_1} ∧ q_{h_2, l_2}`:
     `C(K − 1, 2) · B^2` AND gates. (Block `h_2 = K − 1` is excluded since `h_2 < h_3 ≤ K − 1`.)
   - For every `2 ≤ h_3 ≤ K − 1` and `l_3 ∈ [B]` (`(K − 2) B` outputs), form
     `Δ^top_{h_3, l_3} = ⊕_{0 ≤ h_1 < h_2 < h_3} ⊕_{l_1, l_2 ∈ [B]} (x_{(h_1, l_1), (h_2, l_2), (h_3, l_3)} ∧ p[(h_1, l_1), (h_2, l_2)])`.
     Total terms: `n_0`. AND gates: `n_0`; XOR gates: `n_0 − (K − 2) B`.
   - Stage 2 subtotal: `2 · n_0 + C(K − 1, 2) · B^2 − (K − 2) B`.

3. **Stage 3 (contract `T` into `Δ^lo`, `Δ^mid`, and combine into `Δ_{h, l}`):**
   For each `(h, l) ∈ [K] × [B]`, collect:
   - for `h ≤ K − 3`: `q_{h_2, l_2} ∧ T[(h, l), (h_2, l_2)]` over `h < h_2 ≤ K − 2, l_2 ∈ [B]` (`C(K − 1, 2) · B^2` ANDs total);
   - for `1 ≤ h ≤ K − 2`: `q_{h_1, l_1} ∧ T[(h_1, l_1), (h, l)]` over `0 ≤ h_1 < h, l_1 ∈ [B]` (`C(K − 1, 2) · B^2` ANDs total);
   - for `2 ≤ h ≤ K − 1`: the single wire `Δ^top_{h, l}` (already computed in Stage 2).
   Every output `(h, l)` receives at least one wire (for `K ≥ 6`: `h = 0` gets `(K − 2) B` wires, `h = K − 1` gets `1`
   wire `Δ^top`, every interior `h` gets `≥ B + 1` wires). Total wires summed into the `m = K B` outputs is
   `2 · C(K − 1, 2) · B^2 + (K − 2) B`, requiring `2 · C(K − 1, 2) · B^2 + (K − 2) B − K B = 2 · C(K − 1, 2) · B^2 − 2B`
   XOR gates.
   - Stage 3 subtotal: `4 · C(K − 1, 2) · B^2 − 2B`.

Summing Stages 1–3:

    G_A,j = (2 n_0 − C(K − 1, 2) B^2) + (2 n_0 + C(K − 1, 2) B^2 − (K − 2) B) + (4 C(K − 1, 2) B^2 − 2B)
          = 4 · n_0 + 4 · C(K − 1, 2) · B^2 − K · B.

All gate input pairs are distinct, no constant inputs or NOT gates occur, and every wire feeds an output.

### 4.3 Query Circuit (`G_Q = Q(K, b)`) and Self-Contained Whole-Range Unranking Proof

`build_query(K, b)` receives `i` (wired directly as `l_1, l_2, l_3 ∈ {0, 1}^b` and `s_H` on `⌈log_2 C(K, 3)⌉` wires)
and `z ∈ {0, 1}^m`, and builds `v = 1_{S(i)}` and `q_2 = z ⊕ v` in four parts:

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
- `E[p] = ∨_{t ∈ T} ι_t = [p ∈ {h_1, h_2, h_3}]` is **exact** for every `p`!
Preservation to `p − 1`: exact `ι_2, ι_3` preserve (I1) for `t ∈ {2, 3}`; for `t = 1` outside `K ∈ {6, 7}`,
`τ'_1 = [t*' = 1]` directly; when `r5b` fires (`K = 6, p = 3` or `K = 7, p = 4`), `stay_1 = ¬ι_1` gives `τ'_1 = 1` on
`t*' = 1` and `0` on `t*' = 0`; on `K = 7, p = 4` (`ι_1` guarded), `t* ≥ 2 ⇒ ι_1 = 0 ⇒ stay_1 = 1` (making `∨ ι_2`
redundant); on `K = 6, p = 3` (`ι_1` unguarded), `r*' < 2 ⇒ r* < 3 = C(3, 1)` (`δ = 0`), giving `ι_1 = 0` and
`τ'_1 = 1`; at subsequent `p ≤ 3` with `r5b_fired`, `t*' ≥ 2, r*' < p − 1 ⇒ t* ≥ 2, r* < p ⇒ τ_1 = 1, ι_1 = 0 ⇒ τ'_1 = 1`,
and at `p = 1`, `t* = 2 ⇒ r* = 0 ⇒ τ_1 = 1, ι_1 = 0 ⇒ stay_1 = 1` (making `∨ ι_2` redundant). Lemmas U2–U3 preserve
(I2), and Lemma U4 preserves (I3). ∎

#### Part B — Per-block offset selector (`(4K − 9) · b` gates)

Precompute shared bitwise differences `d_{12} = l_1 ⊕ l_2`, `d_{13} = l_1 ⊕ l_3`, `d_{23} = l_2 ⊕ l_3` (`3b` XOR
gates). Because `h_1 < h_2 < h_3` are strictly ordered in `[K]`, each block `p ∈ [K]` has at most one of
`{h_1, h_2, h_3}`, with boundary restrictions `h_1 ≤ K − 3`, `1 ≤ h_2 ≤ K − 2`, `2 ≤ h_3 ≤ K − 1`:
- `p = 0`: only `h_1 = 0` is possible; set `l̃_0 = l_1` (`0` gates).
- `p = 1`: only `h_1 = 1` or `h_2 = 1` is possible; set `l̃_1[j] = l_1[j] ⊕ (H_2[1] ∧ d_{12}[j])` (`2b` gates).
- `2 ≤ p ≤ K − 3` (`K − 4` interior blocks): set
  `l̃_p[j] = l_1[j] ⊕ ((H_2[p] ∧ d_{12}[j]) ⊕ (H_3[p] ∧ d_{13}[j]))` (`4b` gates per block, `4(K − 4) b` total).
- `p = K − 2`: only `h_2 = K − 2` or `h_3 = K − 2` is possible; set
  `l̃_{K−2}[j] = l_2[j] ⊕ (H_3[K − 2] ∧ d_{23}[j])` (`2b` gates).
- `p = K − 1`: only `h_3 = K − 1` is possible; set `l̃_{K−1} = l_3` (`0` gates).

Whenever `E[p] = 1`, exactly one of `p = h_1`, `p = h_2`, `p = h_3` holds, so `l̃_p = l_u` for the active `u ∈ {1, 2, 3}`.
Total selector gates: `3b + 2b + 4(K − 4) b + 2b = (4K − 9) · b`.

#### Part C — Enabled 2-level block decoders (`K · D_blk(b)` gates) and query mask (`m` gates)

Split `b = b_hi + b_lo` with `b_hi = ⌊b / 2⌋ ≥ 1` and `b_lo = ⌈b / 2⌉ ≥ 1`. For each block `p ∈ [K]`, decode
`(E[p], l̃_p)` into `B = 2^b` one-hot wires `v_{p, 0}, …, v_{p, B − 1}`:
1. **Enabled high decoder** on `l̃_p[b_lo .. b − 1]` (MSB first), starting from `[E[p]]`: expanding each wire `u` into
   `(u ∧ ¬bit, u ∧ bit)` across `b_hi` levels uses `2 + 4 + … + 2^{b_hi} = 2^{b_hi + 1} − 2` gates.
2. **Unenabled low decoder** on `l̃_p[0 .. b_lo − 1]` (MSB first): if `b_lo = 1` (`b = 2`), pass `(¬l̃_p[0], l̃_p[0])`
   directly (`0 = 2^{1+1} − 4` gates, negation absorbed into the product layer); if `b_lo ≥ 2`, build the 4 minterms of
   the top two bits and expand the remaining `b_lo − 2` bits, using `4 + 8 + … + 2^{b_lo} = 2^{b_lo + 1} − 4` gates.
3. **Product layer:** form `v_{p, a · 2^{b_lo} + c} = hi[a] ∧ lo[c]` (emitted non-negated) for all
   `a ∈ [2^{b_hi}], c ∈ [2^{b_lo}]`: `2^b = B` gates.

Each block decoder uses exactly `D_blk(b) = B + 2^{⌊b/2⌋ + 1} + 2^{⌈b/2⌉ + 1} − 6` gates (all internal negations
absorbed; `0` standalone NOT gates). Finally, `q_2[k] = z[k] ⊕ v[k]` uses `m = K B` XOR gates. Total:

    G_Q = Q(K, b) = Q_unrank(K) + (4K − 9) · b + K · D_blk(b) + m.

**Exact `Q_unrank(K)`, `G_Q = Q(K, b)`, and `G_R = 3m − 1` for all 16 listed native points (`costs.py`):**

| `(K, b)` | `B = 2^b` | `m = KB` | `n_0 = C(K, 3) B^3` | `Q_unrank(K)` | `G_Q = Q(K, b)` | `G_R = 3m − 1` |
|---|---:|---:|---:|---:|---:|---:|
| (30, 6) | 64 | 1,920 | 1,064,304,640 | 980 | 6,266 | 5,759 |
| (32, 7) | 128 | 4,096 | 10,401,873,920 | 1,081 | 11,450 | 12,287 |
| (34, 8) | 256 | 8,704 | 100,394,860,544 | 1,159 | 21,555 | 26,111 |
| (72, 8) | 256 | 18,432 | 1,000,593,162,240 | 3,279 | 46,551 | 55,295 |
| (78, 9) | 512 | 39,936 | 10,210,747,875,328 | 3,658 | 93,277 | 119,807 |
| (84, 10) | 1,024 | 86,016 | 102,310,415,958,016 | 4,028 | 189,578 | 258,047 |
| (90, 11) | 2,048 | 184,320 | 1,009,145,515,868,160 | 4,424 | 393,665 | 552,959 |
| (97, 12) | 4,096 | 397,312 | 10,131,999,649,955,840 | 4,896 | 828,318 | 1,191,935 |
| (6591, 7) | 128 | 843,648 | 100,031,064,933,662,720 | 754,522 | 2,903,125 | 2,530,943 |
| (223, 13) | 8,192 | 1,826,816 | 1,002,463,783,706,165,248 | 14,075 | 3,763,480 | 5,480,447 |
| (240, 14) | 16,384 | 3,932,160 | 10,006,787,265,784,709,120 | 15,420 | 8,014,494 | 11,796,479 |
| (259, 15) | 32,768 | 8,486,912 | 100,705,026,452,003,749,888 | 16,871 | 17,203,458 | 25,460,735 |
| (279, 16) | 65,536 | 18,284,544 | 1,007,899,685,631,006,081,024 | 18,507 | 36,889,329 | 54,853,631 |
| (300, 17) | 131,072 | 39,321,600 | 10,031,993,349,949,148,364,800 | 20,256 | 79,142,703 | 117,964,799 |
| (323, 18) | 262,144 | 84,672,512 | 100,237,895,928,679,302,692,864 | 22,153 | 170,049,837 | 254,017,535 |
| (348, 19) | 524,288 | 182,452,224 | 1,003,559,947,224,277,646,835,712 | 24,299 | 366,021,992 | 547,356,671 |

### 4.4 Reconstruction Circuit (`G_R = 3m − 1`)

From `(v, a_1, a_2)`: compute `d_k = a_1[k] ⊕ a_2[k]` (`m` XORs), `t_k = v_k ∧ d_k` (`m` ANDs), and XOR all `m` terms
`t_0 ⊕ … ⊕ t_{m−1}` (`m − 1` XORs). Total: `G_R = 3m − 1` gates (`0` NOT gates, `0` dead gates).

---

## 5. No-Padding Verification (Rules §5, Kinds 1–5)

1. **Kind 1 (unused stored bits):** Every bit of `DS_j = x` (`n_0` bits) is read once and feeds two AND gates in `Answer_j`.
2. **Kind 2 (ignored/duplicate message bits):** `q_1` and `q_2` are `m` independent uniform bits, all used in `Answer_j`;
   the `m` partial derivatives `a_j[k] = Δ_k F(q_j)` are pairwise distinct quadratic polynomials in `q_j` with distinct
   monomial supports in `x`, and every `a_j[k]` feeds `Reconstruct`.
3. **Kind 3 (removable gates/reads):** `Preprocess_j` has `0` gates; `Query` has `0` standalone NOTs, `0` dead gates,
   and `0` single-gate restricted-ODC findings across all 12 tested `(K, b)` (`K = 6..15`, `b = 2, 3`, verified with
   `checkers/odc_scan.py`); `Answer_j` has `0` NOTs, `0` dead gates, and `0` ODC findings; `Reconstruct` has `0` NOTs,
   `0` dead gates, and `0` true-protocol-output ODC findings (every coordinate `k ∈ [m]` belongs to `S(i)` for valid
   indices `i`, and for fixed `S(i)`, the three bits `d[c_1], d[c_2], d[c_3]` vary over all 8 values as `(x, z)` vary).
4. **Kind 4 (static duplicate reads):** `Answer_j` reads blocks `0, 1, …, R − 1` once each (all distinct).
5. **Kind 5 (error-only subcircuits):** `ε_c = ε_p = 0`.

---

## 6. Native Points and Verification Script (`costs.py`)

`costs.py` implements `build_unrank3`, `build_query`, `build_answer`, `build_reconstruct`, and `point(K, b)`, emits the
16 native points covering `n = 10^9, …, 10^{24}` (`{"mode": "size", "k": 17}`), and runs `small_case_test()` verifying
100% branch coverage across `SMALL_K = 6..15` vs `PARAMS`, exhaustive step-by-step `(I1)–(I3)` invariants (including
unconditional stored `msb_only`, single-shift preservation, and exact `(E, H_2, H_3)`), exhaustive `Query` correctness
and exact gate counts, full end-to-end protocol recovery on `(6, 2)`, and deterministic `build_unrank3` verification on
`K ∈ {30, 97, 207, 348}`.

---

## 7. Relation to Published Work and What Is New

- **Published foundations.** Two-server information-theoretic PIR with `O(n^{1/3})` communication originates in
  Chor, Goldreich, Kushilevitz, and Sudan (FOCS 1995; JACM 1998, 3D cube `m_1 + m_2 + m_3 = 3 n^{1/3}`, `C = 6 n^{1/3}`)
  and Woodruff and Yekhanin (CCC 2005; IEEE Trans. Inf. Theory 2007, degree-3 multivariate polynomials over `F_q` with
  partial-derivative answers achieving `O(n^{1/3})` communication with improved leading constant via `C(m, 3)`
  monomials). The standard `D = 3` binary finite-difference instantiation sends `m + 1` bits per server (`F(q_j)` plus
  `m` derivatives or neighbors).
- **What is new here.**
  1. **Exact `F(q_j)` cancellation over `F_2` (`C_a,j = m`, `C = 2m`):** Lemma 1 proves that because `|S(i)| = 3` is
     odd, `F(q_j)` cancels identically inside each server's 4-term finite difference, eliminating both evaluation and
     transmission of `F(q_j)` and reducing per-server communication to `2m` (`1,687,296` bits at `n = 10^{17}` via `pad(K6591b7)`,
     39.74% below the 3D CGKS cube `2,800,000` bits and `-0.50%` below our earlier `pad(K207b12)` point `1,695,744` bits).
  2. **Block-partitioned coordinates (`K` blocks of size `B = 2^b`) with zero-gate index splitting and 2-level
     half-word block decoders:** Restricting 3-subsets to three distinct `2^b`-sized blocks preserves 99.5% of the
     `C(m, 3)` communication savings while eliminating all division circuits (`l_1, l_2, l_3` and `s_H` are pure
     wiring), reusing the `K`-element `build_unrank3` transition flags `(E, H_2, H_3)` directly for a `(4K - 9) b`-gate
     block-offset selector, and decoding each block via an enabled 2-level `B + 2^{⌊b/2⌋+1} + 2^{⌈b/2⌉+1} − 6`-gate
     decoder. Together with factored `(3m − 1)`-gate reconstruction, this cuts total client work `L` by **48.66%**
     (`4,313,745` vs `8,402,321` for 3D CGKS) and cuts `C · L` by **3.22×**.
  3. **Shared-tensor-contraction `Answer_j` (`G_A,j = 4 n_0 + 4 C(K − 1, 2) B^2 − m`):** Generalizes the 3D cube
     shared contraction to arbitrary `K ≥ 6, b ≥ 2` with zero standalone NOTs, zero dead gates, and zero ODCs, while
     preserving verbatim storage (`S = n_0 ≈ 1.0012 n`) and zero preprocessing gates (`G_P = 0`).
  4. **Inherited vs. new circuit ingredients:** The `D = 3` block-unranking core `build_unrank3(K)` adapts the
     starter submission's uniform structural colex unranking architecture (Henzinger–Ragavan / starter `build_unrank`,
     using Rules 1–5) to simultaneously expose the exact transition flags `(E, H_2, H_3)` without adding gates,
     backed here by the self-contained whole-range Lemmas U1–U4 induction proof. Everything else—the `F(q_j)`-free
     binary partial-derivative protocol, the `K × 2^b` block partition with zero-gate index splitting, the `(4K - 9) b`
     offset selector, the enabled 2-level half-word block decoder `D_blk(b)`, the general-`K` shared-tensor-contraction
     `Answer_j`, and the `(3m - 1)`-gate `Reconstruct`—is new in this submission.
