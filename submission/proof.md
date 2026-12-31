# Two-Server CGKS 3D Cube PIR (No Preprocessing, Exact Concrete Costs)

## 0. Theorem Statement

**Theorem (Two-server CGKS 3D cube PIR with range-aware query decoding).**
Let `w = 32768` (`4 KiB`). For every triple of integers `m_1, m_2, m_3 ≥ 2`, put `n_0 = m_1 · m_2 · m_3`,
`M = m_1 + m_2 + m_3`, `R = ⌈n_0 / w⌉`, and `ℓ = ⌈log₂ n_0⌉ = (n_0 − 1).bit_length()`.
The two-server PIR scheme specified in Sections 1–4 below has **perfect correctness** (`ε_c = 0`, declared `"p"`)
and **perfect privacy** (`ε_p = 0`, declared `"p"`) for database size `n_0`, with exact symmetric per-server
quantities (`j ∈ {1, 2}`) and exact closed-form client gate counts:

| Quantity | Server 1 (`j = 1`) | Server 2 (`j = 2`) |
|---|---|---|
| `S_j` (bits) | `n_0` | `n_0` |
| `R_j` (block reads) | `R = ⌈n_0 / w⌉` | `R = ⌈n_0 / w⌉` |
| `B_j` (distinct blocks) | `R` | `R` |
| `U_j` (stored bits used) | `n_0` | `n_0` |
| `G_A,j` (answer gates) | `4 m_1 m_2 m_3 + 4 m_1 m_2 − M` | `4 m_1 m_2 m_3 + 4 m_1 m_2 − M` |
| `G_P,j` (preprocessing gates) | `0` | `0` |
| `C_q,j` (query bits) | `M` | `M` |
| `C_a,j` (answer bits) | `M` | `M` |

and exact closed-form client gate counts:
- `G_Q = D_oh(n_0, m_3) + D_oh(m_1 m_2, m_2) + dec(m_1) + dec(m_2) + dec(m_3) + M`,
- `G_R = 3M − 1`,

where for every integer `m ≥ 2`:
- `dec(m) = 0` if `m = 2`; `dec(m) = 2m − 5` if `m = 2^k + 1` for some integer `k ≥ 1`; and `dec(m) = 2m − 4` otherwise;
- for every `n_max = q_cnt · m` with integer `q_cnt ≥ 2`, writing `m = 2^k · m_odd` (`k = v_2(m) ≥ 0`, `m_odd` odd):
  - if `m_odd = 1`, `D_oh(n_max, m) = 0`;
  - if `m_odd ≥ 3`, with `d = (m_odd − 1).bit_length() ≥ 2`, `ℓ_h = (n_max − 1).bit_length() − k`,
    `j_0 = (q_cnt − 1).bit_length() − 1`, `x_max,0 = ⌊(n_max − 1) / 2^(k + j_0)⌋`, `w_xv,0 = ℓ_h − j_0`,
    `w_diff,0 = (x_max,0 − m_odd).bit_length()`, `or_mask_0 = m_odd | x_max,0 | (2^((m_odd ⊕ x_max,0).bit_length()) − 1)`,
    `σ = 1[3 m_odd ≤ 2^(d + 1)]`, and `τ = 1[m − 2^(k + d − 1) ≥ 2]`:

        D_oh(n_max, m) = g_carry,0 + g_rem,0 + 1[j_0 ≥ 1] · ((j_0 − 1)(3d − 1 − σ) + (3d − 1 − τ)),

    where
    - `g_carry,0 = |{ p ∈ {1, …, w_xv,0 − 1} : not ((m_odd ≫ p) = (x_max,0 ≫ p) and ((m_odd ≫ p) & 1) = 0) }|`,
    - `g_rem,0 = Σ_{p=0}^{d−1} cost_0(p)`, with `cost_0(p) = 1[((or_mask_0 ≫ p) & 1) = 1]` if `p ≥ w_diff,0`;
      `1` if `p < w_diff,0` and (`p = 0`, or `j_0 > 0 ∧ p = d − 1 ∧ σ = 1`, or `j_0 = 0 ∧ p = d − 1 ∧ τ = 1`);
      and `2` otherwise.

**Headline candidate at `n = 10^17` (`c400000x500000x500000`, `m_1 = 400,000`, `m_2 = 500,000`, `m_3 = 500,000`, exact `n_0 = 10^17`, padded with factor 1):**
- `S_1 = S_2 = 100,000,000,000,000,000` (`1.00 n`), `R_1 = R_2 = B_1 = B_2 = 3,051,757,812,500` (`10^17 / 32768` exact), `U_1 = U_2 = 100,000,000,000,000,000`
- `G_A,1 = G_A,2 = 400,000,799,998,600,000`, `G_P,1 = G_P,2 = 0`, `C_q,j = C_a,j = 1,400,000`
- `D_oh(10^17, 500,000) = 1,556`, `D_oh(2·10^11, 500,000) = 778`, `dec(400,000) = 799,996`, `dec(500,000) = 999,996`
- `G_Q = 1,556 + 778 + 799,996 + 999,996 + 999,996 + 1,400,000 = 4,202,322`; `G_R = 3 · 1,400,000 − 1 = 4,199,999`
- **Exact scored costs:**
  - `W = 32768 · 3,051,757,812,500 + 400,000,799,998,600,000 = 500,000,799,998,600,000`
  - `S = 100,000,000,000,000,000`
  - `C = 2,800,000`
  - `L = 8,402,321`
  - `P = 100,000,000,000,000,000`

---

## 1. Storage Layout and Protocol Overview

### 1.1 Storage Layout (`DS_1`, `DS_2`)
Index the `n_0 = m_1 m_2 m_3` database bits as a 3-dimensional binary tensor `x[a_1, a_2, a_3]` for
`(a_1, a_2, a_3) ∈ [m_1] × [m_2] × [m_3]`, where `[m] = {0, …, m − 1}`, via row-major bijection
`i = a_1 · m_2 m_3 + a_2 · m_3 + a_3 ∈ [n_0]`. Both servers store the raw database verbatim:
`DS_1 = DS_2 = x ∈ {0, 1}^{n_0}`, with `x[a_1, a_2, a_3]` at bit position `a_1 m_2 m_3 + a_2 m_3 + a_3`.
Hence `S_1 = S_2 = n_0` and `G_P,1 = G_P,2 = 0`. Bit positions `[0, n_0)` occupy blocks `0, 1, …, R − 1` where
`R = ⌈n_0 / w⌉` (`w = 32768`); any trailing positions `≥ n_0` in block `R − 1` are not stored (rules §3).

### 1.2 Protocol
1. **`Query(i; z)`:** Given `i ∈ [n_0]` (as `ℓ = ⌈log₂ n_0⌉` unsigned binary wires, LSB first) and `M = m_1 + m_2 + m_3`
   independent uniform coin bits `z = (z^(1), z^(2), z^(3)) ∈ {0, 1}^{m_1} × {0, 1}^{m_2} × {0, 1}^{m_3}`:
   - Decompose `i = i_1 m_2 m_3 + i_2 m_3 + i_3` with `i_d ∈ [m_d]`, and form the three one-hot indicator vectors
     `e^(d) ∈ {0, 1}^{m_d}` (`e^(d)_a = 1[a = i_d]`) as signed wire literals `(w, neg)` (§4.2).
   - Set `q_1 = z` (wiring, `0` gates) and `q_2 = z ⊕ (e^(1), e^(2), e^(3))` (`M` XOR/XNOR gates).
   - Keep the signed literals `(e^(1), e^(2), e^(3))` as client state (wiring, `0` gates).
2. **`Answer_j(DS_j, q_j)` (`j ∈ {1, 2}`):** Parse `q_j = (q^(1), q^(2), q^(3)) ∈ {0, 1}^{m_1} × {0, 1}^{m_2} × {0, 1}^{m_3}`.
   Read all `R` blocks `0, 1, …, R − 1` of `DS_j` (constant addresses, `0` address gates) to obtain all `n_0` bits
   `x[a_1, a_2, a_3]` (`U_j = n_0`, ignoring any unstored bits `≥ n_0` in block `R − 1`). Compute and output the three
   partial tensor contractions `a_j = (A_1, A_2, A_3) ∈ {0, 1}^{m_1} × {0, 1}^{m_2} × {0, 1}^{m_3}` over `F_2`:
   - `A_1[a_1] = ⊕_{a_2 ∈ [m_2], a_3 ∈ [m_3]} x[a_1, a_2, a_3] · q^(2)_{a_2} · q^(3)_{a_3}` (`a_1 ∈ [m_1]`),
   - `A_2[a_2] = ⊕_{a_1 ∈ [m_1], a_3 ∈ [m_3]} x[a_1, a_2, a_3] · q^(1)_{a_1} · q^(3)_{a_3}` (`a_2 ∈ [m_2]`),
   - `A_3[a_3] = ⊕_{a_1 ∈ [m_1], a_2 ∈ [m_2]} x[a_1, a_2, a_3] · q^(1)_{a_1} · q^(2)_{a_2}` (`a_3 ∈ [m_3]`).
3. **`Reconstruct(state, a_1, a_2)`:** Compute `d = a_1 ⊕ a_2 ∈ {0, 1}^M`, mask `u_t = d_t ∧ e_t` for each
   `t ∈ [M]` (absorbing each literal's polarity into a single two-input gate), and output `⊕_{t=0}^{M−1} u_t`.

---

## 2. Correctness (Perfect, `ε_c = 0`)

**Theorem (Perfect correctness).** For every `m_1, m_2, m_3 ≥ 2`, every database `x ∈ {0, 1}^{n_0}`, every index
`i = i_1 m_2 m_3 + i_2 m_3 + i_3 ∈ [n_0]`, and every coin string `z ∈ {0, 1}^M`, `Reconstruct` outputs `x[i_1, i_2, i_3]`.

*Proof.* Write `q_1 = (u^(1), u^(2), u^(3)) = z` and `q_2 = (u^(1) ⊕ e^(1), u^(2) ⊕ e^(2), u^(3) ⊕ e^(3))`.
Because `e^(d)_a = 1[a = i_d]`, `Reconstruct` outputs

    out = (A_{1,1}[i_1] ⊕ A_{2,1}[i_1]) ⊕ (A_{1,2}[i_2] ⊕ A_{2,2}[i_2]) ⊕ (A_{1,3}[i_3] ⊕ A_{2,3}[i_3]).

By `F_2`-linearity in `x`, check the coefficient of each database bit `x[a_1, a_2, a_3]` in `out`. Put
`δ_d := 1[a_d = i_d] = e^(d)_{a_d}` and `u_d := u^(d)_{a_d} ∈ {0, 1}` for `d ∈ {1, 2, 3}`. Then:
- `A_{1,1}[i_1] ⊕ A_{2,1}[i_1]` contributes `δ_1 · (u_2 u_3 ⊕ (u_2 ⊕ δ_2)(u_3 ⊕ δ_3)) = δ_1 (u_2 δ_3 ⊕ u_3 δ_2 ⊕ δ_2 δ_3)`;
- `A_{1,2}[i_2] ⊕ A_{2,2}[i_2]` contributes `δ_2 · (u_1 u_3 ⊕ (u_1 ⊕ δ_1)(u_3 ⊕ δ_3)) = δ_2 (u_1 δ_3 ⊕ u_3 δ_1 ⊕ δ_1 δ_3)`;
- `A_{1,3}[i_3] ⊕ A_{2,3}[i_3]` contributes `δ_3 · (u_1 u_2 ⊕ (u_1 ⊕ δ_1)(u_2 ⊕ δ_2)) = δ_3 (u_1 δ_2 ⊕ u_2 δ_1 ⊕ δ_1 δ_2)`.

Summing the three contributions modulo 2:
- the `u_1 δ_2 δ_3` terms cancel (`δ_2 u_1 δ_3 ⊕ δ_3 u_1 δ_2 = 0`);
- the `u_2 δ_1 δ_3` terms cancel (`δ_1 u_2 δ_3 ⊕ δ_3 u_2 δ_1 = 0`);
- the `u_3 δ_1 δ_2` terms cancel (`δ_1 u_3 δ_2 ⊕ δ_2 u_3 δ_1 = 0`);
- the remaining term is `3 · δ_1 δ_2 δ_3 ≡ δ_1 δ_2 δ_3 (mod 2) = 1[(a_1, a_2, a_3) = (i_1, i_2, i_3)]`.

Hence `out = x[i_1, i_2, i_3]` identically on every `(x, i, z)`. Correctness of the range-aware query circuits
computing `e^(1), e^(2), e^(3)` is proved for all `m_1, m_2, m_3 ≥ 2` in Lemmas 1–2 (§4.2). ∎

---

## 3. Privacy (Perfect, `ε_p = 0`)

Each server `j` holds a deterministic function `DS_j = x` of the database and uses no randomness, so its complete
view is determined by `q_j`. For every index `i ∈ [n_0]`, `q_1 = z` is uniform on `{0, 1}^M` (independent of `i`),
and `q_2 = z ⊕ (e^(1), e^(2), e^(3))` is a deterministic translation of uniform `z`, hence likewise uniform on
`{0, 1}^M` (independent of `i`). Therefore the distribution of each server's view is identical for all pairs of
indices `i, i' ∈ [n_0]`: privacy is perfect (`ε_p = 0`). ∎

---

## 4. Circuits and Exact Closed-Form Gate Counts

Every gate is a Boolean function of at most two input bits (cost 1); wires, fan-out, and constants are free
(rules §3). Every closed form below is exact, with zero dead gates, zero merged gates, and zero absorbable NOTs.

### 4.1 Preprocessing: `G_P,1 = G_P,2 = 0`
`DS_1 = DS_2 = x` is the input database directly (`0` gates, `S_1 = S_2 = n_0`, `P_1 = P_2 = n_0`).

### 4.2 Query Circuit: `G_Q = D_oh(n_0, m_3) + D_oh(m_1 m_2, m_2) + dec(m_1) + dec(m_2) + dec(m_3) + M`

`Query` executes three stages: (I) two range-aware constant divisions extracting `(i_1, i_2, i_3)` from `i`;
(II) three LSB-shared range-aware one-hot decoders producing signed literals `e^(1), e^(2), e^(3)`; and
(III) masking `q_2 = z ⊕ (e^(1), e^(2), e^(3))`.

**Lemma 1 (LSB-shared range-aware one-hot decoder `build_onehot_clean` and exact count `dec(m)`).**
For every integer `m ≥ 2` and binary input `x` of width `w = (m − 1).bit_length()` representing an integer
`x ∈ [0, m)`:
1. For a full power of two `m = 2^k` (`k ≥ 1`), `build_full_pow2_lits(c, x, k)` builds the binary tree from MSB
   `b = x_{k−1}` down to `x_0`: at the root (`k = 1`, `0` gates), output signed literals `(x_0, 1)` (`¬x_0`) and
   `(x_0, 0)` (`x_0`); for `k ≥ 2`, the root emits `(x_{k−1}, 1)` and `(x_{k−1}, 0)` (`0` gates), and each
   subsequent level `t = 1, …, k − 1` splits each of the `2^t` parent literals `e` against `x_{k−1−t}` into
   `e ∧ ¬x_{k−1−t}` and `e ∧ x_{k−1−t}` (`2` two-input gates per parent, absorbing any root negation into the gate
   truth table `0b0001`/`0b0010`). Total gates: `Σ_{t=1}^{k−1} 2^{t+1} = 2^{k+1} − 4 = 2m − 4` (which is `0` for `m = 2`).
2. For non-power-of-two `m` (`2^k < m < 2^{k+1}`, `k = (m − 1).bit_length() − 1 ≥ 1`, `m_R = m − 2^k ∈ [1, 2^k − 1]`):
   first run `low = build_full_pow2_lits(c, x[0..k−1], k)` (`2^{k+1} − 4` gates) so `low[j] = 1[x mod 2^k = j]` for
   `j ∈ [2^k]`, and let `msb = x_k = 1[x ≥ 2^k]`.
   - If `m_R = 1` (i.e., `m = 2^k + 1`): `x ≥ 2^k` holds iff `x = 2^k` (for which `x mod 2^k = 0`). Thus
     `out[0] = low[0] ∧ ¬msb` (`1` gate), `out[j] = low[j]` for `1 ≤ j < 2^k` (`0` gates, since `x = 2^k + j ≥ m` is
     impossible), and `out[2^k] = (msb, 0)` (`0` gates). Total: `(2^{k+1} − 4) + 1 = 2(2^k + 1) − 5 = 2m − 5` gates.
   - If `m_R ≥ 2`: for `0 ≤ j < m_R`, `out[j] = low[j] ∧ ¬msb` and `out[2^k + j] = low[j] ∧ msb` (`2 m_R` gates);
     for `m_R ≤ j < 2^k`, `out[j] = low[j]` (`0` gates, since `2^k + j ≥ m` is impossible).
     Total: `(2^{k+1} − 4) + 2 m_R = 2(2^k + m_R) − 4 = 2m − 4` gates.
   Moreover, **when `m_R ≥ 2`, `out` observes `msb = x_k` only on inputs with `(x mod 2^k) < m_R`** (since for
   `j ≥ m_R`, `msb` does not enter `out[j]`, and all other `low[j']` with `j' < m_R` are `0`).
3. All gate pairs are distinct and every gate feeds at least one output literal, so the gate count is exact: `dec(m)`. ∎

**Lemma 2 (Range-aware carry-delta restoring divider `build_divmod_for_onehot` and exact count `D_oh(n_max, m)`).**
Let `m ≥ 2` and `n_max = q_cnt · m` with integer `q_cnt ≥ 2`, and let `x` be an `ℓ`-bit unsigned input (`ℓ = index_width(n_max)`)
guaranteed to satisfy `0 ≤ x < n_max`. Write `m = 2^k m_odd` (`k = v_2(m) ≥ 0`, `m_odd` odd) and `ℓ_q = index_width(q_cnt)`.
`build_divmod_for_onehot(c, x, m, n_max, feeds_onehot=True)` outputs `(q_wires[0..ℓ_q−1], r_wires[0..l_r−1])`
such that on every `x ∈ [0, n_max)`:
- `q_wires` equals `⌊x / m⌋ ∈ [0, q_cnt)` exactly;
- `r_wires` matches `x mod m` on all bits, EXCEPT possibly on its MSB `r_{k+d−1}` when `m_odd ≥ 3` and
  `m_R = m − 2^{k+d−1} ≥ 2` and `(x mod m) mod 2^{k+d−1} ≥ m_R` — precisely the inputs on which `build_onehot_clean(·, m)`
  does not observe `r_{k+d−1}` (Lemma 1.2). Hence feeding `r_wires` into `build_onehot_clean(c, r_wires, m)` computes
  the exact one-hot indicator of `x mod m` on every `x ∈ [0, n_max)`.

*Proof.*
- **Case `m_odd = 1` (`m = 2^k`):** `n_max − 1 = (q_cnt − 1) 2^k + (2^k − 1)` has bit length `k + ℓ_q = ℓ`, so
  `q = x[k..k+ℓ_q−1]` and `r = x[0..k−1]` by pure wiring: `0 = D_oh(n_max, m)` gates.
- **Case `m_odd ≥ 3`:** Put `d = (m_odd − 1).bit_length() ≥ 2` (so `2^{d−1} < m_odd < 2^d`), `x_hi = x[k..ℓ−1]`,
  and `ℓ_h = ℓ − k`. Since `n_max − 1 = (q_cnt m_odd − 1) 2^k + (2^k − 1)`, we have
  `x_hi,max := ⌊(n_max − 1) / 2^k⌋ = q_cnt m_odd − 1` with `x_hi,max.bit_length() = ℓ_h`.
  Because `q_cnt ≥ 2`, `x_hi,max ≥ 2 m_odd − 1 > m_odd`, so the largest `j ∈ {0, …, ℓ_h − 1}` satisfying
  `⌊x_hi,max / 2^j⌋ ≥ m_odd` exists and satisfies `q_cnt m_odd − 1 ≥ 2^j m_odd ⇔ q_cnt − 1 ≥ 2^j ⇔ j ≤ ℓ_q − 1`.
  Thus the first active step is **`j_0 = ℓ_q − 1`**, every step `j > j_0` shifts `x_hi[j]` into `r` without gates
  (so `q_hi[j] = 0`), and the active steps are `j = j_0, j_0 − 1, …, 0` — producing the exact `ℓ_q` quotient bits
  `q_hi[0..ℓ_q−1]`.
  At step `j_0`, `xv = ⌊x_hi / 2^{j_0}⌋` satisfies `0 ≤ xv ≤ x_max,0 := ⌊x_hi,max / 2^{j_0}⌋`, where maximality of
  `j_0` gives `m_odd ≤ x_max,0 ≤ 2 m_odd − 1 < 2^{d+1}`, and `w_xv,0 = len(xv) = ℓ_h − j_0 = x_max,0.bit_length() ∈ {d, d + 1}`.
  At every subsequent step `j < j_0`, the true partial remainder satisfies `0 ≤ r_true < m_odd`, so
  `xv_true = 2 r_true + x_hi[j] ≤ 2 m_odd − 1`, with `w_xv = d + 1` and `w_diff = (2 m_odd − 1 − m_odd).bit_length() = d`.

  At each active step `j`, put `neg_w = 2^{w_xv} − m_odd`. Because `m_odd` is odd, `(neg_w)_0 = 1`, so the carry
  chain `c_0 = 0`, `c_{p+1} = (xv_p ∧ c_p)` if `(neg_w)_p = 0` else `(xv_p ∨ c_p)` starts with `c_1 = xv_0 ∨ 0 = xv_0`
  (`0` gates) and computes `ge = c_{w_xv} = 1[xv + (2^{w_xv} − m_odd) ≥ 2^{w_xv}] = 1[xv ≥ m_odd]`.
  - *Step-`j_0` prefix-skip in carry chain:* If `(m_odd ≫ p) = (x_max,0 ≫ p)` and bit `p` of `m_odd` is `0` (so
    `(neg_w)_p = 1`, since `p ≥ 1` and `m_odd` is odd), then whenever the higher bits of `xv` tie `m_odd` (and hence
    `x_max,0`), the bound `xv ≤ x_max,0` forces `xv_p = 0`, so `xv_p ∨ c_p = c_p` identically (`0` gates, skipping
    that carry gate). Moreover `x_max,0 − m_odd < 2^p`, so `w_diff,0 ≤ p` and no remainder bit `≤ p` reads `c_p`.
    Thus step `j_0`'s carry chain costs exactly `g_carry,0` gates; every subsequent step `j < j_0` has
    `x_max = 2 m_odd − 1 ≥ 2^d > m_odd`, so no skip triggers and its carry chain costs `d` gates.
  - *Remainder update (`p = 0, …, d − 1`):* Let `r_next = xv − ge · m_odd`.
    1. If `p ≥ w_diff`: when `ge = 1`, `xv − m_odd < 2^{w_diff}`, so `(r_next)_p = 0`, hence
       `(r_next)_p = xv_p ∧ ¬ge` (`table 0b0100`, `1` gate). If bit `p` of `or_mask = m_odd | x_max | (2^((m_odd ⊕ x_max).bit_length()) − 1)`
       is `0`, then bit `p` is `0` in every integer in `[m_odd, x_max]`, so `ge = 1 ⇒ xv_p = 0`, whence
       `xv_p ∧ ¬ge = xv_p` (`0` gates).
    2. If `p = 0 < w_diff`: `(neg_w)_0 = 1` and `c_0 = 0`, so `(r_next)_0 = xv_0 ⊕ ge` (`1` gate).
    3. If `j > 0`, `p = d − 1 < w_diff`, and `3 m_odd ≤ 2^{d+1}` (`σ = 1`): we output `r_c[d − 1] = xv_{d−1} ⊕ ge`
       (`1` gate) instead of `xv_{d−1} ⊕ (ge ∧ c_{d−1})`. Whenever this differs from `(r_next)_{d−1}`, we must have
       `ge = 1` and `c_{d−1} = 0` (since `w_diff = d` forces `x_max ≥ m_odd + 2^{d−1} > 2^d`, hence `w_xv = d + 1` and
       `(neg_w)_{d−1} = 0`). Because `2 m_odd − 1 < 2^d + 2^{d−1}`, `ge = 1` and `c_{d−1} = 0` occur only when
       `xv ≥ 2^d`, `xv_{d−1} = 0`, and `r_true = xv − m_odd = (xv mod 2^{d−1}) + (2^d − m_odd) < 2^{d−1}`.
       Then `r_c = r_true + 2^{d−1} < 2^d`, while `r_true ≥ 2^d − m_odd`. At the very next step `j − 1`,
       `xv_true = 2 r_true + x_hi[j − 1] ≥ 2(2^d − m_odd) ≥ m_odd` (using `3 m_odd ≤ 2^{d+1}`!), so `ge_true = 1`,
       and `xv_c = 2 r_c + x_hi[j − 1] = xv_true + 2^d < 2^{d+1}` satisfies: (a) `ge_c = 1 = ge_true` (exact quotient
       bit); (b) bits `0, …, d − 1` of `xv_c` equal those of `xv_true`, so all carries `c_0, …, c_{d−1}` are identical;
       and (c) `(xv_c − m_odd) mod 2^d = (xv_true + 2^d − m_odd) mod 2^d = (xv_true − m_odd) mod 2^d`, so the `+2^d`
       offset cancels completely in one step (and if `j − 1 > 0` also applies `σ = 1`, `xv_c[d−1] ⊕ 1 = xv_true[d−1] ⊕ 1`
       matches the exact same rule!). At `j = 0`, `σ` is not applied, so the final remainder is exact.
    4. If `j = 0`, `p = d − 1 < w_diff`, and `m_R ≥ 2` (`τ = 1`): again `w_diff = d`, so `w_xv = d + 1` and
       `(neg_w)_{d−1} = 0`, and `c_{d−1} = 1[(xv mod 2^{d−1}) + (2^d − m_odd) ≥ 2^{d−1}] = 1[(xv mod 2^{d−1}) ≥ m_odd − 2^{d−1}]`.
       We output `r_c[d − 1] = xv_{d−1} ⊕ c_{d−1}` (`1` gate) instead of `xv_{d−1} ⊕ (ge ∧ c_{d−1})`. The two differ
       only when `ge = 0` and `c_{d−1} = 1`, which implies `(r_true mod 2^{d−1}) = (xv mod 2^{d−1}) ≥ m_odd − 2^{d−1}`,
       hence `((x mod m) mod 2^{k+d−1}) ≥ 2^k (m_odd − 2^{d−1}) = m_R`. By Lemma 1.2, `build_onehot_clean(·, m)` does
       not observe `r_{k+d−1}` on those inputs!
    5. Otherwise (`0 < p < min(w_diff, d)` not covered above): `delta = ge ∧ (¬c_p)` if `(neg_w)_p = 1` (`table 0b0100`)
       else `ge ∧ c_p` (`table 0b1000`), and `(r_next)_p = xv_p ⊕ delta` (`2` gates).
  - *Exact gate count:* Step `j_0` uses `g_carry,0 + g_rem,0` gates. Each of the `j_0 − 1` intermediate steps
    `j ∈ {j_0 − 1, …, 1}` uses `d` carry gates plus `1 + 2(d − 2) + (2 − σ) = 2d − 1 − σ` remainder gates, total
    `3d − 1 − σ`. When `j_0 ≥ 1`, the final step `j = 0` uses `d + 1 + 2(d − 2) + (2 − τ) = 3d − 1 − τ` gates.
    All gate input pairs are distinct (no merges) and every gate feeds `q_hi[0..ℓ_q−1]` or `r[0..d−1]`, giving
    `D_oh(n_max, m)` exactly. ∎

**Total `G_Q`:** Applying Lemma 2 twice (`(n_0, m_3)` with `q_cnt = m_1 m_2 ≥ 4`, and `(m_1 m_2, m_2)` with
`q_cnt = m_1 ≥ 2`), Lemma 1 three times (`m_1, m_2, m_3`), and masking `q_2 = z ⊕ (e^(1), e^(2), e^(3))` via `M`
XOR/XNOR gates (absorbing each literal's `neg` flag into XNOR, `0` standalone NOTs) gives:

    G_Q = D_oh(n_0, m_3) + D_oh(m_1 m_2, m_2) + dec(m_1) + dec(m_2) + dec(m_3) + M.

### 4.3 Answer Circuits: `G_A,1 = G_A,2 = 4 m_1 m_2 m_3 + 4 m_1 m_2 − m_1 − m_2 − m_3`

Each server `j ∈ {1, 2}` reads all `R = ⌈n_0 / w⌉` blocks at constant addresses `0, …, R − 1` (`0` address gates)
and computes `a_j = (A_1, A_2, A_3)` from `x[a_1, a_2, a_3]` and `q_j = (q^(1), q^(2), q^(3))` in five stages:
1. For each `(a_1, a_2) ∈ [m_1] × [m_2]`: `T_{12}[a_1, a_2] = ⊕_{a_3=0}^{m_3−1} (x[a_1, a_2, a_3] ∧ q^(3)_{a_3})`:
   `m_3` ANDs + `m_3 − 1` XORs per `(a_1, a_2)` = `m_1 m_2 (2 m_3 − 1)` gates.
2. For each `a_1 ∈ [m_1]`: `A_1[a_1] = ⊕_{a_2=0}^{m_2−1} (T_{12}[a_1, a_2] ∧ q^(2)_{a_2})`:
   `m_1 (2 m_2 − 1)` gates.
3. For each `a_2 ∈ [m_2]`: `A_2[a_2] = ⊕_{a_1=0}^{m_1−1} (T_{12}[a_1, a_2] ∧ q^(1)_{a_1})`:
   `m_2 (2 m_1 − 1)` gates.
4. For each `(a_1, a_2) ∈ [m_1] × [m_2]`: `p_{12}[a_1, a_2] = q^(1)_{a_1} ∧ q^(2)_{a_2}`: `m_1 m_2` gates.
5. For each `a_3 ∈ [m_3]`: `A_3[a_3] = ⊕_{a_1 ∈ [m_1], a_2 ∈ [m_2]} (x[a_1, a_2, a_3] ∧ p_{12}[a_1, a_2])`:
   `m_1 m_2` ANDs + `m_1 m_2 − 1` XORs per `a_3` = `m_3 (2 m_1 m_2 − 1)` gates.

Every gate has distinct inputs (no merges) and feeds an answer output wire (no dead gates). Summing:

    G_A,j = m_1 m_2 (2 m_3 − 1) + m_1 (2 m_2 − 1) + m_2 (2 m_1 − 1) + m_1 m_2 + m_3 (2 m_1 m_2 − 1)
          = 4 m_1 m_2 m_3 + 4 m_1 m_2 − m_1 − m_2 − m_3.

### 4.4 Reconstruction Circuit: `G_R = 3(m_1 + m_2 + m_3) − 1`

From received answers `a_1, a_2 ∈ {0, 1}^M` and client state `(e^(1), e^(2), e^(3))` (the `M` signed literals
`(w_t, neg_t)` already wired out of `Query` with `0` extra gates):
1. `d_t = a_{1, t} ⊕ a_{2, t}` for `t ∈ [M]`: `M` XOR gates.
2. `u_t = d_t ∧ e_t` for `t ∈ [M]`, computed as `d_t ∧ w_t` (`table 0b1000`) if `neg_t = 0` and `d_t ∧ ¬w_t`
   (`table 0b0100`) if `neg_t = 1`: `M` gates, `0` standalone NOTs.
3. `out = ⊕_{t=0}^{M−1} u_t`: `M − 1` XOR gates.

Total: `G_R = 3M − 1`.

---

## 5. No-Padding Verification (Rules §5, Kinds 1–5)

1. **Kind 1 (unused stored bits):** Every bit `x[a_1, a_2, a_3]` in `[0, n_0)` enters `T_{12}[a_1, a_2]` and
   `A_3[a_3]` on every execution (`U_j = n_0 = S_j`). Positions `≥ n_0` in block `R − 1` are not stored (rules §3).
2. **Kind 2 (ignored/duplicate message bits):** `q_1` and `q_2` each consist of `M` independent uniform bits, every
   bit feeding `Answer_j`. In `a_j = (A_1, A_2, A_3)`, every bit depends on a distinct slice of the arbitrary database
   `x` and is selected by `Reconstruct` whenever `i` lies in that slice; no two message bits are equal on all
   executions.
3. **Kind 3 (removable gates/reads):**
   - `Preprocess_j` has `0` gates.
   - `Answer_j` has `R` distinct constant block reads (every block contains stored bits of `x` used in `Answer_j`),
     zero dead gates, zero NOT gates, and zero single-gate ODCs: every `x[a_1, a_2, a_3]` and `q^(d)_{a_d}` is an
     independent free variable, so every AND and XOR in Stages 1–5 is strictly observable (verified exhaustively with
     `checkers/odc_scan.py --full` over all `2^14 = 16,384` inputs on `(2, 2, 2)`).
   - `Query` has zero dead gates, zero standalone NOT gates, and zero single-gate ODCs over all valid `(i, z)`
     executions (verified via `checkers/odc_scan.py` on all 358 triples `(m_1, m_2, m_3) ∈ [2, 8]^3` and edge cases,
     including `full=True` on `(2, 2, 2)..(3, 4, 5)`, and across 7,880 boundary + power-of-2 + random indices on all
     `2,334` gates of the headline `(400000, 500000, 500000)` divider).
   - `Reconstruct` has zero dead gates, zero NOT gates, and zero single-gate ODCs even restricted to the exact set of
     protocol-reachable `(i, a_1, a_2)` tuples produced by `(x, i, z)` (since for every `m_1, m_2, m_3 ≥ 2`, the three
     off-axis slices `a_1 ≠ i_1`, `a_2 ≠ i_2`, `a_3 ≠ i_3` and the three on-axis off-target regions are pairwise
     disjoint and non-empty, making every `d_t = a_{1,t} ⊕ a_{2,t}` independently variable; verified exhaustively with
     `checkers/odc_scan.py --full` over all 13,544 exact protocol-reachable `(i, a_1, a_2)` vectors on `(2, 2, 2)`).
4. **Kind 4 (static duplicate reads):** The `R` read nodes of `Answer_j` address distinct blocks `0, 1, …, R − 1`.
5. **Kind 5 (error-only subcircuits):** `ε_c = ε_p = 0`.

---

## 6. Native Points and Verification Script (`costs.py`)

`costs.py` emits exact native points at all 16 grid sizes `n = 10^k` (`k = 9, …, 24`), using exact balanced
factorizations `m_1 · m_2 · m_3 = 10^k` (`S = 1.00 n`, `P = 1.00 n`, minimizing `C = 2(m_1 + m_2 + m_3)`), with
headline `c400000x500000x500000` at `n = 10^17`. `costs.small_case_test()` builds and checks `Query`, `Answer_j`,
and `Reconstruct` directly against the closed forms of §0 (including all 16 listed `PARAMS` dividers), tests
exhaustive functional correctness of `Query` on 23 small cubes spanning every divider/decoder regime, and verifies
end-to-end recovery across all `2^{n_0}` databases (via `F_2`-linearity over all basis databases) on `(2, 2, 2)`,
`(2, 2, 3)`, `(2, 3, 2)`, `(2, 3, 3)`, and `(3, 3, 3)`.

---

## 7. Relation to Published Work

- **Prior work.** The two-server 3-dimensional cube PIR protocol is due to Chor, Goldreich, Kushilevitz, and Sudan,
  *Private Information Retrieval*, FOCS 1995 / J. ACM 45(6):965–981 (1998), achieving `O(n^{1/3})` communication with
  verbatim database storage (`S = n`, `G_P = 0`).
- **What is new here.** Exact concrete Boolean-circuit realization and analysis under `rules.md` rev 6.4 for all
  integers `m_1, m_2, m_3 ≥ 2`, including: (1) the ODC-irredundant range-aware divider `build_divmod_for_onehot` with
  closed-form gate count `D_oh(n_max, m)` and exact cross-boundary MSB simplification (`τ`) coupled to (2) the
  LSB-shared range-aware one-hot decoder `build_onehot_clean` (`dec(m)` gates, signed literals absorbed into both
  `Query` and `Reconstruct` with zero standalone NOTs); (3) the shared-tensor-contraction `Answer_j` circuit
  (`4 m_1 m_2 m_3 + 4 m_1 m_2 − M` gates); and (4) the exact `n = 10^17` point `(400,000, 500,000, 500,000)`, which
  establishes the `S ≤ 1n` regime and dramatically improves `S`, `C`, `L`, `P`, `W·C`, `W·L`, and `C·L` over the
  starter baseline.
