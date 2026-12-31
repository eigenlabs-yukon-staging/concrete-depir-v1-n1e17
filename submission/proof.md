# Disjoint-Halves Full-Download Two-Server PIR (Exact Storage & Preprocessing Floor `S = P = ⌈n/2⌉`)

> Written against `rules.md` revision 6.4. Every circuit, proof, and exact integer cost below is completely
> self-contained over the entire declared parameter range `n_0 ≥ 2`.

---

## 0. Theorem Statement

**Theorem (Disjoint-halves full-download two-server PIR).**
Let `w = 32768` (`4 KiB`). For every integer `n_0 ≥ 2`, put `S_1 = ⌈n_0 / 2⌉ = ⌊(n_0 + 1) / 2⌋ ≥ 1`,
`S_2 = ⌊n_0 / 2⌋ ≥ 1`, `R_1 = ⌈S_1 / w⌉`, and `R_2 = ⌈S_2 / w⌉`. The two-server PIR protocol of Sections 1–4
below has **perfect correctness** (`ε_c = 0`, declared `"p"`) and **perfect privacy** (`ε_p = 0`, declared `"p"`)
for database size `n_0`, with exact per-server quantities:

| Quantity | Server 1 (`j = 1`) | Server 2 (`j = 2`) |
|---|---|---|
| `S_j` (bits stored) | `S_1 = ⌈n_0 / 2⌉` | `S_2 = ⌊n_0 / 2⌋` |
| `R_j` (read nodes) | `R_1 = ⌈S_1 / w⌉` | `R_2 = ⌈S_2 / w⌉` |
| `B_j` (distinct blocks read) | `R_1` | `R_2` |
| `U_j` (stored bits used) | `S_1` | `S_2` |
| `G_A,j` (answer gates) | `0` | `0` |
| `G_P,j` (preprocessing gates) | `0` | `0` |
| `C_q,j` (query bits) | `0` | `0` |
| `C_a,j` (answer bits) | `S_1` | `S_2` |

and exact client gate counts:
- `G_Q = 0`,
- `G_R = 3 · (n_0 − 1)`.

Hence the exact scored costs at any even `n_0` divisible by `2w = 65536` are:
`W = n_0 / 2`, `S = n_0 / 2`, `C = n_0 / 2`, `L = 3(n_0 − 1)`, `P = n_0 / 2`, achieving the exact
information-theoretic storage floor `S = ⌈n / 2⌉` (rules §4.3) and preprocessing floor `P = ⌈n / 2⌉`.

**Headline candidate at `n = 10^17` (`n1e17`, exact `n_0 = 10^17`, padded with factor 1):**
- `S_1 = S_2 = 50,000,000,000,000,000` (`0.50 n`), `R_1 = R_2 = B_1 = B_2 = 1,525,878,906,250` (`5 · 10^16 / 32768` exact),
  `U_1 = U_2 = 50,000,000,000,000,000`, `G_A,j = G_P,j = C_q,j = 0`, `C_a,j = 50,000,000,000,000,000`
- `G_Q = 0`, `G_R = 3 · (10^17 − 1) = 299,999,999,999,999,997`
- **Exact scored costs:**
  - `W = 50,000,000,000,000,000`
  - `S = 50,000,000,000,000,000`
  - `C = 50,000,000,000,000,000`
  - `L = 299,999,999,999,999,997`
  - `P = 50,000,000,000,000,000`

---

## 1. Storage Layout and Protocol Overview

### 1.1 Storage Layout (`DS_1`, `DS_2`)
Partition the database `x = (x_0, …, x_{n_0−1}) ∈ {0, 1}^{n_0}` into two disjoint contiguous halves:
- **Server 1 (`DS_1 ∈ {0, 1}^{S_1}`):** stores `(x_0, …, x_{S_1−1})` verbatim at bit positions `0, …, S_1 − 1`,
  occupying blocks `0, 1, …, R_1 − 1` (`R_1 = ⌈S_1 / w⌉`). Any trailing positions `≥ S_1` in block `R_1 − 1` are
  unstored (rules §3).
- **Server 2 (`DS_2 ∈ {0, 1}^{S_2}`):** stores `(x_{S_1}, …, x_{n_0−1})` verbatim at bit positions `0, …, S_2 − 1`,
  occupying blocks `0, 1, …, R_2 − 1` (`R_2 = ⌈S_2 / w⌉`). Any trailing positions `≥ S_2` in block `R_2 − 1` are
  unstored (rules §3).

Both structures are direct slices of `x`, so `G_P,1 = G_P,2 = 0`, `S_1 = ⌈n_0 / 2⌉`, `S_2 = ⌊n_0 / 2⌋`,
and `P = max(S_1, S_2) = ⌈n_0 / 2⌉`.

### 1.2 Protocol
1. **`Query(i)`:** Uses `0` coins and `0` gates (`G_Q = 0`). Outputs empty queries `q_1 = ()` and `q_2 = ()`
   (`C_q,1 = C_q,2 = 0`) and keeps the `ℓ = ⌈log₂ n_0⌉`-bit unsigned binary index `i` in client state (pure wiring).
2. **`Answer_j(DS_j, q_j)` (`j ∈ {1, 2}`):** Uses `0` gates (`G_A,j = 0`). Evaluates `R_j` read nodes at constant
   block addresses `0, 1, …, R_j − 1` and forwards the `S_j` stored bits `a_j = DS_j` directly to the answer output
   (`C_a,j = S_j`, `B_j = R_j`, `U_j = S_j`), ignoring any unstored positions `≥ S_j` in block `R_j − 1`.
3. **`Reconstruct(i, a_1, a_2)`:** Concatenates `a_1 ‖ a_2 = (x_0, …, x_{n_0−1})` (pure wiring) and selects bit `x_i`
   using the binary multiplexer tree of §4.4 (`G_R = 3(n_0 − 1)` gates).

---

## 2. Correctness (Perfect, `ε_c = 0`)

**Theorem (Perfect correctness for all `n_0 ≥ 2`).** For every integer `n_0 ≥ 2`, every database `x ∈ {0, 1}^{n_0}`,
and every index `i ∈ [n_0]`, `Reconstruct` outputs `x_i` using exactly `3(n_0 − 1)` gates.

*Proof.* Because `a_1 = (x_0, …, x_{S_1−1})` and `a_2 = (x_{S_1}, …, x_{n_0−1})` with `S_1 + S_2 = n_0`, wiring
`a_1 ‖ a_2` presents the full vector `items_0 = (x_0, …, x_{n_0−1})` to the multiplexer tree. We prove by strong
induction on `m = len(items) ≥ 1` that the tree of `MUX(s, a, b) = a ⊕ (s ∧ (a ⊕ b))` (`3` gates per MUX) on
`items = (v_0, …, v_{m−1})` and selector bits `(t_0, t_1, …)` encoding `idx ∈ [m]` (LSB first) outputs `v_{idx}` in
exactly `3(m − 1)` gates:
- *Base `m = 1`:* `0 = 3(1 − 1)` gates; returns `v_0 = v_{idx}` (since `idx = 0`).
- *Inductive step (`m ≥ 2`):* At the current level using bit `t_0 = idx mod 2`, pair `(v_{2k}, v_{2k+1})` for
  `0 ≤ k < ⌊m / 2⌋` with `w_k = MUX(t_0, v_{2k}, v_{2k+1})` (`3 ⌊m / 2⌋` gates), and if `m` is odd pass the final
  element `w_{(m−1)/2} = v_{m−1}` through unchanged (`0` gates). This produces `m' = ⌈m / 2⌉ < m` wires
  `(w_0, …, w_{m'−1})`. Put `q = ⌊idx / 2⌋ ∈ [m']` (encoded by `(t_1, t_2, …)`). If `q < ⌊m / 2⌋`, then
  `2q + t_0 = idx`, so `w_q = v_{2q + t_0} = v_{idx}`. If `m` is odd and `q = (m − 1)/2`, then `idx < m` forces
  `t_0 = 0` and `idx = m − 1`, so `w_q = v_{m−1} = v_{idx}`. By the induction hypothesis on `m'`, the remaining
  levels output `w_q = v_{idx}` in `3(m' − 1)` gates. Because `⌊m / 2⌋ + ⌈m / 2⌉ = m`, the total gate count is
  `3 ⌊m / 2⌋ + 3(⌈m / 2⌉ − 1) = 3(m − 1)`. All MUX gate inputs are distinct (tree topology), so no gates merge and
  no gate is dead. Applying this to `m = n_0` gives `x_i` in `3(n_0 − 1)` gates identically (`ε_c = 0`). ∎

---

## 3. Privacy (Perfect, `ε_p = 0`)

Each server `j ∈ {1, 2}` holds a deterministic function `DS_j` of `x`, receives the empty string `q_j = ()`
(independent of `i`), and uses no coins. Hence each server's complete view is identical (in fact, deterministic and
identical bit-for-bit) for every pair of indices `i, i' ∈ [n_0]`: privacy is perfect (`ε_p = 0`). ∎

---

## 4. Circuits and Exact Gate Counts

- **`Preprocess_1`, `Preprocess_2`:** `G_P,1 = G_P,2 = 0` (direct wiring from `x` to `DS_1`, `DS_2`).
- **`Query`:** `G_Q = 0` (empty queries `q_1 = q_2 = ()`, index `i` wired to client state).
- **`Answer_1`, `Answer_2`:** `G_A,1 = G_A,2 = 0`; `R_j = ⌈S_j / w⌉` read nodes at constant addresses `0, …, R_j − 1`,
  forwarding the `S_j` stored bits directly to `a_j` (`B_j = R_j`, `U_j = S_j`).
- **`Reconstruct`:** `G_R = 3(n_0 − 1)` gates (identical in structure to `M(n_0, 1)` in `checkers/reference_circuits.py`,
  `build_mux_tree`), proved exact in Section 2.

---

## 5. No-Padding Verification (Rules §5, Kinds 1–5)

1. **Kind 1 (unused stored bits):** Every stored bit of `DS_1` (`S_1` bits) and `DS_2` (`S_2` bits) is read and
   forwarded to `a_j` on every execution (`U_j = S_j`). Trailing positions `≥ S_j` in block `R_j − 1` are not stored.
2. **Kind 2 (ignored/duplicate message bits):** `q_j` is empty (`0` bits). Every bit of `a_1 ‖ a_2` is a distinct
   database bit `x_t` selected by `Reconstruct` when `i = t`; no two answer bits are equal across all databases `x`.
3. **Kind 3 (removable gates/reads):** `Preprocess_j`, `Query`, and `Answer_j` contain `0` gates, and every read node
   in `Answer_j` supplies at least one stored bit of `x` (`S_j > (R_j − 1) w`). In `Reconstruct`, every 2-to-1 MUX
   `a ⊕ (s ∧ (a ⊕ b))` receives two independent database-dependent inputs `(a, b)` and an active selector bit `s`
   (taking both `0` and `1` on valid indices reaching that MUX), so zero dead gates, zero NOT gates, and zero
   single-gate ODCs exist (verified exhaustively with `checkers/odc_scan.py --full` over all `n_0 · 2^{n_0}` valid
   `(x, i)` vectors for every `n_0 = 2, 3, …, 10`).
4. **Kind 4 (static duplicate reads):** The `R_j` read nodes of `Answer_j` address distinct blocks `0, 1, …, R_j − 1`.
5. **Kind 5 (error-only subcircuits):** `ε_c = ε_p = 0`.

---

## 6. Native Points and Verification Script (`costs.py`)

`costs.py` emits exact native points `n1e9, …, n1e24` for all 16 grid sizes `n = 10^k` (`k = 9, …, 24`), with
headline `n1e17` at `n = 10^17`. `costs.small_case_test()` builds `Reconstruct` directly for `n_0 = 2, …, 12`,
verifying `created == reachable == 3(n_0 − 1)` and exact functional recovery across all `2^{n_0}` databases and all
`n_0` indices for `n_0 ≤ 9` and across all basis databases for `n_0 = 10, 11, 12`.

---

## 7. Relation to Published Work

- **Prior work.** Trivial full-download PIR with balanced disjoint database partitioning between two servers
  (`S_1 = ⌈n/2⌉`, `S_2 = ⌊n/2⌋`, `S_1 + S_2 = n`), noted as the information-theoretic storage floor in `rules.md`
  §4.2–§4.3.
- **What is new here.** Exact concrete formalization and verification across all `n_0 ≥ 2` under `rules.md` rev 6.4,
  establishing the exact `S = ⌈n/2⌉` and `P = ⌈n/2⌉` floors (`5 × 10^{16}` at `n = 10^17`), cutting `W` by `10×`
  relative to CGKS 3D cube in the `S ≤ 1n, 1.1n, 2n` regimes (`W = 5 × 10^{16}`), and reducing `W · P` to `2.5 × 10^{33}`.
