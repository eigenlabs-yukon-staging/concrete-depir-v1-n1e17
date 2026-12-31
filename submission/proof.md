# Half-Parity Euler Finite-Difference Two-Server PIR (4 KiB Records)

> Written against `rules.md` revision 6.4, sections 2 to 8. For every odd degree `D` with `3 <= D <= m/2`
> (`r = (D - 1)/2`), this construction exploits Euler's homogeneous identity over `F_2` together with fixed-parity
> masking (`|z| ≡ r + 1 (mod 2)`) to cut per-server block reads and communication from `V(m, r)` down to
> `V(m - 1, r)`, halve Server 1's storage to `w·2^(m-1)`, strictly reduce Server 2's storage to
> `w·(2^m - 2^(r-1))`, and cut client work `L` by ~13.4% at `n = 10^17` (`m = 51, D = 15`), strictly dominating
> the starter baseline on all five objectives `(W, S, C, L, P)`.

Notation. `w = 32768` (one 4 KiB block). `C(a, b)` is a binomial coefficient, zero when `b < 0` or `b > a`.
`V(m, r) = Σ_{s=0..r} C(m, s)`. `[m] = {0, …, m − 1}`. For `U ⊆ [m]`, `1_U ∈ {0, 1}^m` is its indicator vector,
`|y|` is the Hamming weight of `y ∈ {0, 1}^m`, and `supp(y) = {p ∈ [m] : y_p = 1}`. All arithmetic on bits is over
`F_2`; `⊕` is XOR, `∧` is AND, `∨` is OR, `¬` is NOT.

## 0. The Theorem

**Theorem.** Let `m` and `D` be integers with `D` odd, `3 ≤ D ≤ m/2`, and put `r = (D − 1)/2 ≥ 1` and
`R = V(m − 1, r) = Σ_{s=0..r} C(m − 1, s)`. There is an asymmetric two-server PIR scheme for databases of
`n0 = w·C(m, D)` bits, with perfect correctness (`ε_c = 0`) and perfect one-server privacy (`ε_p = 0`), whose
circuits have exact per-server quantities:

| Quantity | Server 1 (`j = 1`) | Server 2 (`j = 2`) |
|---|---|---|
| `S_j` (bits stored) | `w·2^(m−1)` | `w·(2^m − 2^(r−1))` |
| `R_j` (read nodes) | `V(m − 1, r)` | `V(m − 1, r)` |
| `B_j` (distinct blocks read) | `V(m − 1, r)` | `V(m − 1, r)` |
| `U_j` (distinct stored bits used) | `w·V(m − 1, r)` | `w·V(m − 1, r)` |
| `G_A,j` (answer gates) | `m − 1` | `4m − 9` if `r = 1`; `6m − 12` if `r ≥ 2` |
| `G_P,j` (preprocessing gates) | `w·Z_1(m, D)` | `w·Z(m, D)` |
| `C_q,j` (query bits) | `m − 1` | `m − 1` |
| `C_a,j` (answer bits) | `w·V(m − 1, r)` | `w·V(m − 1, r)` |

and, for the client,

    G_Q = Q(m, D),
    G_R = G_pred(m, D) + w·(4·V(m − 1, r) − 1 − 1[r = 1]) + 3·(w − 1),

where

    Z(m, D)   = Σ_{p=0..m−1} Σ_{t=1..min(D, m−p)} C(m − p − 1, t − 1) · (2^p − V(p, D − t)),
    Z_1(m, D) = Z(m, D) − Σ_{p=m−D..m−1} Σ_{a = D − (m − p) + 1 .. p,\; a ≡ m − p (mod 2)} C(p, a),

`Q(m, D)` is the exact procedure-defined gate count of the query circuit `build_query(m, D)` (§4.3), and
`G_pred(m, D)` is the exact closed-form predicate gate count of §4.4. Hence the scored costs are

    W = w·V(m − 1, r) + (4m − 9 if r = 1 else 6m − 12),
    S = w·(2^m − 2^(r−1)),
    C = (m − 1) + w·V(m − 1, r),
    L = Q(m, D) + G_pred(m, D) + w·(4·V(m − 1, r) − 1 − 1[r = 1]) + 3·(w − 1),
    P = w·(2^m − 2^(r−1)) + w·Z(m, D),

with error bounds `ε_c = ε_p = 0` (perfect). Note that for all `m ≥ 2D ≥ 6`: `G_A,2 > G_A,1`, `S_2 > S_1`, and
`S_2 + G_P,2 > S_1 + G_P,1` (since `Z(m, D) − Z_1(m, D) ≥ 0` and `S_2 − S_1 = w·(2^(m−1) − 2^(r−1)) > 0`).

At `n = 10^17` (`m = 51, D = 15, r = 7`, pad of `n0 = 104,486,509,983,170,560`, `R = V(50, 7) = 118,145,036`):

    W = 3,871,376,539,942          (starter: 4,469,741,060,147; −13.39%)
    S = 73,786,976,294,836,109,312 (starter: 73,786,976,294,838,206,464; −2,097,152 bits; S_1 is half)
    C = 3,871,376,539,698          (starter: 4,469,741,060,147; −13.39%)
    L = 15,488,625,013,444         (starter: 17,879,100,670,726; −13.37%)
    P = 1,178,045,245,237,704,261,632 (starter: 1,178,045,245,237,706,358,784; −2,097,152 units)

## 1. The Scheme and Data Structure Layouts

**Index and polynomials.** Identical to the finite-difference encoding: the index `i ∈ [n0]` arrives as
`⌈log₂ n0⌉` binary wires; its low 15 bits give the copy `c = i mod w` and the upper bits give the colex rank
`s = ⌊i / w⌋ ∈ [C(m, D)]` of the unique `D`-subset `S = {c_1 < … < c_D} ⊆ [m]` with `s = Σ_{t=1..D} C(c_t, t)`.
Copy `c ∈ [w]` defines the homogeneous degree-`D` multilinear polynomial over `F_2`:

    f_c(y) = ⊕_{|T| = D} a^c_T · Π_{p ∈ T} y_p,    y ∈ {0, 1}^m,    a^c_T = x_{w·rank(T) + c}.

Write `f(y) ∈ {0, 1}^w` for the `w`-bit record `(f_0(y), …, f_{w−1}(y))`.

**Layout of `DS_1` (Server 1: odd-weight half-table).** `DS_1` consists of `2^(m−1)` blocks (`S_1 = w·2^(m−1)` bits),
one 4 KiB block per odd-weight vector `y ∈ {0, 1}^m` (`|y| ≡ 1 (mod 2)`). Because `y_0 = 1 ⊕ y_1 ⊕ … ⊕ y_{m−1}` is
uniquely determined by `(y_1, …, y_{m−1})`, `f(y)` is placed at block index

    addr_odd(y) = Σ_{j=1..m−1} y_j · 2^(j−1) ∈ [0, 2^(m−1)).

**Layout of `DS_2` (Server 2: odd-weight table + trimmed even-weight table).** `DS_2` consists of
`2^m − 2^(r−1)` blocks (`S_2 = w·(2^m − 2^(r−1))` bits), laid out as two contiguous sub-tables:
1. **Table 2-ODD** (blocks `0` through `2^(m−1) − 1`): holds `f(y)` for every odd-weight `y ∈ {0, 1}^m` at block
   index `addr_odd(y) = Σ_{j=1..m−1} y_j · 2^(j−1) ∈ [0, 2^(m−1))`.
2. **Table 2-EVEN** (blocks `2^(m−1)` through `2^m − 2^(r−1) − 1`): holds `f(y)` for every even-weight `y ∈ {0, 1}^m`
   such that `(y_0, y_1, …, y_{m−1−r}) ≠ 0^{m−r}`. Define the big-endian `(m − 1)`-bit offset (dropping the parity bit
   `y_{m−1} = y_0 ⊕ … ⊕ y_{m−2}`):

       off_even(y) = Σ_{j=0..m−2} y_j · 2^(m − 2 − j) ∈ [0, 2^(m−1)).

   Then `(y_0, …, y_{m−1−r}) = 0^{m−r}` holds iff `off_even(y) < 2^(r−1)`. Hence the `2^(m−1) − 2^(r−1)` stored
   even-weight records are precisely those with `off_even(y) ∈ [2^(r−1), 2^(m−1))`, stored at block index

       addr_even(y) = off_even(y) + (2^(m−1) − 2^(r−1)) ∈ [2^(m−1), 2^m − 2^(r−1)).

   Notice `2^(m−1) − 2^(r−1)` is a hard-wired integer constant base, which is free (rules §3).

**Query.** The client computes `v = 1_S` from `s`, draws `m − 1` independent fair coins `z_tail = (z_1, …, z_{m−1})`,
sets `q_1 = z_tail` (`m − 1` bits) and `q_2 = (z_1 ⊕ v_1, …, z_{m−1} ⊕ v_{m−1})` (`m − 1` bits), sends `q_1` to
Server 1 and `q_2` to Server 2, and keeps `(v, z_tail, q_2, c)` in client state. Implicitly, the full `m`-bit query
vectors are `q^(1) = (z_0, z_1, …, z_{m−1})` with `z_0 = ((r + 1) mod 2) ⊕ z_1 ⊕ … ⊕ z_{m−1}` (so
`|q^(1)| ≡ r + 1 (mod 2)`) and `q^(2) = q^(1) ⊕ v` (since `|v| = D = 2r + 1` is odd, `|q^(2)| ≡ r (mod 2)`).

**Answer (Server 1).** Server 1 receives `q_1 = (q^(1)_1, …, q^(1)_{m−1})`. For every `F ⊆ [m]` with
`|F| ∈ {r, r − 2, r − 4, …}` (in fixed public order: by decreasing size, then lexicographically), Server 1 reads
block `addr_odd(q^(1) ⊕ 1_F) = Σ_{j=1..m−1} (q^(1)_j ⊕ [j ∈ F]) · 2^(j−1)` from `DS_1` (note `q^(1)_0` is never
needed!) and forwards it. By Pascal's identity,

    Σ_{k ≥ 0} C(m, r − 2k) = Σ_{s=0..r} C(m − 1, s) = V(m − 1, r) = R,

so Server 1 makes `R` reads and sends `w·R` bits.

**Answer (Server 2).** Server 2 receives `q_2 = (q^(2)_1, …, q^(2)_{m−1})`. It reconstructs
`q^(2)_0 = (r mod 2) ⊕ q^(2)_1 ⊕ … ⊕ q^(2)_{m−1}` and defines the pivot coordinate

    p* = min(supp(q^(2)) ∪ {m − 1}) ∈ [m],

along with the order-preserving bijection `φ : [m − 1] → [m] \ {p*}`, `φ(i) = i` if `i < p*` and `i + 1` if `i ≥ p*`.
Server 2 answers in two parts:
- **Part A (Table 2-EVEN, `C(m − 1, r)` blocks):** for every `E_raw ⊆ [m − 1]` of size `|E_raw| = r` in
  lexicographic order, let `E = φ(E_raw) ⊆ [m] \ {p*}` (`|E| = r`) and `y = q^(2) ⊕ 1_E`. Since
  `|y| ≡ |q^(2)| + r ≡ 2r ≡ 0 (mod 2)`, `y` has even weight; Lemma 3 below proves `off_even(y) ≥ 2^(r−1)` on every
  execution, so Server 2 reads `addr_even(y)` from Table 2-EVEN and forwards the block.
- **Part B (Table 2-ODD, `Σ_{k ≥ 0} C(m, r − 1 − 2k)` blocks):** for every `F ⊆ [m]` with
  `|F| ∈ {r − 1, r − 3, …}` in decreasing-size lexicographic order, `y = q^(2) ⊕ 1_F` has odd weight
  (`|y| ≡ r + (r − 1) ≡ 1 (mod 2)`), and Server 2 reads `addr_odd(y)` from Table 2-ODD and forwards the block.

By Pascal's identity, `C(m − 1, r) + Σ_{k ≥ 0} C(m, r − 1 − 2k) = Σ_{s=0..r} C(m − 1, s) = V(m − 1, r) = R`.

**Reconstruction.** From `(v, z_tail, q_2)`, the client computes 1-bit linear-combination masks
`α_1(F)` (`R` bits for Server 1's blocks), `α_{2,ev}(E_raw)` (`C(m − 1, r)` bits for Server 2 Part A), and
`α_{2,od}(F)` (`R − C(m − 1, r)` bits for Server 2 Part B), bitwise-XORs all `2R` masked blocks, and selects bit `c`
with a `w`-to-1 multiplexer tree.

## 2. Correctness (Perfect, `ε_c = 0`)

Fix any database `x ∈ {0, 1}^{n0}`, any index `i` (giving copy `c` and `D`-subset `S`), and any coins `z_tail`.
Write `q^(1)` and `q^(2) = q^(1) ⊕ 1_S` as in §1. As in Henzinger–Ragavan's finite-difference identity:

**Lemma 1 (Finite-difference split).** `a^c_S = Σ_1 ⊕ Σ_2`, where
`Σ_1 = ⊕_{E ⊆ S, |E| ≤ r} f_c(q^(1) ⊕ 1_E)` and `Σ_2 = ⊕_{E ⊆ S, |E| ≤ r} f_c(q^(2) ⊕ 1_E)`.

*Proof.* By linearity it suffices to check one monomial `g(y) = Π_{p ∈ T} y_p` (`|T| = D`): for `T ≠ S`, pairing
`U ⊆ S` with `U △ {p}` for any `p ∈ S \ T` cancels; for `T = S`, `⊕_{U ⊆ S} g(q^(1) ⊕ 1_U) = Π_{p ∈ S} ((q^(1)_p ⊕ 0) ⊕ (q^(1)_p ⊕ 1)) = 1`.
Splitting `{U ⊆ S}` into `|U| ≤ r` (`E = U`, giving `Σ_1`) and `|U| ≥ r + 1` (`E = S \ U`, `|E| ≤ r`, giving
`q^(1) ⊕ 1_U = q^(2) ⊕ 1_E`, i.e., `Σ_2`) partitions `2^S` because `D = 2r + 1`. ∎

**Lemma 2 (Euler's homogeneous identity over `F_2`).** For every `y ∈ {0, 1}^m` and homogeneous degree-`D` (odd)
multilinear polynomial `f_c`:

    ⊕_{p ∈ supp(y)} f_c(y ⊕ e_p) = (|y| − D mod 2) · f_c(y) = { f_c(y) if |y| is even; 0 if |y| is odd.

*Proof.* Fix any monomial `T` with `|T| = D`. If `T ⊈ supp(y)`, then `T ⊈ supp(y ⊕ e_p)` for all `p ∈ supp(y)`, so
`a^c_T` appears `0` times on both sides. If `T ⊆ supp(y)`, then `T ⊆ supp(y ⊕ e_p)` iff `p ∈ supp(y) \ T`, which
occurs for exactly `|y| − D` values of `p`. Since `D` is odd, `(|y| − D) mod 2 = 1` iff `|y|` is even. ∎

**Lemma 3 (Table 2-EVEN address bounds and full block coverage).**
1. On every execution and every `E_raw ∈ C([m − 1], r)`, `y = q^(2) ⊕ 1_{φ(E_raw)}` satisfies `off_even(y) ≥ 2^(r−1)`.
2. Every stored block of `DS_1` and `DS_2` is read on at least one valid execution, and all `R` reads per server are
   pairwise distinct on every execution.

*Proof.*
1. Put `E = φ(E_raw) ⊆ [m] \ {p*}`, `|E| = r`. If `q^(2) = 0^m` (possible only when `r` is even), then `p* = m − 1`,
   so `E ⊆ {0, …, m − 2}` has `|E| = r`, whence `min(E) ≤ (m − 2) − (r − 1) = m − 1 − r`, so `y = 1_E` has at least
   one 1-bit in `{0, …, m − 1 − r}`, giving `off_even(y) ≥ 2^(r−1)`. If `q^(2) ≠ 0^m`, then `q^(2)_{p*} = 1` and
   `p* ∉ E` give `y_{p*} = 1`. If `p* ≤ m − 1 − r`, then `y_{p*} = 1` immediately gives `off_even(y) ≥ 2^(r−1)`.
   If `p* > m − 1 − r`, then there are only `m − 1 − p* < r` coordinates strictly greater than `p*`; since `|E| = r`
   and `p* ∉ E`, `E` must contain some `k < p*`. For that `k < p*`, `q^(2)_k = 0` and `k ∈ E` give `y_k = 1`; moreover
   the `r` elements of `E` cannot all lie in `{m − r, …, m − 1}` (since `p* ∈ {m − r, …, m − 1}` is excluded from `E`,
   leaving at most `r − 1` coordinates there!), so `min(E) ≤ m − 1 − r`, and at `k_0 = min(E) ≤ m − 1 − r < p*` we
   have `q^(2)_{k_0} = 0` and `k_0 ∈ E`, giving `y_{k_0} = 1` and `off_even(y) ≥ 2^(r−1)`.
2. For distinctness: Server 1 reads distinct `F`, giving distinct `q^(1) ⊕ 1_F`; Server 2 Part A reads distinct
   `E = φ(E_raw)` (all even weight) since `φ` is injective, and Part B reads distinct `F` (all odd weight), disjoint
   from Part A. For full block coverage:
   - Any odd-weight `y` is reached on Server 1 via `q^(1) = y ⊕ 1_{F_0}` for any fixed `F_0` of size `r`
     (`|q^(1)| ≡ 1 + r (mod 2)`), and on Server 2 Table 2-ODD via `q^(2) = y ⊕ 1_{F_1}` for any fixed `F_1` of size
     `r − 1` (`|q^(2)| ≡ 1 + (r − 1) ≡ r (mod 2)`).
   - Any even-weight `y` with `off_even(y) ≥ 2^(r−1)` has `p_0 = min(supp(y)) ≤ m − 1 − r`. Choose any `E ⊆ {p_0 + 1, …, m − 1}`
     of size `r` (possible since `m − 1 − p_0 ≥ r`) and set `q^(2) = y ⊕ 1_E`. Then `|q^(2)| ≡ 0 + r = r (mod 2)`,
     `q^(2)_k = 0` for all `k < p_0`, and `q^(2)_{p_0} = 1`, so `p*(q^(2)) = p_0 ∉ E`, and Server 2 Part A reads
     `q^(2) ⊕ 1_E = y`. ∎

**Lemma 4 (Exact recovery of `Σ_1` from Server 1's `R` blocks).** In `Σ_1 = ⊕_{E ⊆ S, |E| ≤ r} f(q^(1) ⊕ 1_E)`, every
`E` with `|E| ≡ r − 1 (mod 2)` has even `|y| = |q^(1) ⊕ 1_E|` (since `|q^(1)| ≡ r + 1 (mod 2)`). Applying Lemma 2 to
every such `E` replaces `f(y)` by `⊕_{p ∈ [m]} (q^(1)_p ⊕ [p ∈ E]) · f(q^(1) ⊕ 1_{E △ {p}})`, where every neighbor
`F = E △ {p}` satisfies `|F| ≡ r (mod 2)` and `|F| ≤ (r − 1) + 1 = r`. Collecting the coefficient `α_1(F)` of each
read set `F` (`|F| ∈ {r, r − 2, …}`):

    α_1(F) = [F ⊆ S] ⊕ ⊕_{p ∈ F} [F \ {p} ⊆ S]·q^(1)_p ⊕ 1[|F| ≤ r − 2]·⊕_{p ∉ F} [F ∪ {p} ⊆ S]·(¬q^(1)_p).

- If `|F \ S| ≥ 2`, every term vanishes, so `α_1(F) = 0`.
- If `F \ S = {u}`, only `p = u` in the second sum survives, giving `α_1(F) = q^(1)_u`.
- If `F ⊆ S`: for `|F| = r`, `α_1(F) = 1 ⊕ ⊕_{p ∈ F} q^(1)_p`; for `|F| ≤ r − 2`,
  `1 ⊕ ⊕_{p ∈ F} q^(1)_p ⊕ ⊕_{p ∈ S \ F} (1 ⊕ q^(1)_p) = 1 ⊕ (D − |F|) ⊕ β_1 = (r mod 2) ⊕ β_1` (since `D` is odd
  and `|F| ≡ r (mod 2)`), where `β_1 = ⊕_{p ∈ S} q^(1)_p`.

Setting `π_E = [E ⊆ S]` and `g_p = (¬v_p) ∧ q^(1)_p`, and noting `π_F ⊕ (π_{F \ {a}} ∧ q^(1)_a) = π_{F \ {a}} ∧ q^(2)_a`
for `a = max F`, this matches the exact circuit expressions:
- `|F| = r`: `α_1(F) = (π_{F \ {a}} ∧ q^(2)_a) ⊕ ⊕_{p ∈ F \ {a}} (π_{F \ {p}} ∧ q^(1)_p)` (which is simply `q^(2)_p`
  when `r = 1`).
- `|F| ≤ r − 2`: `α_1(F) = (π_F ∧ ((r mod 2) ⊕ β_1)) ⊕ ⊕_{p ∈ F} (π_{F \ {p}} ∧ g_p)` (which is `β_1` for `F = ∅`).
Hence `⊕_F α_1(F) · f(q^(1) ⊕ 1_F) = Σ_1`. ∎

**Lemma 5 (Exact recovery of `Σ_2` from Server 2's `R` blocks).** First assume `q^(2) ≠ 0^m`, so `q^(2)_{p*} = 1`.
In `Σ_2 = ⊕_{E ⊆ S, |E| ≤ r} f(q^(2) ⊕ 1_E)`, perform two elimination steps using Lemma 2:
- **Step A (eliminate `|E| = r` with `p* ∈ E`):** For every `E = E' ∪ {p*} ⊆ S` with `|E'| = r − 1` and `p* ∉ E'`,
  the vector `y' = q^(2) ⊕ 1_{E'}` has odd weight (`|y'| ≡ r + (r − 1) ≡ 1 (mod 2)`) and `y'_{p*} = q^(2)_{p*} = 1`.
  By Lemma 2, `⊕_{p ∈ supp(y')} f(y' ⊕ e_p) = 0`; solving for `p = p*` yields

      f(q^(2) ⊕ 1_{E' ∪ {p*}}) = ⊕_{p ∈ supp(y') \ {p*}} f(q^(2) ⊕ 1_{E' △ {p}}).

  Each term on the right has either `p ∉ E'` (`|E' ∪ {p}| = r`, `p* ∉ E' ∪ {p}`, coefficient `q^(2)_p`, read in
  Part A) or `p ∈ E'` (`|E' \ {p}| = r − 2`, `p* ∉ E' \ {p}`, coefficient `¬q^(2)_p`, an even-weight point eliminated
  in Step B). Collecting the Part-A coefficient for `E = φ(E_raw)` (`|E| = r`, `p* ∉ E`), with `P_in = [p* ∈ S]`:
  `α_{2,ev}(E_raw) = [E ⊆ S] ⊕ P_in · ⊕_{p ∈ E} [E \ {p} ⊆ S] · q^(2)_p`. Writing `ṽ_i = v_{φ(i)}`,
  `q̃_{2,i} = q^(2)_{φ(i)} = [i ≥ p*] ∧ q^(2)_{i+1}` (since `q^(2)_i = 0` for `i < p*`), `h̃_i = P_in ∧ q̃_{2,i}`,
  and `ũ_i = ṽ_i ⊕ h̃_i`, this equals `(π̃_{E_raw \ {a}} ∧ ũ_a) ⊕ ⊕_{i ∈ E_raw \ {a}} (π̃_{E_raw \ {i}} ∧ h̃_i)`
  where `a = max E_raw` (simply `ũ_i` for `r = 1`).
- **Step B (eliminate even-weight `|E| ∈ {r − 2, r − 4, …}`):** After Step A, the accumulated weight on an even-weight
  set `E` (`|E| ∈ {r − 2, r − 4, …}`) is `w_ev(E) = π_E` for `|E| ≤ r − 4`, and for `|E| = r − 2` (when `r ≥ 2`):

      w_ev(E) = π_E ∧ (1 ⊕ (P_in ∧ [p* ∉ E] ∧ ⊕_{p ∈ S \ (E ∪ {p*})} (¬q^(2)_p))).

  For every `p ∈ S`, `v_p = 1 ⇒ ¬q^(2)_p = q^(1)_p`, and when `p* ∈ S` and `q^(2) ≠ 0^m`, `q^(2)_{p*} = 1 ⇒ ¬q^(2)_{p*} = 0`.
  Hence `⊕_{p ∈ S \ (E ∪ {p*})} (¬q^(2)_p) = β_1 ⊕ ⊕_{p ∈ E} q^(1)_p =: t_E`, giving
  `w_ev(E) = π_E ∧ ¬(P_in ∧ [p* ∉ E] ∧ t_E)`. Applying Lemma 2 to every even-weight `E` pushes `w_ev(E)` onto its
  odd-weight neighbors `F = E △ {p}` (`|F| ∈ {r − 1, r − 3, …}`, all in Part B) with weight `q^(2)_p ⊕ [p ∈ E]`:
  - `|F| = r − 1` (`r ≥ 2`): `α_{2,od}(F) = π_F ⊕ ⊕_{p ∈ F} (w_ev(F \ {p}) ∧ q^(2)_p)` (and `α_{2,od}(∅) = 1` for `r = 1`).
  - `|F| = r − 3` (`r ≥ 3`): `α_{2,od}(F) = π_F ⊕ ⊕_{p ∈ F} (π_{F \ {p}} ∧ q^(2)_p) ⊕ ⊕_{p ∉ F} (w_ev(F ∪ {p}) ∧ ¬q^(2)_p)`.
    When `r = 4` (`|F| = 1`, `F = {p_0}`), `π_{F} ⊕ (π_∅ ∧ q^(2)_{p_0}) = v_{p_0} ⊕ q^(2)_{p_0} = q^(1)_{p_0}`; when
    `r ≥ 5` (`|F| ≥ 2`, `a = max F`), `π_F ⊕ (π_{F \ {a}} ∧ q^(2)_a) = π_{F \ {a}} ∧ q^(1)_a`.
  - `|F| ≤ r − 5` (`r ≥ 5`): both `|E| = |F| ± 1` satisfy `w_ev(E) = π_E`, so the same simplification as Lemma 4
    gives `α_{2,od}(F) = (π_F ∧ ((r mod 2) ⊕ β_1)) ⊕ ⊕_{p ∈ F} (π_{F \ {p}} ∧ g_p)` (since `1 ⊕ |F| ≡ r (mod 2)` and
    for `u ∉ S`, `q^(2)_u = q^(1)_u = g_u`; for `F = ∅` when `r ≥ 5` is odd, `α_{2,od}(∅) = ¬β_1`).

**Boundary case `q^(2) = 0^m` (even `r ≥ 2` only):** every `y = q^(2) ⊕ 1_E` with `|E| ≤ r` satisfies `|y| ≤ r < D`,
so `f_c(y) = 0` identically for every database `x` and every read block on Server 2. Thus both `Σ_2 = 0` and the
client's XOR of Server 2's masked blocks equal `0` identically regardless of the mask values at `q^(2) = 0^m`.

**Soundness of the five algebraic circuit simplifications in §4.4 (all hold identically on every valid execution):**
1. *`0 ∈ E` in `t_E` (`r ≥ 3`):* `w_ev(E)` is observed only when `π_E = 1` (`v_0 = 1`) and `[p* ∉ E] = 1` (`p* ≠ 0`,
   so `q^(2)_0 = 0`), forcing `q^(1)_0 = q^(2)_0 ⊕ v_0 = 1`. Thus `t_E = ¬t_{E \ {0}}`.
2. *Even `r ≥ 2`, `i = m − 2` in `q̃_{2, i}`:* because `|q^(2)|` is even, `q^(2)_{m−1} = 1` forces `|q^(2)| ≥ 2`,
   hence `s_{m−1} = [p* < m − 1] = 1`, so `q̃_{2, m−2} = s_{m−1} ∧ q^(2)_{m−1} = q^(2)_{m−1}`.
3. *Even `r ≥ 2`, `p* ≤ m − 2` when `q^(2) ≠ 0^m`:* when `q^(2) ≠ 0^m`, `|q^(2)| ≥ 2` forces `p* ≤ m − 2` and
   `s_{m−2} = 0 ⇒ p* = m − 2`, so `[p* = m − 2] = ¬s_{m−2}` and `[p* ≠ m − 1] = 1`. (At `q^(2) = 0^m` all Server 2
   blocks are identically `0`, so correctness holds regardless.)
4. *`r = 1`, `P_in` truncation to `k ≤ m − 3`:* `P_in` is used only in `h̃_i = P_in ∧ s_{i+1} ∧ q^(2)_{i+1}`, which
   is nonzero only when `|q^(2)| ≥ 2`; since `|q^(2)|` is odd, `|q^(2)| ≥ 3`, forcing `p* ≤ m − 3` and
   `s_{m−3} = 0 ⇒ p* = m − 3`.
5. *Odd `r ≥ 3`, `s_{m−2} = 0` in `P_in` and `d_E`:* when `s_{m−2} = 0` and `|q^(2)|` is odd, `q^(2)` has weight
   exactly `1` (`q^(2) = e_{p*}` with `p* ∈ {m − 2, m − 1}`). Then `q̃_{2, i} = 0` for all `i`, so `P_in` is not
   observed in Part A. In Part B, for any `E ⊆ S` of size `r − 2` (odd): if `p* ∉ S`, every `k ∈ S` has `q^(1)_k = 1`,
   so `β_1 = D mod 2 = 1` and `⊕_{k ∈ E} q^(1)_k = (r − 2) mod 2 = 1`, giving `t_E = 0` (so `P_in` is unobserved and
   may be set to `1` whenever `s_{m−2} = 0`); if `p* ∈ E ⊆ S`, then `q^(1)_{p*} = 0` and all other `k ∈ S` have
   `q^(1)_k = 1`, so `β_1 = (D − 1) mod 2 = 0` and `⊕_{k ∈ E} q^(1)_k = (r − 3) mod 2 = 0`, again giving `t_E = 0`
   (so `[p* ≠ m − 2]` and `[p* ≠ m − 1]` are never observed in `d_E` and may be omitted from `d_E`!).

Therefore the client's reconstruction outputs `Σ_1 ⊕ Σ_2 = a^c_S = x_i` on every database, index, and coin string:
correctness is perfect (`ε_c = 0`). ∎

## 3. Privacy (Perfect, `ε_p = 0`)

Each server `j` holds a deterministic function `DS_j` of `x` and uses no coins, so its view is determined by `q_j`.
`q_1 = z_tail` is uniform on `{0, 1}^{m−1}`, independent of `i`. For every fixed `v`, `q_2 = z_tail ⊕ v_tail` is
likewise uniform on `{0, 1}^{m−1}`, independent of `i`. Thus each server's complete view has the exact same
distribution for every pair of indices `i, i'`: privacy is perfect (`ε_p = 0`). ∎

## 4. Circuits and Exact Gate Counts

Every gate is a Boolean function of at most two input bits (cost 1); wires, fan-out, and constants are free
(rules §3). Every closed-form count below is exact (verified against built circuits with zero dead gates and zero
single-gate ODC findings).

### 4.1 Preprocessing: `G_P,1 = w·Z_1(m, D)` and `G_P,2 = w·Z(m, D)`

Per copy, run the subset zeta transform from `F(y) = a_y` (`|y| = D`) and `F(y) = 0` (`|y| ≠ D`): for
`p = 0, …, m − 1` and each `y` with `y_p = 1`, replace `F(y)` by `F(y) ⊕ F(y ⊕ e_p)` (charged iff both inputs are
non-constant, i.e., upper weight `t = |y ∩ {p, …, m − 1}| ∈ [1, D]` and lower weight
`a = |y ∩ [p]| ≥ D − t + 1`). All `Z(m, D)` gates have distinct input pairs, so none merge.
- **Server 2 (`G_P,2 = w·Z(m, D)`):** every omitted block of Table 2-EVEN satisfies `y_0 = … = y_{m−1−r} = 0`, hence
  `|y| ≤ r < D`, so its zeta output is constant `0` with `0` gates. All `Z(m, D)` gates per copy feed stored bits of
  `DS_2`, giving `G_P,2 = w·Z(m, D)`.
- **Server 1 (`G_P,1 = w·Z_1(m, D)`):** only odd-weight outputs `y` are stored in `DS_1`. A gate at step `p` for `y`
  (`y_p = 1`) feeds some odd-weight final output `z` (agreeing with `y` on `{0, …, p}` and satisfying `z ⊇ y` on
  `{p + 1, …, m − 1}`) iff either `|y|` is odd or some `q > p` has `y_q = 0`. Equivalently, the dead gates skipped
  by Server 1 are precisely those with `y_{p+1} = … = y_{m−1} = 1` (so `t = m − p ≤ D`, i.e., `p ≥ m − D`),
  `a ≥ D − (m − p) + 1`, and `a + (m − p)` even. Counting these gives `Z_1(m, D) = Z(m, D) − Σ_{p=m−D..m−1} Σ_{a=D−(m−p)+1..p, a≡m−p (2)} C(p, a)` per copy, and `G_P,1 = w·Z_1(m, D)` over `w` copies.

### 4.2 Answer Circuits: `G_A,1 = m − 1` and `G_A,2 = 4m − 9` (`r = 1`) or `6m − 12` (`r ≥ 2`)

- **Server 1 (`Answer_1`):** Input `q_1 = (q^(1)_1, …, q^(1)_{m−1})` (`C_q,1 = m − 1`). Compute `¬q^(1)_j` for
  `j = 1, …, m − 1` (`m − 1` NOT gates; every `j` appears in some `F` of size `r ≥ 1`, and every NOT feeds only read
  addresses, so none is absorbable). Each of the `R = V(m − 1, r)` read nodes addresses `DS_1` at base `0` with
  offset wires `q^(1)_j` (`j ∉ F`) or `¬q^(1)_j` (`j ∈ F`) for `j = 1, …, m − 1`, and forwards its `w` bits to `a_1`.
  Thus `G_A,1 = m − 1`, `R_1 = B_1 = R`, `U_1 = C_a,1 = w·R`.
- **Server 2 (`Answer_2`):** Input `q_2 = (q^(2)_1, …, q^(2)_{m−1})` (`C_q,2 = m − 1`).
  1. Reconstruct `q^(2)_0 = (r mod 2) ⊕ q^(2)_1 ⊕ … ⊕ q^(2)_{m−1}` via one XNOR (if `r` odd) or XOR (if `r` even)
     and `m − 3` XORs: `m − 2` gates.
  2. Prefix ORs `s_1 = q^(2)_0` (wire), `s_k = s_{k−1} ∨ q^(2)_{k−1}` for `k = 2, …, m − 2`: `m − 3` gates.
     Notice `s_k = [k > p*]` for all `k = 1, …, m − 2`, including when `q^(2) = 0^m` (`s_k = 0` for all `k`, matching
     `p* = m − 1`).
  3. Global Part-A address wires for `k = 1, …, m − 2` (since Table 2-EVEN uses only bits `y_0, …, y_{m−2}`, coordinate
     `m − 1` is never addressed!):
     - `a_k = q^(2)_k ∨ ¬s_k` (`table 0b1101`, used when `k ∈ E_raw, k − 1 ∉ E_raw`): `m − 2` gates (at `k = 0`, `a_0 = 1` constant).
     - `b_k = q^(2)_k ⊕ s_k` (`table 0b0110`, used when `k ∉ E_raw, k − 1 ∈ E_raw`): `m − 2` gates (at `k = 0`, `b_0 = q^(2)_0`).
     - `c_k = ¬(q^(2)_k ∧ s_k)` (`table 0b0111`, used when `k ∈ E_raw, k − 1 ∈ E_raw`; needed iff `r ≥ 2`): `m − 2` gates if `r ≥ 2`, `0` if `r = 1`.
     For any `E_raw ∈ C([m − 1], r)` and `k ∈ {0, …, m − 2}` (with `−1 ∉ E_raw`), bit `k` of `q^(2) ⊕ 1_{φ(E_raw)}` is
     `q^(2)_k` if `k, k − 1 ∉ E_raw`; `a_k` if `k ∈ E_raw, k − 1 ∉ E_raw`; `b_k` if `k ∉ E_raw, k − 1 ∈ E_raw`; and
     `c_k` if `k, k − 1 ∈ E_raw`. (Verification: for `k < p*`, `q^(2)_k = 0, s_k = 0`, giving `(a_k, b_k, c_k) = (1, 0, 1)`;
     for `k = p*`, `q^(2)_k = 1, s_k = 0`, giving `(1, 1, 1)`; for `k > p*`, `s_k = 1`, giving `(q^(2)_k, ¬q^(2)_k, ¬q^(2)_k)`,
     exact in all cases.) Each of the `C(m − 1, r)` Part-A read nodes uses these wires with constant base `2^(m−1) − 2^(r−1)` (zero gates per read node!).
  4. Part-B inversions `¬q^(2)_j` for `j = 1, …, m − 1` (needed iff `r ≥ 2`, since `r = 1` has only `F = ∅`): `m − 1`
     NOT gates if `r ≥ 2`, `0` if `r = 1`. Each Part-B read node uses constant base `0` on bits `1, …, m − 1`.
  Summing: `G_A,2 = (m − 2) + (m − 3) + (m − 2) + (m − 2) = 4m − 9` for `r = 1`, and
  `(4m − 9) + (m − 2) + (m − 1) = 6m − 12` for `r ≥ 2`. Exhaustive ODC scanning (`checkers/odc_scan.py`) over all
  `2^(m−1)` inputs confirms `0` removable gates on every tested `(m, D)` up to `(14, 7)`.

### 4.3 Query Circuit: `G_Q = Q(m, D)`

`build_query(m, D)` takes the rank `s` (`⌈log₂ C(m, D)⌉` wires) and the `m − 1` fair coins `z_tail = (z_1, …, z_{m−1})`.
It runs the exact uniform structural colex unranking circuit `build_unrank(c, s, m, D)` (identical to the starter's
uniform 5-rule unranker satisfying the whole-range simulation invariant (I1)–(I3) for all odd `D` with `3 ≤ D ≤ m/2`,
proved in the starter and mechanically verified in `costs.small_case_test()` via `check_unrank_invariant` and
`branch_coverage_report`) to produce `v = (v_0, …, v_{m−1})`, and then forms `q_2 = (z_1 ⊕ v_1, …, z_{m−1} ⊕ v_{m−1})`
using `m − 1` XOR/XNOR gates (absorbing any negated output literal `v_j` into XNOR). Because `q_1 = z_tail` is wiring
and `z_0` is formed in `Reconstruct`, `Q(m, D)` is exactly 1 gate less than the starter's `Q(m, D)`.

**Exact `Q(m, D)` values for the 31 listed points:**

| `(m, D)` | `Q(m, D)` | `(m, D)` | `Q(m, D)` | `(m, D)` | `Q(m, D)` | `(m, D)` | `Q(m, D)` |
|---|---:|---|---:|---|---:|---|---:|
| (16, 5) | 765 | (20, 7) | 1,596 | (23, 5) | 1,485 | (23, 9) | 2,669 |
| (27, 11) | 4,379 | (29, 5) | 2,219 | (29, 7) | 3,448 | (32, 13) | 7,560 |
| (33, 9) | 6,050 | (35, 15) | 10,003 | (36, 9) | 7,199 | (36, 15) | 10,864 |
| (40, 17) | 15,183 | (41, 11) | 11,519 | (41, 17) | 16,196 | (43, 13) | 15,056 |
| (45, 19) | 21,702 | (46, 13) | 17,294 | (51, 15) | 24,724 | (52, 23) | 33,921 |
| (53, 17) | 30,429 | (53, 23) | 35,805 | (56, 17) | 34,444 | (56, 25) | 42,491 |
| (60, 19) | 44,372 | (61, 27) | 55,310 | (64, 21) | 55,916 | (65, 29) | 67,347 |
| (66, 21) | 59,930 | (70, 23) | 73,454 | (74, 25) | 89,084 |  |  |

### 4.4 Reconstruction Circuit: `G_R = G_pred(m, D) + G_acc(m, D)`

**Part I — Predicate subcircuit (`G_pred(m, D)` gates).** From client state `(v, z_tail, q_2)`:
1. `q^(1)_0 = ((r + 1) mod 2) ⊕ z_1 ⊕ … ⊕ z_{m−1}` (`m − 2` gates); `q^(2)_0 = q^(1)_0 ⊕ v_0` (`1` gate).
2. Prefix ORs `s_1 = q^(2)_0`, `s_k = s_{k−1} ∨ q^(2)_{k−1}` for `k = 2, …, m − 1` (`m − 2` gates). Subtotal (1)–(2): `2m − 3`.
3. Pivot indicators `e_0 = q^(2)_0`, `e_k = q^(2)_k ∧ ¬s_k` (`table 0b0100`), and `P_in`:
   - `r = 1`: `e_k` for `1 ≤ k ≤ m − 4` (`m − 4` gates); `P_in = (q^(2)_0 ∧ v_0) ∨ ∨_{k=1..m−4}(e_k ∧ v_k) ∨ (¬s_{m−3} ∧ v_{m−3})` (`2m − 5` gates). Subtotal: `3m − 9`.
   - `r ≥ 2` even: `e_k` for `1 ≤ k ≤ m − 3` (`m − 3` gates); `P_in = (q^(2)_0 ∧ v_0) ∨ ∨_{k=1..m−3}(e_k ∧ v_k) ∨ (¬s_{m−2} ∧ v_{m−2})` (`2m − 3` gates). Subtotal: `3m − 6`.
   - `r ≥ 3` odd: `e_k` for `1 ≤ k ≤ m − 3` (`m − 3` gates); `P_in = (q^(2)_0 ∧ v_0) ∨ ∨_{k=1..m−3}(e_k ∧ v_k) ∨ ¬s_{m−2}` (`2m − 4` gates, absorbing `¬s_{m−2}` into the final OR gate `table 0b1101`). Subtotal: `3m − 7`.
4. Shared `β_1`, `π_E`, `g_p`:
   - `r ≥ 2`: `β_1 = ⊕_{p=0..m−1} (v_p ∧ q^(1)_p)` (`2m − 1` gates); `π_E = π_{E \ {max E}} ∧ v_{max E}` for `2 ≤ |E| ≤ r − 1` (`Σ_{s=2..r−1} C(m, s)` gates).
   - `r ≥ 3`: `g_p = (¬v_p) ∧ q^(1)_p` (`table 0b0010`) for `p ∈ [m]` (`m` gates).
5. Server 1 masks `α_1(F)` (`|F| ∈ {r, r − 2, …}`):
   - `r = 1`: `α_1({p}) = q^(2)_p` (`0` gates).
   - `r ≥ 2`: `(2r − 1)·C(m, r)` gates for `|F| = r`; `0` gates for `F = ∅` (`α_1(∅) = β_1`); `2m` gates for `|F| = 1`
     (`(v_p ∧ ¬β_1) ⊕ g_p`, when `r ≥ 3` odd); `(2s + 1)·C(m, s)` gates for each `s ∈ {r − 2, r − 4, …}` with `s ≥ 2`.
6. Server 2 Part A masks `α_{2,ev}(E_raw)` (`E_raw ∈ C([m − 1], r)`):
   - Shifted global wires for `i ∈ [m − 1]`: `ṽ_i = MUX(s_{i+1}, v_i, v_{i+1})` (`3(m − 1)` gates);
     `q̃_{2, i} = s_{i+1} ∧ q^(2)_{i+1}` for `0 ≤ i ≤ m − 3`, and for `i = m − 2`: `q^(2)_{m−1}` (`0` gates) if `r` is
     even, else `s_{m−1} ∧ q^(2)_{m−1}` (`1` gate); `h̃_i = P_in ∧ q̃_{2, i}` (`m − 1` gates);
     `ũ_i = ṽ_i ⊕ h̃_i` ONLY for `r − 1 ≤ i ≤ m − 2` (since `max E_raw ≥ r − 1`: `m − r` gates, avoiding `r − 1` dead gates!).
   - For `r = 1`: `α_{2,ev}({i}) = ũ_i` (`0` gates).
   - For `r ≥ 2`: extendable prefix products `π̃_A = π̃_{A \ {max A}} ∧ ṽ_{max A}` for `2 ≤ s ≤ r − 1` over
     `A ⊆ {0, …, (m − 2) − (r − 1 − s)}` (`Σ_{s=2..r−1} C(m − 1 − (r − 1 − s), s)` gates, zero dead prefixes), plus
     `(2r − 1)·C(m − 1, r)` gates for `α_{2,ev}(E_raw)`.
7. Server 2 Part B masks `α_{2,od}(F)` (`|F| ∈ {r − 1, r − 3, …}`):
   - `r = 1`: `α_{2,od}(∅) = 1` (constant, `0` gates).
   - `r = 2`: `w_ev(∅) = ¬(P_in ∧ β_1)` (`1` NAND gate); `α_{2,od}({p}) = v_p ⊕ (w_ev(∅) ∧ q^(2)_p)` (`2m` gates).
   - `r ≥ 3`:
     - `t_E` on extendable subsets of `{1, …, m − 1}` (`Σ_{s=1..r−2} C((m − 1) − max(0, r − 3 − s), s)` XOR gates;
       for `0 ∈ E`, reuse `t_{E \ {0}}` with negated polarity absorbed into `dt`).
     - `d_E` on extendable subsets of `{0, …, m − 3}` (for odd `r ≥ 3`, omitting `{m − 2, m − 1}`:
       `Σ_{s=1..r−2} C((m − 2) − max(0, max(0, r − 4) − s), s)` gates) or `{0, …, m − 2}` (for even `r ≥ 4`, omitting
       `m − 1` and using `s_{m−2}` for `m − 2`: `Σ_{s=1..r−2} C((m − 1) − max(0, r − 3 − s), s)` gates).
     - `w_ev(E) = π_E ∧ ¬(d_{E_d} ∧ t_E)` for all `|E| = r − 2`: `2·C(m, r − 2)` gates.
     - `|F| = r − 1`: `(2r − 2)·C(m, r − 1)` gates.
     - `|F| = r − 3`: `2m − 1` gates if `r = 3` (XNOR absorbs the leading `1 ⊕`); `2(m − 1)·m` gates if `r = 4`
       (starting from `q^(1)_{p_0}`); `(2m − 1)·C(m, r − 3)` gates if `r ≥ 5` (combining `π_F ⊕ (π_{F \ {a}} ∧ q^(2)_a) = π_{F \ {a}} ∧ q^(1)_a`).
     - `|F| ≤ r − 5` (`r ≥ 5`): `0` gates for `F = ∅` (odd `r ≥ 5`, where `¬β_1` is absorbed into the `w` block-AND
       gates in accumulation); `2m` gates for `|F| = 1` (even `r ≥ 6`); `(2s + 1)·C(m, s)` gates for `2 ≤ s ≤ r − 5`.

All subcircuit wires are distinct and no gates merge or go dead (`created == reachable == G_pred(m, D)` verified
mechanically across all `r = 1, 2, 3, 4, 5, 6, 7` in `costs.small_case_test()`).

**Part II — Block masking, accumulation, and bit selection (`G_acc(m, D)` gates).**
- For `r ≥ 2`, all `2R` received blocks have non-constant 1-bit masks (for odd `r ≥ 5`, block `F = ∅` on Server 2
  absorbs `¬β_1` directly into the `w` two-input gates `(¬β_1) ∧ b_j`, `table 0b0010`), costing `w·(2R)` masking gates
  plus `w·(2R − 1)` bitwise XOR gates = `w·(4R − 1)` gates.
- For `r = 1`, `α_{2,od}(∅) = 1` is constant, so that single block is unmasked, costing `w·(2R − 1)` masking gates
  plus `w·(2R − 1)` XOR gates = `w·(4R − 2)` gates.
- Selecting bit `c ∈ [w]` via a `w`-to-1 multiplexer tree costs `3·(w − 1)` gates.

Thus `G_R = G_pred(m, D) + w·(4R − 1 − 1[r = 1]) + 3·(w − 1)`.

## 5. No-Padding Verification (Rules §5, Kinds 1–5)

1. **Kind 1 (unused stored bits):** Lemma 3 proves every single stored block of `DS_1` (`2^(m−1)` blocks) and `DS_2`
   (`2^m − 2^(r−1)` blocks) is read on at least one valid execution, and every bit of every read block feeds an answer
   output wire (`U_j = w·R`).
2. **Kind 2 (ignored/duplicate message bits):** `q_1` and `q_2` are `(m − 1)` independent uniform bits, every bit used
   by its recipient; all `R` answer blocks per server are distinct on every execution and every block has a non-constant
   reconstruction mask (except `F = ∅` at `r = 1`, which is unmasked and always XORed into the output).
3. **Kind 3 (removable gates/reads):** Every circuit has zero dead gates, zero absorbable standalone NOT gates, and
   zero single-gate `{0, 1, a, ¬a, b, ¬b}` ODC-removable gates, verified exhaustively via `checkers/odc_scan.py` on
   `Query` (`(6,3)..(14,7)`), `Answer_2` (`(6,3)..(14,7)`), and `Reconstruct` predicates (`(6,3), (7,3), (8,3)` even
   under `full=True`, `(10,5)` exhaustively over all 129,024 `(S, z)` vectors, and `(14,7), (16,7), (18,9)` with
   boundary-targeted `p* ∈ [m]` + random sweeps).
4. **Kind 4 (static duplicate reads):** All `R` block addresses read by each server are pairwise distinct on every
   execution (Lemma 3).
5. **Kind 5 (error-only subcircuits):** `ε_c = ε_p = 0`.

## 6. Native Points and Verification Script (`costs.py`)

`costs.py` evaluates the exact expressions of §0 for all 31 `(m, D)` pairs from `(16, 5)` through `(74, 25)` covering
`n = 10^9, …, 10^24`, with headline candidate `m51D15` (padded to `n = 10^17`). `costs.small_case_test()` runs:
1. Exhaustive verification of `build_query` over all valid `(s, z_tail)` on all 10 `SMALL_CASES` (993M+ wire checks),
   mechanical verification of `(I1)–(I3)`, and 100% branch coverage over all 31 `PARAMS`.
2. Exact built-circuit verification of `Preprocess_1` (`Z_1`), `Preprocess_2` (`Z`), `Answer_2` (`GA2`, plus full
   block coverage and distinctness), `Reconstruct` predicates (`G_pred`, across `r = 1, 2, 3, 4, 5, 6`), and
   end-to-end exact recovery of `a_S` over all `2^{C(m,D)}` databases via linearity on `(6,3), (7,3), (8,3), (10,5), (14,7)`.

## 7. Relation to Published Work

- **Prior work.** Builds on Henzinger and Ragavan, *Two-Server Private Information Retrieval in Sublinear Time and
  Quasilinear Space* (EUROCRYPT 2026; ePrint 2025/2008, Construction 3.1 / Theorem 3.8) and the challenge's starter
  `fd-table-4KiB` formulation.
- **What is new here.** (1) Applying Euler's homogeneous identity over `F_2` together with fixed-parity masking
  `|z| ≡ r + 1 (mod 2)` (`m − 1` coins and `(m − 1)`-bit queries); (2) Server 1's odd-weight half-table `DS_1`
  (`S_1 = w·2^(m−1)`) with dead-gate-pruned subset zeta transform `Z_1(m, D)`; (3) Server 2's pivot-`p*` elimination
  with `O(m)` global address wires (zero gates per read node) and trimmed even-weight sub-table (`S_2 = w·(2^m − 2^(r−1))`);
  and (4) the exact ODC-irredundant client reconstruction predicate circuit `G_pred(m, D)`, cutting `R_1 = R_2` from
  `V(m, r)` to `V(m − 1, r)` (`−13.39%` in `W` and `C`, `−13.37%` in `L`, and strictly lower `S` and `P` at `n = 10^17`).
