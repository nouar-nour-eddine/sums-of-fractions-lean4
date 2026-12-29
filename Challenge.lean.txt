module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order

/-!
# Challenge: Non-degenerate sums of fractions and a symmetric equation
# with reciprocals

Palomar challenge surface for the Lean 4 formalization of Nour Eddine
Nouar's paper *Non-degenerate sums of fractions and a symmetric equation
with reciprocals* (Zenodo https://doi.org/10.5281/zenodo.25550487).

This file is self-contained: it imports only Mathlib, embeds exactly
the 25 definitions that the headline statements below need — 24 from
the project's `NondegenerateSums/Defs.lean` and `fracCount` from
`NondegenerateSums/Section5.lean`, 25 in total — and states the
headline results with
`sorry` proofs. The 25 definition bodies are verbatim; their
docstrings are verbatim except `fracCount`'s, which has no docstring
in `Section5.lean` and whose docstring here is newly written. The
corresponding `Solution.lean` proves the same declarations, with
identical names and types, from the library. Auditing this file against
the paper is the intended check; no fidelity beyond what is written
here is claimed.

Headline results stated: Theorem 1.1 (`thm_equation`), Corollary 1.2
(`cor_equation`), Theorem 1.3 (`thm_fractions`, main bound), and
Proposition `prop:blockh` (§4) (`prop_blockh`).

Conditionality is explicit, exactly as cited in the paper:
`thm_equation` and `cor_equation` take the hypotheses `BKHypothesis`
(Bloom–Kuperberg, Theorem 3 of [BK], quoted in §1.2 of the paper, as a
`Prop` defined below) and `HBHypothesis` (Heath-Brown's bound for
Cayley's cubic surface [HB], used in Lemma `lem:counts`, §5, as a
`Prop` defined below). Neither is an axiom; both are hypotheses of the
statements as written. `thm_fractions` and `prop_blockh` are
unconditional. One bundling qualification: in the paper the lower
bounds in Theorem 1.1 and Corollary 1.2(ii) are unconditional
constructions, but as formalized here they are delivered only given
`hBK` and `hHB`, because each headline statement bundles its lower
and upper bounds under the same hypotheses.

Not stated here, declared plainly: Remark 4.6 (`rem:k4`, why the proof
does not work for `k = 4`) and Remark 5.3 (`rem:Jr`, discussion of the
order of `J_r(N)` for `r ≥ 4`) are outside this formalization, as are
the introductory discussion statements (earlier bounds of Konyagin–
Korolev, the quoted `r = 2` estimate, and the comparison with other
preprints). The "in particular" sentence of Theorem 1.3 (the special
case `n_i = n`, `Q_i = Q`) is not a separate formal statement; the
general bound from which the paper derives it is `thm_fractions`
below. The equality `J_3(N) = N^{2+o(1)}` in Corollary 1.2(ii) is
encoded by the two bounds stated in `cor_equation`, as in the paper.

Conventions a reader must audit (from `Defs.lean`): the paper's
`[k] = {1, …, k}` is `Fin k`; subsets are `Finset (Fin k)`. The
paper's `ℕ = {1, 2, …}` (Notation, §1.4); Lean's `ℕ` contains `0`, so
positivity `1 ≤ q i` is stated explicitly wherever the paper has
`q ∈ ℕ^k`. The condition `(a_i, q_i) = 1` is
`Nat.Coprime (a i).natAbs (q i)`. Counts (`I_r, F_r, J_r, N(𝔅)`, the
count in Theorem 1.3, and the two external-input counts) are
`Nat.card` of the literal subtype. A bound `f ≪_{r,ε} g` is encoded
as: for every `ε > 0` there is a constant `C ≥ 0`, depending only on
the subscript parameters, with `f ≤ C * g` in the stated range.
Floors `⌊N/6⌋`, `⌊N/2⌋` are natural division `N / 6`, `N / 2`.
Junk-value conventions outside the stated ranges, disclosed for the
audit: `Nat.card` of an infinite subtype is `0` in Lean (the counts
below are finite in range; for `boxCount`, Section 3 proves
`boxCount B = (boxSolutions B).card`, a `Finset` card, so it is not
the infinite-type trap); `eCount` at empty `S` or non-prime `p` and
`gFactor` at some `q_i = 0` take their literal Lean values and are
only used at non-empty `S`, prime `p`, `q_i ≥ 1`; suprema `⨆` over
`Fin 0` are `0` and occur only at `k ≥ 6` in the statements. The
field `Box.G` is constrained only at `S ∈ 𝒮_k` and is unconstrained
outside `𝒮_k`, but `Gamma` and `boxCount` read only `S ∈ 𝒮_k`, so
the extra data cannot affect any statement. `fracSum` at some
`q_i = 0` silently uses Lean's convention `x / 0 = 0` in `ℚ`, which
occurs only outside the stated ranges (`q_i ≥ 1` wherever `fracSum`
is used in a headline statement).
Natural subtraction occurs in `r - 2`, `r - 1`, `(N / 2) - 1` and the
`BKHypothesis` exponents `(j ± 1) / 2` (exact natural division at odd
`j`, as the hypothesis requires); it is exact in every stated range.
Real powers `(N : ℝ) ^ ((r : ℝ) - 1 + ε)`, `(YStar n Q) ^ ε` are
`Real.rpow`; integer powers such as `N ^ (r - 2)`, `R ^ (r - 1)` and
`(Real.log Q) ^ A` are monoid powers. The two are not interchangeable
and are used as written.
-/

@[expose] public section

noncomputable section

namespace SumsFractions

variable {k : ℕ}

/-! ## Definitions

Bodies verbatim: 24 from `NondegenerateSums/Defs.lean` and
`fracCount` from `NondegenerateSums/Section5.lean`, 25 in total;
docstrings verbatim except `fracCount`'s, which is newly written. -/

/-- `𝒮_k`, the family of subsets of `[k]` with at least two elements
(Notation, §1.4). -/
def Sk (k : ℕ) : Finset (Finset (Fin k)) :=
  Finset.univ.powerset.filter (fun S => 2 ≤ S.card)

/-- The subsum `∑_{i ∈ I} a_i / q_i`, as a rational number. -/
def fracSum (a : Fin k → ℤ) (q : Fin k → ℕ) (I : Finset (Fin k)) : ℚ :=
  ∑ i ∈ I, (a i : ℚ) / (q i : ℚ)

/-- A solution of `∑_{i=1}^k a_i/q_i = 0` is *non-degenerate* if
`∑_{i ∈ I} a_i/q_i ≠ 0` for every non-empty proper subset `I` of `[k]`
(§1.2, as in [BK, Section 4.1]). -/
def NonDegenerate (a : Fin k → ℤ) (q : Fin k → ℕ) : Prop :=
  ∀ I : Finset (Fin k), I.Nonempty → I ≠ Finset.univ → fracSum a q I ≠ 0

/-- A *rational solution* is a pair `(a, q) ∈ ℤ^k × ℕ^k` with
`(a_i, q_i) = 1` for all `i` and `∑_{i=1}^k a_i/q_i = 0` (§2.1).
The paper's `ℕ = {1, 2, …}` is the explicit `1 ≤ q i`. -/
def RationalSolution (a : Fin k → ℤ) (q : Fin k → ℕ) : Prop :=
  (∀ i, 1 ≤ q i) ∧ (∀ i, Nat.Coprime (a i).natAbs (q i)) ∧
    fracSum a q Finset.univ = 0

/-- `I_ℓ(p) = {i ∈ [k] : p^ℓ ∣ q_i}` (§2.1). -/
def levelSet (q : Fin k → ℕ) (p ℓ : ℕ) : Finset (Fin k) :=
  Finset.univ.filter (fun i => p ^ ℓ ∣ q i)

/-- `e_p(S) = #{ℓ ≥ 1 : I_ℓ(p) = S}` (§2.1), for non-empty `S`. -/
def eCount (q : Fin k → ℕ) (p : ℕ) (S : Finset (Fin k)) : ℕ :=
  {ℓ : ℕ | 1 ≤ ℓ ∧ levelSet q p ℓ = S}.ncard

/-- `g_S = g_S(q) = ∏_p p^{e_p(S)}` (§2.1), for non-empty `S`.
The product is taken over the primes dividing some `q_i`; for every other
prime `e_p(S) = 0` when `S` is non-empty, so this is the paper's product. -/
def gFactor (q : Fin k → ℕ) (S : Finset (Fin k)) : ℕ :=
  ∏ p ∈ (∏ i, q i).primeFactors, p ^ eCount q p S

/-- A *box* `𝔅` is given by powers of two `G_S ≥ 1`, `S ∈ 𝒮_k`, and real
numbers `n_i ≥ 1`, `i ∈ [k]` (§3.1). -/
structure Box (k : ℕ) where
  G : Finset (Fin k) → ℕ
  hG : ∀ S ∈ Sk k, (∃ t : ℕ, G S = 2 ^ t) ∧ 1 ≤ G S
  n : Fin k → ℝ
  hn : ∀ i, 1 ≤ n i

/-- `Γ_i = ∏_{S ∋ i} G_S`, the product over the `S ∈ 𝒮_k` containing `i`
(§3.1). -/
def Gamma (B : Box k) (i : Fin k) : ℝ :=
  ∏ S ∈ (Sk k).filter (fun S => i ∈ S), (B.G S : ℝ)

/-- `ϱ_i = Γ_i / n_i` (§3.1). -/
def varrho (B : Box k) (i : Fin k) : ℝ :=
  Gamma B i / B.n i

/-- `Y = max(2, Γ_1, …, Γ_k, n_1, …, n_k)` (§3.1). -/
def Ybox (B : Box k) : ℝ :=
  max 2 (max (⨆ i, Gamma B i) (⨆ i, B.n i))

/-- `N(𝔅)`, the number of non-degenerate rational solutions `(a, q)` with
`G_S ≤ g_S(q) < 2G_S` for all `S ∈ 𝒮_k` and `|a_i| ≤ n_i` for all `i`
(§3.1). -/
def boxCount (B : Box k) : ℕ :=
  Nat.card {p : (Fin k → ℤ) × (Fin k → ℕ) //
    RationalSolution p.1 p.2 ∧ NonDegenerate p.1 p.2 ∧
    (∀ S ∈ Sk k, B.G S ≤ gFactor p.2 S ∧ gFactor p.2 S < 2 * B.G S) ∧
    ∀ i, |(p.1 i : ℝ)| ≤ B.n i}

/-- `ρ* = max(1, max_i Q_i/n_i)` (Theorem `thm:fractions`, §1.2). -/
def rhoStar (n Q : Fin k → ℝ) : ℝ :=
  max 1 (⨆ i, Q i / n i)

/-- `Y* = max(2, Q_1, …, Q_k, n_1, …, n_k)`
(Theorem `thm:fractions`, §1.2). -/
def YStar (n Q : Fin k → ℝ) : ℝ :=
  max 2 (max (⨆ i, Q i) (⨆ i, n i))

/-- The number of non-degenerate solutions counted in Theorem 1.3
(`thm:fractions`, §1.2): pairs `(a, q) ∈ ℤ^k × ℕ^k` with
`∑_i a_i/q_i = 0`, `(a_i, q_i) = 1`, `0 < |a_i| ≤ n_i` and
`q_i ≤ Q_i` (the positivity `1 ≤ q_i` is in `RationalSolution`). -/
def fracCount (k : ℕ) (n Q : Fin k → ℝ) : ℕ :=
  Nat.card {p : (Fin k → ℤ) × (Fin k → ℕ) //
    RationalSolution p.1 p.2 ∧ NonDegenerate p.1 p.2 ∧
    ∀ i, 0 < |p.1 i| ∧ |(p.1 i : ℝ)| ≤ n i ∧ (p.2 i : ℝ) ≤ Q i}

/-- A solution of `1/x_1 + … + 1/x_r = 1/y_1 + … + 1/y_r` with
`1 ≤ x_i, y_i ≤ N` (equation (1.1), §1.1). -/
def EqSolution (r N : ℕ) (x y : Fin r → ℕ) : Prop :=
  (∀ i, 1 ≤ x i ∧ x i ≤ N) ∧ (∀ i, 1 ≤ y i ∧ y i ≤ N) ∧
    (∑ i, (1 : ℚ) / (x i : ℚ)) = ∑ i, (1 : ℚ) / (y i : ℚ)

/-- A solution `(x, y)` is *trivial* if `(y_1, …, y_r)` is a permutation
of `(x_1, …, x_r)` (§1.1). -/
def Trivial {r : ℕ} (x y : Fin r → ℕ) : Prop :=
  ∃ σ : Equiv.Perm (Fin r), ∀ i, y i = x (σ i)

/-- A solution is *irreducible* if no `x_i` is equal to a `y_j` (§1.1). -/
def Irreducible {r : ℕ} (x y : Fin r → ℕ) : Prop :=
  ∀ i j, x i ≠ y j

/-- `I_r(N)`, the number of all solutions (§1.1). -/
def Ir (r N : ℕ) : ℕ :=
  Nat.card {p : (Fin r → ℕ) × (Fin r → ℕ) // EqSolution r N p.1 p.2}

/-- `F_r(N)`, the number of non-trivial solutions (§1.1). -/
def Fr (r N : ℕ) : ℕ :=
  Nat.card {p : (Fin r → ℕ) × (Fin r → ℕ) //
    EqSolution r N p.1 p.2 ∧ ¬Trivial p.1 p.2}

/-- `J_r(N)`, the number of irreducible solutions (§1.1). -/
def Jr (r N : ℕ) : ℕ :=
  Nat.card {p : (Fin r → ℕ) × (Fin r → ℕ) //
    EqSolution r N p.1 p.2 ∧ Irreducible p.1 p.2}

/-- The number of solutions of `∑_i a_i/q_i ∈ ℤ` with `(a_i, q_i) = 1`,
`|a_i| ≤ n` and `q_i ≤ Q`, counted in [BK, Theorem 3] as quoted in §1.2
and used in Lemma `lem:counts` (odd `j`, with `n = 1`, `Q = N ≥ 2`). -/
def bkCount (j : ℕ) (n Q : ℝ) : ℕ :=
  Nat.card {p : (Fin j → ℤ) × (Fin j → ℕ) //
    (∀ i, 1 ≤ p.2 i) ∧ (∀ i, Nat.Coprime (p.1 i).natAbs (p.2 i)) ∧
    (∀ i, |(p.1 i : ℝ)| ≤ n) ∧ (∀ i, (p.2 i : ℝ) ≤ Q) ∧
    ∃ m : ℤ, fracSum p.1 p.2 Finset.univ = (m : ℚ)}

/-- **Hypothesis `hBK`** — Bloom–Kuperberg [BK, Theorem 3], in the form
quoted in §1.2: for odd `k ≥ 3`, the number of all solutions of
`∑_i a_i/q_i ∈ ℤ` with `(a_i, q_i) = 1`, `|a_i| ≤ n ≤ Q` and `q_i ≤ Q`
is `≪_k (log Q)^{O_k(1)} n^{(k+1)/2} Q^{(k-1)/2}`.
The implied constant and the exponent of `log Q` depend only on `k`;
the range is restricted to `Q ≥ 2`, the range in which the paper uses it
(Lemma `lem:counts`: "this is the range in which [BK, Theorem 3] is
stated", with `n = 1` and `Q = N`). -/
def BKHypothesis : Prop :=
  ∀ j : ℕ, Odd j → 3 ≤ j →
    ∃ C : ℝ, ∃ A : ℕ, 0 ≤ C ∧
      ∀ n Q : ℝ, 1 ≤ n → n ≤ Q → 2 ≤ Q →
        (bkCount j n Q : ℝ) ≤
          C * (Real.log Q) ^ A * n ^ ((j + 1) / 2) * Q ^ ((j - 1) / 2)

/-- The integer points counted by Heath-Brown [HB] as used in Lemma
`lem:counts` (§5): `ξ ∈ ℤ^4` with `0 < |ξ_i| ≤ B`, on Cayley's cubic
surface `∑_i ∏_{i' ≠ i} X_{i'} = 0`, with coprime coordinates, lying on
none of its nine lines `X_i = X_{i'} = 0` and
`X_{i_1} + X_{i_2} = X_{i_3} + X_{i_4} = 0`.
The six lines `X_i = X_{i'} = 0` are excluded by `0 < |ξ_i|` for all `i`
(on the surface, one vanishing coordinate forces a second one); the three
remaining lines are the three displayed pair conditions. -/
def hbCount (B : ℕ) : ℕ :=
  Nat.card {ξ : Fin 4 → ℤ //
    (∀ i, 0 < |ξ i| ∧ |ξ i| ≤ (B : ℤ)) ∧
    (∑ i, ∏ i' ∈ Finset.univ \ {i}, ξ i') = 0 ∧
    (∀ d : ℕ, (∀ i, (d : ℤ) ∣ ξ i) → d = 1) ∧
    ¬(ξ 0 + ξ 1 = 0 ∧ ξ 2 + ξ 3 = 0) ∧
    ¬(ξ 0 + ξ 2 = 0 ∧ ξ 1 + ξ 3 = 0) ∧
    ¬(ξ 0 + ξ 3 = 0 ∧ ξ 1 + ξ 2 = 0)}

/-- **Hypothesis `hHB`** — Heath-Brown [HB] on Cayley's cubic surface, in
the form used in Lemma `lem:counts` (§5): the number of points counted by
`hbCount B` is `≪ B (log B)^6`, hence `≪ B (log 2B)^6` for all `B ≥ 1`
(the paper's own derivation: "as this number is bounded for bounded `B`,
it is `≪ B (log 2B)^6` for all `B ≥ 1`"). The hypothesis is stated in
this final form, for `B ≥ 1`. -/
def HBHypothesis : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ B : ℕ, 1 ≤ B →
      (hbCount B : ℝ) ≤ C * (B : ℝ) * (Real.log (2 * B)) ^ 6

end SumsFractions

end

open SumsFractions

/-! ## Headline statements

Theorem names are at root in both `Challenge.lean` and `Solution.lean`
because redeclaring `SumsFractions.<name>` after importing the library
is a duplicate declaration; the definitions are `SumsFractions.*` on
both sides. -/

/-- Theorem 1.1 (`thm:equation`) of the paper: for `r ≥ 2` and
`ε > 0`, `⌊N/6⌋ N^{r-2} ≤ F_r(N) ≪_{r,ε} N^{r-1+ε}` for `N ≥ 1`.
Conditional only on the explicit hypotheses `hBK` and `hHB`. -/
theorem thm_equation (hBK : BKHypothesis) (hHB : HBHypothesis) :
    ∀ r : ℕ, 2 ≤ r → ∀ ε : ℝ, 0 < ε →
      (∀ N : ℕ, 1 ≤ N → (N / 6) * N ^ (r - 2) ≤ Fr r N) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
        (Fr r N : ℝ) ≤ C * (N : ℝ) ^ ((r : ℝ) - 1 + ε) := by
  sorry

/-- Corollary 1.2 (`cor:equation`) of the paper: (i)
`J_r(N) ≪_{r,ε} N^{r-1+ε}`; (ii) `⌊N/2⌋(⌊N/2⌋-1) ≤ J_3(N)
≪_ε N^{2+ε}`; (iii) `I_r(N) = r! N^r + O_{r,ε}(N^{r-1+ε})`.
Conditional only on the explicit hypotheses `hBK` and `hHB`. -/
theorem cor_equation (hBK : BKHypothesis) (hHB : HBHypothesis) :
    ∀ r : ℕ, 2 ≤ r → ∀ ε : ℝ, 0 < ε →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
        (Jr r N : ℝ) ≤ C * (N : ℝ) ^ ((r : ℝ) - 1 + ε)) ∧
      ((∀ N : ℕ, (N / 2) * ((N / 2) - 1) ≤ Jr 3 N) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
          (Jr 3 N : ℝ) ≤ C * (N : ℝ) ^ (2 + ε)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
        |(Ir r N : ℝ) - (r.factorial : ℝ) * (N : ℝ) ^ r| ≤
          C * (N : ℝ) ^ ((r : ℝ) - 1 + ε)) := by
  sorry

/-- Theorem 1.3 (`thm:fractions`) of the paper, main bound: for even
`k ≥ 6`, `n_i ≥ 1`, `Q_i ≥ 1` and `ε > 0`, the number of
non-degenerate solutions of `∑_i a_i/q_i = 0` with `q_i ≤ Q_i`,
`(a_i, q_i) = 1`, `0 < |a_i| ≤ n_i` is
`≪_{k,ε} (Y*)^ε (ρ*)^{k/2-1} ∏_i n_i`. Unconditional. The paper's
"in particular" special case `n_i = n`, `Q_i = Q` is not a separate
formal statement. -/
theorem thm_fractions :
    ∀ k : ℕ, Even k → 6 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ n Q : Fin k → ℝ, (∀ i, 1 ≤ n i) → (∀ i, 1 ≤ Q i) →
        (fracCount k n Q : ℝ) ≤ C * (YStar n Q) ^ ε *
          (rhoStar n Q) ^ ((k : ℝ) / 2 - 1) * ∏ i, n i := by
  sorry

/-- Proposition `prop:blockh` (§4) of the paper: for `r ≥ 3`
(`k = 2r`), `ε > 0` there is `C > 0` such that for every box `𝔅` and
every `R ≥ 1` with `ϱ_b ≤ R` for all `b`,
`N(𝔅) ≤ C · Y^ε · R^{r-1} · ∏_b n_b`, i.e.
`N(𝔅) ≪_{k,ε} Y^ε R^{k/2-1} ∏_b n_b`. Unconditional. -/
theorem prop_blockh {r : ℕ} (hr : 3 ≤ r) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (B : Box (2 * r)),
      ∀ R : ℝ, 1 ≤ R → (∀ b, varrho B b ≤ R) →
      (boxCount B : ℝ) ≤ C * Ybox B ^ ε * R ^ (r - 1) * ∏ b, B.n b := by
  sorry
