module

public import NondegenerateSums

/-!
# Solution: Non-degenerate sums of fractions and a symmetric equation
# with reciprocals

Same declarations, names and types as `Challenge.lean`; proofs delegate
to the corresponding library theorems in the `SumsFractions` namespace.
Theorem names are at root in both files because redeclaring
`SumsFractions.<name>` after importing the library is a duplicate
declaration; the definitions are `SumsFractions.*` on both sides.
-/

@[expose] public section

open SumsFractions

/-- Theorem 1.1 (`thm:equation`) of the paper. Conditional only on the
explicit hypotheses `hBK` and `hHB`. -/
theorem thm_equation (hBK : BKHypothesis) (hHB : HBHypothesis) :
    ∀ r : ℕ, 2 ≤ r → ∀ ε : ℝ, 0 < ε →
      (∀ N : ℕ, 1 ≤ N → (N / 6) * N ^ (r - 2) ≤ Fr r N) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
        (Fr r N : ℝ) ≤ C * (N : ℝ) ^ ((r : ℝ) - 1 + ε) :=
  SumsFractions.assembly_thm_equation hBK hHB

/-- Corollary 1.2 (`cor:equation`) of the paper. Conditional only on
the explicit hypotheses `hBK` and `hHB`. -/
theorem cor_equation (hBK : BKHypothesis) (hHB : HBHypothesis) :
    ∀ r : ℕ, 2 ≤ r → ∀ ε : ℝ, 0 < ε →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
        (Jr r N : ℝ) ≤ C * (N : ℝ) ^ ((r : ℝ) - 1 + ε)) ∧
      ((∀ N : ℕ, (N / 2) * ((N / 2) - 1) ≤ Jr 3 N) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
          (Jr 3 N : ℝ) ≤ C * (N : ℝ) ^ (2 + ε)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
        |(Ir r N : ℝ) - (r.factorial : ℝ) * (N : ℝ) ^ r| ≤
          C * (N : ℝ) ^ ((r : ℝ) - 1 + ε)) :=
  SumsFractions.assembly_cor_equation hBK hHB

/-- Theorem 1.3 (`thm:fractions`) of the paper, main bound.
Unconditional; this is `FractionsHypothesis` of
`NondegenerateSums/Section5.lean` unfolded, proved in
`NondegenerateSums/Assembly.lean`. -/
theorem thm_fractions :
    ∀ k : ℕ, Even k → 6 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ n Q : Fin k → ℝ, (∀ i, 1 ≤ n i) → (∀ i, 1 ≤ Q i) →
        (fracCount k n Q : ℝ) ≤ C * (YStar n Q) ^ ε *
          (rhoStar n Q) ^ ((k : ℝ) / 2 - 1) * ∏ i, n i :=
  SumsFractions.fractionsHypothesis_of_section3

/-- Proposition `prop:blockh` (§4) of the paper. Unconditional. -/
theorem prop_blockh {r : ℕ} (hr : 3 ≤ r) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (B : Box (2 * r)),
      ∀ R : ℝ, 1 ≤ R → (∀ b, varrho B b ≤ R) →
      (boxCount B : ℝ) ≤ C * Ybox B ^ ε * R ^ (r - 1) * ∏ b, B.n b :=
  SumsFractions.prop_blockh_unconditional hr
