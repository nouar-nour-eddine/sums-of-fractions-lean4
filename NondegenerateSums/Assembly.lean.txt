module

public import NondegenerateSums.Section3
public import NondegenerateSums.Section4
public import NondegenerateSums.Section5
public import NondegenerateSums.AssemblyFractions

@[expose] public section

/-!
# Assembly — discharge of the Section 3 hypotheses in `prop:blockh`

Assembly step for "Non-degenerate sums of fractions and a symmetric
equation with reciprocals" (Zenodo 25550487 v1).

What this file proves, with no adapter and no patching:

* `blockHypothesis_of_section3` : `BlockHypothesis r` for every `r`,
  discharged from Section 3's `prop_block` (retargeted onto the project's
  `Defs.lean`).  The only conversions are: packaging `X, Z` with the
  disjointness/union/cardinality hypotheses into Section 3's local
  `Partition` structure (Defs.lean has no partition structure), and
  unfolding the project's `Xi`, whose definition is literally the
  expanded product in `prop_block`'s conclusion.  No statement is
  weakened, strengthened, or silently adapted.
* `termsHypothesis_of_section3` : `TermsHypothesis r` for every `r`,
  discharged from Section 3's `lem_terms` with the explicit witness
  `eL X Z o` (the paper's `e_L(S)`, local to Section 3).
* `prop_blockh_unconditional` : `prop:blockh` with NO Section 3
  hypotheses remaining.
* `fractionsHypothesis_of_section3` : `FractionsHypothesis`
  (Section5.lean, exactly as written there) discharged by direct
  application of `fractionsHypothesis_of_block_terms`
  (AssemblyFractions.lean) to `blockHypothesis_of_section3` and
  `termsHypothesis_of_section3` at every `r`.  Its signature
  `(hblock : ∀ r, BlockHypothesis r) (hterms : ∀ r, TermsHypothesis r)
  : FractionsHypothesis` was checked literally against the published
  signature, and `FractionsHypothesis` is the same Section 5
  definition (AssemblyFractions.lean imports Section5); no adapter.
* `assembly_thm_equation` / `assembly_cor_equation` : the final
  `thm:equation` / `cor:equation` statements, taking ONLY the explicit
  external hypotheses `hBK : BKHypothesis` and `hHB : HBHypothesis`.
  `hFrac` is discharged above; no other hypothesis remains.

The two known formulation differences between `FractionsHypothesis`
and the `thm:fractions` statement are: local `fracCount` vs inline
`Nat.card` (same predicate, equality by unfolding proved in
AssemblyFractions.lean), and the paper's "in particular" clause absent
from `FractionsHypothesis` (design decision: prove
`FractionsHypothesis` exactly as written in Section5.lean).
Neither is silently adapted here.

No axioms are declared in this file; external inputs remain the
explicit hypotheses `BKHypothesis`/`HBHypothesis` of Defs.lean.
-/

namespace SumsFractions

open Finset

/-- Discharge of Section 4's `BlockHypothesis` from Section 3's
`prop_block`.  `Xi` is unfolded to its literal definition, which is
exactly the expanded product in `prop_block`'s conclusion. -/
theorem blockHypothesis_of_section3 (r : ℕ) : BlockHypothesis r := by
  intro hr ε hε
  obtain ⟨C, hC, hbound⟩ := prop_block hr hε
  refine ⟨C, hC, fun B X Z peel o hdisj hunion hXcard hZcard => ?_⟩
  have h := hbound B ⟨X, Z, hdisj, hunion, hXcard, hZcard⟩ peel o
  unfold Xi
  refine h.trans_eq ?_
  ring

/-- Discharge of Section 4's `TermsHypothesis` from Section 3's
`lem_terms`, with witness `eL X Z o`. -/
theorem termsHypothesis_of_section3 (r : ℕ) : TermsHypothesis r := by
  intro B X Z o hdisj hunion hXcard hZcard
  exact ⟨eL X Z o, fun L hL =>
    lem_terms B ⟨X, Z, hdisj, hunion, hXcard, hZcard⟩ o L hL⟩

/-- `prop:blockh` (tex lines 402–404) with both Section 3 hypotheses
discharged: for `r ≥ 3`, `ε > 0` there is `C > 0` such that for every
box `𝔅` and every `R ≥ 1` with `ρ_b ≤ R` for all `b`,
`N(𝔅) ≤ C · Y^ε · R^{r-1} · ∏ n_b`.  Unconditional. -/
theorem prop_blockh_unconditional {r : ℕ} (hr : 3 ≤ r) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (B : Box (2 * r)),
      ∀ R : ℝ, 1 ≤ R → (∀ b, varrho B b ≤ R) →
      (boxCount B : ℝ) ≤ C * Ybox B ^ ε * R ^ (r - 1) * ∏ b, B.n b :=
  prop_blockh hr (blockHypothesis_of_section3 r)
    (termsHypothesis_of_section3 r)

/-- `FractionsHypothesis` (Section5.lean, line 833) discharged:
direct application of `fractionsHypothesis_of_block_terms`
(AssemblyFractions.lean) to the Section 3 discharges at every `r`.
No adapter, no patching. -/
theorem fractionsHypothesis_of_section3 : FractionsHypothesis :=
  fractionsHypothesis_of_block_terms
    (fun r => blockHypothesis_of_section3 r)
    (fun r => termsHypothesis_of_section3 r)

/-- Final `thm:equation`, assembly form.  ONLY explicit hypotheses:
`hBK`, `hHB` (external inputs, permanent).  `hFrac` is discharged by
`fractionsHypothesis_of_section3`. -/
theorem assembly_thm_equation (hBK : BKHypothesis) (hHB : HBHypothesis) :
    ∀ r : ℕ, 2 ≤ r → ∀ ε : ℝ, 0 < ε →
      (∀ N : ℕ, 1 ≤ N → (N / 6) * N ^ (r - 2) ≤ Fr r N) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
        (Fr r N : ℝ) ≤ C * (N : ℝ) ^ ((r : ℝ) - 1 + ε) :=
  thm_equation hBK hHB fractionsHypothesis_of_section3

/-- Final `cor:equation`, assembly form.  ONLY explicit hypotheses
`hBK`, `hHB`, as in `assembly_thm_equation`. -/
theorem assembly_cor_equation (hBK : BKHypothesis) (hHB : HBHypothesis) :
    ∀ r : ℕ, 2 ≤ r → ∀ ε : ℝ, 0 < ε →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
        (Jr r N : ℝ) ≤ C * (N : ℝ) ^ ((r : ℝ) - 1 + ε)) ∧
      ((∀ N : ℕ, (N / 2) * ((N / 2) - 1) ≤ Jr 3 N) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
          (Jr 3 N : ℝ) ≤ C * (N : ℝ) ^ (2 + ε)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
        |(Ir r N : ℝ) - (r.factorial : ℝ) * (N : ℝ) ^ r| ≤
          C * (N : ℝ) ^ ((r : ℝ) - 1 + ε)) :=
  cor_equation hBK hHB fractionsHypothesis_of_section3

end SumsFractions
