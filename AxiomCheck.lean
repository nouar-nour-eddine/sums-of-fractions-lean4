/-
Axiom check for the formalization of "Non-degenerate sums of fractions and a symmetric equation
with reciprocals".

This file proves nothing. It makes the build fail if one of the listed theorems depends on an
axiom other than `propext`, `Classical.choice`, `Quot.sound`. A `sorry` (axiom `sorryAx`), a
`native_decide`, a declared `axiom`, or a listed name that no longer exists, all make it fail.
For each theorem it prints the axioms actually used, so the build log shows them.

Run from the root of the project, after `lake build`:

    lake env lean AxiomCheck.lean
-/
import Lean
import NondegenerateSums

open Lean Elab Command

/-- `#assert_standard_axioms d₁ d₂ …` fails unless every axiom on which each `dᵢ` depends is one
of `propext`, `Classical.choice`, `Quot.sound`. It uses `Lean.collectAxioms`, the function behind
`#print axioms`. -/
elab "#assert_standard_axioms " ids:(ppSpace colGt ident)+ : command => do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for id in ids do
    for c in (← liftCoreM <| realizeGlobalConstWithInfos id) do
      let axioms ← collectAxioms c
      let bad := axioms.toList.filter (fun a => !allowed.contains a)
      unless bad.isEmpty do
        throwErrorAt id "'{c}' depends on non-standard axioms: {bad}"
      logInfoAt id m!"'{c}': standard axioms only {axioms.toList}"

-- Theorem 1.1 and Corollary 1.2 (from the hypotheses `BKHypothesis` and `HBHypothesis`, which are
-- arguments), and Theorem 1.3 (no hypothesis).
#assert_standard_axioms
  SumsFractions.assembly_thm_equation
  SumsFractions.assembly_cor_equation
  SumsFractions.thm_fractions
  SumsFractions.thm_fractions_equal

-- The two cited theorems: from the form cited to the form used, and Theorem 1.1 and Corollary 1.2
-- with the cited forms.
#assert_standard_axioms
  SumsFractions.bkCount_floor
  SumsFractions.bkHypothesis_of_cited
  SumsFractions.hbHypothesis_of_cited
  SumsFractions.assembly_thm_equation_cited
  SumsFractions.assembly_cor_equation_cited

-- The sets counted are finite.
#assert_standard_axioms
  SumsFractions.thm_fractions_finite
  SumsFractions.Ir_finite
  SumsFractions.Fr_finite
  SumsFractions.Jr_finite
  SumsFractions.nu_finite

-- Intermediate results of Sections 2 to 5 (`assembly_lem_counts` from the two hypotheses).
#assert_standard_axioms
  SumsFractions.lem_factors_i
  SumsFractions.lem_factors_ii_chain
  SumsFractions.lem_factors_ii_coprime
  SumsFractions.lem_factors_iii
  SumsFractions.lem_crossden
  SumsFractions.lem_lattice
  SumsFractions.lem_sideA
  SumsFractions.lem_sideB
  SumsFractions.prop_block
  SumsFractions.lem_terms
  SumsFractions.prop_choice
  SumsFractions.lem_exchange
  SumsFractions.lem_one
  SumsFractions.lem_reduction
  SumsFractions.prop_Cr
  SumsFractions.prop_blockh_unconditional
  SumsFractions.lem_blocks
  SumsFractions.lem_blocks_J
  SumsFractions.assembly_lem_counts

-- The same results as proved in Sections 4 and 5, with hypotheses that stand for results of
-- earlier sections, and the proofs of those hypotheses.
#assert_standard_axioms
  SumsFractions.prop_blockh
  SumsFractions.fractionsHypothesis_of_block_terms
  SumsFractions.lem_counts
  SumsFractions.thm_equation
  SumsFractions.cor_equation
  SumsFractions.blockHypothesis_of_section3
  SumsFractions.termsHypothesis_of_section3
  SumsFractions.fractionsHypothesis_of_section3
