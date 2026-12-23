import NondegenerateSums.Defs
import Mathlib.Tactic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.BigOperators.Ring.Nat

/-!
# Section 5: the equation with reciprocals

Section 5 of the paper (see `Defs.lean` for the reference): Lemma 5.1 (`lem_blocks`,
`lem_blocks_J`), Lemma 5.2 (`lem_counts`), and the proofs of Theorem 1.1 (`thm_equation`) and
Corollary 1.2 (`cor_equation`), which are stated in Section 1.1. Remark 5.3 is not formalized.

The definitions of the paper used here (`nu`, `theta`, `EqSolution`, `Trivial`, `Irreducible`,
`Ir`, `Fr`, `Jr`, `NonDegenerate`, `fracSum`, `RationalSolution`, `rhoStar`, `YStar`, `bkCount`,
`BKHypothesis`, `hbCount`, `HBHypothesis`) are those of `Defs.lean`. Definitions of this file:
`blockPartitions`, `blockPartitions3` (the partitions of `[2r]` of Lemma 5.1), `fracCount` and
`FractionsHypothesis` (the count and the first assertion of Theorem 1.3), and helpers prefixed
`s5_`.

Hypotheses of the results of this file. None of them is an axiom.
* `hBK : BKHypothesis`: [BK, Theorem 3], used for odd `j` in Lemma 5.2;
* `hHB : HBHypothesis`: the theorem of Heath-Brown, used for `j = 4` in Lemma 5.2;
* `hFrac : FractionsHypothesis`: the first assertion of Theorem 1.3, used for even `j ≥ 6` in
  Lemma 5.2 with `n_i = 1` and `Q_i = N`. This file does not import Sections 3 and 4, where
  Theorem 1.3 is proved. `FractionsHypothesis` is proved in `Assembly.lean`
  (`fractionsHypothesis_of_section3`), and the statements with the hypotheses `hBK` and `hHB`
  only are `assembly_thm_equation`, `assembly_cor_equation` and `assembly_lem_counts` there.

The paper's `≪_{r,ε}`, `≪_{j,ε}` is: for every `ε > 0` there is a constant `C ≥ 0`, depending on
the parameters in the subscript only, such that the count is at most `C * N^(exponent + ε)` for
every `N ≥ 1`. Integer parts are natural-number division.
-/

noncomputable section

namespace SumsFractions


/-! ## Lemma 5.1 -/

/-- The partitions of `[2r]` into sets with at least two elements, not all of which have exactly
two elements (Lemma 5.1). -/
def blockPartitions (r : ℕ) : Finset (Finset (Finset (Fin (2*r)))) :=
  Finset.univ.powerset.filter (fun π =>
    (∀ B ∈ π, 2 ≤ B.card) ∧ (∀ B ∈ π, ∀ B' ∈ π, B ≠ B' → Disjoint B B') ∧
    π.biUnion id = Finset.univ ∧ ∃ B ∈ π, B.card ≠ 2)

/-- The partitions of `[2r]` into sets with at least three elements (Lemma 5.1, second
assertion). -/
def blockPartitions3 (r : ℕ) : Finset (Finset (Finset (Fin (2*r)))) :=
  Finset.univ.powerset.filter (fun π =>
    (∀ B ∈ π, 3 ≤ B.card) ∧ (∀ B ∈ π, ∀ B' ∈ π, B ≠ B' → Disjoint B B') ∧
    π.biUnion id = Finset.univ)

/-- The subtype counted by `nu j N` is finite: signs land in `Bool` and
denominators in `Fin (N+1)`. -/
private lemma s5_finite_nu (j N : ℕ) :
    Finite {p : (Fin j → ℤ) × (Fin j → ℕ) //
      (∀ i, p.1 i = 1 ∨ p.1 i = -1) ∧ (∀ i, 1 ≤ p.2 i ∧ p.2 i ≤ N) ∧
      NonDegenerate p.1 p.2 ∧ fracSum p.1 p.2 Finset.univ = 0} := by
  refine Finite.of_injective
    (fun p => ((fun i => decide (p.1.1 i = 1)),
      (fun i => (⟨p.1.2 i, Nat.lt_succ_of_le (p.2.2.1 i).2⟩ : Fin (N + 1))))) ?_
  intro a b hab
  have hη : ∀ i, a.1.1 i = b.1.1 i := by
    intro i
    have h := congrFun (congrArg Prod.fst hab) i
    simp only [] at h
    rcases a.2.1 i with ha | ha <;> rcases b.2.1 i with hb | hb <;>
      simp [ha, hb] at h ⊢
  have hq : ∀ i, a.1.2 i = b.1.2 i := by
    intro i
    have h := congrFun (congrArg Prod.snd hab) i
    exact congrArg Fin.val h
  apply Subtype.ext
  apply Prod.ext <;> funext i
  · exact hη i
  · exact hq i

/-- A vanishing pair of signed unit fractions has opposite signs and equal
denominators. -/
private lemma s5_pair {k : ℕ} {η : Fin k → ℤ} {q : Fin k → ℕ}
    (hη : ∀ i, η i = 1 ∨ η i = -1) (hq : ∀ i, 1 ≤ q i)
    {i j : Fin k} (hij : i ≠ j)
    (hsum : fracSum η q {i, j} = 0) : η j = -η i ∧ q j = q i := by
  have hterm : (η i : ℚ) / (q i : ℚ) + (η j : ℚ) / (q j : ℚ) = 0 := by
    have h := hsum
    unfold fracSum at h
    rwa [Finset.sum_pair hij] at h
  have hqi : (0 : ℚ) < q i := by exact_mod_cast hq i
  have hqj : (0 : ℚ) < q j := by exact_mod_cast hq j
  rcases hη i with hi | hi <;> rcases hη j with hj | hj
  · -- both +1: sum is positive
    rw [hi, hj] at hterm
    simp only [Int.cast_one] at hterm
    have : (0 : ℚ) < 1 / q i + 1 / q j := by positivity
    linarith
  · -- i is +1, j is -1
    rw [hi, hj] at hterm
    simp only [Int.cast_one, Int.cast_neg, neg_div] at hterm
    constructor
    · rw [hi, hj]
    · have h : (1 : ℚ) / q i = 1 / q j := by linarith [hterm]
      have h' : (q i : ℚ) = q j := by
        rw [one_div, one_div, inv_inj] at h
        exact h
      exact_mod_cast h'.symm
  · -- i is -1, j is +1
    rw [hi, hj] at hterm
    simp only [Int.cast_one, Int.cast_neg, neg_div] at hterm
    constructor
    · rw [hi, hj]; norm_num
    · have h : (1 : ℚ) / q j = 1 / q i := by linarith [hterm]
      have h' : (q j : ℚ) = q i := by
        rw [one_div, one_div, inv_inj] at h
        exact h
      exact_mod_cast h'
  · -- both -1: sum is negative
    rw [hi, hj] at hterm
    simp only [Int.cast_neg, Int.cast_one, neg_div] at hterm
    have : (0 : ℚ) < 1 / q i + 1 / q j := by positivity
    linarith

/-- Maximal vanishing partition: partition `Fin (2*r)` into the maximum
possible number of nonempty vanishing blocks.  Maximality makes every block
non-degenerate, and a singleton cannot vanish, so every block has card ≥ 2. -/
private lemma s5_max_partition {r : ℕ} (hr : 0 < r)
    {η : Fin (2 * r) → ℤ} {q : Fin (2 * r) → ℕ}
    (hη : ∀ i, η i = 1 ∨ η i = -1) (hq : ∀ i, 1 ≤ q i)
    (htot : fracSum η q Finset.univ = 0) :
    ∃ π : Finset (Finset (Fin (2 * r))),
      (∀ B ∈ π, 2 ≤ B.card) ∧
      (∀ B ∈ π, ∀ B' ∈ π, B ≠ B' → Disjoint B B') ∧
      π.biUnion id = Finset.univ ∧
      (∀ B ∈ π, fracSum η q B = 0) ∧
      (∀ B ∈ π, ∀ I ⊆ B, I.Nonempty → I ≠ B → fracSum η q I ≠ 0) := by
  classical
  set cand : Finset (Finset (Finset (Fin (2 * r)))) :=
    Finset.univ.powerset.filter (fun π =>
      (∀ B ∈ π, B.Nonempty) ∧
      (∀ B ∈ π, ∀ B' ∈ π, B ≠ B' → Disjoint B B') ∧
      π.biUnion id = Finset.univ ∧
      ∀ B ∈ π, fracSum η q B = 0) with hcand
  have hmem : ∀ π : Finset (Finset (Fin (2 * r))), π ∈ cand ↔
      (∀ B ∈ π, B.Nonempty) ∧
      (∀ B ∈ π, ∀ B' ∈ π, B ≠ B' → Disjoint B B') ∧
      π.biUnion id = Finset.univ ∧
      ∀ B ∈ π, fracSum η q B = 0 := by
    intro π
    simp [hcand]
  have hne : cand.Nonempty := by
    refine ⟨{Finset.univ}, ?_⟩
    rw [hmem]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro B hB
      rw [Finset.mem_singleton] at hB
      subst hB
      exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    · intro B hB B' hB' hne'
      rw [Finset.mem_singleton] at hB hB'
      exact absurd (hB.trans hB'.symm) hne'
    · simp
    · intro B hB
      rw [Finset.mem_singleton] at hB
      subst hB
      exact htot
  obtain ⟨π, hπcand, hπmax⟩ := Finset.exists_max_image cand Finset.card hne
  rw [hmem] at hπcand
  obtain ⟨hnonempty, hdisj, hunion, hvan⟩ := hπcand
  -- Maximality: no block has a proper nonempty vanishing subblock.
  have hnondeg : ∀ B ∈ π, ∀ I ⊆ B, I.Nonempty → I ≠ B →
      fracSum η q I ≠ 0 := by
    intro B hB I hIB hI hIBne hsumI
    obtain ⟨a, haB, haI⟩ :=
      Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hIB, hIBne⟩)
    have hdiff_ne : (B \ I).Nonempty :=
      ⟨a, Finset.mem_sdiff.mpr ⟨haB, haI⟩⟩
    have hsumDiff : fracSum η q (B \ I) = 0 := by
      have h := Finset.sum_sdiff hIB (f := fun i => (η i : ℚ) / (q i : ℚ))
      unfold fracSum at hsumI ⊢
      have hB' := hvan B hB
      unfold fracSum at hB'
      linarith
    have hI_not : I ∉ π.erase B := by
      intro h
      obtain ⟨hIB', hIπ⟩ := Finset.mem_erase.mp h
      obtain ⟨c, hc⟩ := hI
      exact Finset.disjoint_left.mp (hdisj I hIπ B hB hIB') hc (hIB hc)
    have hdiff_ne_B : B \ I ≠ B := by
      intro h
      obtain ⟨c, hc⟩ := hI
      have hcB : c ∈ B := hIB hc
      have : c ∈ B \ I := h.symm ▸ hcB
      exact (Finset.mem_sdiff.mp this).2 hc
    have hdiff_not : B \ I ∉ π.erase B := by
      intro h
      obtain ⟨-, hπ'⟩ := Finset.mem_erase.mp h
      exact Finset.disjoint_left.mp
        (hdisj (B \ I) hπ' B hB hdiff_ne_B) (Finset.mem_sdiff.mpr ⟨haB, haI⟩) haB
    have hI_ne_diff : I ≠ B \ I := by
      intro h
      obtain ⟨c, hc⟩ := hI
      have : c ∈ B \ I := h ▸ hc
      exact (Finset.mem_sdiff.mp this).2 hc
    set π' := insert I (insert (B \ I) (π.erase B)) with hπ'def
    have hπ'cand : π' ∈ cand := by
      rw [hmem]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro C hC
        simp only [hπ'def, Finset.mem_insert] at hC
        rcases hC with rfl | rfl | hC
        · exact hI
        · exact hdiff_ne
        · exact hnonempty C (Finset.mem_erase.mp hC).2
      · intro C hC D hD hneCD
        simp only [hπ'def, Finset.mem_insert] at hC hD
        rcases hC with rfl | rfl | hC <;> rcases hD with rfl | rfl | hD
        · exact absurd rfl hneCD
        · rw [Finset.disjoint_left]
          intro c hcI hcDiff
          exact (Finset.mem_sdiff.mp hcDiff).2 hcI
        · have hDπ := (Finset.mem_erase.mp hD).2
          have hDB := (Finset.mem_erase.mp hD).1
          exact Disjoint.mono hIB le_rfl (hdisj B hB D hDπ (Ne.symm hDB))
        · rw [Finset.disjoint_left]
          intro c hcDiff hcI
          exact (Finset.mem_sdiff.mp hcDiff).2 hcI
        · exact absurd rfl hneCD
        · have hDπ := (Finset.mem_erase.mp hD).2
          have hDB := (Finset.mem_erase.mp hD).1
          exact Disjoint.mono Finset.sdiff_subset le_rfl
            (hdisj B hB D hDπ (Ne.symm hDB))
        · have hCπ := (Finset.mem_erase.mp hC).2
          have hCB := (Finset.mem_erase.mp hC).1
          exact Disjoint.mono le_rfl hIB (hdisj C hCπ B hB hCB)
        · have hCπ := (Finset.mem_erase.mp hC).2
          have hCB := (Finset.mem_erase.mp hC).1
          exact Disjoint.mono le_rfl Finset.sdiff_subset
            (hdisj C hCπ B hB hCB)
        · exact hdisj C (Finset.mem_erase.mp hC).2 D
            (Finset.mem_erase.mp hD).2 hneCD
      · apply Finset.eq_univ_of_forall
        intro i
        have hi : i ∈ π.biUnion id := by
          rw [hunion]; exact Finset.mem_univ i
        obtain ⟨C, hC, hiC⟩ := Finset.mem_biUnion.mp hi
        simp only [id] at hiC
        have hI_mem : I ∈ π' := by
          rw [hπ'def]; exact Finset.mem_insert_self _ _
        have hdiff_mem : B \ I ∈ π' := by
          rw [hπ'def]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        by_cases hCB : C = B
        · have hiB : i ∈ B := hCB ▸ hiC
          by_cases hiI : i ∈ I
          · exact Finset.mem_biUnion.mpr ⟨I, hI_mem, hiI⟩
          · exact Finset.mem_biUnion.mpr
              ⟨B \ I, hdiff_mem, Finset.mem_sdiff.mpr ⟨hiB, hiI⟩⟩
        · have hC_mem : C ∈ π' := by
            rw [hπ'def]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨hCB, hC⟩))
          exact Finset.mem_biUnion.mpr ⟨C, hC_mem, hiC⟩
      · intro C hC
        simp only [hπ'def, Finset.mem_insert] at hC
        rcases hC with rfl | rfl | hC
        · exact hsumI
        · exact hsumDiff
        · exact hvan C (Finset.mem_erase.mp hC).2
    have hcard' : π'.card = π.card + 1 := by
      have hI_not_insert : I ∉ insert (B \ I) (π.erase B) := by
        simp [hI_ne_diff, hI_not]
      rw [hπ'def, Finset.card_insert_of_notMem hI_not_insert,
        Finset.card_insert_of_notMem hdiff_not,
        Finset.card_erase_of_mem hB]
      have : 0 < π.card := Finset.card_pos.mpr ⟨B, hB⟩
      omega
    have hle := hπmax π' hπ'cand
    omega
  refine ⟨π, ?_, hdisj, hunion, hvan, hnondeg⟩
  intro B hB
  by_contra hlt
  have hlt : B.card < 2 := Nat.lt_of_not_le hlt
  have hpos : 0 < B.card := Finset.card_pos.mpr (hnonempty B hB)
  have hcard1 : B.card = 1 := by omega
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard1
  have hne : (η i : ℚ) / (q i : ℚ) ≠ 0 := by
    apply div_ne_zero
    · rcases hη i with h | h <;> rw [h] <;> norm_num
    · exact_mod_cast (by have h := hq i; omega : q i ≠ 0)
  apply hne
  have h := hvan {i} hB
  simpa [fracSum] using h

/-- Counting injection: if every `a : α` carries signed denominators
`(η a, q a)` and a chosen partition of `Fin (2*r)` (from the finset `P` of
candidate partitions) into disjoint vanishing non-degenerate blocks, and
`(η a, q a)` determines `a`, then `α` injects into the disjoint union over
`π ∈ P` of the products over blocks `B ∈ π` of the `nu B.card N` subtype.
The block datum is read off along the increasing enumeration
`B.orderEmbOfFin`. -/
private lemma s5_card_le {r N : ℕ} {α : Type}
    {P : Finset (Finset (Finset (Fin (2 * r))))}
    (η : α → Fin (2 * r) → ℤ) (q : α → Fin (2 * r) → ℕ)
    (hη : ∀ a i, η a i = 1 ∨ η a i = -1)
    (hq : ∀ a i, 1 ≤ q a i ∧ q a i ≤ N)
    (hchoose : ∀ a, ∃ π ∈ P,
      (∀ B ∈ π, ∀ B' ∈ π, B ≠ B' → Disjoint B B') ∧
      π.biUnion id = Finset.univ ∧
      (∀ B ∈ π, fracSum (η a) (q a) B = 0) ∧
      (∀ B ∈ π, ∀ I ⊆ B, I.Nonempty → I ≠ B → fracSum (η a) (q a) I ≠ 0))
    (hrec : ∀ a b, (∀ i, η a i = η b i ∧ q a i = q b i) → a = b) :
    Nat.card α ≤ ∑ π ∈ P, ∏ B ∈ π, nu B.card N := by
  classical
  choose π hπP hπdisj hπunion hπvan hπnondeg using hchoose
  -- The block datum for `a` and a block `B ∈ π a`.
  have hdata_ex : ∀ a (B : {B // B ∈ π a}),
      ∃ p : {p : (Fin B.1.card → ℤ) × (Fin B.1.card → ℕ) //
          (∀ i, p.1 i = 1 ∨ p.1 i = -1) ∧ (∀ i, 1 ≤ p.2 i ∧ p.2 i ≤ N) ∧
          NonDegenerate p.1 p.2 ∧ fracSum p.1 p.2 Finset.univ = 0},
        p.1.1 = (fun t => η a (B.1.orderEmbOfFin rfl t)) ∧
        p.1.2 = (fun t => q a (B.1.orderEmbOfFin rfl t)) := by
    intro a B
    refine ⟨⟨(fun t => η a (B.1.orderEmbOfFin rfl t),
      fun t => q a (B.1.orderEmbOfFin rfl t)), ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
    · intro t
      exact hη a _
    · intro t
      exact hq a _
    · intro I hI hIuniv hsum
      have hinj : Function.Injective (B.1.orderEmbOfFin rfl) :=
        (B.1.orderEmbOfFin rfl).injective
      have hJsub : I.image (B.1.orderEmbOfFin rfl) ⊆ B.1 := by
        intro j hj
        obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.orderEmbOfFin_mem _ _ _
      have hJne : (I.image (B.1.orderEmbOfFin rfl)).Nonempty :=
        hI.image _
      have hJneB : I.image (B.1.orderEmbOfFin rfl) ≠ B.1 := by
        intro hJ
        have hcardI : (I.image (B.1.orderEmbOfFin rfl)).card = I.card :=
          Finset.card_image_of_injective I hinj
        have hlt : I.card < B.1.card := by
          have hlt' : I.card < Finset.univ.card :=
            Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ I, hIuniv⟩)
          simpa using hlt'
        rw [hJ] at hcardI
        omega
      have hsumJ : fracSum (η a) (q a) (I.image (B.1.orderEmbOfFin rfl)) = 0 := by
        have hEq : fracSum (η a) (q a) (I.image (B.1.orderEmbOfFin rfl)) =
            fracSum (fun t => η a (B.1.orderEmbOfFin rfl t))
              (fun t => q a (B.1.orderEmbOfFin rfl t)) I := by
          unfold fracSum
          rw [Finset.sum_image (fun t _ u _ h => hinj h)]
        rw [hEq]
        exact hsum
      exact hπnondeg a B.1 B.2 _ hJsub hJne hJneB hsumJ
    · have hEq : fracSum (fun t => η a (B.1.orderEmbOfFin rfl t))
            (fun t => q a (B.1.orderEmbOfFin rfl t)) Finset.univ =
          fracSum (η a) (q a) B.1 := by
        unfold fracSum
        conv_rhs =>
          rw [← Finset.image_orderEmbOfFin_univ B.1 rfl,
            Finset.sum_image
              (fun t _ u _ h => (B.1.orderEmbOfFin rfl).injective h)]
      rw [hEq]
      exact hπvan a B.1 B.2
  choose data hdataη hdataq using hdata_ex
  -- Comparing second components of equal sigma values at a common block.
  have key : ∀ {π1 π2 : Finset (Finset (Fin (2 * r)))}
      (hπ1 : π1 ∈ P) (hπ2 : π2 ∈ P)
      (d1 : ∀ B : {B // B ∈ π1},
        {p : (Fin B.1.card → ℤ) × (Fin B.1.card → ℕ) //
          (∀ i, p.1 i = 1 ∨ p.1 i = -1) ∧ (∀ i, 1 ≤ p.2 i ∧ p.2 i ≤ N) ∧
          NonDegenerate p.1 p.2 ∧ fracSum p.1 p.2 Finset.univ = 0})
      (d2 : ∀ B : {B // B ∈ π2},
        {p : (Fin B.1.card → ℤ) × (Fin B.1.card → ℕ) //
          (∀ i, p.1 i = 1 ∨ p.1 i = -1) ∧ (∀ i, 1 ≤ p.2 i ∧ p.2 i ≤ N) ∧
          NonDegenerate p.1 p.2 ∧ fracSum p.1 p.2 Finset.univ = 0}),
      (⟨⟨π1, hπ1⟩, d1⟩ :
        Σ π : {π // π ∈ P}, ∀ B : {B // B ∈ π.1},
          {p : (Fin B.1.card → ℤ) × (Fin B.1.card → ℕ) //
            (∀ i, p.1 i = 1 ∨ p.1 i = -1) ∧ (∀ i, 1 ≤ p.2 i ∧ p.2 i ≤ N) ∧
            NonDegenerate p.1 p.2 ∧ fracSum p.1 p.2 Finset.univ = 0}) =
      ⟨⟨π2, hπ2⟩, d2⟩ →
      ∀ B (hB1 : B ∈ π1) (hB2 : B ∈ π2), d1 ⟨B, hB1⟩ = d2 ⟨B, hB2⟩ := by
    intro π1 π2 hπ1 hπ2 d1 d2 h B hB1 hB2
    have hπeq : π1 = π2 := congrArg Subtype.val (congrArg Sigma.fst h)
    subst hπeq
    have hd : d1 = d2 := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    rw [hd]
  have hinj : Function.Injective
      (fun a => (⟨⟨π a, hπP a⟩, data a⟩ :
        Σ π : {π // π ∈ P}, ∀ B : {B // B ∈ π.1},
          {p : (Fin B.1.card → ℤ) × (Fin B.1.card → ℕ) //
            (∀ i, p.1 i = 1 ∨ p.1 i = -1) ∧ (∀ i, 1 ≤ p.2 i ∧ p.2 i ≤ N) ∧
            NonDegenerate p.1 p.2 ∧ fracSum p.1 p.2 Finset.univ = 0})) := by
    intro a b hab
    apply hrec
    intro i
    have hπeq : π a = π b := congrArg Subtype.val (congrArg Sigma.fst hab)
    have hi : i ∈ (π a).biUnion id := by
      rw [hπunion a]; exact Finset.mem_univ i
    obtain ⟨B, hB, hiB⟩ := Finset.mem_biUnion.mp hi
    simp only [id] at hiB
    obtain ⟨t, ht⟩ : ∃ t, B.orderEmbOfFin rfl t = i := by
      have hrange : i ∈ Set.range (B.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]
        exact hiB
      exact hrange
    have hBb : B ∈ π b := hπeq ▸ hB
    have hdata_eq := key (hπP a) (hπP b) (data a) (data b) hab B hB hBb
    have hpair := congrArg Subtype.val hdata_eq
    have hηeq := congrFun (congrArg Prod.fst hpair) t
    have hqeq := congrFun (congrArg Prod.snd hpair) t
    rw [hdataη a ⟨B, hB⟩, hdataη b ⟨B, hBb⟩] at hηeq
    rw [hdataq a ⟨B, hB⟩, hdataq b ⟨B, hBb⟩] at hqeq
    simp only [] at hηeq hqeq
    rw [ht] at hηeq hqeq
    exact ⟨hηeq, hqeq⟩
  haveI : ∀ j, Finite {p : (Fin j → ℤ) × (Fin j → ℕ) //
      (∀ i, p.1 i = 1 ∨ p.1 i = -1) ∧ (∀ i, 1 ≤ p.2 i ∧ p.2 i ≤ N) ∧
      NonDegenerate p.1 p.2 ∧ fracSum p.1 p.2 Finset.univ = 0} :=
    fun j => s5_finite_nu j N
  haveI : ∀ j, Fintype {p : (Fin j → ℤ) × (Fin j → ℕ) //
      (∀ i, p.1 i = 1 ∨ p.1 i = -1) ∧ (∀ i, 1 ≤ p.2 i ∧ p.2 i ≤ N) ∧
      NonDegenerate p.1 p.2 ∧ fracSum p.1 p.2 Finset.univ = 0} :=
    fun j => Fintype.ofFinite _
  calc Nat.card α ≤ Nat.card
        (Σ π : {π // π ∈ P}, ∀ B : {B // B ∈ π.1},
          {p : (Fin B.1.card → ℤ) × (Fin B.1.card → ℕ) //
            (∀ i, p.1 i = 1 ∨ p.1 i = -1) ∧ (∀ i, 1 ≤ p.2 i ∧ p.2 i ≤ N) ∧
            NonDegenerate p.1 p.2 ∧ fracSum p.1 p.2 Finset.univ = 0}) :=
      Nat.card_le_card_of_injective _ hinj
    _ = ∑ π : {π // π ∈ P}, ∏ B : {B // B ∈ π.1}, nu B.1.card N := by
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [Fintype.card_pi]
      refine Finset.prod_congr rfl fun B _ => ?_
      rw [nu, Nat.card_eq_fintype_card]
    _ = ∑ π ∈ P, ∏ B ∈ π, nu B.card N := by
      have hinner : (∑ π : {π // π ∈ P}, ∏ B : {B // B ∈ π.1}, nu B.1.card N) =
          ∑ π : {π // π ∈ P}, ∏ B ∈ π.1, nu B.card N :=
        Finset.sum_congr rfl fun π _ =>
          Finset.prod_coe_sort π.1 (fun B => nu B.card N)
      rw [hinner]
      exact Finset.sum_coe_sort P (fun π => ∏ B ∈ π, nu B.card N)

/-- Signs and bounds for the signed terms of a solution: `+1/x_i` on the
first `r` indices, `-1/y_i` on the last `r`. -/
private lemma s5_signs_bounds {r N : ℕ} {x y : Fin r → ℕ}
    (hsol : EqSolution r N x y) :
    (∀ i : Fin (2 * r),
      (fun i : Fin (2 * r) => if i.val < r then (1 : ℤ) else -1) i = 1 ∨
      (fun i : Fin (2 * r) => if i.val < r then (1 : ℤ) else -1) i = -1) ∧
    (∀ i : Fin (2 * r),
      1 ≤ (fun i : Fin (2 * r) => if h : i.val < r then x ⟨i.val, h⟩
            else y ⟨i.val - r, by have _hi := i.isLt; omega⟩) i ∧
      (fun i : Fin (2 * r) => if h : i.val < r then x ⟨i.val, h⟩
            else y ⟨i.val - r, by have _hi := i.isLt; omega⟩) i ≤ N) := by
  obtain ⟨hx, hy, -⟩ := hsol
  constructor
  · intro i
    by_cases h : i.val < r <;> simp [h]
  · intro i
    by_cases h : i.val < r
    · dsimp only
      rw [dite_eq_left h]
      exact hx _
    · dsimp only
      rw [dite_eq_right h]
      exact hy _

/-- The denominators of the signed terms recover `x` and `y`. -/
private lemma s5_recovery {r : ℕ} {x y x' y' : Fin r → ℕ}
    (h : ∀ i : Fin (2 * r),
      (fun i : Fin (2 * r) => if h : i.val < r then x ⟨i.val, h⟩
        else y ⟨i.val - r, by have _hi := i.isLt; omega⟩) i =
      (fun i : Fin (2 * r) => if h : i.val < r then x' ⟨i.val, h⟩
        else y' ⟨i.val - r, by have _hi := i.isLt; omega⟩) i) :
    x = x' ∧ y = y' := by
  constructor <;> funext j
  · have hj := h ⟨j.val, by have := j.isLt; omega⟩
    simpa [dite_eq_left j.isLt] using hj
  · have hj := h ⟨r + j.val, by have := j.isLt; omega⟩
    simpa [dite_eq_right (show ¬ r + j.val < r by omega)] using hj

/-- A solution carries a maximal vanishing partition of its signed terms. -/
private lemma s5_signed_partition {r N : ℕ} (hr : 0 < r)
    {x y : Fin r → ℕ} (hsol : EqSolution r N x y) :
    ∃ π : Finset (Finset (Fin (2 * r))),
      (∀ B ∈ π, 2 ≤ B.card) ∧
      (∀ B ∈ π, ∀ B' ∈ π, B ≠ B' → Disjoint B B') ∧
      π.biUnion id = Finset.univ ∧
      (∀ B ∈ π, fracSum
        (fun i : Fin (2 * r) => if i.val < r then (1 : ℤ) else -1)
        (fun i : Fin (2 * r) => if h : i.val < r then x ⟨i.val, h⟩
          else y ⟨i.val - r, by have _hi := i.isLt; omega⟩) B = 0) ∧
      (∀ B ∈ π, ∀ I ⊆ B, I.Nonempty → I ≠ B → fracSum
        (fun i : Fin (2 * r) => if i.val < r then (1 : ℤ) else -1)
        (fun i : Fin (2 * r) => if h : i.val < r then x ⟨i.val, h⟩
          else y ⟨i.val - r, by have _hi := i.isLt; omega⟩) I ≠ 0) := by
  obtain ⟨hsigns, hbounds⟩ := s5_signs_bounds hsol
  obtain ⟨hx, hy, heq⟩ := hsol
  apply s5_max_partition hr hsigns (fun i => (hbounds i).1)
  -- Total signed sum is `∑ 1/x_i - ∑ 1/y_i = 0`.
  have h2 : 2 * r = r + r := by ring
  unfold fracSum
  calc (∑ i : Fin (2 * r),
        ((fun i : Fin (2 * r) => if i.val < r then (1 : ℤ) else -1) i : ℚ) /
        ((fun i : Fin (2 * r) => if h : i.val < r then x ⟨i.val, h⟩
          else y ⟨i.val - r, by have _hi := i.isLt; omega⟩) i : ℚ))
      = ∑ i : Fin (r + r),
        ((fun i : Fin (2 * r) => if i.val < r then (1 : ℤ) else -1)
          ((finCongr h2).symm i) : ℚ) /
        ((fun i : Fin (2 * r) => if h : i.val < r then x ⟨i.val, h⟩
          else y ⟨i.val - r, by have _hi := i.isLt; omega⟩)
          ((finCongr h2).symm i) : ℚ) := by
        apply Fintype.sum_equiv (finCongr h2)
        intro i
        simp
    _ = (∑ j : Fin r,
          ((fun i : Fin (2 * r) => if i.val < r then (1 : ℤ) else -1)
            ((finCongr h2).symm (Fin.castAdd r j)) : ℚ) /
          ((fun i : Fin (2 * r) => if h : i.val < r then x ⟨i.val, h⟩
            else y ⟨i.val - r, by have _hi := i.isLt; omega⟩)
            ((finCongr h2).symm (Fin.castAdd r j)) : ℚ)) +
        ∑ j : Fin r,
          ((fun i : Fin (2 * r) => if i.val < r then (1 : ℤ) else -1)
            ((finCongr h2).symm (Fin.natAdd r j)) : ℚ) /
          ((fun i : Fin (2 * r) => if h : i.val < r then x ⟨i.val, h⟩
            else y ⟨i.val - r, by have _hi := i.isLt; omega⟩)
            ((finCongr h2).symm (Fin.natAdd r j)) : ℚ) :=
        Fin.sum_univ_add _
    _ = (∑ j : Fin r, (1 : ℚ) / (x j : ℚ)) +
        ∑ j : Fin r, ((-1 : ℚ) / (y j : ℚ)) := by
        congr 1
        · apply Finset.sum_congr rfl
          intro j _
          have hlt : ((finCongr h2).symm (Fin.castAdd r j)).val < r := j.isLt
          dsimp only
          rw [ite_eq_left hlt, dite_eq_left hlt]
          simp
        · apply Finset.sum_congr rfl
          intro j _
          have hge : ¬ ((finCongr h2).symm (Fin.natAdd r j)).val < r := by
            show ¬ r + j.val < r
            omega
          dsimp only
          rw [ite_eq_right hge, dite_eq_right hge]
          simp [neg_div]
    _ = 0 := by
        have hneg : (∑ j : Fin r, (-1 : ℚ) / (y j : ℚ)) =
            -(∑ j : Fin r, (1 : ℚ) / (y j : ℚ)) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro j _
          rw [neg_div]
        rw [hneg, ← heq]
        simp

/-- A vanishing block of card 2 in the signed terms gives `x a = y b` for
some `a, b`. -/
private lemma s5_pair_eq {r N : ℕ} {x y : Fin r → ℕ}
    (hsol : EqSolution r N x y) {B : Finset (Fin (2 * r))}
    (hcard : B.card = 2)
    (hvan : fracSum
      (fun i : Fin (2 * r) => if i.val < r then (1 : ℤ) else -1)
      (fun i : Fin (2 * r) => if h : i.val < r then x ⟨i.val, h⟩
        else y ⟨i.val - r, by have _hi := i.isLt; omega⟩) B = 0) :
    ∃ a b, x a = y b := by
  obtain ⟨hsigns, hbounds⟩ := s5_signs_bounds hsol
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hcard
  obtain ⟨hηopp, hqeq⟩ :=
    s5_pair hsigns (fun i => (hbounds i).1) hij hvan
  by_cases hi : i.val < r
  · have hηi : (fun i : Fin (2 * r) => if i.val < r then (1 : ℤ) else -1) i
        = 1 := ite_eq_left hi
    have hηj : (fun i : Fin (2 * r) => if i.val < r then (1 : ℤ) else -1) j
        = -1 := by
      dsimp only
      rw [hηopp]
      dsimp only at hηi
      rw [hηi]
    have hj : ¬ j.val < r := by
      intro hj
      have h1 : (fun i : Fin (2 * r) => if i.val < r then (1 : ℤ) else -1) j
          = 1 := ite_eq_left hj
      rw [hηj] at h1
      norm_num at h1
    refine ⟨⟨i.val, hi⟩, ⟨j.val - r, by have := j.isLt; omega⟩, ?_⟩
    have hqi : (fun i : Fin (2 * r) => if h : i.val < r then x ⟨i.val, h⟩
          else y ⟨i.val - r, by have _hi := i.isLt; omega⟩) i
        = x ⟨i.val, hi⟩ := dite_eq_left hi
    have hqj : (fun i : Fin (2 * r) => if h : i.val < r then x ⟨i.val, h⟩
          else y ⟨i.val - r, by have _hi := i.isLt; omega⟩) j
        = y ⟨j.val - r, by have := j.isLt; omega⟩ := dite_eq_right hj
    rw [← hqi, ← hqj]
    exact hqeq.symm
  · have hηi : (fun i : Fin (2 * r) => if i.val < r then (1 : ℤ) else -1) i
        = -1 := ite_eq_right hi
    have hηj : (fun i : Fin (2 * r) => if i.val < r then (1 : ℤ) else -1) j
        = 1 := by
      dsimp only
      rw [hηopp]
      dsimp only at hηi
      rw [hηi]
      norm_num
    have hj : j.val < r := by
      by_contra hj
      have h1 : (fun i : Fin (2 * r) => if i.val < r then (1 : ℤ) else -1) j
          = -1 := ite_eq_right hj
      rw [hηj] at h1
      norm_num at h1
    refine ⟨⟨j.val, hj⟩, ⟨i.val - r, by have := i.isLt; omega⟩, ?_⟩
    have hqi : (fun i : Fin (2 * r) => if h : i.val < r then x ⟨i.val, h⟩
          else y ⟨i.val - r, by have _hi := i.isLt; omega⟩) i
        = y ⟨i.val - r, by have := i.isLt; omega⟩ := dite_eq_right hi
    have hqj : (fun i : Fin (2 * r) => if h : i.val < r then x ⟨i.val, h⟩
          else y ⟨i.val - r, by have _hi := i.isLt; omega⟩) j
        = x ⟨j.val, hj⟩ := dite_eq_left hj
    rw [← hqj, ← hqi]
    exact hqeq

/-- If every block of a vanishing partition of the signed terms has card 2,
the solution is trivial: the partner involution (the other element of the
block) matches right indices to left indices with equal denominators. -/
private lemma s5_trivial_of_pair_blocks {r N : ℕ} {x y : Fin r → ℕ}
    (hsol : EqSolution r N x y) {π : Finset (Finset (Fin (2 * r)))}
    (hdisj : ∀ B ∈ π, ∀ B' ∈ π, B ≠ B' → Disjoint B B')
    (hunion : π.biUnion id = Finset.univ)
    (hvan : ∀ B ∈ π, fracSum
      (fun i : Fin (2 * r) => if i.val < r then (1 : ℤ) else -1)
      (fun i : Fin (2 * r) => if h : i.val < r then x ⟨i.val, h⟩
        else y ⟨i.val - r, by have _hi := i.isLt; omega⟩) B = 0)
    (hcard : ∀ B ∈ π, B.card = 2) :
    Trivial x y := by
  classical
  obtain ⟨hsigns, hbounds⟩ := s5_signs_bounds hsol
  -- Every index has a unique partner: the other element of its block.
  have hpartner : ∀ i : Fin (2 * r), ∃ j,
      (j ≠ i ∧ ∃ B ∈ π, i ∈ B ∧ j ∈ B) ∧
      ∀ k, (k ≠ i ∧ ∃ B ∈ π, i ∈ B ∧ k ∈ B) → k = j := by
    intro i
    have hi : i ∈ π.biUnion id := by
      rw [hunion]; exact Finset.mem_univ i
    obtain ⟨B, hB, hiB⟩ := Finset.mem_biUnion.mp hi
    simp only [id] at hiB
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (hcard B hB)
    have hiBmem : i ∈ ({u, v} : Finset (Fin (2 * r))) := hiB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiB
    -- Any block containing `i` equals `{u, v}`, by disjointness.
    have hblock_eq : ∀ C ∈ π, i ∈ C → C = {u, v} := by
      intro C hC hiC
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj C hC {u, v} hB hne) hiC hiBmem
    rcases hiB with rfl | rfl
    · refine ⟨v, ⟨huv.symm, {i, v}, hB, by simp, by simp⟩, ?_⟩
      intro k ⟨hkne, C, hC, hiC, hkC⟩
      rw [hblock_eq C hC hiC] at hkC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hkC
      rcases hkC with rfl | rfl
      · exact absurd rfl hkne
      · rfl
    · refine ⟨u, ⟨huv, {u, i}, hB, by simp, by simp⟩, ?_⟩
      intro k ⟨hkne, C, hC, hiC, hkC⟩
      rw [hblock_eq C hC hiC] at hkC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hkC
      rcases hkC with rfl | rfl
      · rfl
      · exact absurd rfl hkne
  choose p hp hpuniq using hpartner
  have hp_invol : ∀ i, p (p i) = i := by
    intro i
    obtain ⟨B, hB, hiB, hpB⟩ := (hp i).2
    have h := hpuniq (p i) i ⟨(hp i).1.symm, B, hB, hpB, hiB⟩
    exact h.symm
  have hp_sign_q : ∀ i,
      (fun i : Fin (2 * r) => if i.val < r then (1 : ℤ) else -1) (p i) =
        -(fun i : Fin (2 * r) => if i.val < r then (1 : ℤ) else -1) i ∧
      (fun i : Fin (2 * r) => if h : i.val < r then x ⟨i.val, h⟩
        else y ⟨i.val - r, by have _hi := i.isLt; omega⟩) (p i) =
      (fun i : Fin (2 * r) => if h : i.val < r then x ⟨i.val, h⟩
        else y ⟨i.val - r, by have _hi := i.isLt; omega⟩) i := by
    intro i
    obtain ⟨B, hB, hiB, hpB⟩ := (hp i).2
    have hBpair : B = {i, p i} := by
      have hsub : ({i, p i} : Finset (Fin (2 * r))) ⊆ B := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact hiB
        · exact hpB
      have hcardle : B.card ≤ ({i, p i} : Finset (Fin (2 * r))).card := by
        rw [hcard B hB, Finset.card_pair (hp i).1.symm]
      exact (Finset.eq_of_subset_of_card_le hsub hcardle).symm
    have hvanB := hvan B hB
    rw [hBpair] at hvanB
    exact s5_pair hsigns (fun i => (hbounds i).1) (hp i).1.symm hvanB
  -- The partner of a right index is a left index, and conversely.
  have hp_right_left : ∀ b : Fin r,
      (p ⟨r + b.val, by have := b.isLt; omega⟩).val < r := by
    intro b
    by_contra hge
    have hηp : (fun i : Fin (2 * r) => if i.val < r then (1 : ℤ) else -1)
        (p ⟨r + b.val, by have := b.isLt; omega⟩) = -1 := ite_eq_right hge
    have hηr : (fun i : Fin (2 * r) => if i.val < r then (1 : ℤ) else -1)
        ⟨r + b.val, by have := b.isLt; omega⟩ = -1 :=
      ite_eq_right (by show ¬ r + b.val < r; omega)
    have h := (hp_sign_q ⟨r + b.val, by have := b.isLt; omega⟩).1
    rw [hηp, hηr] at h
    norm_num at h
  have hp_left_right : ∀ a : Fin r,
      ¬ (p ⟨a.val, by have := a.isLt; omega⟩).val < r := by
    intro a hlt
    have hηp : (fun i : Fin (2 * r) => if i.val < r then (1 : ℤ) else -1)
        (p ⟨a.val, by have := a.isLt; omega⟩) = 1 := ite_eq_left hlt
    have hηl : (fun i : Fin (2 * r) => if i.val < r then (1 : ℤ) else -1)
        ⟨a.val, by have := a.isLt; omega⟩ = 1 := ite_eq_left a.isLt
    have h := (hp_sign_q ⟨a.val, by have := a.isLt; omega⟩).1
    rw [hηp, hηl] at h
    norm_num at h
  refine ⟨⟨fun b => ⟨(p ⟨r + b.val, by have := b.isLt; omega⟩).val,
              hp_right_left b⟩,
            fun a => ⟨(p ⟨a.val, by have := a.isLt; omega⟩).val - r,
              by have h1 := hp_left_right a
                 have h2 := (p ⟨a.val, by have := a.isLt; omega⟩).isLt
                 omega⟩,
            ?_, ?_⟩, ?_⟩
  · intro b
    apply Fin.ext
    dsimp only
    rw [Fin.eta, hp_invol]
    exact Nat.add_sub_cancel_left r b.val
  · intro a
    apply Fin.ext
    dsimp only
    rw [show (⟨r + ((p ⟨a.val, by have := a.isLt; omega⟩).val - r),
            by have h1 := hp_left_right a
               have h2 := (p ⟨a.val, by have := a.isLt; omega⟩).isLt
               omega⟩ : Fin (2 * r)) =
          p ⟨a.val, by have := a.isLt; omega⟩ from
        Fin.ext (by
          show r + ((p ⟨a.val, by have := a.isLt; omega⟩).val - r) =
            (p ⟨a.val, by have := a.isLt; omega⟩).val
          have h1 := hp_left_right a
          omega), hp_invol]
  · intro b
    have hq := (hp_sign_q ⟨r + b.val, by have := b.isLt; omega⟩).2
    dsimp only at hq
    rw [dite_eq_left (hp_right_left b),
      dite_eq_right (show ¬ r + b.val < r by omega)] at hq
    simpa using hq.symm

/-- **Lemma 5.1**, first assertion: for `r ≥ 2` and `N ≥ 1`,
`F_r(N) ≤ ∑_π ∏_{B ∈ π} ν_{|B|}(N)`, where `π` runs over the partitions of `[2r]` into sets with
at least two elements, not all of which have exactly two elements. -/
theorem lem_blocks {r N : ℕ} (hr : 2 ≤ r) (hN : 1 ≤ N) :
    Fr r N ≤ ∑ π ∈ blockPartitions r, ∏ B ∈ π, nu B.card N := by
  unfold Fr
  apply s5_card_le (P := blockPartitions r)
    (η := fun _p i => if i.val < r then (1 : ℤ) else -1)
    (q := fun p i => if h : i.val < r then p.1.1 ⟨i.val, h⟩
      else p.1.2 ⟨i.val - r, by have _hi := i.isLt; omega⟩)
  · intro p i
    by_cases h : i.val < r <;> simp [h]
  · intro p i
    obtain ⟨-, hbounds⟩ := s5_signs_bounds p.2.1
    exact hbounds i
  · intro p
    obtain ⟨π, hcard2, hdisj, hunion, hvan, hnondeg⟩ :=
      s5_signed_partition (by omega) p.2.1
    refine ⟨π, ?_, hdisj, hunion, hvan, hnondeg⟩
    by_cases hall : ∀ B ∈ π, B.card = 2
    · exfalso
      exact p.2.2 (s5_trivial_of_pair_blocks p.2.1 hdisj hunion hvan hall)
    · push Not at hall
      obtain ⟨B, hB, hBne⟩ := hall
      simp only [blockPartitions, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.subset_univ π, hcard2, hdisj, hunion, B, hB, hBne⟩
  · intro a b h
    obtain ⟨h1, h2⟩ := s5_recovery (x := a.1.1) (y := a.1.2)
      (x' := b.1.1) (y' := b.1.2) (fun i => (h i).2)
    apply Subtype.ext
    exact Prod.ext h1 h2

/-- **Lemma 5.1**, second assertion: for `r ≥ 2` and `N ≥ 1`,
`J_r(N) ≤ ∑_π ∏_{B ∈ π} ν_{|B|}(N)`, where `π` runs over the partitions of `[2r]` into sets with
at least three elements. -/
theorem lem_blocks_J {r N : ℕ} (hr : 2 ≤ r) (hN : 1 ≤ N) :
    Jr r N ≤ ∑ π ∈ blockPartitions3 r, ∏ B ∈ π, nu B.card N := by
  unfold Jr
  apply s5_card_le (P := blockPartitions3 r)
    (η := fun _p i => if i.val < r then (1 : ℤ) else -1)
    (q := fun p i => if h : i.val < r then p.1.1 ⟨i.val, h⟩
      else p.1.2 ⟨i.val - r, by have _hi := i.isLt; omega⟩)
  · intro p i
    by_cases h : i.val < r <;> simp [h]
  · intro p i
    obtain ⟨-, hbounds⟩ := s5_signs_bounds p.2.1
    exact hbounds i
  · intro p
    obtain ⟨π, hcard2, hdisj, hunion, hvan, hnondeg⟩ :=
      s5_signed_partition (by omega) p.2.1
    refine ⟨π, ?_, hdisj, hunion, hvan, hnondeg⟩
    have hcard3 : ∀ B ∈ π, 3 ≤ B.card := by
      intro B hB
      by_contra hlt
      have hcard : B.card = 2 := by
        have h2 := hcard2 B hB
        omega
      obtain ⟨a, b, hab⟩ := s5_pair_eq p.2.1 hcard (hvan B hB)
      exact p.2.2 a b hab
    simp only [blockPartitions3, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.subset_univ π, hcard3, hdisj, hunion⟩
  · intro a b h
    obtain ⟨h1, h2⟩ := s5_recovery (x := a.1.1) (y := a.1.2)
      (x' := b.1.1) (y' := b.1.2) (fun i => (h i).2)
    apply Subtype.ext
    exact Prod.ext h1 h2

/-! ## The count and the first assertion of Theorem 1.3 -/

/-- The count of Theorem 1.3: the number of non-degenerate solutions `(a, q) ∈ ℤ^k × ℕ^k` of
`∑_i a_i/q_i = 0` with `q_i ≥ 1`, `(a_i, q_i) = 1`, `0 < |a_i| ≤ n_i` and `q_i ≤ Q_i`. -/
def fracCount (k : ℕ) (n Q : Fin k → ℝ) : ℕ :=
  Nat.card {p : (Fin k → ℤ) × (Fin k → ℕ) //
    RationalSolution p.1 p.2 ∧ NonDegenerate p.1 p.2 ∧
    ∀ i, 0 < |p.1 i| ∧ |(p.1 i : ℝ)| ≤ n i ∧ (p.2 i : ℝ) ≤ Q i}

/-- The first assertion of Theorem 1.3, as a proposition: for even `k ≥ 6` and `ε > 0` there is
`C ≥ 0`, depending on `k` and `ε` only, such that for all real `n_i ≥ 1`, `Q_i ≥ 1` the count
`fracCount k n Q` is at most `C (Y*)^ε (ρ*)^{k/2-1} ∏_i n_i`. It is a hypothesis of the results of
this file, which does not import Sections 3 and 4; it is proved in `Assembly.lean`
(`fractionsHypothesis_of_section3`). -/
def FractionsHypothesis : Prop :=
  ∀ k : ℕ, Even k → 6 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ n Q : Fin k → ℝ, (∀ i, 1 ≤ n i) → (∀ i, 1 ≤ Q i) →
      (fracCount k n Q : ℝ) ≤ C * (YStar n Q) ^ ε *
        (rhoStar n Q) ^ ((k : ℝ) / 2 - 1) * ∏ i, n i

/-! ## Lemma 5.2: helpers and the cases `j = 2`, odd `j`, even `j ≥ 6` -/

/-- Absorbing a power of `1 + log (2x)` into `x ^ ε` for `x ≥ 1`. -/
lemma s5_log_pow_le (A : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      (1 + Real.log (2 * x)) ^ A ≤ C * x ^ ε := by
  set δ : ℝ := ε / (A + 1) with hδdef
  have hA1 : (0 : ℝ) < A + 1 := by positivity
  have hδ : 0 < δ := div_pos hε hA1
  refine ⟨(1 + δ⁻¹) ^ A * (2 : ℝ) ^ (δ * A), by positivity, fun x hx => ?_⟩
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le one_pos hx
  have h2x : (1 : ℝ) ≤ 2 * x := by linarith
  have hlog_nonneg : 0 ≤ Real.log (2 * x) := Real.log_nonneg h2x
  -- `log (2x) ≤ (2x)^δ / δ`
  have hlog_le : Real.log (2 * x) ≤ (2 * x) ^ δ / δ := by
    have h1 : δ * Real.log (2 * x) = Real.log ((2 * x) ^ δ) := by
      rw [Real.log_rpow (by positivity : (0 : ℝ) < 2 * x)]
    have h2 : Real.log ((2 * x) ^ δ) ≤ (2 * x) ^ δ - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by positivity) δ)
    have h3 : δ * Real.log (2 * x) ≤ (2 * x) ^ δ := by linarith [h1 ▸ h2]
    rw [le_div_iff₀ hδ]
    linarith [h3]
  have hone_le : (1 : ℝ) ≤ (2 * x) ^ δ := Real.one_le_rpow h2x hδ.le
  have hbase : 1 + Real.log (2 * x) ≤ (1 + δ⁻¹) * (2 * x) ^ δ := by
    have h4 : Real.log (2 * x) ≤ δ⁻¹ * (2 * x) ^ δ := by
      rw [div_eq_mul_inv, mul_comm ((2 * x) ^ δ) δ⁻¹] at hlog_le
      exact hlog_le
    calc 1 + Real.log (2 * x) ≤ (2 * x) ^ δ + δ⁻¹ * (2 * x) ^ δ := by linarith
      _ = (1 + δ⁻¹) * (2 * x) ^ δ := by ring
  have hbase_nonneg : (0 : ℝ) ≤ 1 + Real.log (2 * x) := by linarith
  have hexp : δ * (A : ℝ) ≤ ε := by
    rw [hδdef, div_mul_eq_mul_div, div_le_iff₀ hA1]
    have hA : (0 : ℝ) ≤ A := by positivity
    nlinarith [hε.le, hA]
  calc (1 + Real.log (2 * x)) ^ A
      ≤ ((1 + δ⁻¹) * (2 * x) ^ δ) ^ A :=
        pow_le_pow_left₀ hbase_nonneg hbase A
    _ = (1 + δ⁻¹) ^ A * (2 : ℝ) ^ (δ * A) * x ^ (δ * A) := by
        rw [mul_pow, ← Real.rpow_natCast ((2 * x) ^ δ) A,
          ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * x),
          Real.mul_rpow (by norm_num) hx0.le]
        ring
    _ ≤ (1 + δ⁻¹) ^ A * (2 : ℝ) ^ (δ * A) * x ^ ε := by
        gcongr

/-- A subtype of pairs `(a, q)` with `|a i| ≤ 1` and `1 ≤ q i ≤ N` is finite. -/
lemma s5c_finite_bounded {j N : ℕ}
    {P : ((Fin j → ℤ) × (Fin j → ℕ)) → Prop}
    (hP : ∀ p, P p → (∀ i, |(p.1 i : ℝ)| ≤ 1) ∧ ∀ i, 1 ≤ p.2 i ∧ p.2 i ≤ N) :
    Finite {p // P p} := by
  apply Finite.of_injective
    (fun p : {p // P p} =>
      ((fun i => (⟨(p.1.1 i + 1).toNat, by
          have hb := (hP p.1 p.2).1 i
          have h1 : -1 ≤ p.1.1 i ∧ p.1.1 i ≤ 1 := by
            have h2 : (-1 : ℝ) ≤ (p.1.1 i : ℝ) ∧ (p.1.1 i : ℝ) ≤ 1 := by
              simpa using abs_le.mp hb
            exact_mod_cast h2
          omega⟩ : Fin 3)),
       (fun i => (⟨p.1.2 i - 1, by
          have hb := (hP p.1 p.2).2 i
          omega⟩ : Fin N))))
  intro p p' hEq
  have h1 : ∀ i, (p.1.1 i + 1).toNat = (p'.1.1 i + 1).toNat := by
    intro i
    have := congrFun (congrArg Prod.fst hEq) i
    exact congrArg Fin.val this
  have h2 : ∀ i, p.1.2 i - 1 = p'.1.2 i - 1 := by
    intro i
    have := congrFun (congrArg Prod.snd hEq) i
    exact congrArg Fin.val this
  apply Subtype.ext
  apply Prod.ext <;> funext i
  · have hb := (hP p.1 p.2).1 i
    have hb' := (hP p'.1 p'.2).1 i
    have ha : -1 ≤ p.1.1 i ∧ p.1.1 i ≤ 1 := by
      have h3 : (-1 : ℝ) ≤ (p.1.1 i : ℝ) ∧ (p.1.1 i : ℝ) ≤ 1 := by
        simpa using abs_le.mp hb
      exact_mod_cast h3
    have ha' : -1 ≤ p'.1.1 i ∧ p'.1.1 i ≤ 1 := by
      have h3 : (-1 : ℝ) ≤ (p'.1.1 i : ℝ) ∧ (p'.1.1 i : ℝ) ≤ 1 := by
        simpa using abs_le.mp hb'
      exact_mod_cast h3
    have := h1 i
    omega
  · have hb := (hP p.1 p.2).2 i
    have hb' := (hP p'.1 p'.2).2 i
    have := h2 i
    omega

/-- The subtype counted by `nu j N` is finite (injection into signs × `Fin N`'s). -/
lemma s5c_finite_nu (j N : ℕ) :
    Finite {p : (Fin j → ℤ) × (Fin j → ℕ) //
      (∀ i, p.1 i = 1 ∨ p.1 i = -1) ∧ (∀ i, 1 ≤ p.2 i ∧ p.2 i ≤ N) ∧
      NonDegenerate p.1 p.2 ∧ fracSum p.1 p.2 Finset.univ = 0} := by
  apply Finite.of_injective
    (fun p : {p : (Fin j → ℤ) × (Fin j → ℕ) //
        (∀ i, p.1 i = 1 ∨ p.1 i = -1) ∧ (∀ i, 1 ≤ p.2 i ∧ p.2 i ≤ N) ∧
        NonDegenerate p.1 p.2 ∧ fracSum p.1 p.2 Finset.univ = 0} =>
      ((fun i => decide (p.1.1 i = 1)),
       (fun i => (⟨p.1.2 i - 1, by
          have hb := p.2.2.1 i
          omega⟩ : Fin N))))
  intro p p' hEq
  have h1 : ∀ i, decide (p.1.1 i = 1) = decide (p'.1.1 i = 1) := by
    intro i
    exact congrFun (congrArg Prod.fst hEq) i
  have h2 : ∀ i, p.1.2 i - 1 = p'.1.2 i - 1 := by
    intro i
    have := congrFun (congrArg Prod.snd hEq) i
    exact congrArg Fin.val this
  apply Subtype.ext
  apply Prod.ext <;> funext i
  · have ha := p.2.1 i
    have ha' := p'.2.1 i
    have hd := h1 i
    rcases ha with ha | ha <;> rcases ha' with ha' | ha' <;> simp_all
  · have hb := p.2.2.1 i
    have hb' := p'.2.2.1 i
    have := h2 i
    omega

/-- Crude bound `ν_j(N) ≤ 2^j N^j`. -/
lemma s5_nu_le (j N : ℕ) : nu j N ≤ 2 ^ j * N ^ j := by
  have hcard : Nat.card {p : (Fin j → ℤ) × (Fin j → ℕ) //
        (∀ i, p.1 i = 1 ∨ p.1 i = -1) ∧ (∀ i, 1 ≤ p.2 i ∧ p.2 i ≤ N) ∧
        NonDegenerate p.1 p.2 ∧ fracSum p.1 p.2 Finset.univ = 0}
      ≤ Nat.card ((Fin j → Bool) × (Fin j → Fin N)) := by
    apply Nat.card_le_card_of_injective
      (fun p : {p : (Fin j → ℤ) × (Fin j → ℕ) //
          (∀ i, p.1 i = 1 ∨ p.1 i = -1) ∧ (∀ i, 1 ≤ p.2 i ∧ p.2 i ≤ N) ∧
          NonDegenerate p.1 p.2 ∧ fracSum p.1 p.2 Finset.univ = 0} =>
        ((fun i => decide (p.1.1 i = 1)),
         (fun i => (⟨p.1.2 i - 1, by
            have hb := p.2.2.1 i
            omega⟩ : Fin N))))
    intro p p' hEq
    have h1 : ∀ i, decide (p.1.1 i = 1) = decide (p'.1.1 i = 1) := by
      intro i
      exact congrFun (congrArg Prod.fst hEq) i
    have h2 : ∀ i, p.1.2 i - 1 = p'.1.2 i - 1 := by
      intro i
      have := congrFun (congrArg Prod.snd hEq) i
      exact congrArg Fin.val this
    apply Subtype.ext
    apply Prod.ext <;> funext i
    · have ha := p.2.1 i
      have ha' := p'.2.1 i
      have hd := h1 i
      rcases ha with ha | ha <;> rcases ha' with ha' | ha' <;> simp_all
    · have hb := p.2.2.1 i
      have hb' := p'.2.2.1 i
      have := h2 i
      omega
  have hcod : Nat.card ((Fin j → Bool) × (Fin j → Fin N)) = 2 ^ j * N ^ j := by
    simp [Nat.card_eq_fintype_card]
  unfold nu
  rw [hcod] at hcard
  exact hcard

/-- Case `j = 2`: `(η₀, q₀)` determines the solution, so `ν₂(N) ≤ 2N`. -/
lemma s5_nu_two_le (N : ℕ) : nu 2 N ≤ 2 * N := by
  have key : ∀ (η : Fin 2 → ℤ) (q : Fin 2 → ℕ),
      (∀ i, η i = 1 ∨ η i = -1) → (∀ i, 1 ≤ q i ∧ q i ≤ N) →
      fracSum η q Finset.univ = 0 → η 1 = -η 0 ∧ q 1 = q 0 := by
    intro η q hη hq hsum
    unfold fracSum at hsum
    rw [Fin.sum_univ_two] at hsum
    have hq0 : (q 0 : ℚ) ≠ 0 := by
      have h := (hq 0).1
      positivity
    have hq1 : (q 1 : ℚ) ≠ 0 := by
      have h := (hq 1).1
      positivity
    have hηabs : ∀ i, |(η i : ℚ)| = 1 := by
      intro i
      rcases hη i with h | h <;> simp [h]
    have habs : |(η 1 : ℚ) / (q 1 : ℚ)| = |(η 0 : ℚ) / (q 0 : ℚ)| := by
      have h : (η 1 : ℚ) / (q 1 : ℚ) = -((η 0 : ℚ) / (q 0 : ℚ)) := by
        linarith [hsum]
      rw [h, abs_neg]
    rw [abs_div, abs_div, hηabs 1, hηabs 0] at habs
    rw [abs_of_nonneg (by positivity : (0 : ℚ) ≤ (q 1 : ℚ)),
      abs_of_nonneg (by positivity : (0 : ℚ) ≤ (q 0 : ℚ))] at habs
    have hqeq : q 1 = q 0 := by
      have h : (q 1 : ℚ) = (q 0 : ℚ) :=
        inv_inj.mp (by simpa [one_div] using habs)
      exact_mod_cast h
    refine ⟨?_, hqeq⟩
    rw [hqeq, ← add_div] at hsum
    have hsum' : (η 0 : ℚ) + (η 1 : ℚ) = 0 := by
      have h := (div_eq_zero_iff.mp hsum).resolve_right hq0
      exact h
    have h : (η 1 : ℚ) = -(η 0 : ℚ) := by linarith
    exact_mod_cast h
  have hcard : Nat.card {p : (Fin 2 → ℤ) × (Fin 2 → ℕ) //
        (∀ i, p.1 i = 1 ∨ p.1 i = -1) ∧ (∀ i, 1 ≤ p.2 i ∧ p.2 i ≤ N) ∧
        NonDegenerate p.1 p.2 ∧ fracSum p.1 p.2 Finset.univ = 0}
      ≤ Nat.card (Bool × Fin N) := by
    apply Nat.card_le_card_of_injective
      (fun p : {p : (Fin 2 → ℤ) × (Fin 2 → ℕ) //
          (∀ i, p.1 i = 1 ∨ p.1 i = -1) ∧ (∀ i, 1 ≤ p.2 i ∧ p.2 i ≤ N) ∧
          NonDegenerate p.1 p.2 ∧ fracSum p.1 p.2 Finset.univ = 0} =>
        (decide (p.1.1 0 = 1),
         (⟨p.1.2 0 - 1, by have hb := p.2.2.1 0; omega⟩ : Fin N)))
    intro p p' hEq
    have hbool : decide (p.1.1 0 = 1) = decide (p'.1.1 0 = 1) :=
      congrArg Prod.fst hEq
    have hfin : p.1.2 0 - 1 = p'.1.2 0 - 1 :=
      congrArg Fin.val (congrArg Prod.snd hEq)
    have hη0 : p.1.1 0 = p'.1.1 0 := by
      have ha := p.2.1 0
      have ha' := p'.2.1 0
      rcases ha with ha | ha <;> rcases ha' with ha' | ha' <;> simp_all
    have hq0 : p.1.2 0 = p'.1.2 0 := by
      have hb := p.2.2.1 0
      have hb' := p'.2.2.1 0
      omega
    have keyp := key p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.2
    have keyp' := key p'.1.1 p'.1.2 p'.2.1 p'.2.2.1 p'.2.2.2.2
    apply Subtype.ext
    apply Prod.ext <;> funext i <;> fin_cases i <;>
      simp [hη0, hq0, keyp.1, keyp.2, keyp'.1, keyp'.2]
  have hcod : Nat.card (Bool × Fin N) = 2 * N := by
    simp [Nat.card_eq_fintype_card]
  unfold nu
  rw [hcod] at hcard
  exact hcard

/-- Lemma 5.2 for odd `j ≥ 3`, from the hypothesis `BKHypothesis` with `n = 1` and `Q = N`. -/
lemma s5_case_odd (hBK : BKHypothesis) {j : ℕ} (hjodd : Odd j) (hj : 3 ≤ j)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      (nu j N : ℝ) ≤ C * (N : ℝ) ^ (theta j + ε) := by
  obtain ⟨Cbk, A, hCbk, hbk⟩ := hBK j hjodd hj
  obtain ⟨Clog, hClog, hlog⟩ := s5_log_pow_le A hε
  obtain ⟨r, hr⟩ := hjodd
  refine ⟨Cbk * Clog + 2 ^ j, by positivity, fun N hN => ?_⟩
  have htheta : theta j = (r : ℝ) := by
    unfold theta
    rw [ite_eq_right (show ¬j = 2 by omega), ite_eq_left (show Odd j from ⟨r, hr⟩), hr]
    push_cast
    ring
  rw [htheta]
  by_cases hN1 : N = 1
  · subst hN1
    have hcrude := s5_nu_le j 1
    simp only [one_pow, mul_one] at hcrude
    have hnu : (nu j 1 : ℝ) ≤ 2 ^ j := by exact_mod_cast hcrude
    simp only [Nat.cast_one, Real.one_rpow, mul_one]
    have hnn : (0 : ℝ) ≤ Cbk * Clog := mul_nonneg hCbk hClog
    linarith
  · have hN2 : 2 ≤ N := by omega
    have hle_nat : nu j N ≤ bkCount j 1 N := by
      haveI : Finite {p : (Fin j → ℤ) × (Fin j → ℕ) //
          (∀ i, 1 ≤ p.2 i) ∧ (∀ i, Nat.Coprime (p.1 i).natAbs (p.2 i)) ∧
          (∀ i, |(p.1 i : ℝ)| ≤ 1) ∧ (∀ i, (p.2 i : ℝ) ≤ (N : ℝ)) ∧
          ∃ m : ℤ, fracSum p.1 p.2 Finset.univ = (m : ℚ)} :=
        s5c_finite_bounded (N := N) (fun p hp =>
          ⟨hp.2.2.1, fun i => ⟨hp.1 i, by exact_mod_cast hp.2.2.2.1 i⟩⟩)
      unfold nu bkCount
      apply Nat.card_le_card_of_injective
        (fun p : {p : (Fin j → ℤ) × (Fin j → ℕ) //
            (∀ i, p.1 i = 1 ∨ p.1 i = -1) ∧ (∀ i, 1 ≤ p.2 i ∧ p.2 i ≤ N) ∧
            NonDegenerate p.1 p.2 ∧ fracSum p.1 p.2 Finset.univ = 0} =>
          (⟨p.1, fun i => (p.2.2.1 i).1,
            fun i => by
              rcases p.2.1 i with h | h <;> simp [h],
            fun i => by
              rcases p.2.1 i with h | h <;> simp [h],
            fun i => by exact_mod_cast (p.2.2.1 i).2,
            ⟨0, by simpa using p.2.2.2.2⟩⟩ :
            {p : (Fin j → ℤ) × (Fin j → ℕ) //
              (∀ i, 1 ≤ p.2 i) ∧ (∀ i, Nat.Coprime (p.1 i).natAbs (p.2 i)) ∧
              (∀ i, |(p.1 i : ℝ)| ≤ 1) ∧ (∀ i, (p.2 i : ℝ) ≤ (N : ℝ)) ∧
              ∃ m : ℤ, fracSum p.1 p.2 Finset.univ = (m : ℚ)}))
      intro p p' hEq
      have hη := congrArg (fun x => x.1.1) hEq
      have hq := congrArg (fun x => x.1.2) hEq
      exact Subtype.ext (Prod.ext hη hq)
    have hbkN := hbk 1 (N : ℝ) le_rfl (by exact_mod_cast hN)
      (by exact_mod_cast hN2)
    have hexp_nat : (j - 1) / 2 = r := by omega
    rw [hexp_nat] at hbkN
    simp only [one_pow, mul_one] at hbkN
    have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hlogN : (Real.log (N : ℝ)) ^ A ≤ Clog * (N : ℝ) ^ ε := by
      refine le_trans (pow_le_pow_left₀
        (Real.log_nonneg hNreal) ?_ A) (hlog (N : ℝ) hNreal)
      have hmono : Real.log (N : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
        Real.log_le_log (by positivity) (by linarith)
      linarith
    calc (nu j N : ℝ) ≤ (bkCount j 1 (N : ℝ) : ℝ) := by exact_mod_cast hle_nat
      _ ≤ Cbk * (Real.log (N : ℝ)) ^ A * (N : ℝ) ^ r := hbkN
      _ ≤ Cbk * (Clog * (N : ℝ) ^ ε) * (N : ℝ) ^ r :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlogN hCbk) (by positivity)
      _ = (Cbk * Clog) * (N : ℝ) ^ ((r : ℝ) + ε) := by
          rw [← Real.rpow_natCast (N : ℝ) r]
          have h : Cbk * (Clog * (N : ℝ) ^ ε) * (N : ℝ) ^ (r : ℝ)
              = (Cbk * Clog) * ((N : ℝ) ^ ε * (N : ℝ) ^ (r : ℝ)) := by ring
          rw [h, ← Real.rpow_add (by positivity : (0 : ℝ) < N), add_comm ε (r : ℝ)]
      _ ≤ (Cbk * Clog + 2 ^ j) * (N : ℝ) ^ ((r : ℝ) + ε) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
          have hpos : (0 : ℝ) < 2 ^ j := by positivity
          linarith

/-- Lemma 5.2 for even `j ≥ 6`, from `FractionsHypothesis` with `n_i = 1` and `Q_i = N`. -/
lemma s5_case_even (hFrac : FractionsHypothesis) {j : ℕ} (hjeven : Even j)
    (hj : 6 ≤ j) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      (nu j N : ℝ) ≤ C * (N : ℝ) ^ (theta j + ε) := by
  obtain ⟨Cf, hCf, hf⟩ := hFrac j hjeven hj ε hε
  refine ⟨Cf * (2 : ℝ) ^ ε, by positivity, fun N hN => ?_⟩
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hN
  haveI : Nonempty (Fin j) := ⟨⟨0, by omega⟩⟩
  have hrho : rhoStar (fun _ : Fin j => (1 : ℝ)) (fun _ : Fin j => (N : ℝ)) = (N : ℝ) := by
    unfold rhoStar
    simp [max_eq_right hNreal]
  have hY : YStar (fun _ : Fin j => (1 : ℝ)) (fun _ : Fin j => (N : ℝ)) ≤ 2 * (N : ℝ) := by
    unfold YStar
    simp only [ciSup_const]
    apply max_le
    · linarith
    · apply max_le <;> linarith
  have hYnn : (0 : ℝ) ≤ YStar (fun _ : Fin j => (1 : ℝ)) (fun _ : Fin j => (N : ℝ)) := by
    unfold YStar
    exact le_trans (by norm_num) (le_max_left _ _)
  have hle_nat : nu j N ≤ fracCount j (fun _ : Fin j => (1 : ℝ)) (fun _ : Fin j => (N : ℝ)) := by
    haveI : Finite {p : (Fin j → ℤ) × (Fin j → ℕ) //
        RationalSolution p.1 p.2 ∧ NonDegenerate p.1 p.2 ∧
        ∀ i, 0 < |p.1 i| ∧ |(p.1 i : ℝ)| ≤ (fun _ : Fin j => (1 : ℝ)) i ∧
          (p.2 i : ℝ) ≤ (fun _ : Fin j => (N : ℝ)) i} :=
      s5c_finite_bounded (N := N) (fun p hp =>
        ⟨fun i => (hp.2.2 i).2.1,
         fun i => ⟨hp.1.1 i, by
           exact_mod_cast (show (p.2 i : ℝ) ≤ (N : ℝ) from (hp.2.2 i).2.2)⟩⟩)
    unfold nu fracCount
    apply Nat.card_le_card_of_injective
      (fun p : {p : (Fin j → ℤ) × (Fin j → ℕ) //
          (∀ i, p.1 i = 1 ∨ p.1 i = -1) ∧ (∀ i, 1 ≤ p.2 i ∧ p.2 i ≤ N) ∧
          NonDegenerate p.1 p.2 ∧ fracSum p.1 p.2 Finset.univ = 0} =>
        (⟨p.1, ⟨fun i => (p.2.2.1 i).1,
            fun i => by rcases p.2.1 i with h | h <;> simp [h],
            p.2.2.2.2⟩,
          p.2.2.2.1,
          fun i => ⟨by rcases p.2.1 i with h | h <;> simp [h],
            by rcases p.2.1 i with h | h <;> simp [h],
            by show ((p.1.2 i : ℕ) : ℝ) ≤ (N : ℝ)
               exact_mod_cast (p.2.2.1 i).2⟩⟩ :
          {p : (Fin j → ℤ) × (Fin j → ℕ) //
            RationalSolution p.1 p.2 ∧ NonDegenerate p.1 p.2 ∧
            ∀ i, 0 < |p.1 i| ∧ |(p.1 i : ℝ)| ≤ (fun _ : Fin j => (1 : ℝ)) i ∧
              (p.2 i : ℝ) ≤ (fun _ : Fin j => (N : ℝ)) i}))
    intro p p' hEq
    have hη := congrArg (fun x => x.1.1) hEq
    have hq := congrArg (fun x => x.1.2) hEq
    exact Subtype.ext (Prod.ext hη hq)
  have hfN := hf (fun _ : Fin j => (1 : ℝ)) (fun _ : Fin j => (N : ℝ))
    (fun _ => le_rfl) (fun _ => hNreal)
  rw [hrho] at hfN
  simp only [Finset.prod_const_one, mul_one] at hfN
  have htheta : theta j = (j : ℝ) / 2 - 1 := by
    unfold theta
    rw [ite_eq_right (show ¬j = 2 by omega),
      ite_eq_right (Nat.not_odd_iff_even.mpr hjeven)]
  rw [htheta]
  calc (nu j N : ℝ) ≤ (fracCount j (fun _ : Fin j => (1 : ℝ)) (fun _ : Fin j => (N : ℝ)) : ℝ) := by
        exact_mod_cast hle_nat
    _ ≤ Cf * (YStar (fun _ : Fin j => (1 : ℝ)) (fun _ : Fin j => (N : ℝ))) ^ ε *
          (N : ℝ) ^ ((j : ℝ) / 2 - 1) := hfN
    _ ≤ Cf * (2 * (N : ℝ)) ^ ε * (N : ℝ) ^ ((j : ℝ) / 2 - 1) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hYnn hY hε.le) hCf)
          (Real.rpow_nonneg (by positivity) _)
    _ = (Cf * (2 : ℝ) ^ ε) * (N : ℝ) ^ ((j : ℝ) / 2 - 1 + ε) := by
        rw [Real.mul_rpow (by norm_num) (by positivity : (0 : ℝ) ≤ N)]
        have h : Cf * ((2 : ℝ) ^ ε * (N : ℝ) ^ ε) * (N : ℝ) ^ ((j : ℝ) / 2 - 1)
            = (Cf * (2 : ℝ) ^ ε) *
              ((N : ℝ) ^ ε * (N : ℝ) ^ ((j : ℝ) / 2 - 1)) := by ring
        rw [h, ← Real.rpow_add (by positivity : (0 : ℝ) < N),
          add_comm ε ((j : ℝ) / 2 - 1)]

/-! ## Lemma 5.2, case `j = 4`: Heath-Brown on Cayley's cubic surface -/

/-- `ξ_i = η_i q_i`. -/
def s5_xi (p : (Fin 4 → ℤ) × (Fin 4 → ℕ)) (i : Fin 4) : ℤ :=
  p.1 i * (p.2 i : ℤ)

/-- `h = gcd_i |ξ_i|`. -/
def s5_h (p : (Fin 4 → ℤ) × (Fin 4 → ℕ)) : ℕ :=
  Finset.univ.gcd fun i => (s5_xi p i).natAbs

/-- `ζ_i = ξ_i / h`. -/
def s5_zeta (p : (Fin 4 → ℤ) × (Fin 4 → ℕ)) (i : Fin 4) : ℤ :=
  s5_xi p i / (s5_h p : ℤ)

/-- The subtype counted by `hbCount B` is finite. -/
lemma s5_finite_hb (B : ℕ) :
    Finite {ξ : Fin 4 → ℤ //
      (∀ i, 0 < |ξ i| ∧ |ξ i| ≤ (B : ℤ)) ∧
      (∑ i, ∏ i' ∈ Finset.univ \ {i}, ξ i') = 0 ∧
      (∀ d : ℕ, (∀ i, (d : ℤ) ∣ ξ i) → d = 1) ∧
      ¬(ξ 0 + ξ 1 = 0 ∧ ξ 2 + ξ 3 = 0) ∧
      ¬(ξ 0 + ξ 2 = 0 ∧ ξ 1 + ξ 3 = 0) ∧
      ¬(ξ 0 + ξ 3 = 0 ∧ ξ 1 + ξ 2 = 0)} := by
  apply Finite.of_injective
    (fun ξ : {ξ : Fin 4 → ℤ //
        (∀ i, 0 < |ξ i| ∧ |ξ i| ≤ (B : ℤ)) ∧
        (∑ i, ∏ i' ∈ Finset.univ \ {i}, ξ i') = 0 ∧
        (∀ d : ℕ, (∀ i, (d : ℤ) ∣ ξ i) → d = 1) ∧
        ¬(ξ 0 + ξ 1 = 0 ∧ ξ 2 + ξ 3 = 0) ∧
        ¬(ξ 0 + ξ 2 = 0 ∧ ξ 1 + ξ 3 = 0) ∧
        ¬(ξ 0 + ξ 3 = 0 ∧ ξ 1 + ξ 2 = 0)} =>
      fun i => (⟨(ξ.1 i + (B : ℤ)).toNat, by
        have hb := (ξ.2.1 i).2
        have h1 := abs_le.mp hb
        omega⟩ : Fin (2 * B + 1)))
  intro ξ ξ' hEq
  apply Subtype.ext
  funext i
  have hval : (ξ.1 i + (B : ℤ)).toNat = (ξ'.1 i + (B : ℤ)).toNat :=
    congrArg Fin.val (congrFun hEq i)
  have hb := abs_le.mp (ξ.2.1 i).2
  have hb' := abs_le.mp (ξ'.2.1 i).2
  omega

/-- `(η, q)` is recovered from `ξ_i = η_i q_i`. -/
lemma s5_recover {p p' : (Fin 4 → ℤ) × (Fin 4 → ℕ)}
    (hη : ∀ i, p.1 i = 1 ∨ p.1 i = -1) (_hq : ∀ i, 1 ≤ p.2 i)
    (hη' : ∀ i, p'.1 i = 1 ∨ p'.1 i = -1) (hq' : ∀ i, 1 ≤ p'.2 i)
    (hξ : ∀ i, s5_xi p i = s5_xi p' i) : p = p' := by
  have hqeq : ∀ i, p.2 i = p'.2 i := by
    intro i
    have h1 : (s5_xi p i).natAbs = p.2 i := by
      unfold s5_xi
      rw [Int.natAbs_mul]
      rcases hη i with h | h <;> simp [h]
    have h2 : (s5_xi p' i).natAbs = p'.2 i := by
      unfold s5_xi
      rw [Int.natAbs_mul]
      rcases hη' i with h | h <;> simp [h]
    rw [hξ i] at h1
    rw [← h1, h2]
  apply Prod.ext
  · funext i
    have hxi := hξ i
    unfold s5_xi at hxi
    rw [hqeq i] at hxi
    have hqi := hq' i
    rcases hη i with h | h <;> rcases hη' i with h' | h' <;>
      rw [h, h'] at hxi ⊢ <;> simp at hxi ⊢ <;> omega
  · funext i
    exact hqeq i

/-- For a solution counted by `ν₄(N)`, `ζ = ξ/h` is counted by
`hbCount (N/h)`, where `h = gcd |ξ_i| ∈ [1, N]`. -/
lemma s5_four_props {N : ℕ} {p : (Fin 4 → ℤ) × (Fin 4 → ℕ)}
    (hp : (∀ i, p.1 i = 1 ∨ p.1 i = -1) ∧ (∀ i, 1 ≤ p.2 i ∧ p.2 i ≤ N) ∧
      NonDegenerate p.1 p.2 ∧ fracSum p.1 p.2 Finset.univ = 0) :
    1 ≤ s5_h p ∧ s5_h p ≤ N ∧
    (∀ i, s5_xi p i = (s5_h p : ℤ) * s5_zeta p i) ∧
    ((∀ i, 0 < |s5_zeta p i| ∧ |s5_zeta p i| ≤ ((N / s5_h p : ℕ) : ℤ)) ∧
     (∑ i, ∏ i' ∈ Finset.univ \ {i}, s5_zeta p i') = 0 ∧
     (∀ d : ℕ, (∀ i, (d : ℤ) ∣ s5_zeta p i) → d = 1) ∧
     ¬(s5_zeta p 0 + s5_zeta p 1 = 0 ∧ s5_zeta p 2 + s5_zeta p 3 = 0) ∧
     ¬(s5_zeta p 0 + s5_zeta p 2 = 0 ∧ s5_zeta p 1 + s5_zeta p 3 = 0) ∧
     ¬(s5_zeta p 0 + s5_zeta p 3 = 0 ∧ s5_zeta p 1 + s5_zeta p 2 = 0)) := by
  obtain ⟨hη, hq, hnd, hsum⟩ := hp
  have hξne : ∀ i, s5_xi p i ≠ 0 := by
    intro i
    unfold s5_xi
    apply mul_ne_zero
    · rcases hη i with h | h <;> simp [h]
    · exact_mod_cast (show p.2 i ≠ 0 by have h := (hq i).1; omega)
  have hξnat : ∀ i, (s5_xi p i).natAbs = p.2 i := by
    intro i
    unfold s5_xi
    rw [Int.natAbs_mul]
    rcases hη i with h | h <;> simp [h]
  have hdvd_nat : ∀ i, s5_h p ∣ p.2 i := by
    intro i
    have h := Finset.gcd_dvd (s := Finset.univ)
      (f := fun i => (s5_xi p i).natAbs) (Finset.mem_univ i)
    rw [hξnat i] at h
    exact h
  have hhpos : 0 < s5_h p := by
    rcases Nat.eq_zero_or_pos (s5_h p) with h | h
    · rw [h] at hdvd_nat
      have h0 := hdvd_nat 0
      simp at h0
      have hq0 := (hq 0).1
      omega
    · exact h
  have hhle : s5_h p ≤ N :=
    le_trans (Nat.le_of_dvd (hq 0).1 (hdvd_nat 0)) (hq 0).2
  have hdvd_int : ∀ i, (s5_h p : ℤ) ∣ s5_xi p i := by
    intro i
    rw [Int.natCast_dvd, hξnat i]
    exact hdvd_nat i
  have hξeq : ∀ i, s5_xi p i = (s5_h p : ℤ) * s5_zeta p i := by
    intro i
    unfold s5_zeta
    rw [mul_comm]
    exact (Int.ediv_mul_cancel (hdvd_int i)).symm
  have hζne : ∀ i, s5_zeta p i ≠ 0 := by
    intro i hi
    apply hξne i
    rw [hξeq i, hi, mul_zero]
  have hζnat_mul : ∀ i, s5_h p * (s5_zeta p i).natAbs = p.2 i := by
    intro i
    have h := congrArg Int.natAbs (hξeq i)
    simpa [Int.natAbs_mul, hξnat i] using h.symm
  have hζbound : ∀ i, 0 < |s5_zeta p i| ∧
      |s5_zeta p i| ≤ ((N / s5_h p : ℕ) : ℤ) := by
    intro i
    refine ⟨abs_pos.mpr (hζne i), ?_⟩
    rw [← Int.natCast_natAbs]
    exact_mod_cast (Nat.le_div_iff_mul_le hhpos).mpr (by
      rw [mul_comm]
      rw [hζnat_mul i]
      exact (hq i).2)
  -- Reciprocals: `1/ζ_i = h · (η_i/q_i)`.
  have hrecipζ : ∀ i, (1 : ℚ) / (s5_zeta p i : ℚ)
      = (s5_h p : ℚ) * ((p.1 i : ℚ) / (p.2 i : ℚ)) := by
    intro i
    have hrecipξ : (1 : ℚ) / ((s5_xi p i : ℤ) : ℚ)
        = (p.1 i : ℚ) / (p.2 i : ℚ) := by
      rcases hη i with h | h <;> simp [s5_xi, h, div_eq_mul_inv]
    have hξcast : ((s5_xi p i : ℤ) : ℚ)
        = (s5_h p : ℚ) * (s5_zeta p i : ℚ) := by
      exact_mod_cast hξeq i
    have hhQ : (s5_h p : ℚ) ≠ 0 := by exact_mod_cast hhpos.ne'
    have hζQ : (s5_zeta p i : ℚ) ≠ 0 := by exact_mod_cast hζne i
    rw [← hrecipξ, hξcast]
    field_simp
  -- No pair `ζ_a + ζ_b = 0` for `a ≠ b`, by non-degeneracy on `{a, b}`.
  have hpair_ne : ∀ a b : Fin 4, a ≠ b → s5_zeta p a + s5_zeta p b ≠ 0 := by
    intro a b hab hpair
    have hζb : s5_zeta p b = -s5_zeta p a := by omega
    have hsumzero : (p.1 a : ℚ) / (p.2 a : ℚ)
        + (p.1 b : ℚ) / (p.2 b : ℚ) = 0 := by
      have hhQ : (s5_h p : ℚ) ≠ 0 := by exact_mod_cast hhpos.ne'
      have hmul : (s5_h p : ℚ) * ((p.1 a : ℚ) / (p.2 a : ℚ)
          + (p.1 b : ℚ) / (p.2 b : ℚ)) = 0 := by
        rw [mul_add, ← hrecipζ a, ← hrecipζ b, hζb]
        simp
      exact (mul_eq_zero.mp hmul).resolve_left hhQ
    have hfrac : fracSum p.1 p.2 {a, b}
        = (p.1 a : ℚ) / (p.2 a : ℚ) + (p.1 b : ℚ) / (p.2 b : ℚ) := by
      unfold fracSum
      rw [Finset.sum_pair hab]
    have hne_univ : ({a, b} : Finset (Fin 4)) ≠ Finset.univ := by
      intro hcon
      have hcard := congrArg Finset.card hcon
      simp [Finset.card_pair hab] at hcard
    exact hnd {a, b} ⟨a, by simp⟩ hne_univ (by rw [hfrac]; exact hsumzero)
  -- Cayley's cubic: `∑_i ∏_{i'≠i} ζ_i' = 0`.
  have hCayley : (∑ i, ∏ i' ∈ Finset.univ \ {i}, s5_zeta p i') = 0 := by
    have hexpand : (∑ i, ∏ i' ∈ Finset.univ \ {i}, s5_zeta p i')
        = s5_zeta p 1 * s5_zeta p 2 * s5_zeta p 3
          + s5_zeta p 0 * s5_zeta p 2 * s5_zeta p 3
          + s5_zeta p 0 * s5_zeta p 1 * s5_zeta p 3
          + s5_zeta p 0 * s5_zeta p 1 * s5_zeta p 2 := by
      have h0 : Finset.univ \ {(0 : Fin 4)} = {1, 2, 3} := by decide
      have h1 : Finset.univ \ {(1 : Fin 4)} = {0, 2, 3} := by decide
      have h2 : Finset.univ \ {(2 : Fin 4)} = {0, 1, 3} := by decide
      have h3 : Finset.univ \ {(3 : Fin 4)} = {0, 1, 2} := by decide
      simp [Fin.sum_univ_four, h0, h1, h2, h3]
      ring
    have hQ : ((∑ i, ∏ i' ∈ Finset.univ \ {i}, s5_zeta p i' : ℤ) : ℚ) = 0 := by
      rw [hexpand]
      push_cast
      have hζQ : ∀ i, (s5_zeta p i : ℚ) ≠ 0 := fun i => by
        exact_mod_cast hζne i
      have hfact : (s5_zeta p 1 : ℚ) * s5_zeta p 2 * s5_zeta p 3
            + s5_zeta p 0 * s5_zeta p 2 * s5_zeta p 3
            + s5_zeta p 0 * s5_zeta p 1 * s5_zeta p 3
            + s5_zeta p 0 * s5_zeta p 1 * s5_zeta p 2
          = (s5_zeta p 0 * s5_zeta p 1 * s5_zeta p 2 * s5_zeta p 3 : ℚ)
            * ((1 : ℚ) / s5_zeta p 0 + 1 / s5_zeta p 1
              + 1 / s5_zeta p 2 + 1 / s5_zeta p 3) := by
        field_simp [hζQ 0, hζQ 1, hζQ 2, hζQ 3]
      have hsum4 : (p.1 0 : ℚ) / (p.2 0 : ℚ) + (p.1 1 : ℚ) / (p.2 1 : ℚ)
          + (p.1 2 : ℚ) / (p.2 2 : ℚ) + (p.1 3 : ℚ) / (p.2 3 : ℚ) = 0 := by
        have h := hsum
        unfold fracSum at h
        rwa [Fin.sum_univ_four] at h
      rw [hfact, hrecipζ 0, hrecipζ 1, hrecipζ 2, hrecipζ 3]
      have hfactor : (s5_h p : ℚ) * ((p.1 0 : ℚ) / (p.2 0 : ℚ))
            + (s5_h p : ℚ) * ((p.1 1 : ℚ) / (p.2 1 : ℚ))
            + (s5_h p : ℚ) * ((p.1 2 : ℚ) / (p.2 2 : ℚ))
            + (s5_h p : ℚ) * ((p.1 3 : ℚ) / (p.2 3 : ℚ))
          = (s5_h p : ℚ) * ((p.1 0 : ℚ) / (p.2 0 : ℚ)
            + (p.1 1 : ℚ) / (p.2 1 : ℚ) + (p.1 2 : ℚ) / (p.2 2 : ℚ)
            + (p.1 3 : ℚ) / (p.2 3 : ℚ)) := by ring
      rw [hfactor, hsum4]
      simp
    exact_mod_cast hQ
  -- Coprimality of `ζ`.
  have hcop : ∀ d : ℕ, (∀ i, (d : ℤ) ∣ s5_zeta p i) → d = 1 := by
    intro d hd
    have hdpos : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h | h
      · rw [h] at hd
        have h0 := hd 0
        simp at h0
        exact absurd h0 (hζne 0)
      · exact h
    have hdvd : d * s5_h p ∣ s5_h p := by
      apply Finset.dvd_gcd
      intro i _
      rw [hξnat i, ← hζnat_mul i]
      have hdvdζ : d ∣ (s5_zeta p i).natAbs :=
        Int.natCast_dvd.mp (hd i)
      obtain ⟨c, hc⟩ := hdvdζ
      refine ⟨c, ?_⟩
      rw [hc]
      ring
    have hle : d * s5_h p ≤ s5_h p := Nat.le_of_dvd hhpos hdvd
    have hdle : d ≤ 1 := by
      have h : s5_h p * d ≤ s5_h p * 1 := by
        rw [mul_one, mul_comm]
        exact hle
      exact Nat.le_of_mul_le_mul_left h hhpos
    omega
  exact ⟨hhpos, hhle, hξeq, hζbound, hCayley, hcop,
    fun h => hpair_ne 0 1 (by norm_num) h.1,
    fun h => hpair_ne 0 2 (by norm_num) h.1,
    fun h => hpair_ne 0 3 (by norm_num) h.1⟩

/-- Lemma 5.2 for `j = 4`, from the hypothesis `HBHypothesis`. -/
lemma s5_case_four (hHB : HBHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      (nu 4 N : ℝ) ≤ C * (N : ℝ) ^ (theta 4 + ε) := by
  obtain ⟨Chb, hChb, hhb⟩ := hHB
  obtain ⟨Clog, hClog, hlog⟩ := s5_log_pow_le 7 hε
  refine ⟨Chb * Clog, mul_nonneg hChb hClog, fun N hN => ?_⟩
  have htheta : theta 4 = 1 := by
    unfold theta
    norm_num
  rw [htheta]
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hN
  -- Counting: fibres over `h = gcd |ξ_i|` inject into `hbCount (N/h)`.
  have hcount_nat : nu 4 N ≤ ∑ h ∈ Finset.Icc 1 N, hbCount (N / h) := by
    haveI : Finite {p : (Fin 4 → ℤ) × (Fin 4 → ℕ) //
        (∀ i, p.1 i = 1 ∨ p.1 i = -1) ∧ (∀ i, 1 ≤ p.2 i ∧ p.2 i ≤ N) ∧
        NonDegenerate p.1 p.2 ∧ fracSum p.1 p.2 Finset.univ = 0} :=
      s5c_finite_nu 4 N
    haveI : Fintype {p : (Fin 4 → ℤ) × (Fin 4 → ℕ) //
        (∀ i, p.1 i = 1 ∨ p.1 i = -1) ∧ (∀ i, 1 ≤ p.2 i ∧ p.2 i ≤ N) ∧
        NonDegenerate p.1 p.2 ∧ fracSum p.1 p.2 Finset.univ = 0} :=
      Fintype.ofFinite _
    have hfiber : (Finset.univ : Finset {p : (Fin 4 → ℤ) × (Fin 4 → ℕ) //
          (∀ i, p.1 i = 1 ∨ p.1 i = -1) ∧ (∀ i, 1 ≤ p.2 i ∧ p.2 i ≤ N) ∧
          NonDegenerate p.1 p.2 ∧ fracSum p.1 p.2 Finset.univ = 0}).card
        = ∑ h ∈ Finset.Icc 1 N,
          (Finset.univ.filter (fun p : {p : (Fin 4 → ℤ) × (Fin 4 → ℕ) //
              (∀ i, p.1 i = 1 ∨ p.1 i = -1) ∧ (∀ i, 1 ≤ p.2 i ∧ p.2 i ≤ N) ∧
              NonDegenerate p.1 p.2 ∧ fracSum p.1 p.2 Finset.univ = 0} =>
            s5_h p.1 = h)).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro p _
      simp only [Finset.coe_Icc, Set.mem_Icc]
      exact ⟨(s5_four_props p.2).1, (s5_four_props p.2).2.1⟩
    have hnu_card : nu 4 N
        = (Finset.univ : Finset {p : (Fin 4 → ℤ) × (Fin 4 → ℕ) //
            (∀ i, p.1 i = 1 ∨ p.1 i = -1) ∧ (∀ i, 1 ≤ p.2 i ∧ p.2 i ≤ N) ∧
            NonDegenerate p.1 p.2 ∧ fracSum p.1 p.2 Finset.univ = 0}).card := by
      unfold nu
      rw [Nat.card_eq_fintype_card, Finset.card_univ]
    rw [hnu_card, hfiber]
    apply Finset.sum_le_sum
    intro h hh
    haveI : Finite {ξ : Fin 4 → ℤ //
        (∀ i, 0 < |ξ i| ∧ |ξ i| ≤ ((N / h : ℕ) : ℤ)) ∧
        (∑ i, ∏ i' ∈ Finset.univ \ {i}, ξ i') = 0 ∧
        (∀ d : ℕ, (∀ i, (d : ℤ) ∣ ξ i) → d = 1) ∧
        ¬(ξ 0 + ξ 1 = 0 ∧ ξ 2 + ξ 3 = 0) ∧
        ¬(ξ 0 + ξ 2 = 0 ∧ ξ 1 + ξ 3 = 0) ∧
        ¬(ξ 0 + ξ 3 = 0 ∧ ξ 1 + ξ 2 = 0)} :=
      s5_finite_hb (N / h)
    have hcard_eq : (Finset.univ.filter (fun p : {p : (Fin 4 → ℤ) × (Fin 4 → ℕ) //
              (∀ i, p.1 i = 1 ∨ p.1 i = -1) ∧ (∀ i, 1 ≤ p.2 i ∧ p.2 i ≤ N) ∧
              NonDegenerate p.1 p.2 ∧ fracSum p.1 p.2 Finset.univ = 0} =>
            s5_h p.1 = h)).card
        = Nat.card {p // p ∈ Finset.univ.filter (fun p : {p : (Fin 4 → ℤ) × (Fin 4 → ℕ) //
              (∀ i, p.1 i = 1 ∨ p.1 i = -1) ∧ (∀ i, 1 ≤ p.2 i ∧ p.2 i ≤ N) ∧
              NonDegenerate p.1 p.2 ∧ fracSum p.1 p.2 Finset.univ = 0} =>
            s5_h p.1 = h)} := by
      simp [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hcard_eq]
    unfold hbCount
    apply Nat.card_le_card_of_injective
      (fun p : {p // p ∈ Finset.univ.filter (fun p : {p : (Fin 4 → ℤ) × (Fin 4 → ℕ) //
              (∀ i, p.1 i = 1 ∨ p.1 i = -1) ∧ (∀ i, 1 ≤ p.2 i ∧ p.2 i ≤ N) ∧
              NonDegenerate p.1 p.2 ∧ fracSum p.1 p.2 Finset.univ = 0} =>
            s5_h p.1 = h)} =>
        (⟨s5_zeta p.1.1, by
          have hOf : s5_h p.1.1 = h := (Finset.mem_filter.mp p.2).2
          have props := s5_four_props p.1.2
          rw [hOf] at props
          exact props.2.2.2⟩ :
          {ξ : Fin 4 → ℤ //
            (∀ i, 0 < |ξ i| ∧ |ξ i| ≤ ((N / h : ℕ) : ℤ)) ∧
            (∑ i, ∏ i' ∈ Finset.univ \ {i}, ξ i') = 0 ∧
            (∀ d : ℕ, (∀ i, (d : ℤ) ∣ ξ i) → d = 1) ∧
            ¬(ξ 0 + ξ 1 = 0 ∧ ξ 2 + ξ 3 = 0) ∧
            ¬(ξ 0 + ξ 2 = 0 ∧ ξ 1 + ξ 3 = 0) ∧
            ¬(ξ 0 + ξ 3 = 0 ∧ ξ 1 + ξ 2 = 0)}))
    intro p p' hEq
    have hζ : s5_zeta p.1.1 = s5_zeta p'.1.1 :=
      congrArg (fun x => x.1) hEq
    have hOf : s5_h p.1.1 = h := (Finset.mem_filter.mp p.2).2
    have hOf' : s5_h p'.1.1 = h := (Finset.mem_filter.mp p'.2).2
    have hξ : ∀ i, s5_xi p.1.1 i = s5_xi p'.1.1 i := by
      intro i
      rw [(s5_four_props p.1.2).2.2.1 i, (s5_four_props p'.1.2).2.2.1 i,
        hOf, hOf', congrFun hζ i]
    have hrec := s5_recover p.1.2.1 (fun i => (p.1.2.2.1 i).1)
      p'.1.2.1 (fun i => (p'.1.2.2.1 i).1) hξ
    exact Subtype.ext (Subtype.ext hrec)
  -- Bounding each fibre and summing the harmonic series.
  have hlog2N_nn : (0 : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
    Real.log_nonneg (by linarith)
  have hterm : ∀ h ∈ Finset.Icc 1 N, (hbCount (N / h) : ℝ)
      ≤ Chb * (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ 6 * (1 / (h : ℝ)) := by
    intro h hh
    obtain ⟨hh1, hhN⟩ := Finset.mem_Icc.mp hh
    have hB1 : 1 ≤ N / h := Nat.div_pos hhN (by omega)
    have hhbN := hhb (N / h) hB1
    refine le_trans hhbN ?_
    have hBreal : ((N / h : ℕ) : ℝ) ≤ (N : ℝ) / (h : ℝ) := Nat.cast_div_le
    have hBleN : ((N / h : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.div_le_self N h
    have hBpos : (0 : ℝ) < 2 * ((N / h : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((N / h : ℕ) : ℝ) := by exact_mod_cast hB1
      linarith
    have hlogle : Real.log (2 * ((N / h : ℕ) : ℝ))
        ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_le_log hBpos (by linarith)
    have hlognn : (0 : ℝ) ≤ Real.log (2 * ((N / h : ℕ) : ℝ)) :=
      Real.log_nonneg (by
        have : (1 : ℝ) ≤ ((N / h : ℕ) : ℝ) := by exact_mod_cast hB1
        linarith)
    calc Chb * ((N / h : ℕ) : ℝ) * (Real.log (2 * ((N / h : ℕ) : ℝ))) ^ 6
        ≤ Chb * ((N : ℝ) / (h : ℝ)) * (Real.log (2 * (N : ℝ))) ^ 6 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hBreal hChb)
            (pow_le_pow_left₀ hlognn hlogle 6)
            (pow_nonneg hlognn 6)
            (mul_nonneg hChb (by positivity))
      _ = Chb * (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ 6 * (1 / (h : ℝ)) := by
          rw [div_eq_mul_inv, one_div]
          ring
  have hharmonic : (∑ h ∈ Finset.Icc 1 N, (1 / (h : ℝ)))
      ≤ 1 + Real.log (N : ℝ) := by
    have h1 : (∑ h ∈ Finset.Icc 1 N, (1 / (h : ℝ)))
        = ((harmonic N : ℚ) : ℝ) := by
      rw [harmonic_eq_sum_Icc]
      push_cast
      apply Finset.sum_congr rfl
      intro h _
      rw [one_div]
    rw [h1]
    exact harmonic_le_one_add_log N
  have hsum_real : (nu 4 N : ℝ)
      ≤ Chb * (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ 6
        * (1 + Real.log (N : ℝ)) := by
    calc (nu 4 N : ℝ) ≤ ∑ h ∈ Finset.Icc 1 N, (hbCount (N / h) : ℝ) := by
          rw [← Nat.cast_sum]
          exact_mod_cast hcount_nat
      _ ≤ ∑ h ∈ Finset.Icc 1 N,
            Chb * (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ 6 * (1 / (h : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (Chb * (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ 6)
            * ∑ h ∈ Finset.Icc 1 N, (1 / (h : ℝ)) := by
          rw [Finset.mul_sum]
      _ ≤ (Chb * (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ 6)
            * (1 + Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hharmonic
            (by positivity)
      _ = Chb * (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ 6
            * (1 + Real.log (N : ℝ)) := by ring
  calc (nu 4 N : ℝ)
      ≤ Chb * (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ 6
          * (1 + Real.log (N : ℝ)) := hsum_real
    _ ≤ Chb * (N : ℝ) * (1 + Real.log (2 * (N : ℝ))) ^ 7 := by
        have hlogmono : Real.log (N : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
          Real.log_le_log (by positivity) (by linarith)
        have hlogN_nn : (0 : ℝ) ≤ Real.log (N : ℝ) := Real.log_nonneg hNreal
        have hpow : (Real.log (2 * (N : ℝ))) ^ 6 * (1 + Real.log (N : ℝ))
            ≤ (1 + Real.log (2 * (N : ℝ))) ^ 7 := by
          calc (Real.log (2 * (N : ℝ))) ^ 6 * (1 + Real.log (N : ℝ))
              ≤ (1 + Real.log (2 * (N : ℝ))) ^ 6
                  * (1 + Real.log (2 * (N : ℝ))) :=
                mul_le_mul
                  (pow_le_pow_left₀ hlog2N_nn (by linarith) 6)
                  (by linarith)
                  (by linarith)
                  (pow_nonneg (by linarith) 6)
            _ = (1 + Real.log (2 * (N : ℝ))) ^ 7 := by ring
        have h : Chb * (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ 6
              * (1 + Real.log (N : ℝ))
            = (Chb * (N : ℝ))
              * ((Real.log (2 * (N : ℝ))) ^ 6 * (1 + Real.log (N : ℝ))) := by
          ring
        rw [h]
        exact mul_le_mul_of_nonneg_left hpow
          (mul_nonneg hChb (by positivity))
    _ ≤ Chb * (N : ℝ) * (Clog * (N : ℝ) ^ ε) :=
        mul_le_mul_of_nonneg_left (hlog (N : ℝ) hNreal)
          (mul_nonneg hChb (by positivity))
    _ = (Chb * Clog) * (N : ℝ) ^ (1 + ε) := by
        have h : Chb * (N : ℝ) * (Clog * (N : ℝ) ^ ε)
            = (Chb * Clog) * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ ε) := by
          rw [Real.rpow_one]
          ring
        rw [h, ← Real.rpow_add (by positivity : (0 : ℝ) < N)]

/-! ## Lemma 5.2 -/

/-- **Lemma 5.2**, with the first assertion of Theorem 1.3 as the hypothesis `hFrac`: for every
`j ≥ 2` and `ε > 0`, `ν_j(N) ≪_{j,ε} N^{θ_j+ε}` for `N ≥ 1`. The statement with the hypotheses
`hBK`, `hHB` only is `assembly_lem_counts` in `Assembly.lean`. -/
theorem lem_counts (hBK : BKHypothesis) (hHB : HBHypothesis)
    (hFrac : FractionsHypothesis) :
    ∀ j : ℕ, 2 ≤ j → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 1 ≤ N → (nu j N : ℝ) ≤ C * (N : ℝ) ^ (theta j + ε) := by
  intro j hj ε hε
  by_cases hj2 : j = 2
  · subst hj2
    refine ⟨2, by norm_num, fun N hN => ?_⟩
    have htheta : theta 2 = 1 := by
      unfold theta
      norm_num
    rw [htheta]
    have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h1 : (N : ℝ) ≤ (N : ℝ) ^ (1 + ε) := by
      nth_rewrite 1 [← Real.rpow_one (N : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hNreal (by linarith)
    calc (nu 2 N : ℝ) ≤ 2 * (N : ℝ) := by
          exact_mod_cast s5_nu_two_le N
      _ ≤ 2 * (N : ℝ) ^ (1 + ε) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
  · rcases Nat.even_or_odd j with heven | hodd
    · by_cases hj4 : j = 4
      · subst hj4
        exact s5_case_four hHB hε
      · have heven' := heven
        obtain ⟨r, hr⟩ := heven'
        have hj6 : 6 ≤ j := by omega
        exact s5_case_even hFrac heven hj6 hε
    · have hj3 : 3 ≤ j := by omega
      exact s5_case_odd hBK hodd hj3 hε

/-! ## Bounded tuples: finiteness and cardinality -/

/-- Bounded tuples `x ∈ [1,N]^r`. -/
abbrev s5_bounded (r N : ℕ) : Type :=
  {x : Fin r → ℕ // ∀ i, 1 ≤ x i ∧ x i ≤ N}

/-- Any subtype of solutions of the reciprocal equation is finite. -/
theorem s5_finite_solutions {r N : ℕ}
    {P : (Fin r → ℕ) × (Fin r → ℕ) → Prop}
    (hP : ∀ p, P p → EqSolution r N p.1 p.2) : Finite {p // P p} := by
  refine Finite.of_injective
    (fun p => ((fun i => (⟨p.1.1 i, Nat.lt_succ_of_le ((hP p.1 p.2).1 i).2⟩ :
        Fin (N + 1))),
      (fun i => (⟨p.1.2 i, Nat.lt_succ_of_le ((hP p.1 p.2).2.1 i).2⟩ :
        Fin (N + 1))))) ?_
  intro a b h
  apply Subtype.ext
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  apply Prod.ext
  · funext i
    have hi := congrFun h1 i
    exact congrArg Fin.val hi
  · funext i
    have hi := congrFun h2 i
    exact congrArg Fin.val hi

theorem s5_finite_bounded (r N : ℕ) : Finite (s5_bounded r N) := by
  refine Finite.of_injective
    (fun x i => (⟨x.1 i, Nat.lt_succ_of_le (x.2 i).2⟩ : Fin (N + 1))) ?_
  intro a b h
  apply Subtype.ext
  funext i
  have hi := congrFun h i
  exact congrArg Fin.val hi

/-- `Nat.card` of a finset-membership subtype. -/
theorem s5_card_coe_finset {α : Type*} (s : Finset α) :
    Nat.card {t : α // t ∈ s} = s.card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]

/-- `Nat.card` of the bounded tuples is `N ^ r`. -/
theorem s5_card_bounded (r N : ℕ) : Nat.card (s5_bounded r N) = N ^ r := by
  have e : s5_bounded r N ≃ (Fin r → {t : ℕ // t ∈ Finset.Icc 1 N}) :=
    { toFun := fun x i => ⟨x.1 i, Finset.mem_Icc.mpr (x.2 i)⟩
      invFun := fun w => ⟨fun i => (w i).1, fun i => Finset.mem_Icc.mp (w i).2⟩
      left_inv := fun x => rfl
      right_inv := fun w => rfl }
  rw [Nat.card_congr e, Nat.card_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, s5_card_coe_finset]
  simp

/-! ## The exponent sum over a block partition -/

theorem s5_theta_le_half {j : ℕ} (_hj : 2 ≤ j) : theta j ≤ (j : ℝ) / 2 := by
  unfold theta
  by_cases h2 : j = 2
  · rw [ite_eq_left h2]
    norm_num [h2]
  · rw [ite_eq_right h2]
    by_cases ho : Odd j
    · rw [ite_eq_left ho]; linarith
    · rw [ite_eq_right ho]; linarith

theorem s5_theta_odd {j : ℕ} (_hj : 2 ≤ j) (ho : Odd j) :
    theta j = (j : ℝ) / 2 - 1 / 2 := by
  have h2 : j ≠ 2 := by rintro rfl; exact absurd ho (by decide)
  unfold theta
  rw [ite_eq_right h2, ite_eq_left ho]
  ring

theorem s5_theta_even_ne_two {j : ℕ} (_hj : 2 ≤ j) (he : Even j) (h2 : j ≠ 2) :
    theta j = (j : ℝ) / 2 - 1 := by
  have ho : ¬ Odd j := Nat.not_odd_iff_even.mpr he
  unfold theta
  rw [ite_eq_right h2, ite_eq_right ho]

/-- For a partition of a `2r`-set into blocks of size `≥ 2`, not all of
size `2`, the sum of the exponents `θ_{|B|}` is at most `r - 1`. -/
theorem s5_sum_theta_le {r : ℕ} {π : Finset (Finset (Fin (2 * r)))}
    (hcard : ∀ B ∈ π, 2 ≤ B.card)
    (hdisj : ∀ B ∈ π, ∀ B' ∈ π, B ≠ B' → Disjoint B B')
    (hunion : π.biUnion id = Finset.univ)
    (hne : ∃ B ∈ π, B.card ≠ 2) :
    ∑ B ∈ π, theta B.card ≤ (r : ℝ) - 1 ∧ π.card ≤ r := by
  classical
  -- The block sizes sum to `2r`.
  have hsum : ∑ B ∈ π, B.card = 2 * r := by
    have h := Finset.card_biUnion (s := π) (t := id)
      (fun B hB B' hB' hne' => hdisj B hB B' hB' hne')
    rw [hunion] at h
    simpa using h.symm
  have hsumR : ∑ B ∈ π, (B.card : ℝ) / 2 = (r : ℝ) := by
    rw [← Finset.sum_div]
    have : (∑ B ∈ π, (B.card : ℝ)) = 2 * r := by
      rw [← Nat.cast_sum, hsum]; push_cast; ring
    rw [this]; ring
  constructor
  · by_cases hcase : ∃ B ∈ π, Even B.card ∧ B.card ≠ 2
    · -- An even block of size `≥ 4` contributes a full `1` of deficit.
      obtain ⟨B₀, hB₀, hev, hne2⟩ := hcase
      have hle : ∀ B ∈ π, theta B.card ≤
          (B.card : ℝ) / 2 - (if B = B₀ then 1 else 0) := by
        intro B hB
        by_cases hBB : B = B₀
        · subst hBB
          rw [ite_eq_left rfl, s5_theta_even_ne_two (hcard B hB) hev hne2]
        · rw [ite_eq_right hBB, sub_zero]
          exact s5_theta_le_half (hcard B hB)
      calc ∑ B ∈ π, theta B.card
          ≤ ∑ B ∈ π, ((B.card : ℝ) / 2 - (if B = B₀ then 1 else 0)) :=
            Finset.sum_le_sum hle
        _ = (r : ℝ) - 1 := by
            rw [Finset.sum_sub_distrib, hsumR,
              Finset.sum_ite_eq' π B₀ (fun _ => (1 : ℝ)), ite_eq_left hB₀]
    · -- Otherwise every block has size `2` or odd size; the number of odd
      -- blocks is even (sizes sum to `2r`) and positive, hence `≥ 2`.
      push Not at hcase
      obtain ⟨B₀, hB₀, hne2⟩ := hne
      have hodd₀ : Odd B₀.card := by
        by_contra ho
        exact hne2 (hcase B₀ hB₀ (Nat.not_odd_iff_even.mp ho))
      set O := π.filter (fun B => Odd B.card) with hO
      have hevenO : Even O.card := by
        have h := (Finset.even_sum_iff_even_card_odd (s := π)
          (fun B => B.card)).mp (by rw [hsum]; exact ⟨r, by ring⟩)
        exact h
      have hOpos : 0 < O.card := by
        rw [Finset.card_pos]
        exact ⟨B₀, Finset.mem_filter.mpr ⟨hB₀, hodd₀⟩⟩
      have hO2 : 2 ≤ O.card := by
        obtain ⟨k, hk⟩ := hevenO
        omega
      have hle : ∀ B ∈ π, theta B.card ≤
          (B.card : ℝ) / 2 - (if Odd B.card then 1 / 2 else 0) := by
        intro B hB
        by_cases ho : Odd B.card
        · rw [ite_eq_left ho, s5_theta_odd (hcard B hB) ho]
        · rw [ite_eq_right ho, sub_zero]
          exact s5_theta_le_half (hcard B hB)
      calc ∑ B ∈ π, theta B.card
          ≤ ∑ B ∈ π, ((B.card : ℝ) / 2 -
              (if Odd B.card then (1 : ℝ) / 2 else 0)) :=
            Finset.sum_le_sum hle
        _ = (r : ℝ) - O.card / 2 := by
            rw [Finset.sum_sub_distrib, hsumR]
            congr 1
            rw [← Finset.sum_filter]
            simp [hO, Finset.sum_const, nsmul_eq_mul]
            ring
        _ ≤ (r : ℝ) - 1 := by
            have : (2 : ℝ) ≤ O.card := by exact_mod_cast hO2
            linarith
  · -- Each block has size `≥ 2`, so there are at most `r` blocks.
    have h2 : 2 * π.card ≤ 2 * r := by
      calc 2 * π.card = ∑ _B ∈ π, 2 := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ B ∈ π, B.card := Finset.sum_le_sum hcard
        _ = 2 * r := hsum
    omega

/-- Product of real powers over a finset. -/
theorem s5_prod_rpow {ι : Type*} [DecidableEq ι] (s : Finset ι) {x : ℝ} (hx : 0 < x)
    (f : ι → ℝ) : ∏ i ∈ s, x ^ f i = x ^ (∑ i ∈ s, f i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
        ← Real.rpow_add hx]

/-! ## Upper bounds from the block partitions and the counts -/

/-- Generic deduction: if `G N` is bounded by the sum over a family of
block partitions (blocks of size `≥ 2`, not all of size `2`) of the
products of the `ν_{|B|}(N)`, and `ν_j(N) ≪ N^{θ_j+ε}`, then
`G N ≪ N^{r-1+ε}`. -/
theorem s5_upper_generic {r : ℕ} (hr : 2 ≤ r) {G : ℕ → ℕ}
    {parts : Finset (Finset (Finset (Fin (2 * r))))}
    (hparts : ∀ π ∈ parts, (∀ B ∈ π, 2 ≤ B.card) ∧
      (∀ B ∈ π, ∀ B' ∈ π, B ≠ B' → Disjoint B B') ∧
      π.biUnion id = Finset.univ ∧ ∃ B ∈ π, B.card ≠ 2)
    (hG : ∀ N, 1 ≤ N → G N ≤ ∑ π ∈ parts, ∏ B ∈ π, nu B.card N)
    (hcounts : ∀ j, 2 ≤ j → ∀ ε > 0, ∃ C ≥ 0, ∀ N ≥ 1,
      (nu j N : ℝ) ≤ C * (N : ℝ) ^ (theta j + ε)) :
    ∀ ε > 0, ∃ C ≥ 0, ∀ N ≥ 1,
      (G N : ℝ) ≤ C * (N : ℝ) ^ ((r : ℝ) - 1 + ε) := by
  intro ε hε
  classical
  have hrR : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  -- A constant for each block size, at `ε / r`.
  have hex : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ (2 ≤ j → ∀ N ≥ 1,
      (nu j N : ℝ) ≤ C * (N : ℝ) ^ (theta j + ε / r)) := by
    intro j
    by_cases hj : 2 ≤ j
    · obtain ⟨C, hC, h⟩ := hcounts j hj (ε / r) (by positivity)
      exact ⟨C, hC, fun _ => h⟩
    · exact ⟨0, le_refl 0, fun h => absurd h hj⟩
  choose Cj hCj0 hCj using hex
  -- One uniform constant `C' ≥ 1` for all block sizes `2 ≤ j ≤ 2r`.
  set C' := (∑ j ∈ Finset.Icc 2 (2 * r), |Cj j|) + 1 with hC'def
  have hC'1 : 1 ≤ C' := by
    have h0 : 0 ≤ ∑ j ∈ Finset.Icc 2 (2 * r), |Cj j| :=
      Finset.sum_nonneg fun j _ => abs_nonneg _
    rw [hC'def]; linarith
  have hC'ge : ∀ j, 2 ≤ j → j ≤ 2 * r → Cj j ≤ C' := by
    intro j hj1 hj2
    calc Cj j ≤ |Cj j| := le_abs_self _
      _ ≤ ∑ i ∈ Finset.Icc 2 (2 * r), |Cj i| :=
          Finset.single_le_sum (f := fun i => |Cj i|) (fun i _ => abs_nonneg _)
            (Finset.mem_Icc.mpr ⟨hj1, hj2⟩)
      _ ≤ C' := by rw [hC'def]; linarith
  refine ⟨(parts.card : ℝ) * C' ^ r,
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _), ?_⟩
  intro N hN
  have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  -- Bound each partition term.
  have hterm : ∀ π ∈ parts, (∏ B ∈ π, (nu B.card N : ℝ)) ≤
      C' ^ r * (N : ℝ) ^ ((r : ℝ) - 1 + ε) := by
    intro π hπ
    obtain ⟨hcard, hdisj, hunion, hne⟩ := hparts π hπ
    obtain ⟨hθ, hπcard⟩ := s5_sum_theta_le hcard hdisj hunion hne
    have hBsize : ∀ B ∈ π, B.card ≤ 2 * r := by
      intro B _
      calc B.card ≤ (Finset.univ : Finset (Fin (2 * r))).card :=
            Finset.card_le_card (Finset.subset_univ B)
        _ = 2 * r := by simp
    have hprod_le : (∏ B ∈ π, (nu B.card N : ℝ)) ≤
        ∏ B ∈ π, (C' * (N : ℝ) ^ (theta B.card + ε / r)) := by
      apply Finset.prod_le_prod₀
      · intro B _
        exact Nat.cast_nonneg _
      · intro B hB
        calc (nu B.card N : ℝ)
            ≤ Cj B.card * (N : ℝ) ^ (theta B.card + ε / r) :=
              hCj B.card (hcard B hB) N hN
          _ ≤ C' * (N : ℝ) ^ (theta B.card + ε / r) :=
              mul_le_mul_of_nonneg_right
                (hC'ge B.card (hcard B hB) (hBsize B hB))
                (Real.rpow_nonneg hNpos.le _)
    have hprod_eq : ∏ B ∈ π, (C' * (N : ℝ) ^ (theta B.card + ε / r)) =
        C' ^ π.card * (N : ℝ) ^ (∑ B ∈ π, (theta B.card + ε / r)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const,
        s5_prod_rpow π hNpos]
    have hexp : ∑ B ∈ π, (theta B.card + ε / r) ≤ (r : ℝ) - 1 + ε := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have hπR : (π.card : ℝ) ≤ r := by exact_mod_cast hπcard
      have hεsum : (π.card : ℝ) * (ε / r) ≤ ε := by
        calc (π.card : ℝ) * (ε / r) = (π.card * ε) / r := by ring
          _ ≤ (r * ε) / r := by
              apply div_le_div_of_nonneg_right _ hrR.le
              exact mul_le_mul_of_nonneg_right hπR hε.le
          _ = ε := by field_simp
      linarith
    calc (∏ B ∈ π, (nu B.card N : ℝ))
        ≤ C' ^ π.card * (N : ℝ) ^ (∑ B ∈ π, (theta B.card + ε / r)) := by
          rw [← hprod_eq]; exact hprod_le
      _ ≤ C' ^ r * (N : ℝ) ^ ((r : ℝ) - 1 + ε) :=
          mul_le_mul (pow_le_pow_right₀ hC'1 hπcard)
            (Real.rpow_le_rpow_of_exponent_le hN1R hexp)
            (Real.rpow_nonneg hNpos.le _)
            (pow_nonneg (by linarith) _)
  calc (G N : ℝ)
      ≤ ((∑ π ∈ parts, ∏ B ∈ π, nu B.card N : ℕ) : ℝ) := by
        exact_mod_cast hG N hN
    _ = ∑ π ∈ parts, ∏ B ∈ π, (nu B.card N : ℝ) := by
        simp [Nat.cast_sum, Nat.cast_prod]
    _ ≤ ∑ _π ∈ parts, (C' ^ r * (N : ℝ) ^ ((r : ℝ) - 1 + ε)) :=
        Finset.sum_le_sum hterm
    _ = (parts.card : ℝ) * (C' ^ r * (N : ℝ) ^ ((r : ℝ) - 1 + ε)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((parts.card : ℝ) * C' ^ r) * (N : ℝ) ^ ((r : ℝ) - 1 + ε) := by ring

theorem s5_upper_of_blocks_counts
    (hblocks : ∀ {r N}, 2 ≤ r → 1 ≤ N →
      Fr r N ≤ ∑ π ∈ blockPartitions r, ∏ B ∈ π, nu B.card N)
    (hcounts : ∀ j, 2 ≤ j → ∀ ε > 0, ∃ C ≥ 0, ∀ N ≥ 1,
      (nu j N : ℝ) ≤ C * (N : ℝ) ^ (theta j + ε)) :
    ∀ r, 2 ≤ r → ∀ ε > 0, ∃ C ≥ 0, ∀ N ≥ 1,
      (Fr r N : ℝ) ≤ C * (N : ℝ) ^ ((r : ℝ) - 1 + ε) := by
  intro r hr
  refine s5_upper_generic hr (parts := blockPartitions r) ?_ ?_ hcounts
  · intro π hπ
    unfold blockPartitions at hπ
    simp only [Finset.mem_filter, Finset.mem_powerset] at hπ
    exact hπ.2
  · intro N hN
    exact hblocks hr hN

theorem s5_J_upper_of_blocks_counts
    (hblocks : ∀ {r N}, 2 ≤ r → 1 ≤ N →
      Jr r N ≤ ∑ π ∈ blockPartitions3 r, ∏ B ∈ π, nu B.card N)
    (hcounts : ∀ j, 2 ≤ j → ∀ ε > 0, ∃ C ≥ 0, ∀ N ≥ 1,
      (nu j N : ℝ) ≤ C * (N : ℝ) ^ (theta j + ε)) :
    ∀ r, 2 ≤ r → ∀ ε > 0, ∃ C ≥ 0, ∀ N ≥ 1,
      (Jr r N : ℝ) ≤ C * (N : ℝ) ^ ((r : ℝ) - 1 + ε) := by
  intro r hr
  refine s5_upper_generic hr (parts := blockPartitions3 r) ?_ ?_ hcounts
  · intro π hπ
    unfold blockPartitions3 at hπ
    simp only [Finset.mem_filter, Finset.mem_powerset] at hπ
    obtain ⟨-, h3, hdisj, hunion⟩ := hπ
    refine ⟨fun B hB => le_trans (by norm_num) (h3 B hB), hdisj, hunion, ?_⟩
    -- `π` is nonempty since its union is the nonempty univ; any block has
    -- size `≥ 3 ≠ 2`.
    have hmem : (⟨0, by omega⟩ : Fin (2 * r)) ∈ π.biUnion id := by
      rw [hunion]; exact Finset.mem_univ _
    obtain ⟨B, hB, -⟩ := Finset.mem_biUnion.mp hmem
    exact ⟨B, hB, by have := h3 B hB; omega⟩
  · intro N hN
    exact hblocks hr hN

/-! ## Lower bounds: explicit families of solutions -/

/-- Peel the first two coordinates off a sum over `Fin r`, `r ≥ 2`. -/
theorem s5_sum_split {r : ℕ} (hr : 2 ≤ r) (g : Fin r → ℚ) :
    ∑ i, g i = g ⟨0, by omega⟩ + g ⟨1, by omega⟩ +
      ∑ j : Fin (r - 2), g ⟨j.val + 2, by have := j.isLt; omega⟩ := by
  have hcast : (∑ i, g i) =
      ∑ i : Fin ((r - 2) + 2), g (Fin.cast (by omega) i) := by
    rw [← Equiv.sum_comp (finCongr (by omega : (r - 2) + 2 = r)) g]
    apply Finset.sum_congr rfl
    intro i _
    simp [finCongr_apply]
  rw [hcast, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have e0 : Fin.cast (by omega : (r - 2) + 2 = r)
      (0 : Fin ((r - 2) + 2)) = ⟨0, by omega⟩ := Fin.ext rfl
  have e1 : Fin.cast (by omega : (r - 2) + 2 = r)
      (Fin.succ (0 : Fin ((r - 2) + 1))) = ⟨1, by omega⟩ := Fin.ext rfl
  have htail : (∑ j : Fin (r - 2),
        g (Fin.cast (by omega : (r - 2) + 2 = r) j.succ.succ)) =
      ∑ j : Fin (r - 2), g ⟨j.val + 2, by have := j.isLt; omega⟩ := by
    apply Finset.sum_congr rfl
    intro j _
    congr 1
  rw [e0, e1, htail, add_assoc]

/-- Peel the first two coordinates off a product over `Fin r`, `r ≥ 2`. -/
theorem s5_prod_split {r : ℕ} (hr : 2 ≤ r) (g : Fin r → ℕ) :
    ∏ i, g i = g ⟨0, by omega⟩ * g ⟨1, by omega⟩ *
      ∏ j : Fin (r - 2), g ⟨j.val + 2, by have := j.isLt; omega⟩ := by
  have hcast : (∏ i, g i) =
      ∏ i : Fin ((r - 2) + 2), g (Fin.cast (by omega) i) := by
    rw [← Equiv.prod_comp (finCongr (by omega : (r - 2) + 2 = r)) g]
    apply Finset.prod_congr rfl
    intro i _
    simp [finCongr_apply]
  rw [hcast, Fin.prod_univ_succ, Fin.prod_univ_succ]
  have e0 : Fin.cast (by omega : (r - 2) + 2 = r)
      (0 : Fin ((r - 2) + 2)) = ⟨0, by omega⟩ := Fin.ext rfl
  have e1 : Fin.cast (by omega : (r - 2) + 2 = r)
      (Fin.succ (0 : Fin ((r - 2) + 1))) = ⟨1, by omega⟩ := Fin.ext rfl
  have htail : (∏ j : Fin (r - 2),
        g (Fin.cast (by omega : (r - 2) + 2 = r) j.succ.succ)) =
      ∏ j : Fin (r - 2), g ⟨j.val + 2, by have := j.isLt; omega⟩ := by
    apply Finset.prod_congr rfl
    intro j _
    congr 1
  rw [e0, e1, htail, mul_assoc]

/-- Extend a tail tuple `w : Fin (r-2) → [1,N]` to all of `ℕ`. -/
def s5_ext {r N : ℕ} (w : Fin (r - 2) → {t : ℕ // t ∈ Finset.Icc 1 N})
    (k : ℕ) : ℕ :=
  if h : k < r - 2 then (w ⟨k, h⟩).1 else 1

theorem s5_ext_apply {r N : ℕ}
    (w : Fin (r - 2) → {t : ℕ // t ∈ Finset.Icc 1 N}) (j : Fin (r - 2)) :
    s5_ext w j.val = (w j).1 := by
  unfold s5_ext
  rw [dite_eq_left j.isLt]

theorem s5_ext_bounds {r N : ℕ} (hN : 1 ≤ N)
    (w : Fin (r - 2) → {t : ℕ // t ∈ Finset.Icc 1 N}) (k : ℕ) :
    1 ≤ s5_ext w k ∧ s5_ext w k ≤ N := by
  unfold s5_ext
  by_cases h : k < r - 2
  · rw [dite_eq_left h]
    exact Finset.mem_Icc.mp (w ⟨k, h⟩).2
  · rw [dite_eq_right h]
    exact ⟨le_refl 1, hN⟩

/-- The left tuple `(2z, 6z, w)` of the lower-bound family for `F_r`. -/
def s5_lowerX {r N : ℕ} (z : ℕ)
    (w : Fin (r - 2) → {t : ℕ // t ∈ Finset.Icc 1 N}) : Fin r → ℕ :=
  fun i => if i.val = 0 then 2 * z
    else if i.val = 1 then 6 * z else s5_ext w (i.val - 2)

/-- The right tuple `(3z, 3z, w)` of the lower-bound family for `F_r`. -/
def s5_lowerY {r N : ℕ} (z : ℕ)
    (w : Fin (r - 2) → {t : ℕ // t ∈ Finset.Icc 1 N}) : Fin r → ℕ :=
  fun i => if i.val = 0 then 3 * z
    else if i.val = 1 then 3 * z else s5_ext w (i.val - 2)

theorem s5_lowerX_zero {r N : ℕ} (hr : 2 ≤ r) (z : ℕ)
    (w : Fin (r - 2) → {t : ℕ // t ∈ Finset.Icc 1 N}) :
    s5_lowerX z w ⟨0, by omega⟩ = 2 * z := rfl

theorem s5_lowerX_one {r N : ℕ} (hr : 2 ≤ r) (z : ℕ)
    (w : Fin (r - 2) → {t : ℕ // t ∈ Finset.Icc 1 N}) :
    s5_lowerX z w ⟨1, by omega⟩ = 6 * z := rfl

theorem s5_lowerY_zero {r N : ℕ} (hr : 2 ≤ r) (z : ℕ)
    (w : Fin (r - 2) → {t : ℕ // t ∈ Finset.Icc 1 N}) :
    s5_lowerY z w ⟨0, by omega⟩ = 3 * z := rfl

theorem s5_lowerY_one {r N : ℕ} (hr : 2 ≤ r) (z : ℕ)
    (w : Fin (r - 2) → {t : ℕ // t ∈ Finset.Icc 1 N}) :
    s5_lowerY z w ⟨1, by omega⟩ = 3 * z := rfl

theorem s5_lowerX_tail {r N : ℕ} (z : ℕ)
    (w : Fin (r - 2) → {t : ℕ // t ∈ Finset.Icc 1 N}) (j : Fin (r - 2))
    (h : j.val + 2 < r) :
    s5_lowerX z w ⟨j.val + 2, h⟩ = (w j).1 := by
  unfold s5_lowerX
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel,
    s5_ext_apply]

theorem s5_lowerY_tail {r N : ℕ} (z : ℕ)
    (w : Fin (r - 2) → {t : ℕ // t ∈ Finset.Icc 1 N}) (j : Fin (r - 2))
    (h : j.val + 2 < r) :
    s5_lowerY z w ⟨j.val + 2, h⟩ = (w j).1 := by
  unfold s5_lowerY
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel,
    s5_ext_apply]

theorem s5_lowerX_bounds {r N : ℕ} {z : ℕ} (hz : 1 ≤ z) (h6z : 6 * z ≤ N)
    (w : Fin (r - 2) → {t : ℕ // t ∈ Finset.Icc 1 N}) (i : Fin r) :
    1 ≤ s5_lowerX z w i ∧ s5_lowerX z w i ≤ N := by
  unfold s5_lowerX
  by_cases h0 : i.val = 0
  · rw [ite_eq_left h0]; omega
  · rw [ite_eq_right h0]
    by_cases h1 : i.val = 1
    · rw [ite_eq_left h1]; omega
    · rw [ite_eq_right h1]
      exact s5_ext_bounds (by omega) w (i.val - 2)

theorem s5_lowerY_bounds {r N : ℕ} {z : ℕ} (hz : 1 ≤ z) (h6z : 6 * z ≤ N)
    (w : Fin (r - 2) → {t : ℕ // t ∈ Finset.Icc 1 N}) (i : Fin r) :
    1 ≤ s5_lowerY z w i ∧ s5_lowerY z w i ≤ N := by
  unfold s5_lowerY
  by_cases h0 : i.val = 0
  · rw [ite_eq_left h0]; omega
  · rw [ite_eq_right h0]
    by_cases h1 : i.val = 1
    · rw [ite_eq_left h1]; omega
    · rw [ite_eq_right h1]
      exact s5_ext_bounds (by omega) w (i.val - 2)

/-- Lower bound `⌊N/6⌋ N^{r-2} ≤ F_r(N)`, from the family
`(2z, 6z, w)`, `(3z, 3z, w)` with `1 ≤ z ≤ N/6`, `w ∈ [1,N]^{r-2}`. -/
theorem s5_lower {r N : ℕ} (hr : 2 ≤ r) : (N / 6) * N ^ (r - 2) ≤ Fr r N := by
  classical
  have hcardDom :
      Nat.card ({z : ℕ // z ∈ Finset.Icc 1 (N / 6)} ×
        (Fin (r - 2) → {t : ℕ // t ∈ Finset.Icc 1 N})) =
        (N / 6) * N ^ (r - 2) := by
    rw [Nat.card_prod, s5_card_coe_finset, Nat.card_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, s5_card_coe_finset]
    simp only [Nat.card_Icc, Nat.add_sub_cancel]
  rw [← hcardDom]
  unfold Fr
  have : Finite {p : (Fin r → ℕ) × (Fin r → ℕ) //
      EqSolution r N p.1 p.2 ∧ ¬ Trivial p.1 p.2} :=
    s5_finite_solutions (fun p hp => hp.1)
  refine Nat.card_le_card_of_injective
    (fun a : {z : ℕ // z ∈ Finset.Icc 1 (N / 6)} ×
        (Fin (r - 2) → {t : ℕ // t ∈ Finset.Icc 1 N}) =>
      (⟨(s5_lowerX a.1.1 a.2, s5_lowerY a.1.1 a.2), ?_⟩ :
        {p : (Fin r → ℕ) × (Fin r → ℕ) //
          EqSolution r N p.1 p.2 ∧ ¬ Trivial p.1 p.2})) ?_
  · -- The pair is a non-trivial solution.
    dsimp only
    obtain ⟨hz1, hz2⟩ := Finset.mem_Icc.mp a.1.2
    have h6z : 6 * a.1.1 ≤ N := by omega
    refine ⟨⟨s5_lowerX_bounds hz1 h6z a.2, s5_lowerY_bounds hz1 h6z a.2,
      ?_⟩, ?_⟩
    · -- Reciprocal sums agree: `1/(2z) + 1/(6z) = 1/(3z) + 1/(3z)`.
      rw [s5_sum_split hr, s5_sum_split hr,
        s5_lowerX_zero hr, s5_lowerX_one hr,
        s5_lowerY_zero hr, s5_lowerY_one hr]
      have htailX : (∑ j : Fin (r - 2),
            (1 : ℚ) / (s5_lowerX a.1.1 a.2
              ⟨j.val + 2, by have := j.isLt; omega⟩ : ℚ)) =
          ∑ j : Fin (r - 2), (1 : ℚ) / ((a.2 j).1 : ℚ) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [s5_lowerX_tail]
      have htailY : (∑ j : Fin (r - 2),
            (1 : ℚ) / (s5_lowerY a.1.1 a.2
              ⟨j.val + 2, by have := j.isLt; omega⟩ : ℚ)) =
          ∑ j : Fin (r - 2), (1 : ℚ) / ((a.2 j).1 : ℚ) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [s5_lowerY_tail]
      rw [htailX, htailY]
      have hzq : (a.1.1 : ℚ) ≠ 0 := by exact_mod_cast (by omega : a.1.1 ≠ 0)
      congr 1
      push_cast
      field_simp
      ring
    · -- Non-trivial: the products `12z²∏w` and `9z²∏w` differ.
      rintro ⟨σ, hσ⟩
      have hprod : ∏ i, s5_lowerY a.1.1 a.2 i = ∏ i, s5_lowerX a.1.1 a.2 i := by
        rw [← Equiv.Perm.prod_comp σ Finset.univ (s5_lowerX a.1.1 a.2)
          (fun i _ => Finset.mem_univ i)]
        apply Finset.prod_congr rfl
        intro i _
        exact hσ i
      rw [s5_prod_split hr, s5_prod_split hr,
        s5_lowerX_zero hr, s5_lowerX_one hr,
        s5_lowerY_zero hr, s5_lowerY_one hr] at hprod
      have htailX : (∏ j : Fin (r - 2),
            s5_lowerX a.1.1 a.2 ⟨j.val + 2, by have := j.isLt; omega⟩) =
          ∏ j : Fin (r - 2), (a.2 j).1 := by
        apply Finset.prod_congr rfl
        intro j _
        rw [s5_lowerX_tail]
      have htailY : (∏ j : Fin (r - 2),
            s5_lowerY a.1.1 a.2 ⟨j.val + 2, by have := j.isLt; omega⟩) =
          ∏ j : Fin (r - 2), (a.2 j).1 := by
        apply Finset.prod_congr rfl
        intro j _
        rw [s5_lowerY_tail]
      rw [htailX, htailY] at hprod
      have hP : 1 ≤ ∏ j : Fin (r - 2), (a.2 j).1 :=
        Finset.one_le_prod (fun j _ => (Finset.mem_Icc.mp (a.2 j).2).1)
      have hQ : 0 < a.1.1 * a.1.1 * ∏ j : Fin (r - 2), (a.2 j).1 :=
        Nat.mul_pos (Nat.mul_pos hz1 hz1) hP
      nlinarith [hprod, hQ]
  · -- Injective: `z` and `w` are read off the left tuple.
    intro a b h
    have hx : s5_lowerX a.1.1 a.2 = s5_lowerX b.1.1 b.2 :=
      congrArg (fun p => p.1.1) h
    apply Prod.ext
    · apply Subtype.ext
      have h0 := congrFun hx ⟨0, by omega⟩
      rw [s5_lowerX_zero hr, s5_lowerX_zero hr] at h0
      omega
    · funext j
      apply Subtype.ext
      have hj := congrFun hx ⟨j.val + 2, by have := j.isLt; omega⟩
      rw [s5_lowerX_tail, s5_lowerX_tail] at hj
      exact hj

/-- Lower bound `⌊N/2⌋(⌊N/2⌋-1) ≤ J_3(N)`, from the family
`(2c, 2c, d)`, `(c, 2d, 2d)` with `c ≠ d` in `[1, N/2]`. -/
theorem s5_J3_lower {N : ℕ} : (N / 2) * ((N / 2) - 1) ≤ Jr 3 N := by
  classical
  set M := N / 2 with hM
  -- The domain of pairs `c ≠ d` in `[1,M]` has cardinality `M(M-1)`.
  have hcardDom :
      Nat.card {p : {t : ℕ // t ∈ Finset.Icc 1 M} ×
          {t : ℕ // t ∈ Finset.Icc 1 M} // p.1 ≠ p.2} = M * (M - 1) := by
    have htot : Nat.card ({t : ℕ // t ∈ Finset.Icc 1 M} ×
        {t : ℕ // t ∈ Finset.Icc 1 M}) = M * M := by
      rw [Nat.card_prod, s5_card_coe_finset]
      simp
    have hsplit := Nat.card_congr
      (Equiv.sumCompl (fun p : {t : ℕ // t ∈ Finset.Icc 1 M} ×
        {t : ℕ // t ∈ Finset.Icc 1 M} => p.1 ≠ p.2)).symm
    rw [Nat.card_sum] at hsplit
    have hdiag : Nat.card {p : {t : ℕ // t ∈ Finset.Icc 1 M} ×
        {t : ℕ // t ∈ Finset.Icc 1 M} // ¬ p.1 ≠ p.2} = M := by
      have e : {p : {t : ℕ // t ∈ Finset.Icc 1 M} ×
            {t : ℕ // t ∈ Finset.Icc 1 M} // ¬ p.1 ≠ p.2} ≃
          {t : ℕ // t ∈ Finset.Icc 1 M} :=
        { toFun := fun p => p.1.1
          invFun := fun t => ⟨(t, t), by simp⟩
          left_inv := by
            intro p
            apply Subtype.ext
            dsimp only
            apply Prod.ext
            · rfl
            · exact not_not.mp p.2
          right_inv := fun t => rfl }
      rw [Nat.card_congr e, s5_card_coe_finset]
      simp
    have hMM : M * (M - 1) + M = M * M := by
      cases M with
      | zero => rfl
      | succ m => rw [Nat.add_sub_cancel]; ring
    omega
  rw [← hcardDom]
  unfold Jr
  have : Finite {p : (Fin 3 → ℕ) × (Fin 3 → ℕ) //
      EqSolution 3 N p.1 p.2 ∧ Irreducible p.1 p.2} :=
    s5_finite_solutions (fun p hp => hp.1)
  refine Nat.card_le_card_of_injective
    (fun a : {p : {t : ℕ // t ∈ Finset.Icc 1 M} ×
        {t : ℕ // t ∈ Finset.Icc 1 M} // p.1 ≠ p.2} =>
      (⟨(![2 * a.1.1.1, 2 * a.1.1.1, a.1.2.1],
          ![a.1.1.1, 2 * a.1.2.1, 2 * a.1.2.1]), ?_⟩ :
        {p : (Fin 3 → ℕ) × (Fin 3 → ℕ) //
          EqSolution 3 N p.1 p.2 ∧ Irreducible p.1 p.2})) ?_
  · dsimp only
    obtain ⟨⟨⟨c, hc⟩, ⟨d, hd⟩⟩, hcd'⟩ := a
    obtain ⟨hc1, hc2⟩ := Finset.mem_Icc.mp hc
    obtain ⟨hd1, hd2⟩ := Finset.mem_Icc.mp hd
    have hcd : c ≠ d := fun h => hcd' (Subtype.ext h)
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro i
      fin_cases i <;> simp <;> omega
    · intro i
      fin_cases i <;> simp <;> omega
    · rw [Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons]
      have hcq : (c : ℚ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
      have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      push_cast
      field_simp
      ring
    · intro i j
      clear hcardDom hM
      obtain ⟨i, hi⟩ := i
      obtain ⟨j, hj⟩ := j
      interval_cases i <;> interval_cases j <;> simp <;> omega
  · intro a b h
    have hy0 : a.1.1.1 = b.1.1.1 := congrArg (fun p => p.1.2 0) h
    have hx2 : a.1.2.1 = b.1.2.1 := by
      have := congrArg (fun p => p.1.1 2) h
      simpa using this
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext
    · exact hy0
    · exact hx2

/-! ## The asymptotic for `I_r`: trivial versus non-trivial solutions -/

/-- All solutions of the reciprocal equation. -/
abbrev s5_sol (r N : ℕ) : Type :=
  {p : (Fin r → ℕ) × (Fin r → ℕ) // EqSolution r N p.1 p.2}

/-- Pairs `{i, j}` of distinct indices. -/
abbrev s5_pairs (r : ℕ) : Type :=
  {P : Finset (Fin r) // P ∈ Finset.powersetCard 2 Finset.univ}

/-- Bounded tuples constant on a given pair of indices. -/
abbrev s5_fiber (r N : ℕ) (P : s5_pairs r) : Type :=
  {x : s5_bounded r N // ∀ i ∈ P.1, ∀ j ∈ P.1, x.1 i = x.1 j}

/-- The trivial solutions number at most `r! N^r`: choose a permutation
for each, and inject into `(x, σ)`. -/
theorem s5_card_trivial_le (r N : ℕ) :
    Nat.card {p : s5_sol r N // Trivial p.1.1 p.1.2} ≤
      r.factorial * N ^ r := by
  classical
  have : Finite (s5_bounded r N) := s5_finite_bounded r N
  have hcard : Nat.card (s5_bounded r N × Equiv.Perm (Fin r)) =
      N ^ r * r.factorial := by
    rw [Nat.card_prod, s5_card_bounded, Nat.card_eq_fintype_card,
      Fintype.card_perm, Fintype.card_fin]
  rw [mul_comm r.factorial (N ^ r), ← hcard]
  refine Nat.card_le_card_of_injective
    (fun p => ((⟨p.1.1.1, p.1.2.1⟩ : s5_bounded r N),
      Classical.choose (p.2 : ∃ σ : Equiv.Perm (Fin r),
        ∀ i, p.1.1.2 i = p.1.1.1 (σ i)))) ?_
  intro a b h
  have hx : a.1.1.1 = b.1.1.1 := congrArg (fun q => q.1.1) h
  have hσ : Classical.choose (a.2 : ∃ σ : Equiv.Perm (Fin r),
        ∀ i, a.1.1.2 i = a.1.1.1 (σ i)) =
      Classical.choose (b.2 : ∃ σ : Equiv.Perm (Fin r),
        ∀ i, b.1.1.2 i = b.1.1.1 (σ i)) := congrArg Prod.snd h
  have ha := Classical.choose_spec (a.2 : ∃ σ : Equiv.Perm (Fin r),
    ∀ i, a.1.1.2 i = a.1.1.1 (σ i))
  have hb := Classical.choose_spec (b.2 : ∃ σ : Equiv.Perm (Fin r),
    ∀ i, b.1.1.2 i = b.1.1.1 (σ i))
  set σa := Classical.choose (a.2 : ∃ σ : Equiv.Perm (Fin r),
    ∀ i, a.1.1.2 i = a.1.1.1 (σ i)) with hσadef
  set σb := Classical.choose (b.2 : ∃ σ : Equiv.Perm (Fin r),
    ∀ i, b.1.1.2 i = b.1.1.1 (σ i)) with hσbdef
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext hx
  funext i
  rw [ha i, hb i, hx, hσ]

/-- The trivial solutions number at least `r!` times the number of
injective bounded tuples, via `(x, σ) ↦ (x, x ∘ σ)`. -/
theorem s5_card_inj_mul_le (r N : ℕ) :
    Nat.card {x : s5_bounded r N // Function.Injective x.1} *
        r.factorial ≤
      Nat.card {p : s5_sol r N // Trivial p.1.1 p.1.2} := by
  classical
  have : Finite (s5_sol r N) := s5_finite_solutions (fun p hp => hp)
  have hcard : Nat.card ({x : s5_bounded r N // Function.Injective x.1} ×
        Equiv.Perm (Fin r)) =
      Nat.card {x : s5_bounded r N // Function.Injective x.1} *
        r.factorial := by
    have hperm : Nat.card (Equiv.Perm (Fin r)) = r.factorial := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rw [Nat.card_prod, hperm]
  rw [← hcard]
  refine Nat.card_le_card_of_injective
    (fun q => (⟨⟨(q.1.1.1, q.1.1.1 ∘ q.2), ?_⟩,
      (⟨q.2, fun i => rfl⟩ : Trivial q.1.1.1 (q.1.1.1 ∘ q.2))⟩ :
      {p : s5_sol r N // Trivial p.1.1 p.1.2})) ?_
  · show EqSolution r N q.1.1.1 (q.1.1.1 ∘ q.2)
    refine ⟨q.1.1.2, fun i => q.1.1.2 (q.2 i), ?_⟩
    simp only [Function.comp_apply]
    rw [Equiv.Perm.sum_comp q.2 Finset.univ
      (fun i => (1 : ℚ) / (q.1.1.1 i : ℚ)) (fun i _ => Finset.mem_univ i)]
  · intro a b h
    have hx : a.1.1.1 = b.1.1.1 := congrArg (fun p => p.1.1.1) h
    have hy : a.1.1.1 ∘ a.2 = b.1.1.1 ∘ b.2 :=
      congrArg (fun p => p.1.1.2) h
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      exact hx
    · apply Equiv.ext
      intro i
      apply a.1.2
      have hi := congrFun hy i
      simp only [Function.comp_apply] at hi
      rw [hi, hx]

/-- The non-injective bounded tuples number at most
`(r choose 2) N^{r-1}`: choose a colliding pair, and note a tuple
constant on a pair is determined by its values off one point of it. -/
theorem s5_card_noninj_le (r N : ℕ) :
    Nat.card {x : s5_bounded r N // ¬ Function.Injective x.1} ≤
      r.choose 2 * N ^ (r - 1) := by
  classical
  have : Finite (s5_bounded r N) := s5_finite_bounded r N
  have hcardA : Nat.card (s5_pairs r) = r.choose 2 := by
    rw [s5_card_coe_finset, Finset.card_powersetCard]
    simp
  have hfiber : ∀ P : s5_pairs r, Nat.card (s5_fiber r N P) ≤ N ^ (r - 1) := by
    intro P
    obtain ⟨a, b, hab, hP⟩ :=
      Finset.card_eq_two.mp (Finset.mem_powersetCard.mp P.2).2
    have htarget :
        Nat.card ({i : Fin r // i ≠ a} → {t : ℕ // t ∈ Finset.Icc 1 N}) =
          N ^ (r - 1) := by
      rw [Nat.card_pi]
      simp only [s5_card_coe_finset, Nat.card_Icc, Nat.add_sub_cancel,
        Finset.prod_const, Finset.card_univ]
      congr 1
      rw [Fintype.card_subtype_compl (p := fun i : Fin r => i = a)]
      simp
    rw [← htarget]
    refine Nat.card_le_card_of_injective
      (fun x i => (⟨x.1.1 i.1, Finset.mem_Icc.mpr (x.1.2 i.1)⟩ :
        {t : ℕ // t ∈ Finset.Icc 1 N})) ?_
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    funext i
    by_cases hi : i = a
    · rw [hi]
      have hxb : x.1.1 a = x.1.1 b :=
        x.2 a (by rw [hP]; simp) b (by rw [hP]; simp)
      have hyb : y.1.1 a = y.1.1 b :=
        y.2 a (by rw [hP]; simp) b (by rw [hP]; simp)
      have hb := congrFun h ⟨b, fun hba => hab hba.symm⟩
      have hb' : x.1.1 b = y.1.1 b := congrArg Subtype.val hb
      rw [hxb, hyb, hb']
    · have hi' := congrFun h ⟨i, hi⟩
      exact congrArg Subtype.val hi'
  have hsigma : Nat.card (Σ P : s5_pairs r, s5_fiber r N P) ≤
      r.choose 2 * N ^ (r - 1) := by
    rw [Nat.card_sigma]
    calc ∑ P : s5_pairs r, Nat.card (s5_fiber r N P)
        ≤ ∑ _P : s5_pairs r, N ^ (r - 1) :=
          Finset.sum_le_sum fun P _ => hfiber P
      _ = Nat.card (s5_pairs r) * N ^ (r - 1) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
            Nat.card_eq_fintype_card]
      _ = r.choose 2 * N ^ (r - 1) := by rw [hcardA]
  have hex : ∀ x : {x : s5_bounded r N // ¬ Function.Injective x.1},
      ∃ i j, i ≠ j ∧ x.1.1 i = x.1.1 j := by
    intro x
    by_contra h
    apply x.2
    intro i j hij
    by_contra hne
    exact h ⟨i, j, hne, hij⟩
  choose i j hij hxij using hex
  refine le_trans (Nat.card_le_card_of_injective
    (fun x => (⟨⟨{i x, j x}, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, Finset.card_pair (hij x)⟩⟩,
      ⟨x.1, ?_⟩⟩ : Σ P : s5_pairs r, s5_fiber r N P)) ?_) hsigma
  · intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · exact hxij x
    · exact (hxij x).symm
    · rfl
  · intro x y h
    have hxy : x.1 = y.1 := congrArg (fun s => s.2.1) h
    exact Subtype.ext hxy

/-- `I_r(N) = r! N^r + O(N^{r-1+ε})`, from the upper bound for `F_r`:
the trivial solutions are `r! N^r` up to `O(N^{r-1})`, and the rest are
counted by `F_r`. -/
theorem s5_Ir_asymp_of_upper
    (hupper : ∀ r, 2 ≤ r → ∀ ε > 0, ∃ C ≥ 0, ∀ N ≥ 1,
      (Fr r N : ℝ) ≤ C * (N : ℝ) ^ ((r : ℝ) - 1 + ε)) :
    ∀ r, 2 ≤ r → ∀ ε > 0, ∃ C ≥ 0, ∀ N ≥ 1,
      |(Ir r N : ℝ) - (r.factorial : ℝ) * (N : ℝ) ^ r| ≤
        C * (N : ℝ) ^ ((r : ℝ) - 1 + ε) := by
  intro r hr ε hε
  obtain ⟨Cf, hCf, hf⟩ := hupper r hr ε hε
  refine ⟨(r.factorial : ℝ) * (r.choose 2 : ℝ) + Cf,
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hCf, ?_⟩
  intro N hN
  classical
  have : Finite (s5_sol r N) := s5_finite_solutions (fun p hp => hp)
  have : Finite (s5_bounded r N) := s5_finite_bounded r N
  -- Split `I_r` into trivial and non-trivial solutions.
  have hIr : Ir r N =
      Nat.card {p : s5_sol r N // Trivial p.1.1 p.1.2} + Fr r N := by
    unfold Ir Fr
    have h1 := Nat.card_congr
      (Equiv.sumCompl (fun p : s5_sol r N => Trivial p.1.1 p.1.2)).symm
    rw [Nat.card_sum] at h1
    rw [h1]
    congr 1
    apply Nat.card_congr
    exact { toFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
            invFun := fun p => ⟨⟨p.1, p.2.1⟩, p.2.2⟩
            left_inv := fun p => rfl
            right_inv := fun p => rfl }
  -- Split the bounded tuples into injective and non-injective.
  have hBdd : N ^ r =
      Nat.card {x : s5_bounded r N // Function.Injective x.1} +
        Nat.card {x : s5_bounded r N // ¬ Function.Injective x.1} := by
    rw [← s5_card_bounded r N]
    have h1 := Nat.card_congr
      (Equiv.sumCompl (fun x : s5_bounded r N =>
        Function.Injective x.1)).symm
    rw [Nat.card_sum] at h1
    exact h1
  have hTle := s5_card_trivial_le r N
  have hTge := s5_card_inj_mul_le r N
  have hNon := s5_card_noninj_le r N
  have hfN := hf N hN
  generalize hT : Nat.card {p : s5_sol r N // Trivial p.1.1 p.1.2} = T
  rw [hT] at hIr hTle hTge
  -- Real-number forms of the counting bounds.
  have hTleR : (T : ℝ) ≤ (r.factorial : ℝ) * (N : ℝ) ^ r := by
    have h : ((T : ℕ) : ℝ) ≤ ((r.factorial * N ^ r : ℕ) : ℝ) := by
      exact_mod_cast hTle
    push_cast at h
    exact h
  have hInjR : (N : ℝ) ^ r - (r.choose 2 : ℝ) * (N : ℝ) ^ (r - 1) ≤
      (Nat.card {x : s5_bounded r N // Function.Injective x.1} : ℝ) := by
    have h1 : N ^ r ≤
        Nat.card {x : s5_bounded r N // Function.Injective x.1} +
          r.choose 2 * N ^ (r - 1) := by omega
    have h2 : ((N ^ r : ℕ) : ℝ) ≤
        (Nat.card {x : s5_bounded r N // Function.Injective x.1} : ℝ) +
          ((r.choose 2 * N ^ (r - 1) : ℕ) : ℝ) := by
      exact_mod_cast h1
    push_cast at h2
    linarith
  have hTgeR : (r.factorial : ℝ) * (N : ℝ) ^ r -
        (r.factorial : ℝ) * (r.choose 2 : ℝ) * (N : ℝ) ^ (r - 1) ≤
      (T : ℝ) := by
    have h1 : ((Nat.card {x : s5_bounded r N //
          Function.Injective x.1} * r.factorial : ℕ) : ℝ) ≤ (T : ℝ) := by
      exact_mod_cast hTge
    push_cast at h1
    have hfact : (0 : ℝ) ≤ r.factorial := Nat.cast_nonneg _
    calc (r.factorial : ℝ) * (N : ℝ) ^ r -
          (r.factorial : ℝ) * (r.choose 2 : ℝ) * (N : ℝ) ^ (r - 1)
        = (r.factorial : ℝ) *
            ((N : ℝ) ^ r - (r.choose 2 : ℝ) * (N : ℝ) ^ (r - 1)) := by ring
      _ ≤ (r.factorial : ℝ) *
            (Nat.card {x : s5_bounded r N // Function.Injective x.1} : ℝ) :=
          mul_le_mul_of_nonneg_left hInjR hfact
      _ = (Nat.card {x : s5_bounded r N // Function.Injective x.1} : ℝ) *
            (r.factorial : ℝ) := by ring
      _ ≤ (T : ℝ) := h1
  -- `N^{r-1} ≤ N^{r-1+ε}` for `N ≥ 1`.
  have hpow : (N : ℝ) ^ (r - 1) ≤ (N : ℝ) ^ ((r : ℝ) - 1 + ε) := by
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have heq : (N : ℝ) ^ (r - 1) = (N : ℝ) ^ (((r - 1 : ℕ) : ℝ)) := by
      rw [Real.rpow_natCast]
    rw [heq]
    apply Real.rpow_le_rpow_of_exponent_le hN1
    have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    rw [hcast]
    linarith [hε.le]
  have hIrR : (Ir r N : ℝ) = (T : ℝ) + (Fr r N : ℝ) := by
    rw [hIr]
    push_cast
    ring
  rw [hIrR]
  calc |(T : ℝ) + (Fr r N : ℝ) - (r.factorial : ℝ) * (N : ℝ) ^ r|
      = |((T : ℝ) - (r.factorial : ℝ) * (N : ℝ) ^ r) + (Fr r N : ℝ)| := by
        congr 1
        ring
    _ ≤ |(T : ℝ) - (r.factorial : ℝ) * (N : ℝ) ^ r| + |(Fr r N : ℝ)| :=
        abs_add_le _ _
    _ ≤ (r.factorial : ℝ) * (r.choose 2 : ℝ) * (N : ℝ) ^ (r - 1) +
          Cf * (N : ℝ) ^ ((r : ℝ) - 1 + ε) := by
        apply add_le_add
        · rw [abs_le]
          have hnn : (0 : ℝ) ≤
              (r.factorial : ℝ) * (r.choose 2 : ℝ) * (N : ℝ) ^ (r - 1) := by
            positivity
          constructor <;> linarith
        · rw [abs_of_nonneg (Nat.cast_nonneg _)]
          exact hfN
    _ ≤ ((r.factorial : ℝ) * (r.choose 2 : ℝ) + Cf) *
          (N : ℝ) ^ ((r : ℝ) - 1 + ε) := by
        have h1 : (r.factorial : ℝ) * (r.choose 2 : ℝ) * (N : ℝ) ^ (r - 1) ≤
            (r.factorial : ℝ) * (r.choose 2 : ℝ) *
              (N : ℝ) ^ ((r : ℝ) - 1 + ε) :=
          mul_le_mul_of_nonneg_left hpow
            (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        have h2 : ((r.factorial : ℝ) * (r.choose 2 : ℝ) + Cf) *
              (N : ℝ) ^ ((r : ℝ) - 1 + ε) =
            (r.factorial : ℝ) * (r.choose 2 : ℝ) *
                (N : ℝ) ^ ((r : ℝ) - 1 + ε) +
              Cf * (N : ℝ) ^ ((r : ℝ) - 1 + ε) := by ring
        rw [h2]
        linarith

/-! ## Theorem 1.1 and Corollary 1.2 -/

/-- **Theorem 1.1**, with the first assertion of Theorem 1.3 as the hypothesis `hFrac`: for
`r ≥ 2` and `ε > 0`, `⌊N/6⌋ N^{r-2} ≤ F_r(N) ≪_{r,ε} N^{r-1+ε}` for `N ≥ 1`. The statement with
the hypotheses `hBK`, `hHB` only is `assembly_thm_equation` in `Assembly.lean`. -/
theorem thm_equation (hBK : BKHypothesis) (hHB : HBHypothesis)
    (hFrac : FractionsHypothesis) :
    ∀ r : ℕ, 2 ≤ r → ∀ ε : ℝ, 0 < ε →
      (∀ N : ℕ, 1 ≤ N → (N / 6) * N ^ (r - 2) ≤ Fr r N) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
        (Fr r N : ℝ) ≤ C * (N : ℝ) ^ ((r : ℝ) - 1 + ε) := by
  intro r hr ε hε
  refine ⟨fun N _ => s5_lower hr, ?_⟩
  exact s5_upper_of_blocks_counts
    (fun hr hN => lem_blocks hr hN) (lem_counts hBK hHB hFrac) r hr ε hε

/-- **Corollary 1.2**, with the first assertion of Theorem 1.3 as the hypothesis `hFrac`:
(i) `J_r(N) ≪_{r,ε} N^{r-1+ε}`;
(ii) `⌊N/2⌋(⌊N/2⌋-1) ≤ J_3(N) ≪_ε N^{2+ε}`;
(iii) `I_r(N) = r! N^r + O_{r,ε}(N^{r-1+ε})`.
The statement with the hypotheses `hBK`, `hHB` only is `assembly_cor_equation` in
`Assembly.lean`. The consequence `J_3(N) = N^{2+o(1)}` is not stated separately. -/
theorem cor_equation (hBK : BKHypothesis) (hHB : HBHypothesis)
    (hFrac : FractionsHypothesis) :
    ∀ r : ℕ, 2 ≤ r → ∀ ε : ℝ, 0 < ε →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
        (Jr r N : ℝ) ≤ C * (N : ℝ) ^ ((r : ℝ) - 1 + ε)) ∧
      ((∀ N : ℕ, (N / 2) * ((N / 2) - 1) ≤ Jr 3 N) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
          (Jr 3 N : ℝ) ≤ C * (N : ℝ) ^ (2 + ε)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
        |(Ir r N : ℝ) - (r.factorial : ℝ) * (N : ℝ) ^ r| ≤
          C * (N : ℝ) ^ ((r : ℝ) - 1 + ε)) := by
  intro r hr ε hε
  have hJ := s5_J_upper_of_blocks_counts
    (fun hr hN => lem_blocks_J hr hN) (lem_counts hBK hHB hFrac)
  have hF : ∀ r : ℕ, 2 ≤ r → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 1 ≤ N → (Fr r N : ℝ) ≤ C * (N : ℝ) ^ ((r : ℝ) - 1 + ε) :=
    s5_upper_of_blocks_counts
      (fun hr hN => lem_blocks hr hN) (lem_counts hBK hHB hFrac)
  refine ⟨hJ r hr ε hε, ⟨fun N => s5_J3_lower, ?_⟩,
    s5_Ir_asymp_of_upper hF r hr ε hε⟩
  obtain ⟨C, hC, hbound⟩ := hJ 3 (by norm_num) ε hε
  refine ⟨C, hC, fun N hN => ?_⟩
  have := hbound N hN
  norm_num at this ⊢
  exact this

end SumsFractions

end
