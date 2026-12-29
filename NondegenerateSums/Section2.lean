module

public import NondegenerateSums.Defs
public import Mathlib.Tactic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.IndexNSmul
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-!
Section 2 of "Non-degenerate sums of fractions and a symmetric equation with
reciprocals" (Zenodo 25550487 v1, DOI 10.5281/zenodo.25550487), tex lines
113-157: lem:factors, lem:crossden, lem:lattice, all proved below with
0 sorry/admit and no custom axioms.

Re-targeted onto the project's `Defs.lean` on 2026-12-23: the definitions
used here (`levelSet`, `eCount`, `gFactor`, `RationalSolution`, `fracSum`)
are the project definitions from `NondegenerateSums.Defs`, used directly,
with no adapter/bridging definitions; the former provisional definitions
have been deleted. The characterization lemmas below (`eCount_eq_card`,
`eCount_eq_min_sub_max`, `factorization_gFactor`) are proved statements
about the project definitions, not new definitions.

lem:lattice proof route differs from the paper's Pick's-theorem argument
(not in Mathlib): fan of disjoint open triangles on consecutive primitive
representatives. Statement, constant 2+8UV/d and hypotheses are unchanged.
-/

namespace SumsFractions

open Finset

variable {k : ℕ}

/-- The product domain in the project definition of `gFactor` equals the
union of the prime factors of the individual `q_i`, when all `q_i > 0`
(so `gFactor` is the paper's `g_S = ∏_p p^{e_p(S)}`, tex line 119). -/
lemma primeFactors_prod_eq_biUnion {q : Fin k → ℕ} (hq : ∀ i, 0 < q i) :
    (∏ i, q i).primeFactors =
      Finset.univ.biUnion (fun i => (q i).primeFactors) := by
  have hprod : (∏ i, q i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => (hq i).ne')
  ext p
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · intro hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ ∏ i, q i := Nat.dvd_of_mem_primeFactors hp
    have hfactpos : 0 < (∏ i, q i).factorization p :=
      hprime.factorization_pos_of_dvd hprod hdvd
    rw [Nat.factorization_prod_apply (fun i _ => (hq i).ne')] at hfactpos
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hfactpos.ne'
    exact ⟨i, Nat.mem_primeFactors.mpr
      ⟨hprime, Nat.dvd_of_factorization_pos hi, (hq i).ne'⟩⟩
  · rintro ⟨i, hi⟩
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hi,
        dvd_trans (Nat.dvd_of_mem_primeFactors hi)
          (Finset.dvd_prod_of_mem q (Finset.mem_univ i)), hprod⟩

lemma gFactor_pos (q : Fin k → ℕ) (S : Finset (Fin k)) :
    0 < gFactor q S := by
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

/-- `e_p(∅) = 0` for the project counting definition: the set of levels
`ℓ ≥ 1` with `I_ℓ(p) = ∅` is either empty or a tail (level sets decrease),
hence empty or infinite, and `Set.ncard` of an infinite set is `0`.
(The paper defines `e_p(S)` for non-empty `S`; this is the value the
project definition takes at `S = ∅`.) -/
lemma eCount_empty (q : Fin k → ℕ) (p : ℕ) : eCount q p ∅ = 0 := by
  rw [eCount, Set.ncard_eq_zero_iff]
  by_cases h : ∃ ℓ, 1 ≤ ℓ ∧ levelSet q p ℓ = ∅
  · right
    obtain ⟨ℓ0, hℓ0, hset0⟩ := h
    apply Set.Infinite.mono _ (Set.Ici_infinite ℓ0)
    intro ℓ hℓ
    simp only [Set.mem_Ici] at hℓ
    refine ⟨le_trans hℓ0 hℓ, ?_⟩
    have hsub : levelSet q p ℓ ⊆ levelSet q p ℓ0 := by
      intro i hi
      simp only [levelSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact dvd_trans (pow_dvd_pow p hℓ) hi
    rw [hset0] at hsub
    exact Finset.subset_empty.mp hsub
  · left
    ext ℓ
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun hℓ => h ⟨ℓ, hℓ⟩

/-- If `p` divides no `q_i` then `e_p(S) = 0` for non-empty `S`:
every level set `I_ℓ(p)`, `ℓ ≥ 1`, is empty. -/
lemma eCount_eq_zero_of_not_mem {q : Fin k → ℕ} (hq : ∀ i, 0 < q i)
    {p : ℕ} (hp : p.Prime) {S : Finset (Fin k)} (hS : S.Nonempty)
    (hpmem : p ∉ (∏ i, q i).primeFactors) :
    eCount q p S = 0 := by
  have hprod : (∏ i, q i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => (hq i).ne')
  have hnotdvd : ∀ i, ¬ p ∣ q i := by
    intro i hi
    exact hpmem (Nat.mem_primeFactors.mpr
      ⟨hp, dvd_trans hi (Finset.dvd_prod_of_mem q (Finset.mem_univ i)), hprod⟩)
  rw [eCount, Set.ncard_eq_zero_iff]
  left
  ext ℓ
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hℓ1, hℓS⟩
  obtain ⟨i, hi⟩ := hS
  have hmem : i ∈ levelSet q p ℓ := by rw [hℓS]; exact hi
  simp only [levelSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  exact hnotdvd i (dvd_trans (dvd_pow_self p (by omega : ℓ ≠ 0)) hmem)

/-- Factorization of `g_S` at a prime is `e_p(S)` (paper tex line 137:
`e_p(S) = v_p(g_S)`). Holds for every `S`, including `S = ∅`
(both sides are `0` there, by `eCount_empty`). -/
lemma factorization_gFactor {q : Fin k → ℕ} (hq : ∀ i, 0 < q i)
    {p : ℕ} (hp : p.Prime) (S : Finset (Fin k)) :
    (gFactor q S).factorization p = eCount q p S := by
  classical
  show (∏ r ∈ (∏ i, q i).primeFactors, r ^ eCount q r S).factorization p =
    eCount q p S
  rw [Nat.factorization_prod_apply]
  · by_cases hpmem : p ∈ (∏ i, q i).primeFactors
    · rw [Finset.sum_eq_single p]
      · rw [Nat.factorization_pow]
        simp [hp.factorization_self]
      · intro r hr hrp
        rw [Nat.factorization_pow]
        have hrprime : r.Prime := Nat.prime_of_mem_primeFactors hr
        have hfact : r.factorization p = 0 := by
          rw [hrprime.factorization]
          simp [hrp]
        simp [hfact]
      · intro hcon
        exact absurd hpmem hcon
    · rw [Finset.sum_eq_zero]
      · rcases S.eq_empty_or_nonempty with rfl | hS
        · exact (eCount_empty q p).symm
        · exact (eCount_eq_zero_of_not_mem hq hp hS hpmem).symm
      · intro r hr
        rw [Nat.factorization_pow]
        have hrprime : r.Prime := Nat.prime_of_mem_primeFactors hr
        have hrp : r ≠ p := fun h => hpmem (h ▸ hr)
        have hfact : r.factorization p = 0 := by
          rw [hrprime.factorization]
          simp [hrp]
        simp [hfact]
  · intro r hr
    exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hr).ne_zero

/-- The project counting definition of `e_p(S)`, truncated at any bound `L`
at least every `v_p(q_i)` (levels above `L` have `I_ℓ(p) = ∅ ≠ S`). -/
lemma eCount_eq_card {q : Fin k → ℕ} (hq : ∀ i, 0 < q i)
    {p : ℕ} (hp : p.Prime) {S : Finset (Fin k)} (hS : S.Nonempty)
    {L : ℕ} (hL : ∀ i, (q i).factorization p ≤ L) :
    eCount q p S =
      ((Finset.Icc 1 L).filter (fun ℓ => levelSet q p ℓ = S)).card := by
  classical
  have hset : {ℓ : ℕ | 1 ≤ ℓ ∧ levelSet q p ℓ = S} =
      ↑((Finset.Icc 1 L).filter (fun ℓ => levelSet q p ℓ = S)) := by
    ext ℓ
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_Icc]
    constructor
    · rintro ⟨hℓ1, hℓS⟩
      refine ⟨⟨hℓ1, ?_⟩, hℓS⟩
      obtain ⟨i, hi⟩ := hS
      have hmem : i ∈ levelSet q p ℓ := by rw [hℓS]; exact hi
      simp only [levelSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact le_trans ((hp.pow_dvd_iff_le_factorization (hq i).ne').mp hmem) (hL i)
    · rintro ⟨⟨hℓ1, -⟩, hℓS⟩
      exact ⟨hℓ1, hℓS⟩
  rw [eCount, hset, Set.ncard_coe_finset]

/-- Min/max characterization of the project `eCount`:
`e_p(S) = min_{i∈S} v_p(q_i) - max_{i∉S} v_p(q_i)` (nat subtraction;
max over `∅` is `0`), for `p` prime, all `q_i > 0`, and `S` non-empty. -/
lemma eCount_eq_min_sub_max {q : Fin k → ℕ} (hq : ∀ i, 0 < q i)
    {p : ℕ} (hp : p.Prime) {S : Finset (Fin k)} (hS : S.Nonempty) :
    eCount q p S =
      S.inf' hS (fun i => (q i).factorization p) -
        Sᶜ.sup (fun i => (q i).factorization p) := by
  classical
  set L := Finset.univ.sup (fun j => (q j).factorization p) with hLdef
  have hL : ∀ j, (q j).factorization p ≤ L :=
    fun j => Finset.le_sup (f := fun j => (q j).factorization p) (Finset.mem_univ j)
  rw [eCount_eq_card hq hp hS hL]
  have hset : (Finset.Icc 1 L).filter (fun ℓ => levelSet q p ℓ = S) =
      Finset.Ioc (Sᶜ.sup (fun i => (q i).factorization p))
        (S.inf' hS (fun i => (q i).factorization p)) := by
    ext ℓ
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hℓ1, hℓL⟩, hℓS⟩
      constructor
      · apply (Finset.sup_lt_iff (show (0 : ℕ) < ℓ by omega)).mpr
        intro i hi
        have hiS : i ∉ S := Finset.mem_compl.mp hi
        by_contra hle
        push_neg at hle
        have hmem : i ∈ levelSet q p ℓ := by
          simp only [levelSet, Finset.mem_filter, Finset.mem_univ, true_and]
          exact (hp.pow_dvd_iff_le_factorization (hq i).ne').mpr hle
        rw [hℓS] at hmem
        exact hiS hmem
      · apply Finset.le_inf'
        intro i hi
        have hmem : i ∈ levelSet q p ℓ := by rw [hℓS]; exact hi
        simp only [levelSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact (hp.pow_dvd_iff_le_factorization (hq i).ne').mp hmem
    · rintro ⟨hsup, hinf⟩
      have hℓ1 : 1 ≤ ℓ := by
        rcases Nat.eq_zero_or_pos ℓ with rfl | h
        · simp at hsup
        · exact h
      refine ⟨⟨hℓ1, ?_⟩, ?_⟩
      · obtain ⟨i, hi⟩ := hS
        exact le_trans (le_trans hinf
          (Finset.inf'_le (fun i => (q i).factorization p) hi)) (hL i)
      · ext i
        simp only [levelSet, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hp.pow_dvd_iff_le_factorization (hq i).ne']
        constructor
        · intro hle
          by_contra hiS
          have hle2 : (q i).factorization p ≤
              Sᶜ.sup (fun i => (q i).factorization p) :=
            Finset.le_sup (f := fun i => (q i).factorization p) (Finset.mem_compl.mpr hiS)
          omega
        · intro hiS
          exact le_trans hinf (Finset.inf'_le _ hiS)
  rw [hset, Nat.card_Ioc]

/-- Sum of `e_p(S)` over a family of sets, by counting levels. -/
lemma sum_eCount_eq_sum_indicator {q : Fin k → ℕ} (hq : ∀ i, 0 < q i)
    {p : ℕ} (hp : p.Prime) (T : Finset (Finset (Fin k)))
    (hT : ∀ S ∈ T, S.Nonempty) {L : ℕ} (hL : ∀ i, (q i).factorization p ≤ L) :
    ∑ S ∈ T, eCount q p S =
      ∑ ℓ ∈ Finset.Icc 1 L, (if levelSet q p ℓ ∈ T then 1 else 0) := by
  classical
  have h1 : ∀ S ∈ T, eCount q p S =
      ∑ ℓ ∈ Finset.Icc 1 L, (if levelSet q p ℓ = S then 1 else 0) := by
    intro S hS
    rw [eCount_eq_card hq hp (hT S hS) hL, Finset.card_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ℓ _
  rw [Finset.sum_ite_eq T (levelSet q p ℓ) (fun _ => 1)]

/-- Paper lem:factors (i) (tex line 124): `q_i = ∏_{S∋i} g_S`. -/
theorem lem_factors_i {q : Fin k → ℕ} (hq : ∀ i, 0 < q i) (i : Fin k) :
    q i = ∏ S ∈ Finset.univ.powerset.filter (fun S => i ∈ S), gFactor q S := by
  classical
  apply Nat.eq_of_factorization_eq (hq i).ne'
    (Finset.prod_ne_zero_iff.mpr (fun S _ => (gFactor_pos q S).ne'))
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_prod_apply
      (fun S _ => (gFactor_pos q S).ne')]
    rw [Finset.sum_congr rfl (fun S _ => factorization_gFactor hq hp S)]
    -- ∑_{S∋i} e_p(S) = v_p(q_i), counting levels ℓ = 1..L
    set L := Finset.univ.sup (fun j => (q j).factorization p) with hLdef
    have hL : ∀ j, (q j).factorization p ≤ L :=
      fun j => Finset.le_sup (f := fun j => (q j).factorization p) (Finset.mem_univ j)
    rw [sum_eCount_eq_sum_indicator hq hp _
      (fun S hS => by
        simp only [Finset.mem_filter, Finset.mem_powerset] at hS
        exact ⟨i, hS.2⟩) hL]
    have hind : ∀ ℓ ∈ Finset.Icc 1 L,
        (if levelSet q p ℓ ∈ Finset.univ.powerset.filter (fun S => i ∈ S)
          then 1 else 0) =
        (if ℓ ≤ (q i).factorization p then 1 else 0) := by
      intro ℓ _
      have hmem : (levelSet q p ℓ ∈
          Finset.univ.powerset.filter (fun S => i ∈ S)) ↔
          ℓ ≤ (q i).factorization p := by
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
          true_and, levelSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hp.pow_dvd_iff_le_factorization (hq i).ne'
      rw [if_congr hmem rfl rfl]
    rw [Finset.sum_congr rfl hind]
    rw [← Finset.card_filter]
    have hset : (Finset.Icc 1 L).filter
        (fun ℓ => ℓ ≤ (q i).factorization p) =
        Finset.Icc 1 ((q i).factorization p) := by
      ext ℓ
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, le_trans h2 (hL i)⟩, h2⟩
    rw [hset, Nat.card_Icc]
    omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp,
      Nat.factorization_eq_zero_of_not_prime _ hp]

/-- If `p ∣ g_S` (`S` non-empty, `p` prime) then `I_{ℓ}(p) = S` for
`ℓ = min_{i∈S} v_p(q_i) ≥ 1`. -/
lemma levelSet_eq_of_dvd_gFactor {q : Fin k → ℕ} (hq : ∀ i, 0 < q i)
    {p : ℕ} (hp : p.Prime) {S : Finset (Fin k)} (hS : S.Nonempty)
    (hdvd : p ∣ gFactor q S) :
    ∃ ℓ ≥ 1, levelSet q p ℓ = S := by
  have hepos : 0 < eCount q p S := by
    have h := hp.factorization_pos_of_dvd (gFactor_pos q S).ne' hdvd
    rwa [factorization_gFactor hq hp S] at h
  rw [eCount_eq_min_sub_max hq hp hS] at hepos
  refine ⟨S.inf' hS (fun i => (q i).factorization p), by omega, ?_⟩
  ext i
  simp only [levelSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hp.pow_dvd_iff_le_factorization (hq i).ne']
  constructor
  · intro hle
    by_contra hiS
    have hle2 : (q i).factorization p ≤
        Sᶜ.sup (fun i => (q i).factorization p) :=
      Finset.le_sup (f := fun i => (q i).factorization p) (Finset.mem_compl.mpr hiS)
    omega
  · intro hiS
    exact Finset.inf'_le _ hiS

/-- Paper lem:factors (ii), chain part (tex line 126). -/
theorem lem_factors_ii_chain {q : Fin k → ℕ} (hq : ∀ i, 0 < q i)
    {p : ℕ} (hp : p.Prime) {S T : Finset (Fin k)}
    (hS : S.Nonempty) (hT : T.Nonempty)
    (hSp : p ∣ gFactor q S) (hTp : p ∣ gFactor q T) :
    S ⊆ T ∨ T ⊆ S := by
  obtain ⟨ℓS, -, hℓS⟩ := levelSet_eq_of_dvd_gFactor hq hp hS hSp
  obtain ⟨ℓT, -, hℓT⟩ := levelSet_eq_of_dvd_gFactor hq hp hT hTp
  have hmono : ∀ {a b : ℕ}, a ≤ b → levelSet q p b ⊆ levelSet q p a := by
    intro a b hab i hi
    simp only [levelSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact dvd_trans (pow_dvd_pow p hab) hi
  rcases le_total ℓS ℓT with h | h
  · exact Or.inr (hℓT ▸ hℓS ▸ hmono h)
  · exact Or.inl (hℓS ▸ hℓT ▸ hmono h)

/-- Paper lem:factors (ii), coprime part (tex lines 126–127):
`(g_S, g_T) = 1` when neither of `S, T` contains the other. -/
theorem lem_factors_ii_coprime {q : Fin k → ℕ} (hq : ∀ i, 0 < q i)
    {S T : Finset (Fin k)} (hS : S.Nonempty) (hT : T.Nonempty)
    (hST : ¬ S ⊆ T) (hTS : ¬ T ⊆ S) :
    Nat.Coprime (gFactor q S) (gFactor q T) := by
  apply Nat.coprime_of_dvd
  intro p hp hSp hTp
  have hp' : p.Prime := hp
  rcases lem_factors_ii_chain hq hp' hS hT hSp hTp with h | h
  · exact hST h
  · exact hTS h

/-- Valuation of a term `a/q` (`a ≠ 0`, `q > 0`, `p` prime). -/
lemma padicValRat_term {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : a ≠ 0)
    {q : ℕ} (hq : 0 < q) :
    padicValRat p ((a : ℚ) / q) =
      (padicValInt p a : ℤ) - (q.factorization p : ℤ) := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [padicValRat.div (by exact_mod_cast ha) (by exact_mod_cast hq.ne'),
    padicValRat.of_int, padicValRat.of_nat,
    Nat.multiplicity_eq_factorization hp]

lemma padicValInt_eq_zero_of_not_dvd {p : ℕ} {a : ℤ}
    (h : ¬ (p : ℤ) ∣ a) : padicValInt p a = 0 :=
  padicValInt.eq_zero_of_not_dvd h

/-- Lower bound for the valuation of a finite sum of rationals, each either
zero or of valuation `≥ -M` (`M ≥ 0`). -/
lemma padicValRat_sum_ge {ι : Type*} {p : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℚ) {M : ℤ} (hM : 0 ≤ M)
    (hf : ∀ i ∈ s, f i = 0 ∨ -M ≤ padicValRat p (f i))
    (hsum : ∑ i ∈ s, f i ≠ 0) :
    -M ≤ padicValRat p (∑ i ∈ s, f i) := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  induction s using Finset.induction with
  | empty => simp at hsum
  | insert a s has ih =>
    rw [Finset.sum_insert has] at hsum ⊢
    by_cases hrest : ∑ i ∈ s, f i = 0
    · rw [hrest, add_zero] at hsum ⊢
      rcases hf a (Finset.mem_insert_self a s) with h | h
      · exact absurd h hsum
      · exact h
    · by_cases ha : f a = 0
      · rw [ha, zero_add] at hsum ⊢
        exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) hrest
      · have h1 : -M ≤ padicValRat p (f a) := by
          rcases hf a (Finset.mem_insert_self a s) with h | h
          · exact absurd h ha
          · exact h
        have h2 : -M ≤ padicValRat p (∑ i ∈ s, f i) :=
          ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) hrest
        exact le_trans (le_min h1 h2) (padicValRat.min_le_padicValRat_add hsum)

/-- Term valuation lower bound: `v_p(a_i/q_i) ≥ -v_p(q_i)`, or the term is `0`. -/
lemma term_eq_zero_or_val_ge {p : ℕ} (hp : p.Prime) {a : ℤ} {q : ℕ} (hq : 0 < q) :
    (a : ℚ) / q = 0 ∨
      -((q.factorization p : ℤ)) ≤ padicValRat p ((a : ℚ) / q) := by
  by_cases ha : a = 0
  · left; simp [ha]
  · right
    rw [padicValRat_term hp ha hq]
    have : (0 : ℤ) ≤ (padicValInt p a : ℤ) := Int.natCast_nonneg _
    omega

/-- Paper lem:factors (iii) (tex lines 128–129): for a rational solution,
`g_S = 1` for every singleton `S = {i}`. -/
theorem lem_factors_iii {a : Fin k → ℤ} {q : Fin k → ℕ}
    (hsol : RationalSolution a q) (i : Fin k) :
    gFactor q {i} = 1 := by
  obtain ⟨hq1, hcop, hsumfrac⟩ := hsol
  have hq : ∀ i, 0 < q i := hq1
  have hsum : ∑ i, (a i : ℚ) / q i = 0 := by
    simpa [fracSum] using hsumfrac
  -- It suffices that every prime exponent vanishes.
  suffices hfact : (gFactor q {i}).factorization = 0 by
    rcases (Nat.factorization_eq_zero_iff' _).mp hfact with h | h
    · exact absurd h (gFactor_pos q {i}).ne'
    · exact h
  ext p
  by_cases hp : p.Prime
  · rw [Finsupp.zero_apply, factorization_gFactor hq hp]
    by_contra he
    have hepos : 0 < eCount q p {i} := Nat.pos_of_ne_zero he
    rw [eCount_eq_min_sub_max hq hp (Finset.singleton_nonempty i)] at hepos
    have hinf : ({i} : Finset (Fin k)).inf' (Finset.singleton_nonempty i)
        (fun j => (q j).factorization p) = (q i).factorization p := by
      apply le_antisymm
      · exact Finset.inf'_le _ (Finset.mem_singleton_self i)
      · apply Finset.le_inf'
        intro j hj
        rw [Finset.mem_singleton] at hj
        rw [hj]
    rw [hinf] at hepos
    set L := (q i).factorization p with hLdef
    have hLpos : 0 < L := by omega
    have hsup : ∀ j ≠ i, (q j).factorization p < L := by
      intro j hj
      have hle : (q j).factorization p ≤
          ({i} : Finset (Fin k))ᶜ.sup (fun j => (q j).factorization p) :=
        Finset.le_sup (f := fun j => (q j).factorization p) (by simp [hj])
      omega
    have hpdvdqi : p ∣ q i :=
      Nat.dvd_of_factorization_pos (by omega : (q i).factorization p ≠ 0)
    have hai : a i ≠ 0 := by
      intro hai0
      have : q i = 1 := by
        have h := hcop i
        rw [hai0] at h
        simpa using h
      rw [this] at hpdvdqi
      exact hp.not_dvd_one hpdvdqi
    have hpa : ¬ (p : ℤ) ∣ a i := by
      intro h
      have h1 : p ∣ (a i).natAbs := by
        obtain ⟨c, hc⟩ := h
        exact ⟨c.natAbs, by rw [hc]; simp [Int.natAbs_mul]⟩
      have h2 : p ∣ Nat.gcd (a i).natAbs (q i) := Nat.dvd_gcd h1 hpdvdqi
      rw [hcop i] at h2
      exact hp.not_dvd_one h2
    haveI : Fact p.Prime := ⟨hp⟩
    have hvali : padicValRat p ((a i : ℚ) / q i) = -(L : ℤ) := by
      rw [padicValRat_term hp hai (hq i),
        padicValInt_eq_zero_of_not_dvd hpa]
      simp [hLdef]
    -- Split the sum as term `i` plus the rest.
    have hsplit : (a i : ℚ) / q i +
        ∑ j ∈ Finset.univ.erase i, (a j : ℚ) / q j = 0 := by
      rw [Finset.add_sum_erase Finset.univ (fun j => (a j : ℚ) / q j)
        (Finset.mem_univ i)]
      exact hsum
    by_cases hrest : ∑ j ∈ Finset.univ.erase i, (a j : ℚ) / q j = 0
    · rw [hrest, add_zero] at hsplit
      rw [div_eq_zero_iff] at hsplit
      rcases hsplit with h | h
      · exact hai (by exact_mod_cast h)
      · exact (hq i).ne' (by exact_mod_cast h)
    · have hvalrest : -((L : ℤ) - 1) ≤
          padicValRat p (∑ j ∈ Finset.univ.erase i, (a j : ℚ) / q j) := by
        apply padicValRat_sum_ge hp _ _ (by omega : (0 : ℤ) ≤ (L : ℤ) - 1) _ hrest
        intro j hj
        have hji : j ≠ i := by
          simpa using Finset.mem_erase.mp hj |>.1
        rcases term_eq_zero_or_val_ge hp (hq j) with h | h
        · exact Or.inl h
        · right
          have hlt : (q j).factorization p < L := hsup j hji
          have hcast : ((q j).factorization p : ℤ) < (L : ℤ) := by
            exact_mod_cast hlt
          omega
      have hterm : (a i : ℚ) / q i =
          -(∑ j ∈ Finset.univ.erase i, (a j : ℚ) / q j) :=
        eq_neg_of_add_eq_zero_left hsplit
      have : padicValRat p ((a i : ℚ) / q i) =
          padicValRat p (∑ j ∈ Finset.univ.erase i, (a j : ℚ) / q j) := by
        rw [hterm, padicValRat.neg]
      omega
  · rw [Finsupp.zero_apply, Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Paper lem:crossden (tex lines 140–142): the denominator of a subsum over a
non-empty proper `A` divides the product of `g_S` over `S` meeting both `A`
and its complement. -/
theorem lem_crossden {a : Fin k → ℤ} {q : Fin k → ℕ}
    (hsol : RationalSolution a q) {A : Finset (Fin k)}
    (hA : A.Nonempty) (hA' : A ≠ Finset.univ) :
    (fracSum a q A).den ∣
      ∏ S ∈ Finset.univ.powerset.filter
          (fun S => (S ∩ A).Nonempty ∧ (S ∩ Aᶜ).Nonempty),
        gFactor q S := by
  classical
  show (∑ i ∈ A, (a i : ℚ) / q i).den ∣
    ∏ S ∈ Finset.univ.powerset.filter
        (fun S => (S ∩ A).Nonempty ∧ (S ∩ Aᶜ).Nonempty),
      gFactor q S
  obtain ⟨hq1, hcop, hsumfrac⟩ := hsol
  have hq : ∀ i, 0 < q i := hq1
  have hsum : ∑ i, (a i : ℚ) / q i = 0 := by
    simpa [fracSum] using hsumfrac
  set x : ℚ := ∑ i ∈ A, (a i : ℚ) / q i with hxdef
  by_cases hx : x = 0
  · rw [hx]
    simp
  apply (Nat.factorization_le_iff_dvd (Rat.den_nz x)
    (Finset.prod_ne_zero_iff.mpr (fun S _ => (gFactor_pos q S).ne'))).mp
  intro p
  by_cases hp : p.Prime
  · -- RHS factorization is B_p := ∑_{S cross} e_p(S).
    rw [Nat.factorization_prod_apply
      (fun S _ => (gFactor_pos q S).ne')]
    rw [Finset.sum_congr rfl (fun S _ => factorization_gFactor hq hp S)]
    set B := ∑ S ∈ Finset.univ.powerset.filter
        (fun S => (S ∩ A).Nonempty ∧ (S ∩ Aᶜ).Nonempty), eCount q p S with hBdef
    set maxA := A.sup (fun i => (q i).factorization p) with hmaxA
    set maxC := Aᶜ.sup (fun i => (q i).factorization p) with hmaxC
    have hAcompl : Aᶜ.Nonempty := by
      have hex : ∃ i, i ∉ A := by
        by_contra hcon
        push_neg at hcon
        exact hA' (Finset.eq_univ_of_forall hcon)
      obtain ⟨i, hi⟩ := hex
      exact ⟨i, Finset.mem_compl.mpr hi⟩
    -- B ≥ min(maxA, maxC), by counting levels.
    have hBge : min maxA maxC ≤ B := by
      set L := Finset.univ.sup (fun j => (q j).factorization p) with hLdef
      have hL : ∀ j, (q j).factorization p ≤ L :=
        fun j => Finset.le_sup (f := fun j => (q j).factorization p) (Finset.mem_univ j)
      have hBsum : B = ∑ ℓ ∈ Finset.Icc 1 L,
          (if levelSet q p ℓ ∈ Finset.univ.powerset.filter
              (fun S => (S ∩ A).Nonempty ∧ (S ∩ Aᶜ).Nonempty)
            then 1 else 0) :=
        sum_eCount_eq_sum_indicator hq hp _
          (fun S hS => by
            simp only [Finset.mem_filter, Finset.mem_powerset] at hS
            obtain ⟨j, hj⟩ := hS.2.1
            exact ⟨j, Finset.mem_inter.mp hj |>.1⟩) hL
      have hind : ∀ ℓ ∈ Finset.Icc 1 (min maxA maxC),
          (if levelSet q p ℓ ∈ Finset.univ.powerset.filter
              (fun S => (S ∩ A).Nonempty ∧ (S ∩ Aᶜ).Nonempty)
            then 1 else 0) = 1 := by
        intro ℓ hℓ
        simp only [Finset.mem_Icc] at hℓ
        rw [if_pos]
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
          true_and]
        have hexA : ∃ i ∈ A, ℓ ≤ (q i).factorization p := by
          by_contra hcon
          push_neg at hcon
          have hsup : maxA ≤ ℓ - 1 := by
            apply Finset.sup_le
            intro i hi
            exact Nat.le_sub_one_of_lt (hcon i hi)
          have : ℓ ≤ maxA := le_trans hℓ.2 (min_le_left _ _)
          omega
        have hexC : ∃ i ∈ Aᶜ, ℓ ≤ (q i).factorization p := by
          by_contra hcon
          push_neg at hcon
          have hsup : maxC ≤ ℓ - 1 := by
            apply Finset.sup_le
            intro i hi
            exact Nat.le_sub_one_of_lt (hcon i hi)
          have : ℓ ≤ maxC := le_trans hℓ.2 (min_le_right _ _)
          omega
        obtain ⟨i, hiA, hiℓ⟩ := hexA
        obtain ⟨j, hjC, hjℓ⟩ := hexC
        constructor
        · exact ⟨i, Finset.mem_inter.mpr ⟨by
            simp only [levelSet, Finset.mem_filter, Finset.mem_univ, true_and]
            exact (hp.pow_dvd_iff_le_factorization (hq i).ne').mpr hiℓ, hiA⟩⟩
        · exact ⟨j, Finset.mem_inter.mpr ⟨by
            simp only [levelSet, Finset.mem_filter, Finset.mem_univ, true_and]
            exact (hp.pow_dvd_iff_le_factorization (hq j).ne').mpr hjℓ, hjC⟩⟩
      have hminL : min maxA maxC ≤ L :=
        le_trans (min_le_left _ _) (Finset.sup_le (fun i _ => hL i))
      calc min maxA maxC
          = ∑ ℓ ∈ Finset.Icc 1 (min maxA maxC), 1 := by
            rw [Finset.sum_const, Nat.card_Icc]
            simp
        _ = ∑ ℓ ∈ Finset.Icc 1 (min maxA maxC),
              (if levelSet q p ℓ ∈ Finset.univ.powerset.filter
                  (fun S => (S ∩ A).Nonempty ∧ (S ∩ Aᶜ).Nonempty)
                then 1 else 0) :=
            (Finset.sum_congr rfl hind).symm
        _ ≤ ∑ ℓ ∈ Finset.Icc 1 L,
              (if levelSet q p ℓ ∈ Finset.univ.powerset.filter
                  (fun S => (S ∩ A).Nonempty ∧ (S ∩ Aᶜ).Nonempty)
                then 1 else 0) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro ℓ hℓ
              simp only [Finset.mem_Icc] at hℓ ⊢
              exact ⟨hℓ.1, le_trans hℓ.2 hminL⟩
            · intro ℓ _ _
              split <;> simp
        _ = B := hBsum.symm
    -- Valuation lower bounds from both sides.
    have hvalA : -(maxA : ℤ) ≤ padicValRat p x := by
      apply padicValRat_sum_ge hp A _ (Int.natCast_nonneg _) _ hx
      intro i hi
      rcases term_eq_zero_or_val_ge hp (hq i) with h | h
      · exact Or.inl h
      · right
        have hle : (q i).factorization p ≤ maxA :=
            Finset.le_sup (f := fun i => (q i).factorization p) hi
        have hcast : ((q i).factorization p : ℤ) ≤ (maxA : ℤ) := by
          exact_mod_cast hle
        omega
    have hsumC : ∑ i ∈ Aᶜ, (a i : ℚ) / q i = -x := by
      have h := Finset.sum_add_sum_compl A (fun i => (a i : ℚ) / q i)
      rw [hsum] at h
      rw [hxdef]
      linarith [h]
    have hvalC : -(maxC : ℤ) ≤ padicValRat p x := by
      have hne : ∑ i ∈ Aᶜ, (a i : ℚ) / q i ≠ 0 := by
        rw [hsumC]
        exact neg_ne_zero.mpr hx
      have h := padicValRat_sum_ge (M := (maxC : ℤ)) hp Aᶜ _ (Int.natCast_nonneg _) (fun i hi => by
        rcases term_eq_zero_or_val_ge hp (hq i) with h0 | h0
        · exact Or.inl h0
        · right
          have hle : (q i).factorization p ≤ maxC :=
            Finset.le_sup (f := fun i => (q i).factorization p) hi
          have hcast : ((q i).factorization p : ℤ) ≤ (maxC : ℤ) := by
            exact_mod_cast hle
          omega) hne
      rwa [hsumC, padicValRat.neg] at h
    have hvalx : -(B : ℤ) ≤ padicValRat p x := by
      have hmin : -((min maxA maxC : ℕ) : ℤ) ≤ padicValRat p x := by
        rw [Nat.cast_min]
        omega
      have hcast : ((min maxA maxC : ℕ) : ℤ) ≤ (B : ℤ) := by
        exact_mod_cast hBge
      omega
    -- Denominator factorization is at most B.
    by_cases hden : x.den.factorization p = 0
    · rw [hden]
      exact Nat.zero_le _
    · have hpdvd : p ∣ x.den :=
        Nat.dvd_of_factorization_pos hden
      have hnum : ¬ (p : ℤ) ∣ x.num := by
        intro h
        have h1 : p ∣ x.num.natAbs := by
          obtain ⟨c, hc⟩ := h
          exact ⟨c.natAbs, by rw [hc]; simp [Int.natAbs_mul]⟩
        have h2 : p ∣ Nat.gcd x.num.natAbs x.den := Nat.dvd_gcd h1 hpdvd
        rw [x.reduced] at h2
        exact hp.not_dvd_one h2
      have hvaleq : padicValRat p x = -(x.den.factorization p : ℤ) := by
        rw [padicValRat_def, padicValInt_eq_zero_of_not_dvd hnum,
          Nat.multiplicity_eq_factorization hp]
        simp
      have hle : (x.den.factorization p : ℤ) ≤ (B : ℤ) := by omega
      exact_mod_cast hle
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

/-- Helper 1 (determinant divisibility): if `H ≤ ℤ²` has finite index `d > 0`,
then `d` divides the determinant of any two elements of `H`. -/
theorem index_dvd_det_of_mem {H : AddSubgroup (ℤ × ℤ)} {d : ℕ} (hd : 0 < d)
    (hindex : H.index = d) {v w : ℤ × ℤ} (hv : v ∈ H) (hw : w ∈ H) :
    (d : ℤ) ∣ (v.1 * w.2 - v.2 * w.1) := by
  have : H.FiniteIndex := ⟨by rw [hindex]; exact hd.ne'⟩
  have hfin : Module.finrank ℤ H = 2 := by
    rw [AddSubgroup.finrank_eq_of_finiteIndex H]
    simp [Module.finrank_prod]
  have : Module.Finite ℤ H :=
    Module.Finite.equiv (LinearEquiv.refl ℤ H.toIntSubmodule : H.toIntSubmodule ≃ₗ[ℤ] H)
  let bH : Module.Basis (Fin 2) ℤ H := Module.finBasisOfFinrankEq ℤ H hfin
  let bE : Module.Basis (Fin 2) ℤ (ℤ × ℤ) := Module.Basis.finTwoProd ℤ
  -- The determinant of the basis of `H`, in coordinates, has natAbs equal to the index.
  have hdet : d = ((bH 0 : ℤ × ℤ).1 * (bH 1 : ℤ × ℤ).2 -
      (bH 0 : ℤ × ℤ).2 * (bH 1 : ℤ × ℤ).1).natAbs := by
    rw [← hindex, AddSubgroup.index_eq_natAbs_det bE H bH]
    congr 1
    rw [Module.Basis.det_apply]
    simp [bE, Module.Basis.toMatrix_apply, Matrix.det_fin_two]
    ring
  have hdvd : (d : ℤ) ∣ ((bH 0 : ℤ × ℤ).1 * (bH 1 : ℤ × ℤ).2 -
      (bH 0 : ℤ × ℤ).2 * (bH 1 : ℤ × ℤ).1) := by
    rw [hdet]
    exact Int.dvd_natAbs.mp dvd_rfl
  -- Expand `v` and `w` in the basis `bH`.
  obtain ⟨a0, a1, hv'⟩ : ∃ a0 a1 : ℤ,
      v = a0 • (bH 0 : ℤ × ℤ) + a1 • (bH 1 : ℤ × ℤ) := by
    refine ⟨bH.repr ⟨v, hv⟩ 0, bH.repr ⟨v, hv⟩ 1, ?_⟩
    have h := bH.sum_repr ⟨v, hv⟩
    rw [Fin.sum_univ_two] at h
    have h' := congrArg (fun x : H => (x : ℤ × ℤ)) h.symm
    simpa using h'
  obtain ⟨c0, c1, hw'⟩ : ∃ c0 c1 : ℤ,
      w = c0 • (bH 0 : ℤ × ℤ) + c1 • (bH 1 : ℤ × ℤ) := by
    refine ⟨bH.repr ⟨w, hw⟩ 0, bH.repr ⟨w, hw⟩ 1, ?_⟩
    have h := bH.sum_repr ⟨w, hw⟩
    rw [Fin.sum_univ_two] at h
    have h' := congrArg (fun x : H => (x : ℤ × ℤ)) h.symm
    simpa using h'
  have hfact : v.1 * w.2 - v.2 * w.1 =
      (a0 * c1 - a1 * c0) * ((bH 0 : ℤ × ℤ).1 * (bH 1 : ℤ × ℤ).2 -
        (bH 0 : ℤ × ℤ).2 * (bH 1 : ℤ × ℤ).1) := by
    rw [hv', hw']
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [hfact]
  exact Dvd.dvd.mul_left hdvd _

/-- Helper 2 (open simplex volume): the open triangle
`{(x, y) : 0 < x, 0 < y, x + y < 1}` has volume `1 / 2`. -/
theorem volume_open_simplex :
    MeasureTheory.volume {(p : ℝ × ℝ) | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1} =
      ENNReal.ofReal (1 / 2) := by
  set s : Set (ℝ × ℝ) := {(p : ℝ × ℝ) | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1} with hs
  have hmeas : MeasurableSet s := by
    have hsum : Measurable fun p : ℝ × ℝ => p.1 + p.2 := by fun_prop
    have hset : s = {p : ℝ × ℝ | 0 < p.1} ∩
        ({p : ℝ × ℝ | 0 < p.2} ∩ {p : ℝ × ℝ | p.1 + p.2 < 1}) := by
      ext p
      simp [hs]
    rw [hset]
    exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt hsum measurable_const))
  -- Vertical sections: for `0 < x < 1` the section is `Ioo 0 (1 - x)`, else empty.
  have hsec : ∀ x : ℝ, MeasureTheory.volume (Prod.mk x ⁻¹' s) =
      (Set.Ioo 0 1).indicator (fun x => ENNReal.ofReal (1 - x)) x := by
    intro x
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      have hpre : Prod.mk x ⁻¹' s = Set.Ioo 0 (1 - x) := by
        ext y
        simp only [hs, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioo]
        constructor
        · rintro ⟨-, hy, hxy⟩
          exact ⟨hy, by linarith⟩
        · rintro ⟨hy, hyx⟩
          exact ⟨hx.1, hy, by linarith⟩
      rw [hpre, Real.volume_Ioo]
      congr 1
      ring
    · rw [Set.indicator_of_notMem hx]
      have hpre : Prod.mk x ⁻¹' s = ∅ := by
        ext y
        simp only [hs, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false]
        rintro ⟨hx0, hy, hxy⟩
        exact hx ⟨hx0, by linarith⟩
      rw [hpre, MeasureTheory.measure_empty]
  rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_apply hmeas]
  simp_rw [hsec]
  rw [MeasureTheory.lintegral_indicator measurableSet_Ioo]
  -- Convert the lintegral of `ofReal (1 - x)` to the Bochner integral.
  have hInt : MeasureTheory.IntegrableOn (fun x : ℝ => 1 - x) (Set.Ioo 0 1) MeasureTheory.volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact (continuous_const.sub continuous_id).intervalIntegrable 0 1
  have hnn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 1)] (fun x : ℝ => 1 - x) :=
    (MeasureTheory.ae_restrict_mem measurableSet_Ioo).mono fun x hx => by
      simp only [Set.mem_Ioo] at hx
      simp only [Pi.zero_apply]
      linarith [hx.2]
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hInt hnn]
  congr 1
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_sub intervalIntegrable_const
      (continuous_id'.intervalIntegrable 0 1),
    intervalIntegral.integral_const, integral_id]
  norm_num

/-- The finite set of coprime points of `H` in the box `|x| ≤ U`, `|y| ≤ V`
(paper, `lem:lattice`: the points being counted). -/
noncomputable def latticePoints (H : AddSubgroup (ℤ × ℤ)) (U V : ℝ) : Finset (ℤ × ℤ) := by
  classical
  exact ((Finset.Icc (-(⌈U⌉₊ : ℤ)) (⌈U⌉₊ : ℤ)) ×ˢ
    (Finset.Icc (-(⌈V⌉₊ : ℤ)) (⌈V⌉₊ : ℤ))).filter
    (fun p => p ∈ H ∧ |(p.1 : ℝ)| ≤ U ∧ |(p.2 : ℝ)| ≤ V ∧
      Nat.Coprime p.1.natAbs p.2.natAbs)

lemma mem_latticePoints {H : AddSubgroup (ℤ × ℤ)} {U V : ℝ} {p : ℤ × ℤ} :
    p ∈ latticePoints H U V ↔
      p ∈ H ∧ |(p.1 : ℝ)| ≤ U ∧ |(p.2 : ℝ)| ≤ V ∧
        Nat.Coprime p.1.natAbs p.2.natAbs := by
  classical
  unfold latticePoints
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨-, h⟩; exact h
  · rintro ⟨hH, hx, hy, hcop⟩
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hH, hx, hy, hcop⟩ <;>
      · have h1 : |(p.1 : ℝ)| ≤ (⌈U⌉₊ : ℝ) := le_trans hx (Nat.le_ceil U)
        have h2 : |(p.2 : ℝ)| ≤ (⌈V⌉₊ : ℝ) := le_trans hy (Nat.le_ceil V)
        rw [abs_le] at h1 h2
        first
          | exact_mod_cast h1.1
          | exact_mod_cast h1.2
          | exact_mod_cast h2.1
          | exact_mod_cast h2.2

/-- Slope key of a lattice point: `x / y`, with `⊤` for `y = 0`. -/
noncomputable def slopeKey (p : ℤ × ℤ) : WithTop ℝ :=
  if p.2 = 0 then ⊤ else ((p.1 : ℝ) / (p.2 : ℝ))

/-- Representatives of `±` pairs of primitive points: `y > 0`, or `y = 0, x > 0`. -/
def IsRep (p : ℤ × ℤ) : Prop := 0 < p.2 ∨ (p.2 = 0 ∧ 0 < p.1)

lemma eq_of_slopeKey_eq_of_rep {a b : ℤ × ℤ}
    (ha : Nat.Coprime a.1.natAbs a.2.natAbs) (hb : Nat.Coprime b.1.natAbs b.2.natAbs)
    (haR : IsRep a) (hbR : IsRep b) (hkey : slopeKey a = slopeKey b) : a = b := by
  by_cases ha2 : a.2 = 0
  · have hb2 : b.2 = 0 := by
      by_contra hb2
      have : slopeKey a = ⊤ := by simp [slopeKey, ha2]
      rw [this] at hkey
      simp [slopeKey, hb2] at hkey
    have ha1 : a.1 = 1 := by
      have hcop : a.1.natAbs = 1 := by
        have := ha; rw [ha2] at this; simpa using this
      have hpos : 0 < a.1 := by
        rcases haR with h | ⟨-, h⟩
        · omega
        · exact h
      omega
    have hb1 : b.1 = 1 := by
      have hcop : b.1.natAbs = 1 := by
        have := hb; rw [hb2] at this; simpa using this
      have hpos : 0 < b.1 := by
        rcases hbR with h | ⟨-, h⟩
        · omega
        · exact h
      omega
    exact Prod.ext (by rw [ha1, hb1]) (by rw [ha2, hb2])
  · have ha2pos : 0 < a.2 := by
      rcases haR with h | ⟨h, -⟩
      · exact h
      · exact absurd h ha2
    have hb2 : b.2 ≠ 0 := by
      intro hb2
      have : slopeKey b = ⊤ := by simp [slopeKey, hb2]
      rw [this] at hkey
      simp [slopeKey, ha2] at hkey
    have hb2pos : 0 < b.2 := by
      rcases hbR with h | ⟨h, -⟩
      · exact h
      · exact absurd h hb2
    have hfrac : (a.1 : ℝ) / a.2 = (b.1 : ℝ) / b.2 := by
      have h := hkey
      simp only [slopeKey, if_neg ha2, if_neg hb2, WithTop.coe_eq_coe] at h
      exact h
    have hcross : a.1 * b.2 = b.1 * a.2 := by
      have h := (div_eq_div_iff (by exact_mod_cast ha2 : (a.2 : ℝ) ≠ 0)
        (by exact_mod_cast hb2 : (b.2 : ℝ) ≠ 0)).mp hfrac
      have h' : ((a.1 * b.2 : ℤ) : ℝ) = ((b.1 * a.2 : ℤ) : ℝ) := by
        push_cast; linarith [h]
      exact_mod_cast h'
    have hdvd1 : a.2 ∣ b.2 := by
      have hcop : IsCoprime a.2 a.1 := by
        rw [Int.isCoprime_iff_nat_coprime]
        exact ha.symm
      apply hcop.dvd_of_dvd_mul_left
      rw [hcross]
      exact dvd_mul_left _ _
    have hdvd2 : b.2 ∣ a.2 := by
      have hcop : IsCoprime b.2 b.1 := by
        rw [Int.isCoprime_iff_nat_coprime]
        exact hb.symm
      apply hcop.dvd_of_dvd_mul_left
      rw [← hcross]
      exact dvd_mul_left _ _
    have h2eq : a.2 = b.2 :=
      le_antisymm (Int.le_of_dvd hb2pos hdvd1) (Int.le_of_dvd ha2pos hdvd2)
    have h1eq : a.1 = b.1 := by
      have h := hcross
      rw [← h2eq] at h
      exact mul_right_cancel₀ ha2 h
    exact Prod.ext h1eq h2eq

lemma det_pos_of_slopeKey_lt {v w : ℤ × ℤ} (hvR : IsRep v) (hwR : IsRep w)
    (hkey : slopeKey w < slopeKey v) :
    0 < v.1 * w.2 - v.2 * w.1 ∧ 0 < w.2 ∧ 0 ≤ v.2 := by
  have hw2 : w.2 ≠ 0 := by
    intro hw2
    have : slopeKey w = ⊤ := by simp [slopeKey, hw2]
    rw [this] at hkey
    exact not_top_lt hkey
  have hw2pos : 0 < w.2 := by
    rcases hwR with h | ⟨h, -⟩
    · exact h
    · exact absurd h hw2
  have hv2nn : 0 ≤ v.2 := by
    rcases hvR with h | ⟨h, -⟩ <;> omega
  refine ⟨?_, hw2pos, hv2nn⟩
  by_cases hv2 : v.2 = 0
  · have hv1 : 0 < v.1 := by
      rcases hvR with h | ⟨-, h⟩
      · omega
      · exact h
    rw [hv2]
    simp
    positivity
  · have hv2pos : 0 < v.2 := lt_of_le_of_ne hv2nn (Ne.symm hv2)
    have hfrac : (w.1 : ℝ) / (w.2 : ℝ) < (v.1 : ℝ) / (v.2 : ℝ) := by
      have h := hkey
      simp only [slopeKey, if_neg hw2, if_neg hv2, WithTop.coe_lt_coe] at h
      exact h
    have h := (div_lt_div_iff₀ (by exact_mod_cast hw2pos : (0 : ℝ) < w.2)
      (by exact_mod_cast hv2pos : (0 : ℝ) < v.2)).mp hfrac
    have h' : ((w.1 * v.2 : ℤ) : ℝ) < ((v.1 * w.2 : ℤ) : ℝ) := by
      push_cast; linarith [h]
    have h'' : w.1 * v.2 < v.1 * w.2 := by exact_mod_cast h'
    rw [mul_comm v.2 w.1]
    omega

/-- The open simplex `{(x, y) : 0 < x, 0 < y, x + y < 1}`. -/
def openSimplex : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}

lemma volume_openSimplex :
    MeasureTheory.volume openSimplex = ENNReal.ofReal (1 / 2) :=
  volume_open_simplex

lemma openSimplex_measurable : MeasurableSet openSimplex := by
  have hsum : Measurable fun p : ℝ × ℝ => p.1 + p.2 := by fun_prop
  have hset : openSimplex = {p : ℝ × ℝ | 0 < p.1} ∩
      ({p : ℝ × ℝ | 0 < p.2} ∩ {p : ℝ × ℝ | p.1 + p.2 < 1}) := by
    ext p
    simp [openSimplex]
  rw [hset]
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt hsum measurable_const))

/-- The linear map `(α, β) ↦ α • v + β • w` on `ℝ × ℝ`. -/
def triMap (v w : ℤ × ℤ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (p.1 * v.1 + p.2 * w.1, p.1 * v.2 + p.2 * w.2)
  map_add' p q := by
    ext <;> simp <;> ring
  map_smul' c p := by
    ext <;> simp <;> ring

lemma triMap_apply (v w : ℤ × ℤ) (p : ℝ × ℝ) :
    triMap v w p = (p.1 * v.1 + p.2 * w.1, p.1 * v.2 + p.2 * w.2) := rfl

lemma det_triMap (v w : ℤ × ℤ) :
    LinearMap.det (triMap v w) = ((v.1 * w.2 - v.2 * w.1 : ℤ) : ℝ) := by
  have h : triMap v w =
      (LinearEquiv.finTwoArrow ℝ ℝ : (Fin 2 → ℝ) ≃ₗ[ℝ] (ℝ × ℝ)).toLinearMap ∘ₗ
        Matrix.toLin' !![(v.1 : ℝ), (w.1 : ℝ); (v.2 : ℝ), (w.2 : ℝ)] ∘ₗ
        (LinearEquiv.finTwoArrow ℝ ℝ).symm.toLinearMap := by
    apply LinearMap.ext
    intro p
    apply Prod.ext <;> simp [triMap_apply, Matrix.toLin'_apply, Matrix.mulVec,
      Fin.sum_univ_two] <;> ring
  rw [h, LinearMap.det_conj, LinearMap.det_toLin', Matrix.det_fin_two]
  simp
  push_cast
  ring

/-- Slope of an interior point of the triangle `0, v, w` lies strictly between
the slope keys of `w` and `v`. -/
lemma slope_mem_of_mem_tri {v w : ℤ × ℤ} (hvR : IsRep v) (hwR : IsRep w)
    (hkey : slopeKey w < slopeKey v) {p : ℝ × ℝ} (hp : p ∈ openSimplex) :
    0 < (triMap v w p).2 ∧
      slopeKey w < ((triMap v w p).1 / (triMap v w p).2 : WithTop ℝ) ∧
      ((triMap v w p).1 / (triMap v w p).2 : WithTop ℝ) < slopeKey v := by
  obtain ⟨hdet, hw2pos, hv2nn⟩ := det_pos_of_slopeKey_lt hvR hwR hkey
  obtain ⟨hα, hβ, -⟩ := hp
  set z := triMap v w p with hz
  have hz1 : z.1 = p.1 * v.1 + p.2 * w.1 := rfl
  have hz2 : z.2 = p.1 * v.2 + p.2 * w.2 := rfl
  have hz2pos : 0 < z.2 := by
    rw [hz2]
    have h1 : 0 ≤ p.1 * (v.2 : ℝ) :=
      mul_nonneg hα.le (by exact_mod_cast hv2nn)
    have h2 : 0 < p.2 * (w.2 : ℝ) :=
      mul_pos hβ (by exact_mod_cast hw2pos)
    linarith
  have hdetR : (0 : ℝ) < (v.1 : ℝ) * w.2 - v.2 * w.1 := by
    have h : ((v.1 * w.2 - v.2 * w.1 : ℤ) : ℝ) > 0 := by exact_mod_cast hdet
    push_cast at h
    linarith [h]
  refine ⟨hz2pos, ?_, ?_⟩
  · have hw2 : w.2 ≠ 0 := ne_of_gt hw2pos
    have hfrac : (w.1 : ℝ) / (w.2 : ℝ) < z.1 / z.2 := by
      rw [div_lt_div_iff₀ (by exact_mod_cast hw2pos : (0 : ℝ) < w.2) hz2pos]
      rw [hz1, hz2]
      nlinarith [hdetR, hα]
    have hkeyw : slopeKey w = ((w.1 : ℝ) / (w.2 : ℝ) : WithTop ℝ) := by
      simp [slopeKey, hw2]
    rw [hkeyw]
    exact WithTop.coe_lt_coe.mpr hfrac
  · by_cases hv2 : v.2 = 0
    · have : slopeKey v = ⊤ := by simp [slopeKey, hv2]
      rw [this]
      exact WithTop.coe_lt_top _
    · have hv2pos : 0 < v.2 := lt_of_le_of_ne hv2nn (Ne.symm hv2)
      have hfrac : z.1 / z.2 < (v.1 : ℝ) / (v.2 : ℝ) := by
        rw [div_lt_div_iff₀ hz2pos (by exact_mod_cast hv2pos : (0 : ℝ) < v.2)]
        rw [hz1, hz2]
        nlinarith [hdetR, hβ]
      have hkeyv : slopeKey v = ((v.1 : ℝ) / (v.2 : ℝ) : WithTop ℝ) := by
        simp [slopeKey, hv2]
      rw [hkeyv]
      exact WithTop.coe_lt_coe.mpr hfrac

/-- **lem:lattice** (paper §2). `H ⊆ ℤ²` a subgroup of finite index `d`,
`U, V > 0`: the number of `(x, y) ∈ H` with `|x| ≤ U`, `|y| ≤ V` and `x, y`
coprime is `≤ 2 + 8UV/d`.

Proof route differs from the paper's (Pick's theorem, not in Mathlib): a fan of
pairwise disjoint open triangles on consecutive primitive representatives,
each of area `≥ d/2`, inside the rectangle `[-U, U] × [0, V]`. Same statement,
same constant. -/
theorem lem_lattice (H : AddSubgroup (ℤ × ℤ)) (d : ℕ) (hd : 0 < d)
    (hindex : H.index = d) (U V : ℝ) (hU : 0 < U) (hV : 0 < V) :
    ((latticePoints H U V).card : ℝ) ≤ 2 + 8 * U * V / d := by
  classical
  set P := latticePoints H U V with hPdef
  set R := P.filter IsRep with hRdef
  have hP : ∀ p, p ∈ P ↔ p ∈ H ∧ |(p.1 : ℝ)| ≤ U ∧ |(p.2 : ℝ)| ≤ V ∧
      Nat.Coprime p.1.natAbs p.2.natAbs := fun p => mem_latticePoints
  have hnegP : ∀ p ∈ P, -p ∈ P := by
    intro p hp
    rw [hP] at hp ⊢
    obtain ⟨hH, hx, hy, hcop⟩ := hp
    exact ⟨H.neg_mem hH, by simpa using hx, by simpa using hy, by simpa using hcop⟩
  have hrep_neg : ∀ p ∈ P, IsRep (-p) ↔ ¬ IsRep p := by
    intro p hp
    rw [hP] at hp
    have hcop := hp.2.2.2
    unfold IsRep
    simp only [Prod.fst_neg, Prod.snd_neg]
    constructor
    · rintro (h | ⟨h, h1⟩)
      · push_neg
        exact ⟨by omega, fun _ => by omega⟩
      · push_neg
        refine ⟨by omega, fun _ => ?_⟩
        have : p.1.natAbs = 1 := by
          have hc := hcop
          rw [show p.2 = 0 by omega] at hc
          simpa using hc
        omega
    · intro h
      push_neg at h
      by_cases hp2 : p.2 = 0
      · right
        refine ⟨by omega, ?_⟩
        have h1 : p.1 ≠ 0 := by
          intro h1
          rw [h1, hp2] at hcop
          simp at hcop
        have := h.2 hp2
        omega
      · left
        have := h.1
        omega
  have hcardP : P.card = 2 * R.card := by
    have hbij : R.card = (P.filter (fun p => ¬ IsRep p)).card := by
      apply Finset.card_bij (fun p _ => -p)
      · intro p hp
        rw [hRdef, Finset.mem_filter] at hp
        rw [Finset.mem_filter]
        exact ⟨hnegP p hp.1, by
          have := (hrep_neg p hp.1).mp
          intro hrep
          exact this (by simpa using hrep) hp.2⟩
      · intro p _ q _ h
        simpa using congrArg Neg.neg h
      · intro q hq
        rw [Finset.mem_filter] at hq
        refine ⟨-q, ?_, by simp⟩
        rw [hRdef, Finset.mem_filter]
        exact ⟨hnegP q hq.1, (hrep_neg q hq.1).mpr hq.2⟩
    have hsplit : (P.filter IsRep).card +
        (P.filter (fun p => ¬ IsRep p)).card = P.card :=
      Finset.card_filter_add_card_filter_not IsRep
    rw [← hRdef] at hsplit
    omega
  -- Enumerate representatives by increasing slope key.
  have hkeyinj : Function.Injective (fun p : {p // p ∈ R} => slopeKey p.1) := by
    intro a b hab
    have haR : a.1 ∈ P ∧ IsRep a.1 := Finset.mem_filter.mp a.2
    have hbR : b.1 ∈ P ∧ IsRep b.1 := Finset.mem_filter.mp b.2
    have hcop_a := ((hP a.1).mp haR.1).2.2.2
    have hcop_b := ((hP b.1).mp hbR.1).2.2.2
    exact Subtype.ext (eq_of_slopeKey_eq_of_rep hcop_a hcop_b haR.2 hbR.2 hab)
  set r : {p // p ∈ R} → {p // p ∈ R} → Prop :=
    fun a b => slopeKey a.1 ≤ slopeKey b.1 with hrdef
  haveI : Std.Total r := ⟨fun a b => le_total _ _⟩
  haveI : Std.Antisymm r := ⟨fun a b hab hba => hkeyinj (le_antisymm hab hba)⟩
  haveI : IsTrans {p // p ∈ R} r := ⟨fun a b c hab hbc => le_trans hab hbc⟩
  set l := (Finset.univ : Finset {p // p ∈ R}).sort r with hldef
  have hlen : l.length = R.card := by
    rw [hldef, Finset.length_sort, Finset.card_univ, Fintype.card_coe]
  have hnodup : l.Nodup := Finset.sort_nodup _ _
  have hsorted : l.Pairwise r := Finset.pairwise_sort _ _
  set m := R.card with hmdef
  -- `e i` = i-th representative in slope order.
  set e : Fin m → ℤ × ℤ := fun i => (l.get ⟨i.1, by rw [hlen]; exact i.2⟩).1 with hedef
  have heR : ∀ i : Fin m, e i ∈ R := fun i =>
    (l.get ⟨i.1, by rw [hlen]; exact i.2⟩).2
  have heP : ∀ i : Fin m, e i ∈ P ∧ IsRep (e i) := fun i =>
    Finset.mem_filter.mp (heR i)
  have hkey_mono : ∀ a b : Fin m, a.1 ≤ b.1 → slopeKey (e a) ≤ slopeKey (e b) := by
    intro a b hab
    by_cases h : a.1 = b.1
    · have : a = b := Fin.ext h
      rw [this]
    · have hlt : a.1 < b.1 := lt_of_le_of_ne hab h
      have hle := hsorted.rel_get_of_lt (show (⟨a.1, by rw [hlen]; exact a.2⟩ : Fin l.length) <
        ⟨b.1, by rw [hlen]; exact b.2⟩ from hlt)
      exact hle
  have hkey_strict : ∀ a b : Fin m, a.1 < b.1 → slopeKey (e a) < slopeKey (e b) := by
    intro a b hab
    refine lt_of_le_of_ne (hkey_mono a b hab.le) ?_
    intro hkey
    have hsub : l.get ⟨a.1, by rw [hlen]; exact a.2⟩ =
        l.get ⟨b.1, by rw [hlen]; exact b.2⟩ := hkeyinj hkey
    have := (List.Nodup.get_inj_iff hnodup).mp hsub
    simp at this
    omega
  by_cases hm0 : m = 0
  · rw [hcardP, hm0]
    simp
    positivity
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
  -- Triangles on consecutive representatives.
  set T : Fin (m - 1) → Set (ℝ × ℝ) := fun i =>
    triMap (e ⟨i.1 + 1, by have := i.2; omega⟩) (e ⟨i.1, by have := i.2; omega⟩) ''
      openSimplex with hTdef
  have hdet_ge : ∀ i : Fin (m - 1),
      (d : ℤ) ≤ (e ⟨i.1 + 1, by have := i.2; omega⟩).1 *
          (e ⟨i.1, by have := i.2; omega⟩).2 -
        (e ⟨i.1 + 1, by have := i.2; omega⟩).2 *
          (e ⟨i.1, by have := i.2; omega⟩).1 := by
    intro i
    set v := e ⟨i.1 + 1, by have := i.2; omega⟩
    set w := e ⟨i.1, by have := i.2; omega⟩
    have hkey : slopeKey w < slopeKey v :=
      hkey_strict ⟨i.1, by have := i.2; omega⟩ ⟨i.1 + 1, by have := i.2; omega⟩
        (by simp)
    obtain ⟨hdetpos, -, -⟩ := det_pos_of_slopeKey_lt (heP _).2 (heP _).2 hkey
    have hdvd := index_dvd_det_of_mem hd hindex ((hP v).mp (heP _).1).1
      ((hP w).mp (heP _).1).1
    exact Int.le_of_dvd hdetpos hdvd
  have hslope : ∀ (i : Fin (m - 1)) {z : ℝ × ℝ}, z ∈ T i →
      slopeKey (e ⟨i.1, by have := i.2; omega⟩) <
        ((z.1 / z.2 : ℝ) : WithTop ℝ) ∧
      ((z.1 / z.2 : ℝ) : WithTop ℝ) <
        slopeKey (e ⟨i.1 + 1, by have := i.2; omega⟩) := by
    intro i z hz
    obtain ⟨p, hp, rfl⟩ := hz
    have hkey : slopeKey (e ⟨i.1, by have := i.2; omega⟩) <
        slopeKey (e ⟨i.1 + 1, by have := i.2; omega⟩) :=
      hkey_strict _ _ (by simp)
    obtain ⟨-, h1, h2⟩ := slope_mem_of_mem_tri (heP _).2 (heP _).2 hkey hp
    exact ⟨h1, h2⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (m - 1)))) T := by
    have key : ∀ i j : Fin (m - 1), i.1 < j.1 → Disjoint (T i) (T j) := by
      intro i j hij
      rw [Set.disjoint_left]
      intro z hzi hzj
      obtain ⟨-, hzi2⟩ := hslope i hzi
      obtain ⟨hzj1, -⟩ := hslope j hzj
      have hmono : slopeKey (e ⟨i.1 + 1, by have := i.2; omega⟩) ≤
          slopeKey (e ⟨j.1, by have := j.2; omega⟩) :=
        hkey_mono _ _ (by simp; omega)
      exact absurd (lt_of_lt_of_le hzi2 hmono) (not_lt_of_gt hzj1)
    intro i _ j _ hij
    rcases lt_trichotomy i.1 j.1 with h | h | h
    · exact key i j h
    · exact absurd (Fin.ext h) hij
    · exact (key j i h).symm
  have hmeasT : ∀ i : Fin (m - 1), MeasurableSet (T i) := by
    intro i
    set v := e ⟨i.1 + 1, by have := i.2; omega⟩
    set w := e ⟨i.1, by have := i.2; omega⟩
    have hdetne : LinearMap.det (triMap v w) ≠ 0 := by
      rw [det_triMap]
      have hge := hdet_ge i
      have : (0 : ℤ) < v.1 * w.2 - v.2 * w.1 := lt_of_lt_of_le (by exact_mod_cast hd) hge
      exact_mod_cast ne_of_gt this
    let eqv := (triMap v w).equivOfDetNeZero hdetne
    have himg : T i = eqv '' openSimplex := rfl
    rw [himg]
    exact eqv.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr
      openSimplex_measurable
  have hvolT : ∀ i : Fin (m - 1),
      ENNReal.ofReal ((d : ℝ) / 2) ≤ MeasureTheory.volume (T i) := by
    intro i
    set v := e ⟨i.1 + 1, by have := i.2; omega⟩
    set w := e ⟨i.1, by have := i.2; omega⟩
    have hvol : MeasureTheory.volume (T i) =
        ENNReal.ofReal ((v.1 * w.2 - v.2 * w.1 : ℤ) : ℝ) * ENNReal.ofReal (1 / 2) := by
      have hprod : MeasureTheory.volume (T i) =
          (MeasureTheory.volume.prod MeasureTheory.volume) (T i) := by
        rw [MeasureTheory.Measure.volume_eq_prod]
      have hTi : T i = triMap v w '' openSimplex := rfl
      have hpos : (0 : ℤ) < v.1 * w.2 - v.2 * w.1 :=
        lt_of_lt_of_le (by exact_mod_cast hd) (hdet_ge i)
      have hposR : (0 : ℝ) < ((v.1 * w.2 - v.2 * w.1 : ℤ) : ℝ) := by
        exact_mod_cast hpos
      rw [hprod, hTi, MeasureTheory.Measure.addHaar_image_linearMap, det_triMap,
        abs_of_pos hposR, ← MeasureTheory.Measure.volume_eq_prod,
        volume_openSimplex]
    have hdetnn : (0 : ℝ) ≤ ((v.1 * w.2 - v.2 * w.1 : ℤ) : ℝ) := by
      have hge := hdet_ge i
      have hpos : (0 : ℤ) < v.1 * w.2 - v.2 * w.1 :=
        lt_of_lt_of_le (by exact_mod_cast hd) hge
      exact_mod_cast hpos.le
    rw [hvol, ← ENNReal.ofReal_mul hdetnn]
    apply ENNReal.ofReal_le_ofReal
    have hge : (d : ℝ) ≤ ((v.1 * w.2 - v.2 * w.1 : ℤ) : ℝ) := by
      exact_mod_cast hdet_ge i
    have hcast : (((v.1 * w.2 - v.2 * w.1 : ℤ) : ℝ)) * (1 / 2) =
        ((v.1 * w.2 - v.2 * w.1 : ℤ) : ℝ) / 2 := by ring
    rw [hcast]
    linarith
  have hsubset : ⋃ i ∈ (Finset.univ : Finset (Fin (m - 1))), T i ⊆
      Set.Icc (-U) U ×ˢ Set.Icc 0 V := by
    intro z hz
    simp only [Set.mem_iUnion, Finset.mem_univ, true_and] at hz
    obtain ⟨i, -, p, hp, hz⟩ := hz
    subst hz
    set v := e ⟨i.1 + 1, by have := i.2; omega⟩
    set w := e ⟨i.1, by have := i.2; omega⟩
    obtain ⟨hα, hβ, hαβ⟩ := hp
    have hv := (hP v).mp (heP _).1
    have hw := (hP w).mp (heP _).1
    have hvR : IsRep v := (heP ⟨i.1 + 1, by have := i.2; omega⟩).2
    have hwR : IsRep w := (heP ⟨i.1, by have := i.2; omega⟩).2
    have hv2nn : 0 ≤ v.2 := by rcases hvR with h | ⟨h, -⟩ <;> omega
    have hw2nn : 0 ≤ w.2 := by rcases hwR with h | ⟨h, -⟩ <;> omega
    constructor
    · simp only [Set.mem_Icc]
      have h1 : |(triMap v w p).1| ≤ p.1 * U + p.2 * U := by
        calc |(triMap v w p).1| = |p.1 * v.1 + p.2 * w.1| := rfl
          _ ≤ |p.1 * v.1| + |p.2 * w.1| := abs_add_le _ _
          _ = p.1 * |(v.1 : ℝ)| + p.2 * |(w.1 : ℝ)| := by
              rw [abs_mul, abs_mul, abs_of_pos hα, abs_of_pos hβ]
          _ ≤ p.1 * U + p.2 * U :=
              add_le_add (mul_le_mul_of_nonneg_left hv.2.1 hα.le)
                (mul_le_mul_of_nonneg_left hw.2.1 hβ.le)
      have h2 : p.1 * U + p.2 * U ≤ U := by
        have : (p.1 + p.2) * U ≤ 1 * U :=
          mul_le_mul_of_nonneg_right hαβ.le hU.le
        linarith [this]
      exact ⟨neg_le_of_abs_le (le_trans h1 h2), le_of_abs_le (le_trans h1 h2)⟩
    · simp only [Set.mem_Icc]
      constructor
      · have h1 : 0 ≤ p.1 * (v.2 : ℝ) :=
          mul_nonneg hα.le (by exact_mod_cast hv2nn)
        have h2 : 0 ≤ p.2 * (w.2 : ℝ) :=
          mul_nonneg hβ.le (by exact_mod_cast hw2nn)
        show (0 : ℝ) ≤ (triMap v w p).2
        simp only [triMap_apply]
        linarith
      · have h1 : (triMap v w p).2 ≤ p.1 * V + p.2 * V := by
          show p.1 * v.2 + p.2 * w.2 ≤ p.1 * V + p.2 * V
          have hv2le : (v.2 : ℝ) ≤ V := le_trans (le_abs_self _) hv.2.2.1
          have hw2le : (w.2 : ℝ) ≤ V := le_trans (le_abs_self _) hw.2.2.1
          exact add_le_add (mul_le_mul_of_nonneg_left hv2le hα.le)
            (mul_le_mul_of_nonneg_left hw2le hβ.le)
        have h2 : p.1 * V + p.2 * V ≤ V := by
          have : (p.1 + p.2) * V ≤ 1 * V :=
            mul_le_mul_of_nonneg_right hαβ.le hV.le
          linarith [this]
        linarith
  have hvolRect : MeasureTheory.volume (Set.Icc (-U) U ×ˢ Set.Icc 0 V) =
      ENNReal.ofReal (2 * U * V) := by
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
      Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith : (0:ℝ) ≤ U - -U)]
    congr 1
    ring
  have hsum : ((m - 1 : ℕ) : ℝ) * ((d : ℝ) / 2) ≤ 2 * U * V := by
    have h1 : ∑ _i : Fin (m - 1), ENNReal.ofReal ((d : ℝ) / 2) ≤
        ∑ i : Fin (m - 1), MeasureTheory.volume (T i) :=
      Finset.sum_le_sum fun i _ => hvolT i
    have h2 : ∑ i : Fin (m - 1), MeasureTheory.volume (T i) =
        MeasureTheory.volume (⋃ i ∈ (Finset.univ : Finset (Fin (m - 1))), T i) :=
      (MeasureTheory.measure_biUnion_finset hdisj (fun i _ => hmeasT i)).symm
    have h3 : MeasureTheory.volume (⋃ i ∈ (Finset.univ : Finset (Fin (m - 1))), T i) ≤
        ENNReal.ofReal (2 * U * V) := by
      rw [← hvolRect]
      exact MeasureTheory.measure_mono hsubset
    have h4 : ∑ _i : Fin (m - 1), ENNReal.ofReal ((d : ℝ) / 2) =
        ENNReal.ofReal (((m - 1 : ℕ) : ℝ) * ((d : ℝ) / 2)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    have h5 := le_trans h1 (le_trans (le_of_eq h2) h3)
    rw [h4] at h5
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity : (0:ℝ) ≤ 2 * U * V)).mp h5
  rw [hcardP]
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hmcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub hm1, Nat.cast_one]
  rw [hmcast] at hsum
  push_cast
  field_simp
  nlinarith [hsum, hdR]

end SumsFractions
