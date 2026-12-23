import NondegenerateSums.Defs
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 4: the choice of the halves

Section 4 of the paper (see `Defs.lean` for the reference): Lemma 4.2 (`lem_exchange`), Lemma 4.3
(`lem_one`), Lemma 4.4 (`lem_reduction`), Proposition 4.5 (`prop_Cr`), Proposition 4.1
(`prop_choice`) and Proposition 4.7 (`prop_blockh`). Remark 4.6 is not formalized. The proof of
Theorem 1.3 (Section 4.6) is in `AssemblyFractions.lean`.

The definitions of the paper used here (`Sk`, `omega`, `kappa`, `ChoiceHyp`, `Delta`, `ell`,
`Peelable`, `Core`, `CrStatement`, `Box`, `Gamma`, `varrho`, `Ybox`, `boxCount`, `Cross`, `DX`,
`Peeling`, `Pm`, `Tm`, `PiM`, `CM`, `OrderOf`, `Ztail`, `Tprime`, `Ks`, `Cs`, `Theta`, `Xi`) are
those of `Defs.lean`. Definitions of this file: `sec4_ChoiceConclusion` (the conclusion of
Proposition 4.1), `sec4_Lfamily` (the family `ℒ` of `(C_r)`, the same as the `let` family in
`CrStatement`), the propositions `BlockHypothesis` and `TermsHypothesis`, and two private ones
that serve proofs (`sec4a_c`, `sec4b_phi`). Helpers are prefixed `sec4_`, `sec4a_`, `sec4b_`,
`sec4c_`.

This file does not import `Section3.lean`. The two results of Section 3 that Proposition 4.7 uses,
Proposition 3.3 and Lemma 3.4, enter `prop_blockh` as the hypotheses `BlockHypothesis r` and
`TermsHypothesis r`. They are proved from `prop_block` and `lem_terms` in `Assembly.lean`
(`blockHypothesis_of_section3`, `termsHypothesis_of_section3`), and Proposition 4.7 without
hypotheses, as the paper states it, is `prop_blockh_unconditional` there. The two cited results
(Bloom–Kuperberg, Heath-Brown) are not used in Section 4. No axiom is declared in this file.
-/

namespace SumsFractions

open Finset

noncomputable section

/-- Membership in `𝒮_k` is `2 ≤ |S|`. -/
private lemma sec4_mem_Sk {k : ℕ} {S : Finset (Fin k)} :
    S ∈ Sk k ↔ 2 ≤ S.card := by
  simp [Sk]

/-- The integer `ω_T(S)` of `Defs.lean`, cast to `ℝ`. -/
private lemma sec4_omega_cast {k : ℕ} (T S : Finset (Fin k)) :
    (omega T S : ℝ) =
      if (S ∩ T).Nonempty then
        ((S ∩ T).card : ℝ) - 1 + (if S ⊆ T then 1 else 0)
      else 0 := by
  unfold omega
  by_cases h : (S ∩ T).Nonempty
  · rw [if_pos h, if_neg (Finset.nonempty_iff_ne_empty.mp h)]
    push_cast
    split_ifs <;> simp
  · rw [if_neg h, if_pos (Finset.not_nonempty_iff_eq_empty.mp h)]
    simp

/-- `ℓ(A, a)` with the positive part summed over `𝒮_k`
(`ell` of `Defs.lean` sums over `J ⊊ A`, `a ∈ J`, `|J| ≥ 2`). -/
private lemma sec4_ell_eq {k : ℕ} (gamma : Finset (Fin k) → ℝ)
    (A : Finset (Fin k)) (a : Fin k) :
    ell gamma A a =
      (∑ J ∈ (Sk k).filter (fun J => J ⊂ A ∧ a ∈ J), gamma J) -
        ∑ S ∈ (Sk k).filter (fun S => S ∩ A = {a}), gamma S := by
  unfold ell
  congr 1
  apply Finset.sum_congr _ (fun J _ => rfl)
  ext J
  simp only [Finset.mem_filter, sec4_mem_Sk, Finset.mem_powerset]
  constructor
  · rintro ⟨-, hsub, ha, hcard⟩
    exact ⟨hcard, hsub, ha⟩
  · rintro ⟨hcard, hsub, ha⟩
    exact ⟨Finset.subset_univ J, hsub, ha, hcard⟩

/-- The conclusion of Proposition 4.1:
there is a peelable `r`-set `X` with `Δ_{[k]\X} ≤ (r-1)Λ`, `k = 2r`. -/
def sec4_ChoiceConclusion (r : ℕ) (gamma : Finset (Fin (2 * r)) → ℝ)
    (beta : Fin (2 * r) → ℝ) (Lambda : ℝ) : Prop :=
  ∃ X : Finset (Fin (2 * r)), X.card = r ∧ Peelable gamma X ∧
    Delta beta gamma Xᶜ ≤ (r - 1 : ℝ) * Lambda

/-- `ℒ`: the `r`-sets containing no member of `𝒦` (statement `(C_r)`, Lemma 4.4),
the same family as the `let` family in `CrStatement`. -/
def sec4_Lfamily (r : ℕ) (K : Finset (Finset (Fin (2 * r)))) :
    Finset (Finset (Fin (2 * r))) :=
  Finset.univ.powerset.filter fun T => T.card = r ∧ ∀ W ∈ K, ¬ W ⊆ T

/-- Proposition 3.3 as a hypothesis of `prop_blockh` (this file does not import
`Section3.lean`); proved from `prop_block` in `Assembly.lean`
(`blockHypothesis_of_section3`). For `r ≥ 3` and every `ε > 0` there is
`C ≥ 0` (depending on `k = 2r` and `ε` only) such that for every box,
every partition `[2r] = X ⊔ Z` into `r`-sets, every peeling of `X` and
every order of `Z`, `N(𝔅) ≤ C · Y^ε · (Ξ · ∏ n_b)`. -/
def BlockHypothesis (r : ℕ) : Prop :=
  3 ≤ r → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (B : Box (2 * r)) (X Z : Finset (Fin (2 * r)))
      (peel : Peeling (2 * r) r X) (o : OrderOf (2 * r) r Z),
      Disjoint X Z → X ∪ Z = Finset.univ → X.card = r → Z.card = r →
      (boxCount B : ℝ) ≤ C * Ybox B ^ ε * (Xi B X Z peel o * ∏ b, B.n b)

/-- Lemma 3.4 as a hypothesis of `prop_blockh` (this file does not import
`Section3.lean`); proved from `lem_terms` in `Assembly.lean`
(`termsHypothesis_of_section3`). For every box, partition and order there are
integers `e_L(S)` with, for every `L ⊆ [r-1]`,
`Θ_L = ∏_{b ∈ Z \ j(L)} ϱ_b · ∏_{S ∈ 𝒮_k} G_S^{e_L(S)}`,
`e_L(S) ≤ 0`, `e_∅(S) = -ω_Z(S)`, and `Θ_L ≤ R^{r-|L|}` whenever
`R ≥ 1` and `ϱ_b ≤ R` for all `b`. Here the integers are allowed to depend on the box, which
the paper's do not; this makes the hypothesis weaker. -/
def TermsHypothesis (r : ℕ) : Prop :=
  ∀ (B : Box (2 * r)) (X Z : Finset (Fin (2 * r)))
    (o : OrderOf (2 * r) r Z),
    Disjoint X Z → X ∪ Z = Finset.univ → X.card = r → Z.card = r →
    ∃ e : Finset ℕ → Finset (Fin (2 * r)) → ℤ,
      ∀ L : Finset ℕ, (∀ s ∈ L, 1 ≤ s ∧ s < r) →
        Theta B X Z o L =
            (∏ b ∈ Z \ L.image o.j, varrho B b) *
              ∏ S ∈ Sk (2 * r), (B.G S : ℝ) ^ (e L S) ∧
          (∀ S ∈ Sk (2 * r), e L S ≤ 0) ∧
          (∀ S ∈ Sk (2 * r), e ∅ S = -omega Z S) ∧
          ∀ R : ℝ, 1 ≤ R → (∀ b, varrho B b ≤ R) →
            Theta B X Z o L ≤ R ^ (r - L.card)


/-- The coefficient `c(S)` in the proof of Lemma 4.3. -/
private def sec4a_c {k : ℕ} (T A : Finset (Fin k)) (a : Fin k)
    (S : Finset (Fin k)) : ℝ :=
  (omega T S : ℝ) - (if a ∈ S then 1 else 0)
    - (if S ⊂ A ∧ a ∈ S then 1 else 0)
    + (if S ∩ A = {a} then 1 else 0)

/-- `c(S) ≥ 0` for `|S| ≥ 2`, `A ⊆ T`, `a ∈ A` (proof of Lemma 4.3). -/
private lemma sec4a_c_nonneg {k : ℕ} {T A : Finset (Fin k)} {a : Fin k}
    (hAT : A ⊆ T) (ha : a ∈ A) {S : Finset (Fin k)} (hS : 2 ≤ S.card) :
    0 ≤ sec4a_c T A a S := by
  have haT : a ∈ T := hAT ha
  have hind1 : (if a ∈ S then (1 : ℝ) else 0) ≤ 1 := by
    split_ifs <;> norm_num
  have hind2 : (if S ⊂ A ∧ a ∈ S then (1 : ℝ) else 0) ≤ 1 := by
    split_ifs <;> norm_num
  have hind3 : (0 : ℝ) ≤ (if S ∩ A = {a} then 1 else 0) := by
    split_ifs <;> norm_num
  unfold sec4a_c
  rw [sec4_omega_cast]
  by_cases hne : (S ∩ T).Nonempty
  · rw [ite_eq_left hne]
    by_cases hsub : S ⊆ T
    · rw [ite_eq_left hsub, Finset.inter_eq_left.mpr hsub]
      have hScard : (2 : ℝ) ≤ S.card := by exact_mod_cast hS
      linarith
    · rw [ite_eq_right hsub]
      have hcard1 : (1 : ℝ) ≤ (S ∩ T).card := by
        exact_mod_cast Finset.card_pos.mpr hne
      by_cases haS : a ∈ S
      · have hnotsub : ¬ S ⊂ A := fun h => hsub (h.subset.trans hAT)
        rw [ite_eq_left haS, ite_eq_right (by simp [hnotsub])]
        by_cases hcard2 : 2 ≤ (S ∩ T).card
        · have h2 : (2 : ℝ) ≤ (S ∩ T).card := by exact_mod_cast hcard2
          linarith
        · have hcard_eq : (S ∩ T).card = 1 := by
            have := Finset.card_pos.mpr hne
            omega
          have hSA : S ∩ A = {a} := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_singleton]
            constructor
            · rintro ⟨hxS, hxA⟩
              have hxST : x ∈ S ∩ T := Finset.mem_inter.mpr ⟨hxS, hAT hxA⟩
              have haST : a ∈ S ∩ T := Finset.mem_inter.mpr ⟨haS, haT⟩
              obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcard_eq
              rw [hb] at hxST haST
              simp only [Finset.mem_singleton] at hxST haST
              rw [hxST, haST]
            · intro hx
              subst hx
              exact ⟨haS, ha⟩
          rw [ite_eq_left hSA]
          have h1 : ((S ∩ T).card : ℝ) = 1 := by exact_mod_cast hcard_eq
          linarith
      · have hSAne : S ∩ A ≠ {a} := by
          intro h
          have hmem : a ∈ S ∩ A := by rw [h]; simp
          exact haS (Finset.mem_inter.mp hmem).1
        rw [ite_eq_right haS, ite_eq_right (by simp [haS]), ite_eq_right hSAne]
        linarith
  · rw [ite_eq_right hne]
    have haS : a ∉ S := fun h => hne ⟨a, Finset.mem_inter.mpr ⟨h, haT⟩⟩
    have hSAne : S ∩ A ≠ {a} := by
      intro h
      have hmem : a ∈ S ∩ A := by rw [h]; simp
      exact haS (Finset.mem_inter.mp hmem).1
    rw [ite_eq_right haS, ite_eq_right (by simp [haS]), ite_eq_right hSAne]
    norm_num

/-- Lemma 4.2: if `A ∩ B = {a}` with `|A|, |B| ≥ 2`, then `ℓ(A, a) + ℓ(B, a) ≤ 0`
(for `γ_S ≥ 0`, `S ∈ 𝒮_k`, as assumed throughout §4.1). -/
theorem lem_exchange {k : ℕ} {gamma : Finset (Fin k) → ℝ}
    (hgamma : ∀ S ∈ Sk k, 0 ≤ gamma S)
    {A B : Finset (Fin k)} {a : Fin k} (hAB : A ∩ B = {a})
    (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) : ell gamma A a + ell gamma B a ≤ 0 := by
  have _unused : 2 ≤ A.card ∧ 2 ≤ B.card := ⟨hA, hB⟩
  have haAB : a ∈ A ∩ B := by rw [hAB]; simp
  have haA : a ∈ A := (Finset.mem_inter.mp haAB).1
  have haB : a ∈ B := (Finset.mem_inter.mp haAB).2
  -- The positive part of `ell A a` is contained in the negative part of
  -- `ell B a`, and vice versa.
  have hsub1 : (Sk k).filter (fun J => J ⊂ A ∧ a ∈ J)
      ⊆ (Sk k).filter (fun S => S ∩ B = {a}) := by
    intro J hJ
    rw [Finset.mem_filter] at hJ ⊢
    refine ⟨hJ.1, ?_⟩
    ext x
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hxJ, hxB⟩
      have hxA : x ∈ A := hJ.2.1.subset hxJ
      have hxAB : x ∈ A ∩ B := Finset.mem_inter.mpr ⟨hxA, hxB⟩
      rw [hAB] at hxAB
      exact Finset.mem_singleton.mp hxAB
    · intro hx
      subst hx
      exact ⟨hJ.2.2, haB⟩
  have hsub2 : (Sk k).filter (fun J => J ⊂ B ∧ a ∈ J)
      ⊆ (Sk k).filter (fun S => S ∩ A = {a}) := by
    intro J hJ
    rw [Finset.mem_filter] at hJ ⊢
    refine ⟨hJ.1, ?_⟩
    ext x
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hxJ, hxA⟩
      have hxB : x ∈ B := hJ.2.1.subset hxJ
      have hxAB : x ∈ A ∩ B := Finset.mem_inter.mpr ⟨hxA, hxB⟩
      rw [hAB] at hxAB
      exact Finset.mem_singleton.mp hxAB
    · intro hx
      subst hx
      exact ⟨hJ.2.2, haA⟩
  have hle1 : ∑ J ∈ (Sk k).filter (fun J => J ⊂ A ∧ a ∈ J), gamma J
      ≤ ∑ S ∈ (Sk k).filter (fun S => S ∩ B = {a}), gamma S :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub1
      (fun S hS _ => hgamma S (Finset.mem_filter.mp hS).1)
  have hle2 : ∑ J ∈ (Sk k).filter (fun J => J ⊂ B ∧ a ∈ J), gamma J
      ≤ ∑ S ∈ (Sk k).filter (fun S => S ∩ A = {a}), gamma S :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub2
      (fun S hS _ => hgamma S (Finset.mem_filter.mp hS).1)
  rw [sec4_ell_eq, sec4_ell_eq]
  linarith

/-- Lemma 4.3.  Hypotheses (4.1): `γ_S ≥ 0`, `β_b ≤ Λ`, `β_b ≤ κ_b`. -/
theorem lem_one {r : ℕ} {gamma : Finset (Fin (2 * r)) → ℝ}
    {beta : Fin (2 * r) → ℝ} {Lambda : ℝ}
    (hgamma : ∀ S ∈ Sk (2 * r), 0 ≤ gamma S)
    (hbetaL : ∀ b, beta b ≤ Lambda) (hbetak : ∀ b, beta b ≤ kappa gamma b)
    {T A : Finset (Fin (2 * r))} (hT : T.card = r) (hAT : A ⊆ T)
    (hA : 2 ≤ A.card) {a : Fin (2 * r)} (ha : a ∈ A) :
    Delta beta gamma T + ell gamma A a ≤ (r - 1 : ℝ) * Lambda := by
  have haT : a ∈ T := hAT ha
  have hr2 : 2 ≤ r := by
    have h := Finset.card_le_card hAT
    omega
  -- `β_b ≤ Λ` off `a`, and `β_a ≤ κ_a`.
  have herase : ∑ b ∈ T.erase a, beta b ≤ (r - 1 : ℝ) * Lambda := by
    calc ∑ b ∈ T.erase a, beta b ≤ ∑ _b ∈ T.erase a, Lambda :=
          Finset.sum_le_sum (fun b _ => hbetaL b)
      _ = (r - 1 : ℝ) * Lambda := by
          rw [Finset.sum_const, Finset.card_erase_of_mem haT, hT,
            nsmul_eq_mul]
          congr 1
          rw [Nat.cast_sub (by omega : 1 ≤ r)]
          simp
  have hbeta_sum : ∑ b ∈ T, beta b
      ≤ (r - 1 : ℝ) * Lambda + kappa gamma a := by
    have hsplit : ∑ b ∈ T, beta b
        = (∑ b ∈ T.erase a, beta b) + beta a :=
      (Finset.sum_erase_add T beta haT).symm
    rw [hsplit]
    have := hbetak a
    linarith
  -- The coefficient sum is `-∑ c(S) γ_S ≤ 0`.
  have hcoeff : ∑ S ∈ Sk (2 * r), (-sec4a_c T A a S) * gamma S
      = kappa gamma a - ∑ S ∈ Sk (2 * r), (omega T S : ℝ) * gamma S
        + (∑ J ∈ (Sk (2 * r)).filter (fun J => J ⊂ A ∧ a ∈ J), gamma J)
        - ∑ S ∈ (Sk (2 * r)).filter (fun S => S ∩ A = {a}), gamma S := by
    unfold kappa
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro S _
    unfold sec4a_c
    split_ifs <;> ring
  have hnonpos : ∑ S ∈ Sk (2 * r), (-sec4a_c T A a S) * gamma S ≤ 0 := by
    apply Finset.sum_nonpos
    intro S hS
    have hScard : 2 ≤ S.card := by
      have h := Finset.mem_filter.mp hS
      exact h.2
    exact mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sec4a_c_nonneg hAT ha hScard)) (hgamma S hS)
  have hident : Delta beta gamma T + ell gamma A a
      = (∑ b ∈ T, beta b) - kappa gamma a
        + ∑ S ∈ Sk (2 * r), (-sec4a_c T A a S) * gamma S := by
    unfold Delta
    rw [sec4_ell_eq]
    linarith [hcoeff]
  rw [hident]
  linarith

/-- A set `A` with `2 ≤ |A| ≤ r` containing no core is peelable
(§4.3, before Lemma 4.4), by strong induction on `|A|`. -/
private lemma sec4a_peelable_of_core_free {r : ℕ}
    {gamma : Finset (Fin (2 * r)) → ℝ} :
    ∀ n : ℕ, ∀ A : Finset (Fin (2 * r)), A.card = n →
      2 ≤ A.card → A.card ≤ r →
      (∀ W : Finset (Fin (2 * r)), W ⊆ A → ¬ Core gamma r W) →
      Peelable gamma A := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A hcard h2 hrA hcf
    by_cases hA2 : A.card = 2
    · exact Peelable.two hA2
    · have h3 : 3 ≤ A.card := by omega
      -- `A` is not a core, so some `a ∈ A` has `ell gamma A a ≤ 0`.
      have hnotcore : ¬ Core gamma r A := hcf A (Finset.Subset.refl A)
      have hex : ∃ a ∈ A, ell gamma A a ≤ 0 := by
        by_contra hcon
        push Not at hcon
        exact hnotcore ⟨h3, hrA, hcon⟩
      obtain ⟨a, ha, hell⟩ := hex
      have herase_card : (A.erase a).card = A.card - 1 :=
        Finset.card_erase_of_mem ha
      have hlt : (A.erase a).card < n := by omega
      have hrec : Peelable gamma (A.erase a) :=
        ih _ hlt _ rfl (by omega) (by omega)
          (fun W hW => hcf W (hW.trans (Finset.erase_subset a A)))
      exact Peelable.step h3 ha hell
        (by rwa [Finset.sdiff_singleton_eq_erase])

/-- Lemma 4.4: Proposition 4.1 follows from `(C_r)`. -/
theorem lem_reduction {r : ℕ} (hr : 3 ≤ r) (hCr : CrStatement r)
    {gamma : Finset (Fin (2 * r)) → ℝ} {beta : Fin (2 * r) → ℝ} {Lambda : ℝ}
    (hHyp : ChoiceHyp gamma Lambda beta) :
    sec4_ChoiceConclusion r gamma beta Lambda := by
  classical
  obtain ⟨hgamma, hLambda, hbeta⟩ := hHyp
  have _unused := hLambda
  have hbetaL : ∀ b, beta b ≤ Lambda := fun b => (hbeta b).1
  have hbetak : ∀ b, beta b ≤ kappa gamma b := fun b => (hbeta b).2
  by_contra hfail
  unfold sec4_ChoiceConclusion at hfail
  push Not at hfail
  -- `hfail T hT hpeel : (r-1)Λ < Δ_{Tᶜ}` for peelable `r`-sets `T`.
  have hcard_compl : ∀ T : Finset (Fin (2 * r)), T.card = r → Tᶜ.card = r := by
    intro T hT
    rw [Finset.card_compl, Fintype.card_fin, hT]
    omega
  -- A large `r`-set contains no core (by Lemma 4.3, `lem_one`).
  have hlarge_corefree : ∀ T : Finset (Fin (2 * r)), T.card = r →
      (r - 1 : ℝ) * Lambda < Delta beta gamma T →
      ∀ W : Finset (Fin (2 * r)), W ⊆ T → ¬ Core gamma r W := by
    intro T hT hlarge W hWT hcore
    obtain ⟨h3, _hWr, hpos⟩ := hcore
    obtain ⟨b, hb⟩ : W.Nonempty := Finset.card_pos.mp (by omega)
    have hone := lem_one hgamma hbetaL hbetak hT hWT (by omega) hb
    have hbpos := hpos b hb
    linarith
  have hpeel : ∀ T : Finset (Fin (2 * r)), T.card = r →
      (∀ W : Finset (Fin (2 * r)), W ⊆ T → ¬ Core gamma r W) →
      Peelable gamma T := by
    intro T hT hcf
    exact sec4a_peelable_of_core_free T.card T rfl (by omega) (by omega) hcf
  -- Core-free `r`-sets have core-free complements, and are large.
  have hcf_compl : ∀ T : Finset (Fin (2 * r)), T.card = r →
      (∀ W : Finset (Fin (2 * r)), W ⊆ T → ¬ Core gamma r W) →
      ∀ W : Finset (Fin (2 * r)), W ⊆ Tᶜ → ¬ Core gamma r W := by
    intro T hT hcf
    have hlargeTc : (r - 1 : ℝ) * Lambda < Delta beta gamma Tᶜ :=
      hfail T hT (hpeel T hT hcf)
    exact hlarge_corefree Tᶜ (hcard_compl T hT) hlargeTc
  have hlarge_of_cf : ∀ T : Finset (Fin (2 * r)), T.card = r →
      (∀ W : Finset (Fin (2 * r)), W ⊆ T → ¬ Core gamma r W) →
      (r - 1 : ℝ) * Lambda < Delta beta gamma T := by
    intro T hT hcf
    have hcfc := hcf_compl T hT hcf
    have h := hfail Tᶜ (hcard_compl T hT) (hpeel Tᶜ (hcard_compl T hT) hcfc)
    rwa [compl_compl] at h
  -- The family `𝒦` of cores satisfies the hypotheses of `(C_r)`.
  set K : Finset (Finset (Fin (2 * r))) :=
    Finset.univ.filter (fun W => Core gamma r W) with hK
  have hKmem : ∀ W : Finset (Fin (2 * r)), W ∈ K ↔ Core gamma r W := by
    intro W
    simp [hK]
  obtain ⟨hLne, hOmega⟩ := hCr K
    (by
      intro W hW
      have hcore := (hKmem W).mp hW
      exact ⟨hcore.1, hcore.2.1⟩)
    (by
      intro W hW F hF hcard
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
      have hWc := (hKmem W).mp hW
      have hFc := (hKmem F).mp hF
      have haWF : a ∈ W ∩ F := by rw [ha]; simp
      have haW : a ∈ W := (Finset.mem_inter.mp haWF).1
      have haF : a ∈ F := (Finset.mem_inter.mp haWF).2
      have hW3 := hWc.1
      have hF3 := hFc.1
      have hex := lem_exchange hgamma ha (by omega) (by omega)
      have h1 := hWc.2.2 a haW
      have h2 := hFc.2.2 a haF
      linarith)
    (by
      intro T hT
      constructor
      · rintro ⟨W, hW, hWT⟩
        by_contra hcon
        push Not at hcon
        have hcfTc : ∀ W' : Finset (Fin (2 * r)), W' ⊆ Tᶜ →
            ¬ Core gamma r W' :=
          fun W' hW' hcore => hcon W' ((hKmem W').mpr hcore) hW'
        have hcfT := hcf_compl Tᶜ (hcard_compl T hT) hcfTc
        rw [compl_compl] at hcfT
        exact hcfT W hWT ((hKmem W).mp hW)
      · rintro ⟨W, hW, hWTc⟩
        by_contra hcon
        push Not at hcon
        have hcfT : ∀ W' : Finset (Fin (2 * r)), W' ⊆ T →
            ¬ Core gamma r W' :=
          fun W' hW' hcore => hcon W' ((hKmem W').mpr hcore) hW'
        exact hcf_compl T hT hcfT W hWTc ((hKmem W).mp hW))
  change (sec4_Lfamily r K).Nonempty at hLne
  change ∀ S ∈ Sk (2 * r),
      (S.card : ℝ) * (sec4_Lfamily r K).card / (2 * r) ≤
        ∑ T ∈ sec4_Lfamily r K, (omega T S : ℝ) at hOmega
  set L : Finset (Finset (Fin (2 * r))) := sec4_Lfamily r K with hLdef
  have hLmem : ∀ T : Finset (Fin (2 * r)), T ∈ L ↔ T.card = r ∧
      ∀ W : Finset (Fin (2 * r)), W ⊆ T → ¬ Core gamma r W := by
    intro T
    constructor
    · intro hT
      rw [hLdef] at hT
      unfold sec4_Lfamily at hT
      rw [Finset.mem_filter] at hT
      refine ⟨hT.2.1, ?_⟩
      intro W hWT hcore
      exact hT.2.2 W ((hKmem W).mpr hcore) hWT
    · rintro ⟨hcard, hcf⟩
      rw [hLdef]
      unfold sec4_Lfamily
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ T), hcard, ?_⟩
      intro W hW hWT
      exact hcf W hWT ((hKmem W).mp hW)
  have hLcompl : ∀ T ∈ L, Tᶜ ∈ L := by
    intro T hT
    rw [hLmem] at hT ⊢
    exact ⟨hcard_compl T hT.1, hcf_compl T hT.1 hT.2⟩
  have hLlarge : ∀ T ∈ L, (r - 1 : ℝ) * Lambda < Delta beta gamma T := by
    intro T hT
    exact hlarge_of_cf T ((hLmem T).mp hT).1 ((hLmem T).mp hT).2
  -- Every point lies in exactly `|ℒ|/2` members of `ℒ`,
  -- by the complement involution.
  have hcount : ∀ b : Fin (2 * r),
      ((L.filter (fun T => b ∈ T)).card : ℝ) = (L.card : ℝ) / 2 := by
    intro b
    have hbij : (L.filter (fun T => b ∉ T)).card
        = (L.filter (fun T => b ∈ T)).card := by
      apply Finset.card_nbij' (fun T => Tᶜ) (fun T => Tᶜ)
      · intro T hT
        simp only [Finset.mem_coe, Finset.mem_filter] at hT ⊢
        refine ⟨hLcompl T hT.1, ?_⟩
        rw [Finset.mem_compl]
        exact hT.2
      · intro T hT
        simp only [Finset.mem_coe, Finset.mem_filter] at hT ⊢
        refine ⟨hLcompl T hT.1, ?_⟩
        simp [Finset.mem_compl, hT.2]
      · intro T _
        exact compl_compl T
      · intro T _
        exact compl_compl T
    have hsum := Finset.card_filter_add_card_filter_not (s := L) (p := fun T => b ∈ T)
    have htwo : 2 * (L.filter (fun T => b ∈ T)).card = L.card := by omega
    have hcast : (2 : ℝ) * ((L.filter (fun T => b ∈ T)).card : ℝ)
        = (L.card : ℝ) := by exact_mod_cast htwo
    linarith
  -- Averaging `Δ_T` over `T ∈ ℒ`.
  have hsum_beta : ∑ T ∈ L, ∑ b ∈ T, beta b
      = ((L.card : ℝ) / 2) * ∑ b, beta b := by
    calc ∑ T ∈ L, ∑ b ∈ T, beta b
        = ∑ T ∈ L, ∑ b, (if b ∈ T then beta b else 0) := by
          apply Finset.sum_congr rfl
          intro T _
          rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ b, ∑ T ∈ L, (if b ∈ T then beta b else 0) := Finset.sum_comm
      _ = ∑ b, ((L.card : ℝ) / 2) * beta b := by
          apply Finset.sum_congr rfl
          intro b _
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcount b]
      _ = ((L.card : ℝ) / 2) * ∑ b, beta b := by
          rw [Finset.mul_sum]
  have hsum_omega : ∑ T ∈ L, ∑ S ∈ Sk (2 * r), (omega T S : ℝ) * gamma S
      = ∑ S ∈ Sk (2 * r), (∑ T ∈ L, (omega T S : ℝ)) * gamma S := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro S _
    rw [Finset.sum_mul]
  have hsumDelta : ∑ T ∈ L, Delta beta gamma T
      = ((L.card : ℝ) / 2) * ∑ b, beta b
        - ∑ S ∈ Sk (2 * r), (∑ T ∈ L, (omega T S : ℝ)) * gamma S := by
    unfold Delta
    rw [Finset.sum_sub_distrib, hsum_beta, hsum_omega]
  have hsum_kappa : ∑ b, kappa gamma b
      = ∑ S ∈ Sk (2 * r), (S.card : ℝ) * gamma S := by
    calc ∑ b, kappa gamma b
        = ∑ b, ∑ S ∈ Sk (2 * r), (if b ∈ S then gamma S else 0) := by
          apply Finset.sum_congr rfl
          intro b _
          unfold kappa
          rw [Finset.sum_filter]
      _ = ∑ S ∈ Sk (2 * r), ∑ b, (if b ∈ S then gamma S else 0) :=
          Finset.sum_comm
      _ = ∑ S ∈ Sk (2 * r), (S.card : ℝ) * gamma S := by
          apply Finset.sum_congr rfl
          intro S _
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
            nsmul_eq_mul]
  -- With `μ = |ℒ|/(2r) ≤ |ℒ|/2`.
  set mu : ℝ := (L.card : ℝ) / (2 * r) with hmu
  have hlpos : (0 : ℝ) < (L.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hLne
  have hrR : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hmu_nonneg : 0 ≤ mu := by
    rw [hmu]
    positivity
  have hmu_mul : mu * (2 * r) = (L.card : ℝ) := by
    rw [hmu]
    exact div_mul_cancel₀ _ (by positivity)
  have hmu_le : mu ≤ (L.card : ℝ) / 2 := by
    have h1 : mu * 1 ≤ mu * r :=
      mul_le_mul_of_nonneg_left (by linarith) hmu_nonneg
    linarith
  have hbeta_le_L : ∑ b, beta b ≤ 2 * r * Lambda := by
    calc ∑ b, beta b ≤ ∑ _b : Fin (2 * r), Lambda :=
          Finset.sum_le_sum (fun b _ => hbetaL b)
      _ = 2 * r * Lambda := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast
          ring
  have hbeta_le_k : ∑ b, beta b ≤ ∑ b, kappa gamma b :=
    Finset.sum_le_sum (fun b _ => hbetak b)
  have hmain_le : ((L.card : ℝ) / 2) * ∑ b, beta b
      ≤ (L.card : ℝ) * ((r : ℝ) - 1) * Lambda
        + mu * ∑ S ∈ Sk (2 * r), (S.card : ℝ) * gamma S := by
    have hcoeff_nonneg : 0 ≤ (L.card : ℝ) / 2 - mu := by linarith
    have step1 : ((L.card : ℝ) / 2 - mu) * ∑ b, beta b
        ≤ ((L.card : ℝ) / 2 - mu) * (2 * r * Lambda) :=
      mul_le_mul_of_nonneg_left hbeta_le_L hcoeff_nonneg
    have step2 : mu * ∑ b, beta b ≤ mu * ∑ b, kappa gamma b :=
      mul_le_mul_of_nonneg_left hbeta_le_k hmu_nonneg
    rw [hsum_kappa] at step2
    have heq : ((L.card : ℝ) / 2 - mu) * (2 * r * Lambda)
        = (L.card : ℝ) * ((r : ℝ) - 1) * Lambda := by
      linear_combination (-Lambda) * hmu_mul
    have hsplit : ((L.card : ℝ) / 2) * ∑ b, beta b
        = ((L.card : ℝ) / 2 - mu) * ∑ b, beta b + mu * ∑ b, beta b := by
      ring
    rw [hsplit]
    linarith
  -- The `Ω(S)` bound from `(C_r)` makes the remaining sum nonpositive.
  have homega_nonpos : ∑ S ∈ Sk (2 * r),
      (mu * (S.card : ℝ) - ∑ T ∈ L, (omega T S : ℝ)) * gamma S ≤ 0 := by
    apply Finset.sum_nonpos
    intro S hS
    apply mul_nonpos_of_nonpos_of_nonneg _ (hgamma S hS)
    have h := hOmega S hS
    have heq : mu * (S.card : ℝ) = (S.card : ℝ) * (L.card : ℝ) / (2 * r) := by
      rw [hmu]
      ring
    rw [heq]
    linarith
  have hmu_sum : mu * ∑ S ∈ Sk (2 * r), (S.card : ℝ) * gamma S
      = ∑ S ∈ Sk (2 * r), (mu * (S.card : ℝ)) * gamma S := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    ring
  have hcombine : ∑ S ∈ Sk (2 * r), (mu * (S.card : ℝ)) * gamma S
        - ∑ S ∈ Sk (2 * r), (∑ T ∈ L, (omega T S : ℝ)) * gamma S
      = ∑ S ∈ Sk (2 * r),
          (mu * (S.card : ℝ) - ∑ T ∈ L, (omega T S : ℝ)) * gamma S := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro S _
    ring
  -- But every member of the nonempty `ℒ` is large: contradiction.
  have hlower : (L.card : ℝ) * ((r - 1 : ℝ) * Lambda)
      < ∑ T ∈ L, Delta beta gamma T := by
    have h := Finset.sum_lt_sum_of_nonempty hLne (fun T hT => hLlarge T hT)
    rwa [Finset.sum_const, nsmul_eq_mul] at h
  linarith [hsumDelta, hmain_le, homega_nonpos, hmu_sum, hcombine, hlower]

/-! ## Proof of Proposition 4.5: the three steps -/

section Sec4b

variable {r : ℕ} {K : Finset (Finset (Fin (2 * r)))}

private theorem sec4b_mem_L {T : Finset (Fin (2 * r))} :
    T ∈ sec4_Lfamily r K ↔ T.card = r ∧ ∀ W ∈ K, ¬ W ⊆ T := by
  simp [sec4_Lfamily]

private theorem sec4b_card_compl_of {T : Finset (Fin (2 * r))} (hT : T.card = r) :
    Tᶜ.card = r := by
  rw [card_compl, Fintype.card_fin, hT]
  omega

private theorem sec4b_compl_mem_L
    (hKcompl : ∀ T : Finset (Fin (2 * r)), T.card = r →
      ((∃ W ∈ K, W ⊆ T) ↔ ∃ W ∈ K, W ⊆ Tᶜ))
    {T : Finset (Fin (2 * r))} (hT : T ∈ sec4_Lfamily r K) : Tᶜ ∈ sec4_Lfamily r K := by
  obtain ⟨hcard, hno⟩ := sec4b_mem_L.mp hT
  refine sec4b_mem_L.mpr ⟨sec4b_card_compl_of hcard, ?_⟩
  intro W hW hsub
  obtain ⟨W', hW', hsub'⟩ :=
    (hKcompl Tᶜ (sec4b_card_compl_of hcard)).mp ⟨W, hW, hsub⟩
  rw [compl_compl] at hsub'
  exact hno W' hW' hsub'

private theorem sec4b_exists_mem_subset_of_not_mem {T : Finset (Fin (2 * r))}
    (hcard : T.card = r) (hT : T ∉ sec4_Lfamily r K) : ∃ W ∈ K, W ⊆ T := by
  by_contra hcon
  exact hT (sec4b_mem_L.mpr ⟨hcard, fun W hW hsub => hcon ⟨W, hW, hsub⟩⟩)

/-- Lovász recolouring (proof of Proposition 4.5, first step): `ℒ ≠ ∅`. -/
private theorem sec4b_L_nonempty (_hr : 3 ≤ r)
    (hKsize : ∀ W ∈ K, 3 ≤ W.card ∧ W.card ≤ r)
    (hKinter : ∀ W ∈ K, ∀ F ∈ K, (W ∩ F).card ≠ 1) :
    (sec4_Lfamily r K).Nonempty := by
  classical
  set mono : (Fin (2 * r) → Bool) → Finset (Finset (Fin (2 * r))) :=
    fun c => K.filter (fun W => ∃ col, ∀ x ∈ W, c x = col) with hmono
  obtain ⟨c, -, hcmin⟩ := Finset.exists_min_image Finset.univ
    (fun c => (mono c).card) ⟨fun _ => true, Finset.mem_univ _⟩
  have hmono_empty : mono c = ∅ := by
    by_contra hne
    obtain ⟨E, hE⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hE' := hE
    simp only [hmono, Finset.mem_filter] at hE'
    obtain ⟨hEK, col, hcol⟩ := hE'
    obtain ⟨v, hvE⟩ : E.Nonempty :=
      Finset.card_pos.mp (by have h := (hKsize E hEK).1; omega)
    set c' := Function.update c v (!c v) with hc'
    have hss : mono c' ⊂ mono c := by
      rw [Finset.ssubset_iff_subset_ne]
      constructor
      · intro F hF
        have hF' := hF
        simp only [hmono, Finset.mem_filter] at hF'
        obtain ⟨hFK, col', hcol'⟩ := hF'
        simp only [hmono, Finset.mem_filter]
        refine ⟨hFK, col', fun x hxF => ?_⟩
        by_cases hx : x = v
        · subst hx
          by_contra hne2
          obtain ⟨w, hw, hwv⟩ : ∃ w ∈ F ∩ E, w ≠ x := by
            by_contra hcon
            push_neg at hcon
            have hFE : F ∩ E = {x} := Finset.eq_singleton_iff_unique_mem.mpr
              ⟨Finset.mem_inter.mpr ⟨hxF, hvE⟩, fun w hw => hcon w hw⟩
            have h := hKinter F hFK E hEK
            rw [hFE] at h
            simp at h
          obtain ⟨hwF, hwE⟩ := Finset.mem_inter.mp hw
          have hc'w : c' w = col' := hcol' w hwF
          rw [hc', Function.update_of_ne hwv] at hc'w
          have hc'v : c' x = col' := hcol' x hxF
          rw [hc', Function.update_self] at hc'v
          rw [hcol w hwE] at hc'w
          rw [← hc'w, ← hcol x hvE] at hc'v
          simp at hc'v
        · have h1 : c' x = c x := by rw [hc']; exact Function.update_of_ne hx _ _
          rw [← h1]
          exact hcol' x hxF
      · intro heq
        have hE'' := hE
        rw [← heq] at hE''
        simp only [hmono, Finset.mem_filter] at hE''
        obtain ⟨-, col', hcol'⟩ := hE''
        obtain ⟨w, hwE, hwv⟩ : ∃ w ∈ E, w ≠ v := by
          by_contra hcon
          push_neg at hcon
          have hsub : E ⊆ {v} := fun y hy => Finset.mem_singleton.mpr (hcon y hy)
          have h := Finset.card_le_card hsub
          simp at h
          have h3 := (hKsize E hEK).1
          omega
        have h1 : c' v = col' := hcol' v hvE
        rw [hc', Function.update_self] at h1
        have h2 : c' w = col' := hcol' w hwE
        rw [hc', Function.update_of_ne hwv] at h2
        rw [hcol w hwE, ← hcol v hvE] at h2
        rw [← h2] at h1
        simp at h1
    have hlt := Finset.card_lt_card hss
    have hle := hcmin c' (Finset.mem_univ c')
    omega
  have hsum : (Finset.univ.filter fun x => c x = true).card +
      (Finset.univ.filter fun x => c x = false).card = 2 * r := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun x => c x = true)
    have hfilter : Finset.univ.filter (fun x => ¬ c x = true) =
        Finset.univ.filter (fun x => c x = false) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases c x <;> simp
    rw [hfilter] at h
    simpa using h
  obtain ⟨col, hcolcard⟩ : ∃ col, r ≤ (Finset.univ.filter fun x => c x = col).card := by
    by_cases h : r ≤ (Finset.univ.filter fun x => c x = true).card
    · exact ⟨true, h⟩
    · exact ⟨false, by omega⟩
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcolcard
  refine ⟨T, sec4b_mem_L.mpr ⟨hTcard, ?_⟩⟩
  intro W hWK hWT
  have hWmono : W ∈ mono c := by
    simp only [hmono, Finset.mem_filter]
    refine ⟨hWK, col, fun x hxW => ?_⟩
    have hxT := hTsub (hWT hxW)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxT
    exact hxT
  rw [hmono_empty] at hWmono
  simp at hWmono

/-- Bound for a pair of complementary sets, `|S| ≥ 3` (proof of Proposition 4.5, second step). -/
private theorem sec4b_omega_pair_compl (hr : 3 ≤ r)
    {S T : Finset (Fin (2 * r))} (hS : 3 ≤ S.card) :
    (S.card : ℝ) / r ≤ (omega T S : ℝ) + (omega Tᶜ S : ℝ) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hcard_inter_compl : (S ∩ Tᶜ).card = S.card - (S ∩ T).card := by
    have h := Finset.card_sdiff_add_card_inter S T
    have hsdiff : S \ T = S ∩ Tᶜ := by
      ext x
      simp [Finset.mem_compl, and_comm]
    rw [hsdiff] at h
    omega
  set x := (S ∩ T).card with hxdef
  set s := S.card with hsdef
  have hxle : x ≤ s := Finset.card_le_card Finset.inter_subset_left
  have hdiv : (s : ℝ) / r ≤ s :=
    div_le_self (by positivity) (by exact_mod_cast (by omega : 1 ≤ r))
  by_cases hx0 : x = 0
  · have hinter : S ∩ T = ∅ := Finset.card_eq_zero.mp hx0
    have hsub : S ⊆ Tᶜ := by
      intro y hy
      rw [Finset.mem_compl]
      intro hyT
      have hy' : y ∈ S ∩ T := Finset.mem_inter.mpr ⟨hy, hyT⟩
      rw [hinter] at hy'
      simp at hy'
    have hinter2 : S ∩ Tᶜ = S := Finset.inter_eq_left.mpr hsub
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have homega1 : (omega T S : ℝ) = 0 := by
      rw [sec4_omega_cast]; simp [hinter]
    have homega2 : (omega Tᶜ S : ℝ) = s := by
      have hne : (S ∩ Tᶜ).Nonempty := by rw [hinter2]; exact hSne
      rw [sec4_omega_cast, if_pos hne, hinter2, if_pos hsub]
      push_cast
      ring
    rw [homega1, homega2, zero_add]
    exact hdiv
  by_cases hxs : x = s
  · have hinter : S ∩ T = S :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (le_of_eq hxs.symm)
    have hsub : S ⊆ T := by
      intro y hy
      rw [← hinter] at hy
      exact (Finset.mem_inter.mp hy).2
    have hinter2 : S ∩ Tᶜ = ∅ := by
      ext y
      constructor
      · intro hy
        obtain ⟨hyS, hyTc⟩ := Finset.mem_inter.mp hy
        exact ((Finset.mem_compl.mp hyTc) (hsub hyS)).elim
      · intro hy
        simp at hy
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have homega1 : (omega T S : ℝ) = s := by
      have hne : (S ∩ T).Nonempty := by rw [hinter]; exact hSne
      rw [sec4_omega_cast, if_pos hne, hinter, if_pos hsub]
      push_cast
      ring
    have homega2 : (omega Tᶜ S : ℝ) = 0 := by
      rw [sec4_omega_cast]; simp [hinter2]
    rw [homega1, homega2, add_zero]
    exact hdiv
  · have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
    have hxlt : x < s := lt_of_le_of_ne hxle hxs
    have hne1 : (S ∩ T).Nonempty := Finset.card_pos.mp hxpos
    have hne2 : (S ∩ Tᶜ).Nonempty := Finset.card_pos.mp (by
      rw [hcard_inter_compl]; omega)
    have hnsub1 : ¬ S ⊆ T := by
      intro hsub
      have h : S ∩ T = S := Finset.inter_eq_left.mpr hsub
      exact hxs (by rw [hxdef, h])
    have hnsub2 : ¬ S ⊆ Tᶜ := by
      intro hsub
      have h : S ∩ Tᶜ = S := Finset.inter_eq_left.mpr hsub
      have hcard := congrArg Finset.card h
      rw [hcard_inter_compl] at hcard
      omega
    have homega : (omega T S : ℝ) + (omega Tᶜ S : ℝ) = (s : ℝ) - 2 := by
      rw [sec4_omega_cast, sec4_omega_cast, if_pos hne1, if_pos hne2,
        if_neg hnsub1, if_neg hnsub2]
      rw [hcard_inter_compl, Nat.cast_sub hxle]
      push_cast
      ring
    rw [homega, div_le_iff₀ hr0]
    have hs3 : (3 : ℝ) ≤ s := by exact_mod_cast hS
    have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith [mul_le_mul_of_nonneg_right hs3 (show (0 : ℝ) ≤ r - 1 by linarith)]

/-- `omega T {a,b} = 2[a,b ∈ T]` (proof of Proposition 4.5, third step). -/
private theorem sec4b_omega_pair_set {a b : Fin (2 * r)} (hab : a ≠ b)
    (T : Finset (Fin (2 * r))) :
    (omega T {a, b} : ℝ) = if a ∈ T ∧ b ∈ T then 2 else 0 := by
  by_cases ha : a ∈ T <;> by_cases hb : b ∈ T <;>
    simp [sec4_omega_cast, ha, hb, hab, Finset.insert_subset_iff]

/-- Partition of a family by membership of `a` and `b`. -/
private theorem sec4b_card_partition (L : Finset (Finset (Fin (2 * r))))
    (a b : Fin (2 * r)) :
    L.card = (L.filter fun T => a ∈ T ∧ b ∈ T).card +
      (L.filter fun T => a ∈ T ∧ ¬ b ∈ T).card +
      (L.filter fun T => ¬ a ∈ T ∧ b ∈ T).card +
      (L.filter fun T => ¬ a ∈ T ∧ ¬ b ∈ T).card := by
  classical
  have h1 := Finset.card_filter_add_card_filter_not (s := L) (fun T => a ∈ T)
  have h2 := Finset.card_filter_add_card_filter_not
    (s := L.filter fun T => a ∈ T) (fun T => b ∈ T)
  have h3 := Finset.card_filter_add_card_filter_not
    (s := L.filter fun T => ¬ a ∈ T) (fun T => b ∈ T)
  simp only [Finset.filter_filter] at h2 h3
  omega

/-- Complementation gives a bijection between two filtered subfamilies. -/
private theorem sec4b_card_filter_compl {L : Finset (Finset (Fin (2 * r)))}
    (hcomplL : ∀ T ∈ L, Tᶜ ∈ L)
    {p q : Finset (Fin (2 * r)) → Prop} [DecidablePred p] [DecidablePred q]
    (hpq : ∀ T ∈ L, p T ↔ q Tᶜ) :
    (L.filter p).card = (L.filter q).card := by
  classical
  apply Finset.card_bij (fun T _ => Tᶜ)
  · intro T hT
    obtain ⟨hTL, hpT⟩ := Finset.mem_filter.mp hT
    exact Finset.mem_filter.mpr ⟨hcomplL T hTL, (hpq T hTL).mp hpT⟩
  · intro T₁ _ T₂ _ h
    exact compl_injective h
  · intro T hT
    obtain ⟨hTL, hqT⟩ := Finset.mem_filter.mp hT
    refine ⟨Tᶜ, Finset.mem_filter.mpr ⟨hcomplL T hTL, ?_⟩, compl_compl T⟩
    have h := (hpq Tᶜ (hcomplL T hTL)).mpr
    rw [compl_compl] at h
    exact h hqT

/-- The case `|S| ≥ 3` of `(C_r)` (proof of Proposition 4.5, second step). -/
private theorem sec4b_large_case (hr : 3 ≤ r)
    (hKcompl : ∀ T : Finset (Fin (2 * r)), T.card = r →
      ((∃ W ∈ K, W ⊆ T) ↔ ∃ W ∈ K, W ⊆ Tᶜ))
    {S : Finset (Fin (2 * r))} (hS : 3 ≤ S.card) :
    (S.card : ℝ) * (sec4_Lfamily r K).card / (2 * r) ≤
      ∑ T ∈ sec4_Lfamily r K, (omega T S : ℝ) := by
  have hcompl_sum : ∑ T ∈ sec4_Lfamily r K, (omega Tᶜ S : ℝ) =
      ∑ T ∈ sec4_Lfamily r K, (omega T S : ℝ) := by
    apply Finset.sum_bij (fun T _ => Tᶜ)
    · intro T hT
      exact sec4b_compl_mem_L hKcompl hT
    · intro T₁ _ T₂ _ h
      exact compl_injective h
    · intro T hT
      exact ⟨Tᶜ, sec4b_compl_mem_L hKcompl hT, compl_compl T⟩
    · intro T _
      rfl
  have hpair : ∑ T ∈ sec4_Lfamily r K, (S.card : ℝ) / r ≤
      ∑ T ∈ sec4_Lfamily r K, ((omega T S : ℝ) + (omega Tᶜ S : ℝ)) :=
    Finset.sum_le_sum fun T _ => sec4b_omega_pair_compl hr hS
  rw [Finset.sum_add_distrib, hcompl_sum] at hpair
  have hconst : ∑ T ∈ sec4_Lfamily r K, (S.card : ℝ) / r =
      ((sec4_Lfamily r K).card : ℝ) * ((S.card : ℝ) / r) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hconst] at hpair
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have heq : (S.card : ℝ) * (sec4_Lfamily r K).card / (2 * r) =
      (((sec4_Lfamily r K).card : ℝ) * ((S.card : ℝ) / r)) / 2 := by
    field_simp
  rw [heq]
  linarith

/-- `Φ_b` of claim (i) in the proof of Proposition 4.5: the good swap points for a separating side
`T` with `a ∈ T`, `b ∉ T`. -/
private def sec4b_phi (K : Finset (Finset (Fin (2 * r)))) (a b : Fin (2 * r))
    (T : Finset (Fin (2 * r))) : Finset (Fin (2 * r)) :=
  (T.erase a).filter fun t => insert b (T.erase t) ∈ sec4_Lfamily r K

/-- The consequences of claim (i) in the proof of Proposition 4.5: `Φ_b ≠ ∅`, and `Φ_b = {u}` implies
`{a,b,u} ∈ 𝒦`. -/
private theorem sec4b_phi_key (hr : 3 ≤ r)
    (hKsize : ∀ W ∈ K, 3 ≤ W.card ∧ W.card ≤ r)
    (hKinter : ∀ W ∈ K, ∀ F ∈ K, (W ∩ F).card ≠ 1)
    (hKcompl : ∀ T : Finset (Fin (2 * r)), T.card = r →
      ((∃ W ∈ K, W ⊆ T) ↔ ∃ W ∈ K, W ⊆ Tᶜ))
    {a b : Fin (2 * r)} {T : Finset (Fin (2 * r))} (ha : a ∈ T) (hb : b ∉ T)
    (hT : T ∈ sec4_Lfamily r K) :
    (sec4b_phi K a b T).Nonempty ∧
      ∀ u, sec4b_phi K a b T = {u} → {a, b, u} ∈ K := by
  classical
  obtain ⟨hTcard, hTno⟩ := sec4b_mem_L.mp hT
  have hTc : Tᶜ ∈ sec4_Lfamily r K := sec4b_compl_mem_L hKcompl hT
  have hswap_card : ∀ t ∈ T, (insert b (T.erase t)).card = r := by
    intro t htT
    rw [Finset.card_insert_of_notMem (by simp [hb]),
      Finset.card_erase_of_mem htT, hTcard]
    omega
  have hswap_not : ∀ t ∈ T.erase a, t ∉ sec4b_phi K a b T →
      insert b (T.erase t) ∉ sec4_Lfamily r K := by
    intro t ht htPhi hmem
    exact htPhi (Finset.mem_filter.mpr ⟨ht, hmem⟩)
  -- The key inclusion of claim (i).
  have key : ∀ t ∈ T.erase a, t ∉ sec4b_phi K a b T →
      ∃ W ∈ K, W ⊆ insert a (insert b (sec4b_phi K a b T)) := by
    intro t ht htPhi
    obtain ⟨hta, htT⟩ := Finset.mem_erase.mp ht
    obtain ⟨W, hWK, hWsub⟩ := sec4b_exists_mem_subset_of_not_mem
      (hswap_card t htT) (hswap_not t ht htPhi)
    refine ⟨W, hWK, ?_⟩
    intro x hxW
    by_contra hxnot
    simp only [Finset.mem_insert, not_or] at hxnot
    obtain ⟨hxa, hxb, hxPhi⟩ := hxnot
    have hxVt := hWsub hxW
    simp only [Finset.mem_insert, Finset.mem_erase] at hxVt
    obtain ⟨hxt, hxT⟩ : x ≠ t ∧ x ∈ T := by
      rcases hxVt with h | h
      · exact absurd h hxb
      · exact h
    have hxerase : x ∈ T.erase a := Finset.mem_erase.mpr ⟨hxa, hxT⟩
    have hxb' : x ≠ b := fun h => hb (h ▸ hxT)
    have hcompl_eq : (insert b (T.erase x))ᶜ = insert x (Tᶜ.erase b) := by
      ext y
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_erase]
      constructor
      · intro hy
        push_neg at hy
        by_cases hyx : y = x
        · exact Or.inl hyx
        · exact Or.inr ⟨hy.1, hy.2 hyx⟩
      · rintro (rfl | ⟨hyb, hyTc⟩)
        · rintro (h | ⟨h, -⟩)
          · exact hxb' h
          · exact h rfl
        · rintro (h | ⟨-, h⟩)
          · exact hyb h
          · exact hyTc h
    have hside_not : insert x (Tᶜ.erase b) ∉ sec4_Lfamily r K := by
      intro hmem
      apply hswap_not x hxerase hxPhi
      have h := sec4b_compl_mem_L hKcompl hmem
      rw [← hcompl_eq, compl_compl] at h
      exact h
    have hside_card : (insert x (Tᶜ.erase b)).card = r := by
      rw [← hcompl_eq]
      exact sec4b_card_compl_of (hswap_card x hxT)
    obtain ⟨W', hW'K, hW'sub⟩ :=
      sec4b_exists_mem_subset_of_not_mem hside_card hside_not
    have hxW' : x ∈ W' := by
      by_contra hxW'
      apply (sec4b_mem_L.mp hTc).2 W' hW'K
      intro y hyW'
      have hy := hW'sub hyW'
      simp only [Finset.mem_insert, Finset.mem_erase] at hy
      rcases hy with h | h
      · subst h
        exact absurd hyW' hxW'
      · exact h.2
    have hInter : W ∩ W' = {x} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨Finset.mem_inter.mpr ⟨hxW, hxW'⟩, ?_⟩
      intro y hy
      obtain ⟨hyW, hyW'⟩ := Finset.mem_inter.mp hy
      by_contra hyx
      have hyVt := hWsub hyW
      have hySide := hW'sub hyW'
      simp only [Finset.mem_insert, Finset.mem_erase] at hyVt hySide
      obtain ⟨hyb, hyTc⟩ : y ≠ b ∧ y ∈ Tᶜ := by
        rcases hySide with h | h
        · exact absurd h hyx
        · exact h
      rcases hyVt with h | h
      · exact hyb h
      · exact (Finset.mem_compl.mp hyTc) h.2
    have hne := hKinter W hWK W' hW'K
    rw [hInter] at hne
    simp at hne
  have herase_card : (T.erase a).card = r - 1 := by
    rw [Finset.card_erase_of_mem ha, hTcard]
  constructor
  · by_contra hne
    have hPhi_empty : sec4b_phi K a b T = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hne
    obtain ⟨t, ht⟩ : (T.erase a).Nonempty :=
      Finset.card_pos.mp (by rw [herase_card]; omega)
    have htPhi : t ∉ sec4b_phi K a b T := by
      rw [hPhi_empty]
      simp
    obtain ⟨W, hWK, hWsub⟩ := key t ht htPhi
    rw [hPhi_empty] at hWsub
    have hcardle : W.card ≤ 2 := by
      calc W.card ≤ (insert a (insert b (∅ : Finset (Fin (2 * r))))).card :=
            Finset.card_le_card hWsub
        _ ≤ 2 := by
            have h := Finset.card_insert_le a (insert b (∅ : Finset (Fin (2 * r))))
            simp at h ⊢
            omega
    have h3 := (hKsize W hWK).1
    omega
  · intro u hu
    obtain ⟨t, ht, htu⟩ : ∃ t ∈ T.erase a, t ≠ u := by
      by_contra hcon
      push_neg at hcon
      have hsub : T.erase a ⊆ {u} :=
        fun y hy => Finset.mem_singleton.mpr (hcon y hy)
      have h := Finset.card_le_card hsub
      rw [herase_card] at h
      simp at h
      omega
    have htPhi : t ∉ sec4b_phi K a b T := by
      rw [hu]
      simp [htu]
    obtain ⟨W, hWK, hWsub⟩ := key t ht htPhi
    rw [hu] at hWsub
    have hWeq : W = {a, b, u} := by
      apply Finset.eq_of_subset_of_card_le hWsub
      have h1 : ({a, b, u} : Finset (Fin (2 * r))).card ≤ 3 := by
        calc ({a, b, u} : Finset (Fin (2 * r))).card
            ≤ (insert b ({u} : Finset (Fin (2 * r)))).card + 1 := Finset.card_insert_le a _
          _ ≤ 3 := by
              have h := Finset.card_insert_le b ({u} : Finset (Fin (2 * r)))
              simp at h
              omega
      have h2 := (hKsize W hWK).1
      omega
    rwa [hWeq] at hWK

/-- Charge bound from claim (i) (claim (ii) in the proof of Proposition 4.5): a charge is at
most `1/4`, and at most `1/2` when `{a,b,t} ∈ 𝒦`. -/
private theorem sec4b_charge_le (hr : 3 ≤ r)
    (hKsize : ∀ W ∈ K, 3 ≤ W.card ∧ W.card ≤ r)
    (hKinter : ∀ W ∈ K, ∀ F ∈ K, (W ∩ F).card ≠ 1)
    (hKcompl : ∀ T : Finset (Fin (2 * r)), T.card = r →
      ((∃ W ∈ K, W ⊆ T) ↔ ∃ W ∈ K, W ⊆ Tᶜ))
    {a b : Fin (2 * r)} {T : Finset (Fin (2 * r))} (ha : a ∈ T) (hb : b ∉ T)
    (hT : T ∈ sec4_Lfamily r K) {t : Fin (2 * r)} (ht : t ∈ sec4b_phi K a b T) :
    1 / (2 * ((sec4b_phi K a b T).card : ℝ)) ≤
      1 / 4 + (if {a, b, t} ∈ K then 1 / 4 else 0) := by
  obtain ⟨hne, hsing⟩ := sec4b_phi_key hr hKsize hKinter hKcompl ha hb hT
  have hpos : 0 < (sec4b_phi K a b T).card := Finset.card_pos.mpr hne
  by_cases h2 : 2 ≤ (sec4b_phi K a b T).card
  · have hle : 1 / (2 * ((sec4b_phi K a b T).card : ℝ)) ≤ 1 / 4 := by
      apply one_div_le_one_div_of_le (by norm_num)
      have h : (2 : ℝ) ≤ ((sec4b_phi K a b T).card : ℝ) := by exact_mod_cast h2
      linarith
    split_ifs <;> linarith
  · have hcard : (sec4b_phi K a b T).card = 1 := by omega
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard
    have htu : t = u := by
      rw [hu] at ht
      exact Finset.mem_singleton.mp ht
    subst htu
    have hmem := hsing t hu
    rw [if_pos hmem, hcard]
    norm_num

/-- Claim (iii) in the proof of Proposition 4.5: `|Ψ| ≤ r - 2`. -/
private theorem sec4b_psi_card_le (hr : 3 ≤ r)
    (hKsize : ∀ W ∈ K, 3 ≤ W.card ∧ W.card ≤ r)
    (hKinter : ∀ W ∈ K, ∀ F ∈ K, (W ∩ F).card ≠ 1)
    (hKcompl : ∀ T : Finset (Fin (2 * r)), T.card = r →
      ((∃ W ∈ K, W ⊆ T) ↔ ∃ W ∈ K, W ⊆ Tᶜ))
    {a b : Fin (2 * r)} {V : Finset (Fin (2 * r))} (hab : a ≠ b) (hV : V ∈ sec4_Lfamily r K)
    (ha : a ∈ V) (hb : b ∈ V) :
    (Vᶜ.filter fun u => {a, b, u} ∈ K).card ≤ r - 2 := by
  classical
  by_contra hcon
  push_neg at hcon
  set Psi := Vᶜ.filter fun u => {a, b, u} ∈ K with hPsi
  obtain ⟨hVcard, hVno⟩ := sec4b_mem_L.mp hV
  have hVc_card : Vᶜ.card = r := sec4b_card_compl_of hVcard
  have hPsi_sub : Psi ⊆ Vᶜ := Finset.filter_subset _ _
  have hPsi_card_le : Psi.card ≤ r := by
    calc Psi.card ≤ Vᶜ.card := Finset.card_le_card hPsi_sub
      _ = r := hVc_card
  obtain ⟨u1, hu1⟩ : Psi.Nonempty := Finset.card_pos.mp (by omega)
  have hu1' := hu1
  simp only [hPsi, Finset.mem_filter] at hu1'
  obtain ⟨hu1Vc, hu1K⟩ := hu1'
  have hu1V : u1 ∉ V := Finset.mem_compl.mp hu1Vc
  set E := (V.erase a).erase b with hE
  have hEcard : E.card = r - 2 := by
    have h1 : (V.erase a).card = r - 1 := by
      rw [Finset.card_erase_of_mem ha, hVcard]
    have h2 : E.card = (V.erase a).card - 1 :=
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩)
    omega
  obtain ⟨V0, hV0sub, hV0card⟩ :=
    Finset.exists_subset_card_eq (s := E) (n := r - 3) (by rw [hEcard]; omega)
  obtain ⟨d, hdE, hdV0⟩ : ∃ d ∈ E, d ∉ V0 := by
    by_contra hcon2
    push_neg at hcon2
    have hsub : E ⊆ V0 := fun y hy => hcon2 y hy
    have h := Finset.card_le_card hsub
    rw [hEcard, hV0card] at h
    omega
  have hEeq : E = insert d V0 := by
    have hsub : insert d V0 ⊆ E := Finset.insert_subset hdE hV0sub
    have hcard : (insert d V0).card = r - 2 := by
      rw [Finset.card_insert_of_notMem hdV0, hV0card]
      omega
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hEcard])).symm
  have hd_b : d ≠ b := (Finset.mem_erase.mp hdE).1
  have hd_a : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hdE).2).1
  have hV0V : V0 ⊆ V := by
    intro y hy
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hV0sub hy)).2).2
  have haV0 : a ∉ V0 := fun h =>
    (Finset.mem_erase.mp (Finset.mem_erase.mp (hV0sub h)).2).1 rfl
  have hbV0 : b ∉ V0 := fun h => (Finset.mem_erase.mp (hV0sub h)).1 rfl
  have hu1V0 : u1 ∉ V0 := fun h => hu1V (hV0V h)
  have hau1 : a ≠ u1 := fun h => hu1V (h ▸ ha)
  have hbu1 : b ≠ u1 := fun h => hu1V (h ▸ hb)
  set A := insert a (insert b (insert u1 V0)) with hA
  have hAcard : A.card = r := by
    rw [hA, Finset.card_insert_of_notMem (by simp [hab, hau1, haV0]),
      Finset.card_insert_of_notMem (by simp [hbu1, hbV0]),
      Finset.card_insert_of_notMem hu1V0, hV0card]
    omega
  have hsubA : ({a, b, u1} : Finset (Fin (2 * r))) ⊆ A := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> simp [hA]
  obtain ⟨W', hW'K, hW'sub⟩ := (hKcompl A hAcard).mp ⟨{a, b, u1}, hu1K, hsubA⟩
  have hW'sub2 : W' ⊆ insert d (Vᶜ \ Psi) := by
    intro x hxW'
    have hxA : x ∉ A := Finset.mem_compl.mp (hW'sub hxW')
    have hxa : x ≠ a := fun h => hxA (by rw [h]; simp [hA])
    have hxb : x ≠ b := fun h => hxA (by rw [h]; simp [hA])
    have hxu1 : x ≠ u1 := fun h => hxA (by rw [h]; simp [hA])
    have hxV0 : x ∉ V0 := fun h => hxA (by simp [hA, h])
    by_cases hxd : x = d
    · rw [hxd]
      exact Finset.mem_insert_self d _
    · apply Finset.mem_insert_of_mem
      apply Finset.mem_sdiff.mpr
      constructor
      · rw [Finset.mem_compl]
        intro hxV
        have hxE : x ∈ E :=
          Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hxV⟩⟩
        rw [hEeq] at hxE
        simp only [Finset.mem_insert] at hxE
        rcases hxE with h | h
        · exact hxd h
        · exact hxV0 h
      · intro hxPsi
        have hxPsi' := hxPsi
        simp only [hPsi, Finset.mem_filter] at hxPsi'
        obtain ⟨hxVc, hxK⟩ := hxPsi'
        have hInter : ({a, b, x} : Finset (Fin (2 * r))) ∩ W' = {x} := by
          apply Finset.eq_singleton_iff_unique_mem.mpr
          refine ⟨Finset.mem_inter.mpr ⟨by simp, hxW'⟩, ?_⟩
          intro y hy
          obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
          by_contra hyx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy1
          have hyA : y ∉ A := Finset.mem_compl.mp (hW'sub hy2)
          rcases hy1 with rfl | rfl | h
          · exact hyA (by simp [hA])
          · exact hyA (by simp [hA])
          · exact hyx h
        have hne := hKinter {a, b, x} hxK W' hW'K
        rw [hInter] at hne
        simp at hne
  have hcardle : W'.card ≤ 2 := by
    calc W'.card ≤ (insert d (Vᶜ \ Psi)).card := Finset.card_le_card hW'sub2
      _ ≤ (Vᶜ \ Psi).card + 1 := Finset.card_insert_le d _
      _ ≤ 2 := by
          have hsdiff : (Vᶜ \ Psi).card = r - Psi.card := by
            rw [Finset.card_sdiff, hVc_card, Finset.inter_eq_left.mpr hPsi_sub]
          omega
  have h3 := (hKsize W' hW'K).1
  omega

/-- Charging in one direction (claim (ii) in the proof of Proposition 4.5): separating sides
with `a ∈ T`, `b ∉ T` send total charge `|Sep|/2` to joining sides, and the total charge sent
in this direction is at most the sum over the joining sides `V` (with `a, b ∈ V`) of
`∑_{u ∈ Vᶜ} (1/4 + [{a,b,u} ∈ 𝒦]/4)`. -/
private theorem sec4b_charge_direction (hr : 3 ≤ r)
    (hKsize : ∀ W ∈ K, 3 ≤ W.card ∧ W.card ≤ r)
    (hKinter : ∀ W ∈ K, ∀ F ∈ K, (W ∩ F).card ≠ 1)
    (hKcompl : ∀ T : Finset (Fin (2 * r)), T.card = r →
      ((∃ W ∈ K, W ⊆ T) ↔ ∃ W ∈ K, W ⊆ Tᶜ))
    {a b : Fin (2 * r)} (hab : a ≠ b) :
    (∑ e ∈ ((sec4_Lfamily r K).filter fun T => a ∈ T ∧ ¬ b ∈ T).sigma
        (fun T => sec4b_phi K a b T),
      1 / (2 * ((sec4b_phi K a b e.1).card : ℝ))) =
      (((sec4_Lfamily r K).filter fun T => a ∈ T ∧ ¬ b ∈ T).card : ℝ) / 2 ∧
    (∑ e ∈ ((sec4_Lfamily r K).filter fun T => a ∈ T ∧ ¬ b ∈ T).sigma
        (fun T => sec4b_phi K a b T),
      1 / (2 * ((sec4b_phi K a b e.1).card : ℝ))) ≤
      ∑ V ∈ (sec4_Lfamily r K).filter (fun T => a ∈ T ∧ b ∈ T),
        ∑ u ∈ Vᶜ, (1 / 4 + (if {a, b, u} ∈ K then 1 / 4 else 0)) := by
  classical
  set L := sec4_Lfamily r K with hL
  set Sep := L.filter fun T => a ∈ T ∧ ¬ b ∈ T with hSep
  set J := L.filter fun T => a ∈ T ∧ b ∈ T with hJ
  have hSep_props : ∀ T ∈ Sep, T ∈ L ∧ a ∈ T ∧ b ∉ T := by
    intro T hT
    obtain ⟨hTL, haT, hbT⟩ := Finset.mem_filter.mp hT
    exact ⟨hTL, haT, hbT⟩
  constructor
  · rw [show (∑ e ∈ Sep.sigma (fun T => sec4b_phi K a b T),
          1 / (2 * ((sec4b_phi K a b e.1).card : ℝ))) =
        ∑ T ∈ Sep, ∑ t ∈ sec4b_phi K a b T,
          1 / (2 * ((sec4b_phi K a b T).card : ℝ)) from
        (Finset.sum_sigma' Sep (fun T => sec4b_phi K a b T)
          (fun T _ => 1 / (2 * ((sec4b_phi K a b T).card : ℝ)))).symm]
    have hinner : ∀ T ∈ Sep,
        ∑ t ∈ sec4b_phi K a b T,
          1 / (2 * ((sec4b_phi K a b T).card : ℝ)) = 1 / 2 := by
      intro T hT
      obtain ⟨hTL, haT, hbT⟩ := hSep_props T hT
      obtain ⟨hne, -⟩ := sec4b_phi_key hr hKsize hKinter hKcompl haT hbT hTL
      rw [Finset.sum_const, nsmul_eq_mul]
      have hpos : (0 : ℝ) < ((sec4b_phi K a b T).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr hne
      field_simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    ring
  · have hmaps : ∀ e ∈ Sep.sigma (fun T => sec4b_phi K a b T),
        insert b (e.1.erase e.2) ∈ J := by
      intro e he
      obtain ⟨hTsep, htPhi⟩ := Finset.mem_sigma.mp he
      obtain ⟨hTL, haT, hbT⟩ := hSep_props e.1 hTsep
      obtain ⟨htErase, htL⟩ := Finset.mem_filter.mp htPhi
      obtain ⟨hta, htT⟩ := Finset.mem_erase.mp htErase
      refine Finset.mem_filter.mpr ⟨htL, ?_, Finset.mem_insert_self b _⟩
      exact Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨Ne.symm hta, haT⟩)
    calc (∑ e ∈ Sep.sigma (fun T => sec4b_phi K a b T),
          1 / (2 * ((sec4b_phi K a b e.1).card : ℝ)))
        = ∑ V ∈ J, ∑ e ∈ (Sep.sigma (fun T => sec4b_phi K a b T)).filter
            (fun e => insert b (e.1.erase e.2) = V),
            1 / (2 * ((sec4b_phi K a b e.1).card : ℝ)) :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ ≤ ∑ V ∈ J, ∑ u ∈ Vᶜ, (1 / 4 + (if {a, b, u} ∈ K then 1 / 4 else 0)) := by
          apply Finset.sum_le_sum
          intro V hV
          apply Finset.sum_le_sum_of_injOn (fun e => e.2)
          · intro e he e' he' heq
            rw [Finset.mem_coe] at he he'
            obtain ⟨heSigma, heTarget⟩ := Finset.mem_filter.mp he
            obtain ⟨he'Sigma, he'Target⟩ := Finset.mem_filter.mp he'
            obtain ⟨hTsep, htPhi⟩ := Finset.mem_sigma.mp heSigma
            obtain ⟨hT'sep, ht'Phi⟩ := Finset.mem_sigma.mp he'Sigma
            obtain ⟨hTL, haT, hbT⟩ := hSep_props e.1 hTsep
            obtain ⟨hT'L, haT', hbT'⟩ := hSep_props e'.1 hT'sep
            obtain ⟨htErase, -⟩ := Finset.mem_filter.mp htPhi
            obtain ⟨ht'Erase, -⟩ := Finset.mem_filter.mp ht'Phi
            obtain ⟨hta, htT⟩ := Finset.mem_erase.mp htErase
            obtain ⟨ht'a, ht'T'⟩ := Finset.mem_erase.mp ht'Erase
            have heq' : e.2 = e'.2 := heq
            have herase_eq : e.1.erase e.2 = e'.1.erase e'.2 := by
              have h1 : (insert b (e.1.erase e.2)).erase b = e.1.erase e.2 :=
                Finset.erase_insert (by simp [hbT])
              have h2 : (insert b (e'.1.erase e'.2)).erase b = e'.1.erase e'.2 :=
                Finset.erase_insert (by simp [hbT'])
              rw [heTarget] at h1
              rw [he'Target] at h2
              rw [← h1, ← h2]
            have hTeq : e.1 = e'.1 := by
              calc e.1 = insert e.2 (e.1.erase e.2) :=
                    (Finset.insert_erase htT).symm
                _ = insert e'.2 (e'.1.erase e'.2) := by rw [herase_eq, heq']
                _ = e'.1 := Finset.insert_erase ht'T'
            exact Sigma.ext hTeq (by rw [heq'])
          · intro u hu
            obtain ⟨e, he, heu⟩ := Finset.mem_image.mp hu
            obtain ⟨heSigma, heTarget⟩ := Finset.mem_filter.mp he
            obtain ⟨hTsep, htPhi⟩ := Finset.mem_sigma.mp heSigma
            obtain ⟨hTL, haT, hbT⟩ := hSep_props e.1 hTsep
            obtain ⟨htErase, -⟩ := Finset.mem_filter.mp htPhi
            obtain ⟨hta, htT⟩ := Finset.mem_erase.mp htErase
            rw [← heu, Finset.mem_compl]
            intro hmem
            rw [← heTarget] at hmem
            simp only [Finset.mem_insert, Finset.mem_erase] at hmem
            rcases hmem with h | h
            · exact hbT (h ▸ htT)
            · exact h.1 rfl
          · intro e he
            obtain ⟨heSigma, -⟩ := Finset.mem_filter.mp he
            obtain ⟨hTsep, htPhi⟩ := Finset.mem_sigma.mp heSigma
            obtain ⟨hTL, haT, hbT⟩ := hSep_props e.1 hTsep
            exact sec4b_charge_le hr hKsize hKinter hKcompl haT hbT hTL htPhi
          · intro u _ _
            split_ifs <;> norm_num

/-- The case `S = {a,b}` of `(C_r)` (proof of Proposition 4.5, third step). -/
private theorem sec4b_pair_case (hr : 3 ≤ r)
    (hKsize : ∀ W ∈ K, 3 ≤ W.card ∧ W.card ≤ r)
    (hKinter : ∀ W ∈ K, ∀ F ∈ K, (W ∩ F).card ≠ 1)
    (hKcompl : ∀ T : Finset (Fin (2 * r)), T.card = r →
      ((∃ W ∈ K, W ⊆ T) ↔ ∃ W ∈ K, W ⊆ Tᶜ))
    {a b : Fin (2 * r)} (hab : a ≠ b) :
    (2 : ℝ) * ((sec4_Lfamily r K).card : ℝ) / (2 * r) ≤
      ∑ T ∈ sec4_Lfamily r K, (omega T {a, b} : ℝ) := by
  set L := sec4_Lfamily r K with hL
  set J := L.filter fun T => a ∈ T ∧ b ∈ T with hJ
  set SepA := L.filter fun T => a ∈ T ∧ ¬ b ∈ T with hSepA
  set SepB := L.filter fun T => ¬ a ∈ T ∧ b ∈ T with hSepB
  set N := L.filter fun T => ¬ a ∈ T ∧ ¬ b ∈ T with hN
  have hcomplL : ∀ T ∈ L, Tᶜ ∈ L := fun T hT => sec4b_compl_mem_L hKcompl hT
  have hcardL : L.card = J.card + SepA.card + SepB.card + N.card :=
    sec4b_card_partition L a b
  have hNJ : N.card = J.card := by
    apply sec4b_card_filter_compl hcomplL
      (p := fun T => ¬ a ∈ T ∧ ¬ b ∈ T) (q := fun T => a ∈ T ∧ b ∈ T)
    intro T _
    simp [Finset.mem_compl]
  have homega_sum : ∑ T ∈ L, (omega T {a, b} : ℝ) = 2 * (J.card : ℝ) := by
    have h : ∀ T ∈ L, (omega T {a, b} : ℝ) = if a ∈ T ∧ b ∈ T then 2 else 0 :=
      fun T _ => sec4b_omega_pair_set hab T
    rw [Finset.sum_congr rfl h, ← Finset.sum_filter]
    simp only [← hJ]
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  obtain ⟨hchargeA_eq, hchargeA_le⟩ :=
    sec4b_charge_direction hr hKsize hKinter hKcompl hab
  obtain ⟨hchargeB_eq, hchargeB_le⟩ :=
    sec4b_charge_direction hr hKsize hKinter hKcompl (Ne.symm hab)
  simp only [← hL, ← hSepA, ← hJ] at hchargeA_eq hchargeA_le
  simp only [← hL] at hchargeB_eq hchargeB_le
  have hSepB_eq : (L.filter fun T => b ∈ T ∧ ¬ a ∈ T) = SepB := by
    apply Finset.filter_congr
    intro T _
    exact and_comm
  have hJ_eq : (L.filter fun T => b ∈ T ∧ a ∈ T) = J := by
    apply Finset.filter_congr
    intro T _
    exact and_comm
  rw [hSepB_eq] at hchargeB_eq hchargeB_le
  rw [hJ_eq] at hchargeB_le
  have hbound_eq : ∀ V : Finset (Fin (2 * r)),
      (∑ u ∈ Vᶜ, ((1 : ℝ) / 4 + (if {b, a, u} ∈ K then 1 / 4 else 0))) =
        ∑ u ∈ Vᶜ, ((1 : ℝ) / 4 + (if {a, b, u} ∈ K then 1 / 4 else 0)) := by
    intro V
    apply Finset.sum_congr rfl
    intro u _
    have h : ({b, a, u} : Finset (Fin (2 * r))) = {a, b, u} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [h]
  have hsumJ : (∑ V ∈ J, ∑ u ∈ Vᶜ,
          ((1 : ℝ) / 4 + (if {b, a, u} ∈ K then 1 / 4 else 0))) =
        ∑ V ∈ J, ∑ u ∈ Vᶜ, ((1 : ℝ) / 4 + (if {a, b, u} ∈ K then 1 / 4 else 0)) :=
      Finset.sum_congr rfl (fun V _ => hbound_eq V)
  have hchargeB_le2 : (∑ e ∈ SepB.sigma
          (fun T => sec4b_phi K b a T),
        1 / (2 * ((sec4b_phi K b a e.1).card : ℝ))) ≤
        ∑ V ∈ J, ∑ u ∈ Vᶜ, (1 / 4 + (if {a, b, u} ∈ K then 1 / 4 else 0)) :=
      le_trans hchargeB_le (le_of_eq hsumJ)
  have hRHS : (∑ V ∈ J, ∑ u ∈ Vᶜ,
        (1 / 4 + (if {a, b, u} ∈ K then 1 / 4 else 0))) ≤
      (J.card : ℝ) * ((r : ℝ) - 1) / 2 := by
    calc (∑ V ∈ J, ∑ u ∈ Vᶜ, (1 / 4 + (if {a, b, u} ∈ K then 1 / 4 else 0)))
        ≤ ∑ V ∈ J, ((r : ℝ) - 1) / 2 := by
          apply Finset.sum_le_sum
          intro V hV
          obtain ⟨hVL, haV, hbV⟩ := Finset.mem_filter.mp hV
          have hVc : Vᶜ.card = r :=
            sec4b_card_compl_of (sec4b_mem_L.mp hVL).1
          have hPsi := sec4b_psi_card_le hr hKsize hKinter hKcompl hab hVL haV hbV
          have hsum_eq : (∑ u ∈ Vᶜ,
                (1 / 4 + (if {a, b, u} ∈ K then 1 / 4 else 0))) =
              (r : ℝ) / 4 +
                ((Vᶜ.filter fun u => {a, b, u} ∈ K).card : ℝ) / 4 := by
            rw [Finset.sum_add_distrib]
            have h1 : (∑ u ∈ Vᶜ, (1 : ℝ) / 4) = (r : ℝ) / 4 := by
              rw [Finset.sum_const, nsmul_eq_mul, hVc]
              ring
            have h2 : (∑ u ∈ Vᶜ, (if {a, b, u} ∈ K then (1 : ℝ) / 4 else 0)) =
                ((Vᶜ.filter fun u => {a, b, u} ∈ K).card : ℝ) / 4 := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              ring
            rw [h1, h2]
          rw [hsum_eq]
          have hPsi_real :
              ((Vᶜ.filter fun u => {a, b, u} ∈ K).card : ℝ) ≤ (r : ℝ) - 2 := by
            have hcast : (((r - 2 : ℕ)) : ℝ) = (r : ℝ) - 2 := by
              rw [Nat.cast_sub (by omega : 2 ≤ r)]
              norm_num
            have h : ((Vᶜ.filter fun u => {a, b, u} ∈ K).card : ℝ) ≤
                ((r - 2 : ℕ) : ℝ) := by exact_mod_cast hPsi
            rw [hcast] at h
            exact h
          linarith
      _ = (J.card : ℝ) * ((r : ℝ) - 1) / 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  have hSep_le : ((SepA.card : ℝ) + (SepB.card : ℝ)) / 2 ≤
      (J.card : ℝ) * ((r : ℝ) - 1) := by
    have h1 : (SepA.card : ℝ) / 2 ≤ (J.card : ℝ) * ((r : ℝ) - 1) / 2 := by
      rw [← hchargeA_eq]
      exact le_trans hchargeA_le hRHS
    have h2 : (SepB.card : ℝ) / 2 ≤ (J.card : ℝ) * ((r : ℝ) - 1) / 2 := by
      rw [← hchargeB_eq]
      exact le_trans hchargeB_le2 hRHS
    linarith
  rw [homega_sum, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * r)]
  have hL_real : (L.card : ℝ) =
      2 * (J.card : ℝ) + (SepA.card : ℝ) + (SepB.card : ℝ) := by
    rw [hNJ] at hcardL
    have h := congrArg (fun n : ℕ => (n : ℝ)) hcardL
    push_cast at h
    linarith
  have hJnn : (0 : ℝ) ≤ (J.card : ℝ) := by positivity
  nlinarith [hSep_le, hL_real, hJnn]

end Sec4b

/-! ## Propositions 4.5 and 4.1 -/

/-- Proposition 4.5: `(C_r)` holds for `r ≥ 3`. -/
theorem prop_Cr {r : ℕ} (hr : 3 ≤ r) : CrStatement r := by
  intro K hKsize hKinter hKcompl
  change (sec4_Lfamily r K).Nonempty ∧
    ∀ S ∈ Sk (2 * r),
      (S.card : ℝ) * (sec4_Lfamily r K).card / (2 * r) ≤
        ∑ T ∈ sec4_Lfamily r K, (omega T S : ℝ)
  refine ⟨sec4b_L_nonempty hr hKsize hKinter, ?_⟩
  intro S hS
  have hScard : 2 ≤ S.card := sec4_mem_Sk.mp hS
  by_cases hS3 : 3 ≤ S.card
  · exact sec4b_large_case hr hKcompl hS3
  · have hSeq : S.card = 2 := by omega
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hSeq
    have h := sec4b_pair_case hr hKsize hKinter hKcompl hab
    rw [Finset.card_pair hab]
    push_cast
    exact h

/-- Proposition 4.1: for `r ≥ 3` and `k = 2r`, under (4.1) there is a peelable `r`-set `X`
with `Δ_{[k]∖X} ≤ (r-1)Λ`. -/
theorem prop_choice {r : ℕ} (hr : 3 ≤ r)
    {gamma : Finset (Fin (2 * r)) → ℝ} {beta : Fin (2 * r) → ℝ} {Lambda : ℝ}
    (hHyp : ChoiceHyp gamma Lambda beta) :
    sec4_ChoiceConclusion r gamma beta Lambda :=
  lem_reduction hr (prop_Cr hr) hHyp

/-! ## Proposition 4.7: helpers and the statement -/

/-- Peeling chain extracted from `Peelable` (§4.1): the nested
sets `X_m` and points `i_m` with `ℓ(X_m,i_m) ≤ 0`. -/
private theorem sec4c_chain {k : ℕ} {gamma : Finset (Fin k) → ℝ} :
    ∀ {A : Finset (Fin k)}, Peelable gamma A →
    ∃ (Xset : ℕ → Finset (Fin k)) (ipeel : ℕ → Fin k),
      Xset A.card = A ∧
      (∀ m, 2 ≤ m → m ≤ A.card → (Xset m).card = m) ∧
      ∀ m, 3 ≤ m → m ≤ A.card → ipeel m ∈ Xset m ∧
        Xset (m - 1) = (Xset m).erase (ipeel m) ∧
        ell gamma (Xset m) (ipeel m) ≤ 0 := by
  intro A h
  induction h with
  | @two A hcard =>
    obtain ⟨a, -⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
    refine ⟨fun _ => A, fun _ => a, rfl, fun m hm1 hm2 => by show A.card = m; omega,
      fun m hm1 hm2 => by omega⟩
  | @step A a hcard ha hell hrec ih =>
    obtain ⟨Xset, ipeel, htop, hcards, hells⟩ := ih
    have herase : (A \ {a}).card = A.card - 1 := by
      rw [Finset.sdiff_singleton_eq_erase]
      exact Finset.card_erase_of_mem ha
    refine ⟨fun m => if m = A.card then A else Xset m,
      fun m => if m = A.card then a else ipeel m, by simp, ?_, ?_⟩
    · intro m hm1 hm2
      by_cases hm : m = A.card
      · simp [hm]
      · simp only [hm, ite_false]
        exact hcards m hm1 (by rw [herase]; omega)
    · intro m hm1 hm2
      by_cases hm : m = A.card
      · have hm1' : m - 1 ≠ A.card := by omega
        have htop' : Xset (A.card - 1) = A \ {a} := by
          rw [herase] at htop
          exact htop
        have hne : A.card - 1 ≠ A.card := by omega
        simp [hm, hne, htop', ha, hell, Finset.sdiff_singleton_eq_erase]
      · obtain ⟨h1, h2, h3⟩ := hells m hm1 (by rw [herase]; omega)
        have hm1' : m - 1 ≠ A.card := by omega
        simpa [hm, hm1'] using ⟨h1, h2, h3⟩


/-- A product of `G_S` over a subfamily of `𝒮_k` is `≥ 1`. -/
private theorem sec4c_one_le_prod_G {r : ℕ} {B : Box (2 * r)}
    {s : Finset (Finset (Fin (2 * r)))} (hs : s ⊆ Sk (2 * r)) :
    1 ≤ ∏ S ∈ s, (B.G S : ℝ) :=
  Finset.one_le_prod₀ fun S hS =>
    by exact_mod_cast (B.hG S (hs hS)).2

/-- `log₂` of a product of `G_S` over a subfamily of `𝒮_k`. -/
private theorem sec4c_logb_prod_G {r : ℕ} {B : Box (2 * r)}
    {s : Finset (Finset (Fin (2 * r)))} (hs : s ⊆ Sk (2 * r)) :
    Real.logb 2 (∏ S ∈ s, (B.G S : ℝ)) =
      ∑ S ∈ s, Real.logb 2 (B.G S : ℝ) :=
  Real.logb_prod s _ fun S hS =>
    ne_of_gt (lt_of_lt_of_le zero_lt_one
      (by exact_mod_cast (B.hG S (hs hS)).2))

/-- `β_b = κ_b - log₂ n_b` for `β_b = log₂ ϱ_b`, `γ_S = log₂ G_S`
(proof of Proposition 4.7: `κ_b = log₂ Γ_b`). -/
private theorem sec4c_beta_eq {r : ℕ} {B : Box (2 * r)}
    (b : Fin (2 * r)) :
    Real.logb 2 (varrho B b) =
      kappa (fun S => Real.logb 2 (B.G S : ℝ)) b - Real.logb 2 (B.n b) := by
  have hGamma : 1 ≤ Gamma B b :=
    sec4c_one_le_prod_G (Finset.filter_subset _ _)
  have hn : 1 ≤ B.n b := B.hn b
  unfold varrho
  show Real.logb 2 (Gamma B b / B.n b) =
    (∑ S ∈ (Sk (2 * r)).filter (fun S => b ∈ S),
        Real.logb 2 (B.G S : ℝ))
      - Real.logb 2 (B.n b)
  rw [Real.logb_div (ne_of_gt (lt_of_lt_of_le zero_lt_one hGamma))
    (ne_of_gt (lt_of_lt_of_le zero_lt_one hn))]
  unfold Gamma
  rw [sec4c_logb_prod_G (Finset.filter_subset _ _)]

/-- `Θ_L > 0` for every `L`: `D_X`, the `n_b`, `K_s` and `C'_s` are
all positive products/quotients thereof. -/
private theorem sec4c_theta_pos {r : ℕ} {B : Box (2 * r)}
    {X Z : Finset (Fin (2 * r))} {o : OrderOf (2 * r) r Z}
    (L : Finset ℕ) : 0 < Theta B X Z o L := by
  have hprodG : ∀ s : Finset (Finset (Fin (2 * r))), s ⊆ Sk (2 * r) →
      0 < ∏ S ∈ s, (B.G S : ℝ) :=
    fun s hs => lt_of_lt_of_le zero_lt_one (sec4c_one_le_prod_G hs)
  have hD : 0 < DX B X Z := hprodG _ (Finset.filter_subset _ _)
  have hprodn : 0 < ∏ b ∈ Z, B.n b :=
    Finset.prod_pos fun b _ => lt_of_lt_of_le zero_lt_one (B.hn b)
  unfold Theta
  apply mul_pos (div_pos hD hprodn)
  apply Finset.prod_pos
  intro s _
  have hK : 0 < Ks B o s := hprodG _ (Finset.filter_subset _ _)
  have hC : 0 < Cs B o s := hprodG _ (Finset.filter_subset _ _)
  have hn : 0 < B.n (o.j s) := lt_of_lt_of_le zero_lt_one (B.hn _)
  positivity

/-- `log₂ Θ_∅ = Δ_Z` (§4.1), proved from the definitions:
the coefficient of `γ_S` is `[S cross] = |S ∩ Z| - ω_Z(S)`, `Z = Xᶜ`. -/
private theorem sec4c_logb_theta_empty {r : ℕ} {B : Box (2 * r)}
    (X : Finset (Fin (2 * r))) (o : OrderOf (2 * r) r Xᶜ)
    (gamma : Finset (Fin (2 * r)) → ℝ) (beta : Fin (2 * r) → ℝ)
    (hgamma : ∀ S, gamma S = Real.logb 2 (B.G S : ℝ))
    (hbeta : ∀ b, beta b = Real.logb 2 (varrho B b)) :
    Real.logb 2 (Theta B X Xᶜ o ∅) = Delta beta gamma Xᶜ := by
  have hD : 1 ≤ DX B X Xᶜ := sec4c_one_le_prod_G (Finset.filter_subset _ _)
  have hprodn : 1 ≤ ∏ b ∈ Xᶜ, B.n b :=
    Finset.one_le_prod₀ fun b _ => B.hn b
  have hbeta_eq : ∀ b, beta b = kappa gamma b - Real.logb 2 (B.n b) := by
    intro b
    rw [hbeta b, sec4c_beta_eq b]
    congr 1
    unfold kappa
    exact Finset.sum_congr rfl fun S _ => (hgamma S).symm
  have hlogTheta : Real.logb 2 (Theta B X Xᶜ o ∅) =
      (∑ S ∈ (Sk (2 * r)).filter (fun S => Cross X Xᶜ S), gamma S)
        - ∑ b ∈ Xᶜ, Real.logb 2 (B.n b) := by
    unfold Theta
    simp only [Finset.prod_empty, mul_one]
    rw [Real.logb_div (ne_of_gt (lt_of_lt_of_le zero_lt_one hD))
      (ne_of_gt (lt_of_lt_of_le zero_lt_one hprodn))]
    unfold DX
    rw [sec4c_logb_prod_G (Finset.filter_subset _ _),
      Real.logb_prod _ _ (fun b _ =>
        ne_of_gt (lt_of_lt_of_le zero_lt_one (B.hn b)))]
    congr 1
    exact Finset.sum_congr rfl fun S _ => (hgamma S).symm
  have hkappa_sum : ∑ b ∈ Xᶜ, kappa gamma b =
      ∑ S ∈ Sk (2 * r), ((S ∩ Xᶜ).card : ℝ) * gamma S := by
    have step1 : ∀ b, kappa gamma b =
        ∑ S ∈ Sk (2 * r), if b ∈ S then gamma S else 0 := by
      intro b
      unfold kappa
      rw [Finset.sum_filter]
    calc ∑ b ∈ Xᶜ, kappa gamma b
        = ∑ b ∈ Xᶜ, ∑ S ∈ Sk (2 * r), if b ∈ S then gamma S else 0 :=
          Finset.sum_congr rfl fun b _ => step1 b
      _ = ∑ S ∈ Sk (2 * r), ∑ b ∈ Xᶜ, if b ∈ S then gamma S else 0 :=
          Finset.sum_comm
      _ = ∑ S ∈ Sk (2 * r), ((S ∩ Xᶜ).card : ℝ) * gamma S := by
          apply Finset.sum_congr rfl
          intro S _
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.sum_const, Finset.inter_comm Xᶜ S, nsmul_eq_mul]
  have hcoeff : ∀ S ∈ Sk (2 * r),
      (if Cross X Xᶜ S then gamma S else 0) =
        ((S ∩ Xᶜ).card : ℝ) * gamma S - (omega Xᶜ S : ℝ) * gamma S := by
    intro S _
    by_cases hZ : (S ∩ Xᶜ).Nonempty
    · by_cases hsub : S ⊆ Xᶜ
      · have hX : ¬ (S ∩ X).Nonempty := by
          rintro ⟨x, hx⟩
          rw [Finset.mem_inter] at hx
          exact Finset.mem_compl.mp (hsub hx.1) hx.2
        rw [ite_eq_right (fun h => hX
          (Finset.nonempty_iff_ne_empty.mpr h.1))]
        rw [sec4_omega_cast, ite_eq_left hZ, ite_eq_left hsub]
        ring
      · have hX : (S ∩ X).Nonempty := by
          have hex : ∃ x ∈ S, x ∉ Xᶜ := by
            by_contra h
            push Not at h
            exact hsub h
          obtain ⟨x, hxS, hxZ⟩ := hex
          exact ⟨x, Finset.mem_inter.mpr
            ⟨hxS, by simpa [Finset.mem_compl] using hxZ⟩⟩
        rw [ite_eq_left ⟨Finset.nonempty_iff_ne_empty.mp hX,
          Finset.nonempty_iff_ne_empty.mp hZ⟩]
        rw [sec4_omega_cast, ite_eq_left hZ, ite_eq_right hsub]
        ring
    · have hempty : S ∩ Xᶜ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hZ
      rw [ite_eq_right (fun h => hZ
        (Finset.nonempty_iff_ne_empty.mpr h.2))]
      rw [sec4_omega_cast, ite_eq_right hZ]
      simp [hempty]
  have hcross : (∑ S ∈ (Sk (2 * r)).filter (fun S => Cross X Xᶜ S),
        gamma S) =
      (∑ S ∈ Sk (2 * r), ((S ∩ Xᶜ).card : ℝ) * gamma S)
        - ∑ S ∈ Sk (2 * r), (omega Xᶜ S : ℝ) * gamma S := by
    calc (∑ S ∈ (Sk (2 * r)).filter (fun S => Cross X Xᶜ S), gamma S)
        = ∑ S ∈ Sk (2 * r),
            if Cross X Xᶜ S then gamma S else 0 :=
          Finset.sum_filter _ _
      _ = ∑ S ∈ Sk (2 * r),
            (((S ∩ Xᶜ).card : ℝ) * gamma S - (omega Xᶜ S : ℝ) * gamma S) :=
          Finset.sum_congr rfl hcoeff
      _ = _ := Finset.sum_sub_distrib _ _
  have hbeta_sum : ∑ b ∈ Xᶜ, beta b =
      (∑ b ∈ Xᶜ, kappa gamma b) - ∑ b ∈ Xᶜ, Real.logb 2 (B.n b) := by
    calc ∑ b ∈ Xᶜ, beta b
        = ∑ b ∈ Xᶜ, (kappa gamma b - Real.logb 2 (B.n b)) :=
          Finset.sum_congr rfl fun b _ => hbeta_eq b
      _ = _ := Finset.sum_sub_distrib _ _
  rw [hlogTheta, hcross]
  unfold Delta
  rw [hbeta_sum, hkappa_sum]
  ring

/-- `log₂ (Π_m / C_m) = ℓ(X_m, i_m)` (§4.1). -/
private theorem sec4c_logb_pi_div {r : ℕ} {B : Box (2 * r)}
    (gamma : Finset (Fin (2 * r)) → ℝ)
    (hgamma : ∀ S, gamma S = Real.logb 2 (B.G S : ℝ))
    {X : Finset (Fin (2 * r))} (P : Peeling (2 * r) r X) (m : ℕ) :
    Real.logb 2 (PiM B P m / CM B P m) =
      ell gamma (P.stage m) (P.peel m) := by
  have hPm_sub : Pm P m ⊆ Sk (2 * r) := by
    intro J hJ
    exact sec4_mem_Sk.mpr (Finset.mem_filter.mp hJ).2.2.2
  have hPi : 1 ≤ PiM B P m := sec4c_one_le_prod_G hPm_sub
  have hC : 1 ≤ CM B P m :=
    sec4c_one_le_prod_G (Finset.filter_subset _ _)
  have hPm_eq : Pm P m =
      (Sk (2 * r)).filter (fun J => J ⊂ P.stage m ∧ P.peel m ∈ J) := by
    ext J
    simp only [Pm, Finset.mem_filter, Finset.mem_powerset, sec4_mem_Sk]
    constructor
    · rintro ⟨-, hpeel, hsub, hcard⟩
      exact ⟨hcard, hsub, hpeel⟩
    · rintro ⟨hcard, hsub, hpeel⟩
      exact ⟨Finset.subset_univ J, hpeel, hsub, hcard⟩
  rw [sec4_ell_eq,
    Real.logb_div (ne_of_gt (lt_of_lt_of_le zero_lt_one hPi))
      (ne_of_gt (lt_of_lt_of_le zero_lt_one hC))]
  unfold PiM CM Tm
  rw [hPm_eq, sec4c_logb_prod_G (Finset.filter_subset _ _),
    sec4c_logb_prod_G (Finset.filter_subset _ _)]
  congr 1
  · exact Finset.sum_congr rfl fun J _ => (hgamma J).symm
  · exact Finset.sum_congr rfl fun T _ => (hgamma T).symm

/-- `Ξ = ∏_{m=3}^r max(1, Π_m/C_m) · ∑_{L ⊆ [r-1]} Θ_L`
(§3.4, after Proposition 3.3: the expansion of `∏_{s=1}^{r-1} (1 + n_{j_s}K_s/C'_s)`). -/
private theorem sec4c_xi_eq {r : ℕ} {B : Box (2 * r)}
    {X Z : Finset (Fin (2 * r))} (peel : Peeling (2 * r) r X)
    (o : OrderOf (2 * r) r Z) :
    Xi B X Z peel o =
      (∏ m ∈ Finset.Icc 3 r, max 1 (PiM B peel m / CM B peel m)) *
        ∑ L ∈ (Finset.Icc 1 (r - 1)).powerset, Theta B X Z o L := by
  unfold Xi Theta
  rw [Finset.prod_one_add, ← Finset.mul_sum, mul_assoc]

/-- Proposition 4.7, with Proposition 3.3 and Lemma 3.4 as hypotheses: let `R ≥ 1` and `𝔅`
a box with `ϱ_b ≤ R` for all `b`; then
`N(𝔅) ≪_{k,ε} Y^ε R^{k/2-1} ∏ n_b` (`k = 2r`, so `R^{r-1}`).
The statement without the two hypotheses, as in the paper, is
`prop_blockh_unconditional` in `Assembly.lean`. -/
theorem prop_blockh {r : ℕ} (hr : 3 ≤ r)
    (hblock : BlockHypothesis r) (hterms : TermsHypothesis r) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (B : Box (2 * r)),
      ∀ R : ℝ, 1 ≤ R → (∀ b, varrho B b ≤ R) →
      (boxCount B : ℝ) ≤ C * Ybox B ^ ε * R ^ (r - 1) * ∏ b, B.n b := by
  intro ε hε
  obtain ⟨C0, hC0, hbound⟩ := hblock hr ε hε
  refine ⟨(C0 + 1) * 2 ^ (r - 1),
    mul_pos (by linarith) (pow_pos (by norm_num) _), ?_⟩
  intro B R hR hrho
  have hn : ∀ i, 1 ≤ B.n i := B.hn
  have hG1 : ∀ S ∈ Sk (2 * r), 1 ≤ (B.G S : ℝ) :=
    fun S hS => by exact_mod_cast (B.hG S hS).2
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  set gamma : Finset (Fin (2 * r)) → ℝ :=
    fun S => Real.logb 2 (B.G S : ℝ) with hgamma_def
  set beta : Fin (2 * r) → ℝ := fun b => Real.logb 2 (varrho B b)
    with hbeta_def
  set Lambda : ℝ := Real.logb 2 R with hLambda_def
  have hgamma_nonneg : ∀ S ∈ Sk (2 * r), 0 ≤ gamma S :=
    fun S hS => Real.logb_nonneg (by norm_num) (hG1 S hS)
  have hGamma1 : ∀ i, 1 ≤ Gamma B i :=
    fun i => sec4c_one_le_prod_G (Finset.filter_subset _ _)
  have hrho_pos : ∀ i, 0 < varrho B i := fun i =>
    div_pos (lt_of_lt_of_le zero_lt_one (hGamma1 i))
      (lt_of_lt_of_le zero_lt_one (hn i))
  have hbeta_eq : ∀ b, beta b = kappa gamma b - Real.logb 2 (B.n b) :=
    fun b => sec4c_beta_eq b
  have hbetak : ∀ b, beta b ≤ kappa gamma b := by
    intro b
    rw [hbeta_eq b]
    have hlogn : 0 ≤ Real.logb 2 (B.n b) :=
      Real.logb_nonneg (by norm_num) (hn b)
    linarith
  have hbetaL : ∀ b, beta b ≤ Lambda := by
    intro b
    exact (Real.logb_le_logb (by norm_num) (hrho_pos b) hRpos).mpr (hrho b)
  have hLambda : 0 ≤ Lambda := Real.logb_nonneg (by norm_num) hR
  obtain ⟨X, hXcard, hpeel, hDelta⟩ :=
    prop_choice hr ⟨hgamma_nonneg, hLambda,
      fun b => ⟨hbetaL b, hbetak b⟩⟩
  -- Peeling of `X` with `Π_m ≤ C_m`, from peelability.
  obtain ⟨Xset, ipeel, htop, hcards, hells⟩ := sec4c_chain hpeel
  rw [hXcard] at htop hcards hells
  let peel : Peeling (2 * r) r X :=
    ⟨Xset, ipeel, htop, hcards,
      fun m hm1 hm2 => ⟨(hells m hm1 hm2).1, by
        rw [(hells m hm1 hm2).2.1, Finset.sdiff_singleton_eq_erase]⟩⟩
  -- An order of `Z = Xᶜ`.
  have hXc_card : Xᶜ.card = r := by
    rw [Finset.card_compl, hXcard]
    simp
    omega
  obtain ⟨o⟩ : Nonempty (OrderOf (2 * r) r Xᶜ) := by
    refine ⟨⟨fun s => if h : 1 ≤ s ∧ s ≤ r then
        Xᶜ.orderEmbOfFin hXc_card ⟨s - 1, by omega⟩
      else Xᶜ.orderEmbOfFin hXc_card ⟨0, by omega⟩, ?_, ?_, ?_⟩⟩
    · intro s hs1 hsr
      simp only [dite_eq_left (show 1 ≤ s ∧ s ≤ r from ⟨hs1, hsr⟩)]
      exact Finset.orderEmbOfFin_mem _ _ _
    · intro s hs t ht h
      rw [Set.mem_Icc] at hs ht
      simp only [dite_eq_left (show 1 ≤ s ∧ s ≤ r from ⟨hs.1, hs.2⟩),
        dite_eq_left (show 1 ≤ t ∧ t ≤ r from ⟨ht.1, ht.2⟩)] at h
      have hval := congrArg Fin.val
        ((Xᶜ.orderEmbOfFin hXc_card).strictMono.injective h)
      simp only at hval
      omega
    · intro b hb
      have hb' : b ∈ Set.range (Xᶜ.orderEmbOfFin hXc_card) := by
        rw [Finset.range_orderEmbOfFin]
        exact hb
      obtain ⟨⟨t, ht⟩, hseq⟩ := hb'
      refine ⟨t + 1, by omega, by omega, ?_⟩
      simp only [dite_eq_left (show 1 ≤ t + 1 ∧ t + 1 ≤ r from
        ⟨by omega, by omega⟩)]
      have hidx : (⟨t + 1 - 1, by omega⟩ : Fin r) = ⟨t, ht⟩ :=
        Fin.ext (by simp)
      rw [hidx]
      exact hseq
  have hdisj : Disjoint X Xᶜ := by
    rw [Finset.disjoint_left]
    intro b hb hbC
    exact Finset.mem_compl.mp hbC hb
  have hunion : X ∪ Xᶜ = Finset.univ := by
    ext b
    by_cases hb : b ∈ X <;> simp [hb]
  -- `max(1, Π_m/C_m) = 1` for `3 ≤ m ≤ r`.
  have hprod_max : ∏ m ∈ Finset.Icc 3 r,
      max 1 (PiM B peel m / CM B peel m) = 1 := by
    apply Finset.prod_eq_one
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hPi : 1 ≤ PiM B peel m :=
      sec4c_one_le_prod_G (by
        intro J hJ
        exact sec4_mem_Sk.mpr (Finset.mem_filter.mp hJ).2.2.2)
    have hC : 1 ≤ CM B peel m :=
      sec4c_one_le_prod_G (Finset.filter_subset _ _)
    have hdiv_pos : 0 < PiM B peel m / CM B peel m :=
      div_pos (lt_of_lt_of_le zero_lt_one hPi)
        (lt_of_lt_of_le zero_lt_one hC)
    have hlog_le : Real.logb 2 (PiM B peel m / CM B peel m) ≤ 0 := by
      rw [sec4c_logb_pi_div gamma (fun S => rfl) peel m]
      exact (hells m hm.1 hm.2).2.2
    have hle_one : PiM B peel m / CM B peel m ≤ 1 := by
      have h := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hdiv_pos
        zero_lt_one).mp (by simpa using hlog_le)
      exact h
    exact max_eq_left hle_one
  -- `Θ_L ≤ R^{r-1}` for every `L ⊆ [r-1]`.
  obtain ⟨e, he⟩ := hterms B X Xᶜ o hdisj hunion hXcard hXc_card
  have hTheta : ∀ L ∈ (Finset.Icc 1 (r - 1)).powerset,
      Theta B X Xᶜ o L ≤ R ^ (r - 1) := by
    intro L hL
    have hLsub := Finset.mem_powerset.mp hL
    have hLcond : ∀ s ∈ L, 1 ≤ s ∧ s < r := by
      intro s hs
      have h := hLsub hs
      rw [Finset.mem_Icc] at h
      omega
    by_cases hL0 : L = ∅
    · subst hL0
      have hTheta_pos : 0 < Theta B X Xᶜ o ∅ := sec4c_theta_pos ∅
      have hle_log : Real.logb 2 (Theta B X Xᶜ o ∅) ≤
          Real.logb 2 (R ^ (r - 1)) := by
        rw [sec4c_logb_theta_empty X o gamma beta
          (fun S => rfl) (fun b => rfl), Real.logb_pow]
        have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
        rw [hcast]
        exact hDelta
      exact (Real.logb_le_logb (by norm_num) hTheta_pos
        (pow_pos hRpos _)).mp hle_log
    · have hboundL := (he L hLcond).2.2.2 R hR hrho
      have hLcard_pos : 0 < L.card :=
        Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hL0)
      exact le_trans hboundL (pow_le_pow_right₀ hR (by omega))
  -- `Ξ ≤ 2^{r-1} R^{r-1}` and `Ξ ≥ 0`.
  have hXi : Xi B X Xᶜ peel o ≤ 2 ^ (r - 1) * R ^ (r - 1) := by
    rw [sec4c_xi_eq peel o, hprod_max, one_mul]
    calc ∑ L ∈ (Finset.Icc 1 (r - 1)).powerset, Theta B X Xᶜ o L
        ≤ ∑ _L ∈ (Finset.Icc 1 (r - 1)).powerset, R ^ (r - 1) :=
          Finset.sum_le_sum hTheta
      _ = 2 ^ (r - 1) * R ^ (r - 1) := by
          rw [Finset.sum_const, Finset.card_powerset, Nat.card_Icc,
            nsmul_eq_mul]
          have hcard : r - 1 + 1 - 1 = r - 1 := by omega
          rw [hcard]
          push_cast
          ring
  have hXi_nonneg : 0 ≤ Xi B X Xᶜ peel o := by
    rw [sec4c_xi_eq peel o, hprod_max, one_mul]
    exact Finset.sum_nonneg fun L _ => (sec4c_theta_pos L).le
  -- Apply Proposition 3.3 (the hypothesis `hblock`).
  have hN := hbound B X Xᶜ peel o hdisj hunion hXcard hXc_card
  have hY2 : 2 ≤ Ybox B := by
    unfold Ybox
    exact le_max_left _ _
  have hrpow_pos : 0 < Ybox B ^ ε :=
    Real.rpow_pos_of_pos (by linarith) ε
  have hprodn_pos : 0 < ∏ b, B.n b :=
    Finset.prod_pos fun b _ => lt_of_lt_of_le zero_lt_one (hn b)
  calc (boxCount B : ℝ)
      ≤ C0 * Ybox B ^ ε * (Xi B X Xᶜ peel o * ∏ b, B.n b) := hN
    _ ≤ (C0 + 1) * Ybox B ^ ε *
          ((2 ^ (r - 1) * R ^ (r - 1)) * ∏ b, B.n b) := by
        apply mul_le_mul _ _
          (mul_nonneg hXi_nonneg hprodn_pos.le)
          (mul_nonneg (by linarith) hrpow_pos.le)
        · exact mul_le_mul_of_nonneg_right (by linarith) hrpow_pos.le
        · exact mul_le_mul_of_nonneg_right hXi hprodn_pos.le
    _ = (C0 + 1) * 2 ^ (r - 1) * Ybox B ^ ε * R ^ (r - 1) *
          ∏ b, B.n b := by ring


end

end SumsFractions
