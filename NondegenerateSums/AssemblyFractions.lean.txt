module

public import NondegenerateSums.Section3
public import NondegenerateSums.Section4
public import NondegenerateSums.Section5
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Assembly: `thm:fractions` from `prop:blockh`

Derivation of `FractionsHypothesis` (Section5.lean, line 833, exactly as
written there: the first component of `thm:fractions`, tex lines 79–87,
without the "in particular" clause, whose dropping is an announced
assembly step) from `prop_blockh` (Section 4), following the proof of
`thm:fractions` at tex lines 413–414: sort the counted solutions by the
powers of two `G_S` with `G_S ≤ g_S(q) < 2G_S`, `S ∈ 𝒮_k`; there are at
most `(1 + log₂ Y*)^(2^k)` such boxes; for a box that occurs,
`Γ_i ≤ q_i ≤ Q_i`, so `ϱ_i ≤ Q_i / n_i ≤ ρ*` and the box's `Y ≤ Y*`;
apply `prop_blockh` with `R = ρ*` and absorb
`(1 + log₂ Y*)^(2^k) ≪_{k,ε} (Y*)^ε` by replacing `ε` by `ε/2`.

The Section 3 inputs remain the explicit hypotheses `BlockHypothesis`
and `TermsHypothesis` of Section 4 (for every `r`, in particular
`r = k/2`), to be discharged from Section 3 at assembly; the result is
not claimed unconditional. No adapter and no patches: `fracCount` is
used as defined in Section 5, and its equality with the inline
`Nat.card` of the same predicate is proved by unfolding below.
Helpers are prefixed `asm_`.
-/

namespace SumsFractions

open Finset

noncomputable section

variable {k : ℕ}

/-- `fracCount` (Section5.lean) unfolded: it is literally the `Nat.card`
of the subtype cut out by the same predicate (equality proof by
unfolding, not an adapter). -/
lemma asm_fracCount_eq_nat_card (k : ℕ) (n Q : Fin k → ℝ) :
    fracCount k n Q =
      Nat.card {p : (Fin k → ℤ) × (Fin k → ℕ) //
        RationalSolution p.1 p.2 ∧ NonDegenerate p.1 p.2 ∧
        ∀ i, 0 < |p.1 i| ∧ |(p.1 i : ℝ)| ≤ n i ∧ (p.2 i : ℝ) ≤ Q i} :=
  rfl

/-- The solutions counted by `fracCount k n Q`, as a `Finset` via the
a-priori bounds `|a_i| ≤ ⌈n_i⌉₊` and `1 ≤ q_i ≤ ⌈Q_i⌉₊`. -/
noncomputable def asm_fracSolutions (k : ℕ) (n Q : Fin k → ℝ) :
    Finset ((Fin k → ℤ) × (Fin k → ℕ)) := by
  classical
  exact ((Fintype.piFinset (fun i =>
      Finset.Icc (-(⌈n i⌉₊ : ℤ)) (⌈n i⌉₊ : ℤ))) ×ˢ
    (Fintype.piFinset (fun i =>
      Finset.Icc 1 ⌈Q i⌉₊))).filter
    (fun aq => RationalSolution aq.1 aq.2 ∧ NonDegenerate aq.1 aq.2 ∧
      ∀ i, 0 < |aq.1 i| ∧ |(aq.1 i : ℝ)| ≤ n i ∧ (aq.2 i : ℝ) ≤ Q i)

lemma asm_mem_fracSolutions {n Q : Fin k → ℝ}
    {aq : (Fin k → ℤ) × (Fin k → ℕ)} :
    aq ∈ asm_fracSolutions k n Q ↔
      RationalSolution aq.1 aq.2 ∧ NonDegenerate aq.1 aq.2 ∧
        ∀ i, 0 < |aq.1 i| ∧ |(aq.1 i : ℝ)| ≤ n i ∧ (aq.2 i : ℝ) ≤ Q i := by
  classical
  unfold asm_fracSolutions
  simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
    Finset.mem_Icc]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · intro h
    refine ⟨⟨?_, ?_⟩, h⟩
    · intro i
      have hi := (h.2.2 i).2.1
      have hceil : n i ≤ (⌈n i⌉₊ : ℝ) := Nat.le_ceil _
      have habs : |(aq.1 i : ℝ)| ≤ (⌈n i⌉₊ : ℝ) := le_trans hi hceil
      have h2 := abs_le.mp habs
      exact ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩
    · intro i
      have hq1 : 1 ≤ aq.2 i := h.1.1 i
      have hqQ : (aq.2 i : ℝ) ≤ Q i := (h.2.2 i).2.2
      have hceil : Q i ≤ (⌈Q i⌉₊ : ℝ) := Nat.le_ceil _
      refine ⟨hq1, ?_⟩
      exact_mod_cast le_trans hqQ hceil

lemma asm_fracCount_eq_card (k : ℕ) (n Q : Fin k → ℝ) :
    fracCount k n Q = (asm_fracSolutions k n Q).card := by
  unfold fracCount
  rw [Nat.card_congr
      (Equiv.subtypeEquivRight (fun aq => asm_mem_fracSolutions.symm)),
    Nat.card_eq_fintype_card, Fintype.card_coe]

/-- The dyadic exponent assignment of a solution: `e_S = log₂ g_S(q)`
for `S ∈ 𝒮_k`, and `0` outside `𝒮_k` (tex line 413). -/
def asm_assign (q : Fin k → ℕ) : Finset (Fin k) → ℕ :=
  fun S => if S ∈ Sk k then Nat.log 2 (gFactor q S) else 0

/-- The box formed by an exponent assignment `e` and the `n_i` of the
theorem: `G_S = 2^(e_S)` (tex line 413). -/
def asm_box (e : Finset (Fin k) → ℕ) (n : Fin k → ℝ) (hn : ∀ i, 1 ≤ n i) :
    Box k where
  G := fun S => 2 ^ e S
  hG := fun S _ => ⟨⟨e S, rfl⟩, Nat.one_le_two_pow⟩
  n := n
  hn := hn

/-- `2 ≤ Y*` (tex line 82). -/
lemma asm_two_le_YStar (n Q : Fin k → ℝ) : 2 ≤ YStar n Q :=
  le_max_left _ _

/-- `n_i ≤ Y*`. -/
lemma asm_n_le_YStar [Nonempty (Fin k)] (n Q : Fin k → ℝ) (i : Fin k) :
    n i ≤ YStar n Q := by
  unfold YStar
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans ?_ (le_max_right _ _)
  exact le_ciSup (Set.finite_range _).bddAbove i

/-- `Q_i ≤ Y*`. -/
lemma asm_Q_le_YStar [Nonempty (Fin k)] (n Q : Fin k → ℝ) (i : Fin k) :
    Q i ≤ YStar n Q := by
  unfold YStar
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans ?_ (le_max_left _ _)
  exact le_ciSup (Set.finite_range _).bddAbove i

/-- `1 ≤ ρ*` (tex line 82). -/
lemma asm_one_le_rhoStar (n Q : Fin k → ℝ) : 1 ≤ rhoStar n Q :=
  le_max_left _ _

/-- `Q_i / n_i ≤ ρ*`. -/
lemma asm_div_le_rhoStar (n Q : Fin k → ℝ) (i : Fin k) :
    Q i / n i ≤ rhoStar n Q := by
  have : Nonempty (Fin k) := ⟨i⟩
  unfold rhoStar
  refine le_trans (b := ⨆ j, Q j / n j) ?_ (le_max_right _ _)
  exact le_ciSup (Set.finite_range (fun j => Q j / n j)).bddAbove i

/-- For `S ∈ 𝒮_k`, the dyadic size of `g_S(q)` brackets it:
`G_S ≤ g_S(q) < 2G_S` (tex line 413). -/
lemma asm_dyadic {q : Fin k → ℕ} {S : Finset (Fin k)} (hS : S ∈ Sk k) :
    2 ^ asm_assign q S ≤ gFactor q S ∧
      gFactor q S < 2 * 2 ^ asm_assign q S := by
  unfold asm_assign
  rw [if_pos hS]
  constructor
  · exact Nat.pow_log_le_self 2 (gFactor_pos q S).ne'
  · have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (gFactor q S)
    rwa [pow_succ'] at h

/-- `Γ_i ≤ q_i` for the box of a solution's dyadic assignment: each
`G_S ≤ g_S(q)` for `S ∈ 𝒮_k` containing `i`, and
`∏_{S ∈ 𝒮_k, i ∈ S} g_S(q) ≤ ∏_{S ∋ i} g_S(q) = q_i`
(`lem:factors` (i), tex line 413: `Γ_i ≤ q_i`). -/
lemma asm_Gamma_le_q {q : Fin k → ℕ} (hq : ∀ i, 0 < q i)
    (n : Fin k → ℝ) (hn : ∀ i, 1 ≤ n i) (i : Fin k) :
    Gamma (asm_box (asm_assign q) n hn) i ≤ (q i : ℝ) := by
  have hprod_nat :
      ∏ S ∈ (Sk k).filter (fun S => i ∈ S), gFactor q S ≤ q i := by
    rw [lem_factors_i hq i]
    apply Finset.prod_le_prod_of_subset_of_one_le
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
      exact ⟨Finset.subset_univ S, hS.2⟩
    · intro S _ _
      exact gFactor_pos q S
  have hGamma :
      Gamma (asm_box (asm_assign q) n hn) i ≤
        ((∏ S ∈ (Sk k).filter (fun S => i ∈ S), gFactor q S : ℕ) : ℝ) := by
    unfold Gamma asm_box
    push_cast
    apply Finset.prod_le_prod₀
    · intro S _
      positivity
    · intro S hS
      have hSk : S ∈ Sk k := (Finset.mem_filter.mp hS).1
      exact_mod_cast (asm_dyadic hSk).1
  exact le_trans hGamma (by exact_mod_cast hprod_nat)

/-- Fibre counting: image card `≤ B`, each fibre card `≤ D`, `D ≥ 0`
implies total card `≤ B * D`. -/
lemma asm_card_le_of_fibers {α β : Type*} [DecidableEq β]
    {s : Finset α} {proj : α → β} {B D : ℝ} (hD : 0 ≤ D)
    (himage : ((s.image proj).card : ℝ) ≤ B)
    (hfiber : ∀ t ∈ s.image proj,
      ((s.filter (fun x => proj x = t)).card : ℝ) ≤ D) :
    (s.card : ℝ) ≤ B * D := by
  classical
  have hcard : s.card
      = ∑ t ∈ s.image proj, (s.filter (fun x => proj x = t)).card :=
    Finset.card_eq_sum_card_fiberwise
      (fun x hx => Finset.mem_image_of_mem proj hx)
  calc (s.card : ℝ)
      = ∑ t ∈ s.image proj,
          ((s.filter (fun x => proj x = t)).card : ℝ) := by
        rw [hcard]; push_cast; rfl
    _ ≤ ∑ _t ∈ s.image proj, D := Finset.sum_le_sum hfiber
    _ = ((s.image proj).card : ℝ) * D := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ B * D := mul_le_mul_of_nonneg_right himage hD

/-- `thm:fractions` (first component, tex lines 79–87 and proof
413–414) derived from `prop_blockh`: `FractionsHypothesis` exactly as
written in Section5.lean:833, conditional on the explicit Section 3
hypotheses `BlockHypothesis`/`TermsHypothesis` (for `r = k/2` in
particular), to be discharged from Section 3 at assembly. -/
theorem fractionsHypothesis_of_block_terms
    (hblock : ∀ r : ℕ, BlockHypothesis r)
    (hterms : ∀ r : ℕ, TermsHypothesis r) :
    FractionsHypothesis := by
  intro k hk_even hk6 ε hε
  obtain ⟨r, hr⟩ := hk_even
  have hk2 : k = 2 * r := by omega
  subst hk2
  have hr3 : 3 ≤ r := by omega
  obtain ⟨C1, hC1, hbox⟩ :=
    prop_blockh hr3 (hblock r) (hterms r) (ε / 2) (by linarith)
  obtain ⟨C2, hC2, hlog⟩ := s5_log_pow_le (2 ^ (2 * r)) (show (0:ℝ) < ε / 2 by linarith)
  have hlog2pos : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C1 * C2 * (Real.log 2)⁻¹ ^ (2 ^ (2 * r)), by positivity, ?_⟩
  intro n Q hn hQ
  haveI : Nonempty (Fin (2 * r)) := ⟨⟨0, by omega⟩⟩
  set Y : ℝ := YStar n Q with hYdef
  set rho : ℝ := rhoStar n Q with hrhodef
  have hY2 : 2 ≤ Y := asm_two_le_YStar n Q
  have hYpos : 0 < Y := by linarith
  have hrho1 : 1 ≤ rho := asm_one_le_rhoStar n Q
  have hprod_pos : 0 < ∏ i, n i :=
    Finset.prod_pos (fun i _ => by linarith [hn i])
  -- The bound for one occurring box (tex line 414).
  set D : ℝ := C1 * Y ^ (ε / 2) * rho ^ (((2 * r : ℕ) : ℝ) / 2 - 1) *
    ∏ i, n i with hDdef
  have hDnn : 0 ≤ D := by
    rw [hDdef]
    positivity
  have hfiber : ∀ e ∈ (asm_fracSolutions (2 * r) n Q).image
        (fun aq => asm_assign aq.2),
      (((asm_fracSolutions (2 * r) n Q).filter
        (fun aq => asm_assign aq.2 = e)).card : ℝ) ≤ D := by
    intro e he
    obtain ⟨aq, haq_mem, heq⟩ := Finset.mem_image.mp he
    subst heq
    have haq := asm_mem_fracSolutions.mp haq_mem
    have hqpos : ∀ i, 0 < aq.2 i := haq.1.1
    set B : Box (2 * r) := asm_box (asm_assign aq.2) n hn with hBdef
    -- The fibre is contained in the solutions counted by `N(𝔅)`.
    have hsub : (asm_fracSolutions (2 * r) n Q).filter
          (fun aq' => asm_assign aq'.2 = asm_assign aq.2) ⊆
        boxSolutions B := by
      intro aq' haq'
      have haq'_mem := (Finset.mem_filter.mp haq').1
      have haq'_eq := (Finset.mem_filter.mp haq').2
      have haq' := asm_mem_fracSolutions.mp haq'_mem
      rw [mem_boxSolutions]
      refine ⟨haq'.1, haq'.2.1, ?_, fun i => (haq'.2.2 i).2.1⟩
      intro S hS
      have hd := asm_dyadic (q := aq'.2) hS
      have hG : B.G S = 2 ^ asm_assign aq'.2 S := by
        show 2 ^ asm_assign aq.2 S = 2 ^ asm_assign aq'.2 S
        rw [haq'_eq]
      rw [hG]
      exact hd
    have hfiber_le : (((asm_fracSolutions (2 * r) n Q).filter
          (fun aq' => asm_assign aq'.2 = asm_assign aq.2)).card : ℝ) ≤
        (boxCount B : ℝ) := by
      rw [boxCount_eq_card_boxSolutions]
      exact_mod_cast Finset.card_le_card hsub
    -- For this occurring box, `Γ_i ≤ q_i ≤ Q_i`, so `ϱ_i ≤ ρ*` and
    -- the box's `Y ≤ Y*` (tex line 414).
    have hGammaQ : ∀ i, Gamma B i ≤ Q i := by
      intro i
      exact le_trans (asm_Gamma_le_q hqpos n hn i) (haq.2.2 i).2.2
    have hvarrho : ∀ i, varrho B i ≤ rho := by
      intro i
      unfold varrho
      refine le_trans ?_ (asm_div_le_rhoStar n Q i)
      exact div_le_div_of_nonneg_right (hGammaQ i) (show (0:ℝ) ≤ n i by linarith [hn i])
    have hYbox : Ybox B ≤ Y := by
      unfold Ybox
      apply max_le hY2
      apply max_le
      · apply ciSup_le
        intro i
        exact le_trans (hGammaQ i) (asm_Q_le_YStar n Q i)
      · apply ciSup_le
        intro i
        exact asm_n_le_YStar n Q i
    have hbound := hbox B rho hrho1 hvarrho
    refine le_trans hfiber_le (le_trans hbound ?_)
    rw [hDdef]
    have hexp : (((2 * r : ℕ) : ℝ) / 2 - 1) = ((r - 1 : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub (show 1 ≤ r by omega)]
      ring
    have hrho_pow : rho ^ (r - 1) = rho ^ (((2 * r : ℕ) : ℝ) / 2 - 1) := by
      rw [hexp, Real.rpow_natCast]
    rw [hrho_pow]
    apply mul_le_mul_of_nonneg_right _ hprod_pos.le
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by linarith) _)
    apply mul_le_mul_of_nonneg_left _ hC1.le
    exact Real.rpow_le_rpow (by
      have := B.two_le_Y; linarith) hYbox (by linarith)
  -- The number of occurring boxes is at most `(1 + log₂ Y*)^(2^k)`
  -- (tex line 413).
  set M : ℕ := Nat.log 2 ⌊Y⌋₊ + 1 with hMdef
  have himage_nat :
      ((asm_fracSolutions (2 * r) n Q).image
        (fun aq => asm_assign aq.2)).card ≤ M ^ (2 ^ (2 * r)) := by
    have hsub : (asm_fracSolutions (2 * r) n Q).image
          (fun aq => asm_assign aq.2) ⊆
        Fintype.piFinset (fun S : Finset (Fin (2 * r)) =>
          if S ∈ Sk (2 * r) then Finset.range M else {0}) := by
      intro e he
      obtain ⟨aq, haq_mem, heq⟩ := Finset.mem_image.mp he
      subst heq
      have haq := asm_mem_fracSolutions.mp haq_mem
      rw [Fintype.mem_piFinset]
      intro S
      by_cases hS : S ∈ Sk (2 * r)
      · rw [if_pos hS, Finset.mem_range]
        -- `g_S(q) ≤ q_i ≤ Q_i ≤ Y*` for `i ∈ S`, so
        -- `log₂ g_S(q) ≤ log₂ ⌊Y*⌋₊ < M`.
        have hScard : 2 ≤ S.card := mem_Sk.mp hS
        obtain ⟨i, hiS⟩ : S.Nonempty :=
          Finset.card_pos.mp (by omega)
        have hg_le_q : gFactor aq.2 S ≤ aq.2 i := by
          rw [lem_factors_i haq.1.1 i]
          apply Finset.single_le_prod (fun T _ => gFactor_pos aq.2 T)
          simp only [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.subset_univ S, hiS⟩
        have hg_le_Y : (gFactor aq.2 S : ℝ) ≤ Y :=
          le_trans (by exact_mod_cast hg_le_q)
            (le_trans (haq.2.2 i).2.2 (asm_Q_le_YStar n Q i))
        have hg_le_floor : gFactor aq.2 S ≤ ⌊Y⌋₊ := Nat.le_floor hg_le_Y
        have hlog_le : Nat.log 2 (gFactor aq.2 S) ≤ Nat.log 2 ⌊Y⌋₊ :=
          Nat.log_mono_right hg_le_floor
        unfold asm_assign
        rw [if_pos hS]
        omega
      · rw [if_neg hS, Finset.mem_singleton]
        unfold asm_assign
        rw [if_neg hS]
    refine le_trans (Finset.card_le_card hsub) ?_
    rw [Fintype.card_piFinset]
    have hprod : ∏ S : Finset (Fin (2 * r)),
          (if S ∈ Sk (2 * r) then Finset.range M else {0}).card =
        M ^ (Sk (2 * r)).card := by
      rw [← Finset.prod_subset (Finset.subset_univ (Sk (2 * r)))
        (fun S _ hS => by rw [if_neg hS]; simp)]
      rw [Finset.prod_congr rfl (g := fun _ => M)
        (fun S hS => by rw [if_pos hS, Finset.card_range])]
      exact Finset.prod_const M
    rw [hprod]
    apply Nat.pow_le_pow_right (by omega)
    refine le_trans (Finset.card_le_card (s := Sk (2 * r))
      (t := Finset.univ.powerset) ?_) ?_
    · intro S _
      simp
    · simp
  have hM_le : (M : ℝ) ≤ 1 + Real.logb 2 Y := by
    have hfloor2 : 2 ≤ ⌊Y⌋₊ := Nat.le_floor (by exact_mod_cast hY2)
    have hpow : (2:ℝ) ^ (Nat.log 2 ⌊Y⌋₊ : ℝ) ≤ Y := by
      rw [Real.rpow_natCast]
      have h1 : 2 ^ Nat.log 2 ⌊Y⌋₊ ≤ ⌊Y⌋₊ :=
        Nat.pow_log_le_self 2 (by omega)
      have h2 : (⌊Y⌋₊ : ℝ) ≤ Y := Nat.floor_le (by linarith)
      exact le_trans (by exact_mod_cast h1) h2
    have hlog_le : (Nat.log 2 ⌊Y⌋₊ : ℝ) ≤ Real.logb 2 Y :=
      (Real.le_logb_iff_rpow_le (by norm_num) hYpos).mpr hpow
    rw [hMdef]
    push_cast
    linarith
  have himage : (((asm_fracSolutions (2 * r) n Q).image
        (fun aq => asm_assign aq.2)).card : ℝ) ≤
      (Real.log 2)⁻¹ ^ (2 ^ (2 * r)) * (C2 * Y ^ (ε / 2)) := by
    have h1 : (((asm_fracSolutions (2 * r) n Q).image
          (fun aq => asm_assign aq.2)).card : ℝ) ≤
        (1 + Real.logb 2 Y) ^ (2 ^ (2 * r)) := by
      refine le_trans (b := (M : ℝ) ^ (2 ^ (2 * r))) (by exact_mod_cast himage_nat) ?_
      push_cast
      exact pow_le_pow_left₀ (by positivity) hM_le _
    have hbase : 1 + Real.logb 2 Y ≤
        (Real.log 2)⁻¹ * (1 + Real.log (2 * Y)) := by
      have hlogY : Real.logb 2 Y = Real.log Y / Real.log 2 := rfl
      rw [hlogY, Real.log_mul (by norm_num) hYpos.ne']
      have hinv : (0:ℝ) ≤ (Real.log 2)⁻¹ := by positivity
      have heq : (Real.log 2)⁻¹ * (1 + (Real.log 2 + Real.log Y)) =
          (Real.log 2)⁻¹ + 1 + Real.log Y / Real.log 2 := by
        field_simp
        ring
      rw [heq]
      linarith
    have hbase_nn : (0:ℝ) ≤ 1 + Real.logb 2 Y := by
      have : (0:ℝ) ≤ Real.logb 2 Y :=
        Real.logb_nonneg (by norm_num) (by linarith)
      linarith
    refine le_trans h1 ?_
    calc (1 + Real.logb 2 Y) ^ (2 ^ (2 * r))
        ≤ ((Real.log 2)⁻¹ * (1 + Real.log (2 * Y))) ^ (2 ^ (2 * r)) :=
          pow_le_pow_left₀ hbase_nn hbase _
      _ = (Real.log 2)⁻¹ ^ (2 ^ (2 * r)) *
            (1 + Real.log (2 * Y)) ^ (2 ^ (2 * r)) := mul_pow _ _ _
      _ ≤ (Real.log 2)⁻¹ ^ (2 ^ (2 * r)) * (C2 * Y ^ (ε / 2)) :=
          mul_le_mul_of_nonneg_left (hlog Y (by linarith)) (by positivity)
  -- Assemble (tex line 414): replacing `ε` by `ε/2` absorbs the
  -- logarithmic factor.
  have hcount : ((asm_fracSolutions (2 * r) n Q).card : ℝ) ≤
      ((Real.log 2)⁻¹ ^ (2 ^ (2 * r)) * (C2 * Y ^ (ε / 2))) * D :=
    asm_card_le_of_fibers hDnn himage hfiber
  rw [asm_fracCount_eq_card]
  refine le_trans hcount ?_
  have hYY : Y ^ (ε / 2) * Y ^ (ε / 2) = Y ^ ε := by
    rw [← Real.rpow_add hYpos]
    congr 1
    ring
  rw [hDdef]
  calc ((Real.log 2)⁻¹ ^ (2 ^ (2 * r)) * (C2 * Y ^ (ε / 2))) *
        (C1 * Y ^ (ε / 2) * rho ^ (((2 * r : ℕ) : ℝ) / 2 - 1) *
          ∏ i, n i)
      = (C1 * C2 * (Real.log 2)⁻¹ ^ (2 ^ (2 * r))) *
          (Y ^ (ε / 2) * Y ^ (ε / 2)) *
          rho ^ (((2 * r : ℕ) : ℝ) / 2 - 1) * ∏ i, n i := by ring
    _ = (C1 * C2 * (Real.log 2)⁻¹ ^ (2 ^ (2 * r))) * Y ^ ε *
          rho ^ (((2 * r : ℕ) : ℝ) / 2 - 1) * ∏ i, n i := by
        rw [hYY]
    _ ≤ (C1 * C2 * (Real.log 2)⁻¹ ^ (2 ^ (2 * r))) * Y ^ ε *
          rho ^ (((2 * r : ℕ) : ℝ) / 2 - 1) * ∏ i, n i := le_rfl

end

end SumsFractions
