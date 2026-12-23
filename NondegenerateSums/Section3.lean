import NondegenerateSums.Section2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Section 3: the two halves

Section 3 of the paper (see `Defs.lean` for the reference): Lemma 3.1 (`lem_sideA`), Lemma 3.2
(`lem_sideB`), Proposition 3.3 (`prop_block`) and Lemma 3.4 (`lem_terms`).

The definitions of the paper used here (`Sk`, `Box`, `Gamma`, `varrho`, `Ybox`, `boxCount`,
`Cross`, `DX`, `Peeling`, `Pm`, `Tm`, `PiM`, `CM`, `OrderOf`, `Ztail`, `Tprime`, `Ks`, `Cs`,
`omega`, `Theta`, `RationalSolution`, `NonDegenerate`, `fracSum`, `gFactor`) are those of
`Defs.lean`.

Definitions of this file, which serve the statements and proofs of Section 3 only:
* `Partition`: a partition `[k] = X ⊔ Z` with `|X| = |Z| = r`;
* `crossSets`, `internalSets`, `relevantA`, `relevantB`: subfamilies of `Sk` (`crossSets` through
  `Cross` of `Defs.lean`);
* `Coord`, `gval`, `aval`, `qOf`: a family of integers `g_S`, `a_b` is a function on the
  coordinates `Finset (Fin k) ⊕ Fin k`, zero outside the coordinates of the family;
* `SideACond`, `SideBCond`, `sideAFamilies`, `sideBFamilies`: the conditions of Lemmas 3.1 and 3.2
  and the finite sets of the families that satisfy them (`mem_sideAFamilies`,
  `mem_sideBFamilies`); the number of families of the paper is the cardinality of these sets;
* `boxSolutions`: the finite set of the solutions counted by `boxCount`
  (`boxCount_eq_card_boxSolutions`), and the maps `encX`, `encZ` from solutions to families;
* `eL`: the exponents `e_L(S)` of Lemma 3.4, given by the formula of the paper's proof; the lemma
  itself only says that such integers exist.

Indices. The index `s` of the paper (`j_s`, `Z_s`, `K_s`, `C'_s`, `1 ≤ s ≤ r`) is a natural number
in `Defs.lean`. The auxiliary results `Theta_eq` and `Theta_le` take `1 ≤ s ≤ r` for `s ∈ L`; the
statement `lem_terms` takes `1 ≤ s < r`, that is `L ⊆ [r-1]` as in the paper. The proof of
Lemma 3.2 counts step by step with an index `s : Fin r`, which stands for the paper's index
`s.val + 1`: it writes `o.j (s.val + 1)`, `Ztail o (s.val + 1)`, `Ks B o (s.val + 1)`,
`Cs B o (s.val + 1)` and `Tprime o (s.val + 1)`. The statements `lem_sideB` and `prop_block` have
the product `∏ s ∈ Finset.Icc 1 (r - 1), …` of the paper.

The paper's `≪_{k,ε}` (Section 3.1: the implied constants depend on `k` and `ε` only) is: for
every `ε > 0` there is a constant `C`, chosen before the box, the partition, the peeling and the
order, such that the count is at most `C * Y^ε *` (the right-hand side of the paper).
-/

namespace SumsFractions

open Finset

variable {k r : ℕ}


/-! ### Helper lemmas (divisor bound, sequential counting, p-adic core,
congruence lattice) -/

/-- The divisor bound (1.2): `τ(z) ≪_ε z ^ ε`. -/
theorem divisor_card_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℕ, 1 ≤ z → (z.divisors.card : ℝ) ≤ C * (z : ℝ) ^ ε := by
  classical
  -- `A = 2 ^ ε > 1`; for every prime `p ≥ 2` and exponent `e`,
  -- `e + 1 ≤ C₀ * p ^ (ε * e)` with `C₀ = A / (A - 1)`, while for the
  -- "large" primes with `2 ≤ p ^ ε` the constant can be taken to be `1`.
  -- There are only boundedly many small primes, so the accumulated
  -- constant `C₀ ^ (#small primes)` is bounded independently of `z`.
  set A : ℝ := (2 : ℝ) ^ ε with hAdef
  have hA : 1 < A := Real.one_lt_rpow one_lt_two hε
  set C₀ : ℝ := A / (A - 1) with hC₀def
  have hC₀pos : 0 < C₀ := by positivity
  have hC₀ge : 1 ≤ C₀ := by
    rw [hC₀def, le_div_iff₀ (by linarith : (0 : ℝ) < A - 1)]
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 : ℝ) ^ (1 / ε))
  refine ⟨C₀ ^ N, pow_nonneg hC₀pos.le N, fun z hz => ?_⟩
  have hz0 : z ≠ 0 := by omega
  -- Factorisation formula for the divisor count.
  have htau : (z.divisors.card : ℝ)
      = ∏ p ∈ z.primeFactors, ((z.factorization p + 1 : ℕ) : ℝ) := by
    rw [Nat.card_divisors hz0]
    push_cast
    rfl
  -- Pointwise bound for each prime factor.
  have hpoint : ∀ p ∈ z.primeFactors,
      ((z.factorization p + 1 : ℕ) : ℝ)
        ≤ (if (2 : ℝ) ≤ (p : ℝ) ^ ε then 1 else C₀)
            * (p : ℝ) ^ (ε * (z.factorization p : ℝ)) := by
    intro p hp
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : 2 ≤ p := hpprime.two_le
    set e : ℕ := z.factorization p with hedef
    -- `(p ^ ε) ^ e = p ^ (ε * e)`.
    have hpow : ((p : ℝ) ^ ε) ^ e = (p : ℝ) ^ (ε * (e : ℝ)) := by
      rw [← Real.rpow_natCast ((p : ℝ) ^ ε) e,
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ p)]
    by_cases hlarge : (2 : ℝ) ≤ (p : ℝ) ^ ε
    · simp only [hlarge, ite_true, one_mul]
      rw [← hpow]
      have h1 : e + 1 ≤ 2 ^ e := Nat.lt_two_pow_self
      calc ((e + 1 : ℕ) : ℝ) ≤ ((2 ^ e : ℕ) : ℝ) := by exact_mod_cast h1
        _ = (2 : ℝ) ^ e := by push_cast; ring
        _ ≤ ((p : ℝ) ^ ε) ^ e :=
            pow_le_pow_left₀ (by norm_num) hlarge e
    · simp only [hlarge, ite_false]
      -- General bound via `e + 1 ≤ A ^ (e + 1) / (A - 1) = C₀ * A ^ e`
      -- and `A ^ e = 2 ^ (ε * e) ≤ p ^ (ε * e)`.
      have hgen : ((e + 1 : ℕ) : ℝ) ≤ C₀ * A ^ e := by
        have h := Nat.cast_le_pow_div_sub (α := ℝ) hA (e + 1)
        refine h.trans_eq ?_
        rw [hC₀def, pow_succ']
        field_simp
      refine hgen.trans (mul_le_mul_of_nonneg_left ?_ hC₀pos.le)
      have hAe : A ^ e = (2 : ℝ) ^ (ε * (e : ℝ)) := by
        rw [hAdef, ← Real.rpow_natCast ((2 : ℝ) ^ ε) e,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [hAe]
      exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp2)
        (mul_nonneg hε.le (Nat.cast_nonneg e))
  -- Product of the constants: `C₀` raised to the number of small primes.
  have hsmall_card :
      (z.primeFactors.filter (fun p : ℕ => ¬ (2 : ℝ) ≤ (p : ℝ) ^ ε)).card ≤ N := by
    refine (Finset.card_le_card ?_).trans_eq (Finset.card_range N)
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_range]
    by_contra hple
    push Not at hple
    have hlt : (2 : ℝ) ^ (1 / ε) < (p : ℝ) :=
      hN.trans_le (by exact_mod_cast hple)
    have hlt2 : ((2 : ℝ) ^ (1 / ε)) ^ ε < (p : ℝ) ^ ε :=
      Real.rpow_lt_rpow (by positivity) hlt hε
    have h2 : ((2 : ℝ) ^ (1 / ε)) ^ ε = 2 := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        one_div_mul_cancel hε.ne', Real.rpow_one]
    rw [h2] at hlt2
    exact hp.2 hlt2.le
  have hconst : (∏ p ∈ z.primeFactors,
        (if (2 : ℝ) ≤ (p : ℝ) ^ ε then (1 : ℝ) else C₀)) ≤ C₀ ^ N := by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    exact pow_le_pow_right₀ hC₀ge hsmall_card
  -- Product of the prime-power terms is `z ^ ε`.
  have hprod : (∏ p ∈ z.primeFactors, (p : ℝ) ^ (ε * (z.factorization p : ℝ)))
      = (z : ℝ) ^ ε := by
    have hterm : ∀ p ∈ z.primeFactors,
        (p : ℝ) ^ (ε * (z.factorization p : ℝ))
          = ((p : ℝ) ^ z.factorization p) ^ ε := by
      intro p _
      rw [mul_comm ε (z.factorization p : ℝ), ← Real.rpow_natCast (p : ℝ),
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ p)]
    rw [Finset.prod_congr rfl hterm,
      Real.finsetProd_rpow _ _ (fun p _ => by positivity) ε]
    congr 1
    have hzprod : ∏ p ∈ z.primeFactors, p ^ z.factorization p = z := by
      have h := Nat.prod_factorization_pow_eq_self hz0
      simpa [Finsupp.prod, Nat.support_factorization] using h
    have hcast : (∏ p ∈ z.primeFactors, (p : ℝ) ^ z.factorization p)
        = ((∏ p ∈ z.primeFactors, p ^ z.factorization p : ℕ) : ℝ) := by
      push_cast
      rfl
    rw [hcast, hzprod]
  calc (z.divisors.card : ℝ)
      = ∏ p ∈ z.primeFactors, ((z.factorization p + 1 : ℕ) : ℝ) := htau
    _ ≤ ∏ p ∈ z.primeFactors,
          (if (2 : ℝ) ≤ (p : ℝ) ^ ε then (1 : ℝ) else C₀)
            * (p : ℝ) ^ (ε * (z.factorization p : ℝ)) :=
        Finset.prod_le_prod₀ (fun p _ => by positivity) hpoint
    _ = (∏ p ∈ z.primeFactors,
          (if (2 : ℝ) ≤ (p : ℝ) ^ ε then (1 : ℝ) else C₀))
          * ∏ p ∈ z.primeFactors, (p : ℝ) ^ (ε * (z.factorization p : ℝ)) :=
        Finset.prod_mul_distrib
    _ ≤ C₀ ^ N * (z : ℝ) ^ ε := by
        rw [hprod]
        exact mul_le_mul_of_nonneg_right hconst
          (Real.rpow_nonneg (Nat.cast_nonneg z) ε)

/-- A family of tuples of positive integers with fixed product `h` has at
most `τ(h) ^ (number of coordinates)` elements, since each coordinate
divides `h`. -/
theorem card_le_divisor_pow_of_prod_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : Finset (ι → ℕ)} {h : ℕ}
    (hs : ∀ g ∈ s, (∀ i, 1 ≤ g i) ∧ ∏ i, g i = h) :
    s.card ≤ h.divisors.card ^ Fintype.card ι := by
  by_cases hsempty : s = ∅
  · simp [hsempty]
  obtain ⟨g₀, hg₀⟩ := Finset.nonempty_of_ne_empty hsempty
  have hh : h ≠ 0 := by
    have hpos : 0 < ∏ i, g₀ i :=
      Finset.prod_pos (fun i _ => (hs g₀ hg₀).1 i)
    rw [(hs g₀ hg₀).2] at hpos
    omega
  have hmaps : ∀ g ∈ s, g ∈ Fintype.piFinset (fun _ => h.divisors) := by
    intro g hg
    rw [Fintype.mem_piFinset]
    intro i
    rw [Nat.mem_divisors]
    refine ⟨?_, hh⟩
    have hdvd : g i ∣ ∏ j, g j := Finset.dvd_prod_of_mem g (Finset.mem_univ i)
    rwa [(hs g hg).2] at hdvd
  calc s.card ≤ (Fintype.piFinset (fun _ => h.divisors)).card :=
        Finset.card_le_card_of_injOn id hmaps (fun a _ b _ hab => hab)
    _ = h.divisors.card ^ Fintype.card ι := by
        rw [Fintype.card_piFinset]
        simp

/-- Sequential block counting: if the values on the blocks determine an
element of `s`, and the number of possibilities for each block given the
previous blocks is at most the corresponding bound, then
`|s| ≤ ∏ (bounds)`. -/
theorem card_le_prod_block_bounds {Coord : Type*} [DecidableEq Coord]
    [DecidableEq (Coord → ℤ)]
    {s : Finset (Coord → ℤ)} {blocks : List (Finset Coord × ℝ)}
    (hB : ∀ b ∈ blocks, 0 ≤ b.2)
    (hdet : ∀ f ∈ s, ∀ g ∈ s, (∀ b ∈ blocks, ∀ c ∈ b.1, f c = g c) → f = g)
    (hbound : ∀ (pre : List (Finset Coord × ℝ)) (b : Finset Coord × ℝ)
        (post : List (Finset Coord × ℝ)), blocks = pre ++ b :: post →
        ∀ f ∈ s,
          ((s.filter (fun g => ∀ b' ∈ pre, ∀ c ∈ b'.1, g c = f c)).image
            (fun g c => if c ∈ b.1 then g c else 0)).card ≤ b.2) :
    (s.card : ℝ) ≤ (blocks.map Prod.snd).prod := by
  induction blocks generalizing s with
  | nil =>
      simp only [List.map_nil, List.prod_nil]
      by_cases hsempty : s = ∅
      · simp [hsempty]
      obtain ⟨f₀, hf₀⟩ := Finset.nonempty_of_ne_empty hsempty
      have hsub : s ⊆ {f₀} := by
        intro f hf
        rw [Finset.mem_singleton]
        exact hdet f hf f₀ hf₀ (fun b hb => by simp at hb)
      have := Finset.card_le_card hsub
      simp at this
      exact_mod_cast this
  | cons b blocks ih =>
      -- Projection onto the first block.
      set proj : (Coord → ℤ) → (Coord → ℤ) :=
        fun g c => if c ∈ b.1 then g c else 0 with hproj
      set T : Finset (Coord → ℤ) := s.image proj with hT
      -- Number of possibilities for the first block.
      have hTcard : (T.card : ℝ) ≤ b.2 := by
        by_cases hsempty : s = ∅
        · simp [hT, hsempty, hB b (by simp)]
        obtain ⟨f₀, hf₀⟩ := Finset.nonempty_of_ne_empty hsempty
        have h := hbound [] b blocks rfl f₀ hf₀
        have hfilter : s.filter (fun g => ∀ b' ∈ ([] : List (Finset Coord × ℝ)),
            ∀ c ∈ b'.1, g c = f₀ c) = s := by
          apply Finset.filter_true_of_mem
          intro g _
          simp
        rw [hfilter] at h
        exact h
      -- Tail product is nonnegative.
      have htail_nonneg : 0 ≤ (blocks.map Prod.snd).prod := by
        apply List.prod_nonneg
        intro x hx
        obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hx
        exact hB b' (List.mem_cons_of_mem b hb')
      -- Each fibre over a value of the first-block projection satisfies
      -- the hypotheses for the tail blocks.
      have hfiber : ∀ t ∈ T,
          ((s.filter (fun g => proj g = t)).card : ℝ)
            ≤ (blocks.map Prod.snd).prod := by
        intro t _
        apply ih (s := s.filter (fun g => proj g = t))
        · intro b' hb'
          exact hB b' (List.mem_cons_of_mem b hb')
        · intro f hf g hg hagree
          rw [Finset.mem_filter] at hf hg
          apply hdet f hf.1 g hg.1
          intro b' hb'
          rcases List.mem_cons.mp hb' with rfl | hb'
          · intro c hc
            have hfc : f c = proj f c := by simp [hproj, hc]
            have hgc : g c = proj g c := by simp [hproj, hc]
            rw [hfc, hgc, hf.2, hg.2]
          · exact hagree b' hb'
        · intro pre b' post hblocks f hf
          rw [Finset.mem_filter] at hf
          have h := hbound (b :: pre) b' post (by rw [hblocks]; rfl) f hf.1
          -- The two filtered sets coincide: agreement with `f` on the
          -- first block is exactly membership in the fibre.
          have hfilter_eq :
              (s.filter (fun g => proj g = t)).filter
                  (fun g => ∀ b'' ∈ pre, ∀ c ∈ b''.1, g c = f c)
                = s.filter (fun g => ∀ b'' ∈ b :: pre, ∀ c ∈ b''.1, g c = f c) := by
            ext g
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨⟨hg, hgt⟩, hagree⟩
              refine ⟨hg, fun b'' hb'' => ?_⟩
              rcases List.mem_cons.mp hb'' with rfl | hb''
              · intro c hc
                have hgc : g c = proj g c := by simp [hproj, hc]
                have hfc : f c = proj f c := by simp [hproj, hc]
                rw [hgc, hfc, hgt, hf.2]
              · exact hagree b'' hb''
            · rintro ⟨hg, hagree⟩
              have hagree_b : ∀ c ∈ b.1, g c = f c := hagree b (by simp)
              have hgt : proj g = t := by
                rw [← hf.2]
                funext c
                by_cases hc : c ∈ b.1
                · simp [hproj, hc, hagree_b c hc]
                · simp [hproj, hc]
              exact ⟨⟨hg, hgt⟩,
                fun b'' hb'' => hagree b'' (List.mem_cons_of_mem b hb'')⟩
          rw [hfilter_eq]
          exact h
      -- Assemble: `|s| = ∑_{t ∈ T} |fibre t| ≤ |T| * (tail product)
      -- ≤ b.2 * (tail product)`.
      have hcard : s.card
          = ∑ t ∈ T, (s.filter (fun g => proj g = t)).card :=
        Finset.card_eq_sum_card_fiberwise
          (fun g hg => Finset.mem_image_of_mem proj hg)
      calc (s.card : ℝ)
          = ∑ t ∈ T, ((s.filter (fun g => proj g = t)).card : ℝ) := by
            rw [hcard]
            push_cast
            rfl
        _ ≤ ∑ _t ∈ T, (blocks.map Prod.snd).prod :=
            Finset.sum_le_sum hfiber
        _ = (T.card : ℝ) * (blocks.map Prod.snd).prod := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ b.2 * (blocks.map Prod.snd).prod :=
            mul_le_mul_of_nonneg_right hTcard htail_nonneg
        _ = ((b :: blocks).map Prod.snd).prod := by
            simp [List.map_cons, List.prod_cons]


/-- The paper's `q_b = ∏_{S ∈ 𝒮, b ∈ S} g_S`. -/
def qOf (𝒮 : Finset (Finset (Fin k))) (g : Finset (Fin k) → ℕ) (b : Fin k) : ℕ :=
  ∏ S ∈ 𝒮.filter (fun S => b ∈ S), g S

/-- Factorization is monotone under divisibility (nonzero arguments). -/
lemma factorization_le_of_dvd {m n p : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (h : m ∣ n) :
    m.factorization p ≤ n.factorization p :=
  (Nat.factorization_le_iff_dvd hm hn).mpr h p

/-- `v_p(t) ≥ -v_p(t.den)` for `t ≠ 0`. -/
lemma neg_den_factorization_le_padicValRat {p : ℕ} (hp : p.Prime) {t : ℚ} (ht : t ≠ 0) :
    -((t.den.factorization p : ℤ)) ≤ padicValRat p t := by
  conv_rhs => rw [← Rat.num_div_den t]
  rw [padicValRat_term hp (Rat.num_ne_zero.mpr ht) t.den_pos]
  have h0 : (0 : ℤ) ≤ (padicValInt p t.num : ℤ) := Int.natCast_nonneg _
  omega

/-- 1. For a family `g` with `(g S, g T) = 1` whenever neither of `S, T ∈ 𝒮` contains the other:
if a prime divides both `g S` and `g T` (`S, T ∈ 𝒮`), then `S` and `T` are comparable by
inclusion. -/
theorem chain_of_dvd_g {𝒮 : Finset (Finset (Fin k))} {g : Finset (Fin k) → ℕ}
    (hgcop : ∀ S ∈ 𝒮, ∀ T ∈ 𝒮, ¬ S ⊆ T → ¬ T ⊆ S → Nat.Coprime (g S) (g T))
    {p : ℕ} (hp : p.Prime) {S T : Finset (Fin k)}
    (hS : S ∈ 𝒮) (hT : T ∈ 𝒮) (hpS : p ∣ g S) (hpT : p ∣ g T) :
    S ⊆ T ∨ T ⊆ S := by
  by_cases h1 : S ⊆ T
  · exact Or.inl h1
  by_cases h2 : T ⊆ S
  · exact Or.inr h2
  exfalso
  have hcop := hgcop S hS T hT h1 h2
  rw [Nat.coprime_iff_gcd_eq_one] at hcop
  have hdvd : p ∣ Nat.gcd (g S) (g T) := Nat.dvd_gcd hpS hpT
  rw [hcop] at hdvd
  exact hp.not_dvd_one hdvd

/-- 2. Factorization of a product of `g S` over a subfamily of `𝒮`. -/
theorem factorization_prod_g {𝒮 : Finset (Finset (Fin k))} {g : Finset (Fin k) → ℕ}
    (hgpos : ∀ S ∈ 𝒮, 0 < g S)
    {p : ℕ} (_hp : p.Prime) (𝒯 : Finset (Finset (Fin k)))
    (h𝒯 : ∀ S ∈ 𝒯, S ∈ 𝒮) :
    (∏ S ∈ 𝒯, g S).factorization p = ∑ S ∈ 𝒯, (g S).factorization p :=
  Nat.factorization_prod_apply (fun S hS => (hgpos S (h𝒯 S hS)).ne')

/-- 3. The inequality (3.1).  For a family of positive `g S`, `S ∈ 𝒮`, coprime whenever their
sets are not nested: with `J ⊆ X`, `J ∈ 𝒮`, `t = ∑_{b ∈ X} a_b / q_b`,
`t.den` dividing the product of `g S` over the sets `S` crossing `X`
(meeting both `X` and `Xᶜ`), `p ∣ g J`, and `σ_J = ∑_{b ∈ J} a_b / q_b ≠ 0`:
`v_p(σ_J) ≥ -∑_{S ∈ 𝒮, J ⊊ S} e_p(S)`. -/
theorem basic_inequality {𝒮 : Finset (Finset (Fin k))} {g : Finset (Fin k) → ℕ}
    (hgpos : ∀ S ∈ 𝒮, 0 < g S)
    (hgcop : ∀ S ∈ 𝒮, ∀ T ∈ 𝒮, ¬ S ⊆ T → ¬ T ⊆ S → Nat.Coprime (g S) (g T))
    {X J : Finset (Fin k)} (hJX : J ⊆ X) (hJ : J ∈ 𝒮)
    {a : Fin k → ℤ} {t : ℚ}
    (ht : t = ∑ b ∈ X, (a b : ℚ) / qOf 𝒮 g b)
    (hden : t.den ∣ ∏ S ∈ 𝒮.filter (fun S => (S ∩ X).Nonempty ∧ (S ∩ Xᶜ).Nonempty), g S)
    {p : ℕ} (hp : p.Prime) (hpJ : p ∣ g J)
    (hσ : (∑ b ∈ J, (a b : ℚ) / qOf 𝒮 g b) ≠ 0) :
    -(∑ S ∈ 𝒮.filter (fun S => J ⊂ S), ((g S).factorization p : ℤ)) ≤
      padicValRat p (∑ b ∈ J, (a b : ℚ) / qOf 𝒮 g b) := by
  classical
  set A : ℕ := ∑ S ∈ 𝒮.filter (fun S => J ⊂ S), (g S).factorization p with hA
  have hAcast : (∑ S ∈ 𝒮.filter (fun S => J ⊂ S), ((g S).factorization p : ℤ)) = (A : ℤ) := by
    rw [hA, Nat.cast_sum]
  rw [hAcast]
  -- Any subfamily of `𝒮` whose members with `e_p > 0` all strictly contain
  -- `J` has total `e_p`-sum at most `A`.
  have hsum_le : ∀ 𝒯 : Finset (Finset (Fin k)), (∀ S ∈ 𝒯, S ∈ 𝒮) →
      (∀ S ∈ 𝒯, (g S).factorization p ≠ 0 → J ⊂ S) →
      ∑ S ∈ 𝒯, (g S).factorization p ≤ A := by
    intro 𝒯 h𝒯 hsub
    calc ∑ S ∈ 𝒯, (g S).factorization p
        = ∑ S ∈ 𝒯.filter (fun S => (g S).factorization p ≠ 0),
            (g S).factorization p :=
          (Finset.sum_filter_of_ne (fun S _ hne => hne)).symm
      _ ≤ A := by
          rw [hA]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun S hS => by
              obtain ⟨hS𝒯, hne⟩ := Finset.mem_filter.mp hS
              exact Finset.mem_filter.mpr ⟨h𝒯 S hS𝒯, hsub S hS𝒯 hne⟩)
            (fun S _ _ => Nat.zero_le _)
  -- If `p ∣ g S` and `S ⊄ J` then `J ⊊ S` (chain property).
  have hstrict : ∀ S ∈ 𝒮, p ∣ g S → ¬ S ⊆ J → J ⊂ S := by
    intro S hS hpS hnot
    rcases chain_of_dvd_g hgcop hp hJ hS hpJ hpS with h | h
    · exact ⟨h, hnot⟩
    · exact absurd h hnot
  -- Bound for `t`: `v_p(t) ≥ -A` unless `t = 0`.  Crossing sets with
  -- `e_p > 0` strictly contain `J`: they cannot be contained in `J ⊆ X`
  -- since they meet `Xᶜ`.
  have ht_bound : t = 0 ∨ -(A : ℤ) ≤ padicValRat p t := by
    by_cases ht0 : t = 0
    · exact Or.inl ht0
    right
    have hprod_pos :
        0 < ∏ S ∈ 𝒮.filter (fun S => (S ∩ X).Nonempty ∧ (S ∩ Xᶜ).Nonempty), g S :=
      Finset.prod_pos (fun S hS => hgpos S (Finset.mem_filter.mp hS).1)
    have hfac_le : t.den.factorization p ≤ A := by
      calc t.den.factorization p
          ≤ (∏ S ∈ 𝒮.filter (fun S => (S ∩ X).Nonempty ∧ (S ∩ Xᶜ).Nonempty),
              g S).factorization p :=
            factorization_le_of_dvd t.den_pos.ne' hprod_pos.ne' hden
        _ = ∑ S ∈ 𝒮.filter (fun S => (S ∩ X).Nonempty ∧ (S ∩ Xᶜ).Nonempty),
              (g S).factorization p :=
            factorization_prod_g hgpos hp _
              (fun S hS => (Finset.mem_filter.mp hS).1)
        _ ≤ A := hsum_le _
              (fun S hS => (Finset.mem_filter.mp hS).1)
              (by
                intro S hS hne
                obtain ⟨hS𝒮, -, hXc⟩ := Finset.mem_filter.mp hS
                apply hstrict S hS𝒮 (Nat.dvd_of_factorization_pos hne)
                intro hSJ
                obtain ⟨b, hb⟩ := hXc
                rw [Finset.mem_inter] at hb
                exact (Finset.mem_compl.mp hb.2) (hJX (hSJ hb.1)))
    have h1 := neg_den_factorization_le_padicValRat hp ht0
    have h2 : (t.den.factorization p : ℤ) ≤ (A : ℤ) := by exact_mod_cast hfac_le
    linarith
  -- Bound for the complementary sum `τ = ∑_{b ∈ X \ J} a_b / q_b`:
  -- for `b ∉ J`, every `S ∋ b` with `e_p(S) > 0` strictly contains `J`
  -- (it cannot be contained in `J` since `b ∈ S \ J`), so `v_p(q_b) ≤ A`.
  set τ : ℚ := ∑ b ∈ X \ J, (a b : ℚ) / qOf 𝒮 g b with hτdef
  have hτ_bound : τ = 0 ∨ -(A : ℤ) ≤ padicValRat p τ := by
    by_cases hτ0 : τ = 0
    · exact Or.inl hτ0
    right
    rw [hτdef]
    apply padicValRat_sum_ge hp (X \ J) (fun b => (a b : ℚ) / qOf 𝒮 g b)
      (Int.natCast_nonneg A) _ hτ0
    intro b hb
    have hbJ : b ∉ J := (Finset.mem_sdiff.mp hb).2
    have hqpos : 0 < qOf 𝒮 g b :=
      Finset.prod_pos (fun S hS => hgpos S (Finset.mem_filter.mp hS).1)
    rcases term_eq_zero_or_val_ge hp hqpos with h | h
    · exact Or.inl h
    right
    have hqfac : (qOf 𝒮 g b).factorization p ≤ A := by
      unfold qOf
      rw [factorization_prod_g hgpos hp _
        (fun S hS => (Finset.mem_filter.mp hS).1)]
      apply hsum_le _ (fun S hS => (Finset.mem_filter.mp hS).1)
      intro S hS hne
      obtain ⟨hS𝒮, hbS⟩ := Finset.mem_filter.mp hS
      apply hstrict S hS𝒮 (Nat.dvd_of_factorization_pos hne)
      intro hSJ
      exact hbJ (hSJ hbS)
    have h2 : ((qOf 𝒮 g b).factorization p : ℤ) ≤ (A : ℤ) := by exact_mod_cast hqfac
    linarith
  -- `σ_J = t - τ`; combine the two bounds.
  have hsplit : (∑ b ∈ J, (a b : ℚ) / qOf 𝒮 g b) = t + (-τ) := by
    have h := Finset.sum_sdiff (f := fun b => (a b : ℚ) / qOf 𝒮 g b) hJX
    rw [← ht] at h
    have h' : τ + (∑ b ∈ J, (a b : ℚ) / qOf 𝒮 g b) = t := h
    linear_combination h'
  rcases ht_bound with ht0 | htval
  · have hτ0 : τ ≠ 0 := by
      intro hτ0
      apply hσ
      rw [hsplit, ht0, hτ0]
      simp
    rcases hτ_bound with h | h
    · exact absurd h hτ0
    · rw [hsplit, ht0, zero_add, padicValRat.neg]
      exact h
  rcases hτ_bound with hτ0 | hτval
  · rw [hsplit, hτ0, neg_zero, add_zero]
    exact htval
  · have : Fact p.Prime := ⟨hp⟩
    have hmin := padicValRat.min_le_padicValRat_add (p := p) (q := t) (r := -τ)
      (by rw [← hsplit]; exact hσ)
    rw [padicValRat.neg] at hmin
    rw [hsplit]
    exact le_trans (le_min htval hτval) hmin

/-- 4. If `σ = M / Dden ≠ 0` and at every prime `p ∣ gJ` the valuation bound
`v_p(σ) ≥ -A p` holds with `e_p(gJ) + A p ≤ e_p(Dden)`, then `gJ ∣ M`.
(The hypothesis `0 < gJ` is necessary: for `gJ = 0`, `M = Dden = 1`, `A = 0`
all other hypotheses hold but `0 ∤ 1`.) -/
theorem dvd_of_val_ge {gJ : ℕ} (hgJ : 0 < gJ) {M : ℤ} {σ : ℚ} {Dden : ℕ}
    (hD : 0 < Dden) (hσ : σ = (M : ℚ) / Dden) (hσ0 : σ ≠ 0)
    {A : ℕ → ℕ}
    (hval : ∀ p : ℕ, p.Prime → p ∣ gJ → -(A p : ℤ) ≤ padicValRat p σ)
    (hfac : ∀ p : ℕ, p.Prime → p ∣ gJ →
      gJ.factorization p + A p ≤ Dden.factorization p) :
    gJ ∣ M.natAbs := by
  have hM : M ≠ 0 := by
    intro h
    apply hσ0
    rw [hσ, h]
    simp
  rw [← Nat.factorization_le_iff_dvd hgJ.ne' (Int.natAbs_ne_zero.mpr hM),
    Finsupp.le_def]
  intro p
  by_cases hp : p.Prime ∧ p ∣ gJ
  · obtain ⟨hp, hpdvd⟩ := hp
    have : Fact p.Prime := ⟨hp⟩
    have hvalp := hval p hp hpdvd
    rw [hσ, padicValRat_term hp hM hD] at hvalp
    have hfacp := hfac p hp hpdvd
    have hle : gJ.factorization p ≤ padicValInt p M := by
      have h1 : ((gJ.factorization p + A p : ℕ) : ℤ) ≤ (Dden.factorization p : ℤ) := by
        exact_mod_cast hfacp
      push_cast at h1
      have h2 : (gJ.factorization p : ℤ) ≤ (padicValInt p M : ℤ) := by omega
      exact_mod_cast h2
    have hdvd : (p : ℤ) ^ gJ.factorization p ∣ M :=
      (padicValInt_dvd_iff _ _).mpr (Or.inr hle)
    have hdvd' : ((p ^ gJ.factorization p : ℕ) : ℤ) ∣ M := by
      push_cast
      exact hdvd
    exact (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hM)).mp
      (Int.natCast_dvd.mp hdvd')
  · have h0 : gJ.factorization p = 0 := by
      rw [Nat.factorization_eq_zero_iff]
      by_cases hpp : p.Prime
      · exact Or.inr (Or.inl (fun hdvd => hp ⟨hpp, hdvd⟩))
      · exact Or.inl hpp
    rw [h0]
    exact Nat.zero_le _

/-- 5. Step (3) of the proof of Lemma 3.1.  If `v_p(w) = 0` (and `w ≠ 0`; note
`padicValRat p 0 = 0` by convention, so `w ≠ 0` does not follow), then there
is a residue class `r mod p^E`, depending only on `a, w, p, E`, such that
every `h'` with `a + h' * w = 0` or `v_p(a + h' * w) ≥ E` satisfies
`h' ≡ r [ZMOD p^E]`. -/
theorem residue_congruence_of_val_ge {p E : ℕ} (hp : p.Prime) {a : ℤ} {w : ℚ}
    (hw0 : w ≠ 0) (hw : padicValRat p w = 0) :
    ∃ r : ℤ, ∀ h' : ℤ,
      ((a : ℚ) + (h' : ℚ) * w = 0 ∨
        (E : ℤ) ≤ padicValRat p ((a : ℚ) + (h' : ℚ) * w)) →
      h' ≡ r [ZMOD (p : ℤ) ^ E] := by
  have : Fact p.Prime := ⟨hp⟩
  have hnum : w.num ≠ 0 := Rat.num_ne_zero.mpr hw0
  have hw_eq : w = (w.num : ℚ) / (w.den : ℚ) := (Rat.num_div_den w).symm
  -- `v_p(w) = 0` with `num, den` coprime forces `p ∤ num` and `p ∤ den`.
  have hvalw : (padicValInt p w.num : ℤ) - (w.den.factorization p : ℤ) = 0 := by
    have h := hw
    nth_rewrite 1 [hw_eq] at h
    rw [padicValRat_term hp hnum w.den_pos] at h
    exact h
  have hcop : Nat.Coprime w.num.natAbs w.den := w.reduced
  have hcontra : ¬ (p ∣ w.num.natAbs ∧ p ∣ w.den) := by
    rintro ⟨h1, h2⟩
    have hdvd : p ∣ Nat.gcd w.num.natAbs w.den := Nat.dvd_gcd h1 h2
    rw [Nat.coprime_iff_gcd_eq_one] at hcop
    rw [hcop] at hdvd
    exact hp.not_dvd_one hdvd
  have hnum_not_dvd : ¬ p ∣ w.num.natAbs := by
    intro hdvd
    apply hcontra
    refine ⟨hdvd, ?_⟩
    have hdvdZ : (p : ℤ) ∣ w.num := Int.natCast_dvd.mpr hdvd
    have hpos : 1 ≤ padicValInt p w.num := by
      have h := (padicValInt_dvd_iff 1 w.num).mp (by simpa using hdvdZ)
      rcases h with h | h
      · exact absurd h hnum
      · exact h
    have hfacpos : 1 ≤ w.den.factorization p := by
      have h1 : (1 : ℤ) ≤ (w.den.factorization p : ℤ) := by
        have h2 : (1 : ℤ) ≤ (padicValInt p w.num : ℤ) := by exact_mod_cast hpos
        omega
      exact_mod_cast h1
    exact Nat.dvd_of_factorization_pos (by omega)
  have hden_not_dvd : ¬ p ∣ w.den := by
    intro hdvd
    apply hcontra
    refine ⟨?_, hdvd⟩
    have hfacpos : 1 ≤ w.den.factorization p :=
      (hp.pow_dvd_iff_le_factorization w.den_pos.ne').mp (by simpa using hdvd)
    have hpos : 1 ≤ padicValInt p w.num := by
      have h1 : (1 : ℤ) ≤ (padicValInt p w.num : ℤ) := by
        have h2 : (1 : ℤ) ≤ (w.den.factorization p : ℤ) := by exact_mod_cast hfacpos
        omega
      exact_mod_cast h1
    have hdvdZ : (p : ℤ) ∣ w.num := by
      have h := (padicValInt_dvd_iff 1 w.num).mpr (Or.inr hpos)
      simpa using h
    exact Int.natCast_dvd.mp hdvdZ
  -- `w.num` is invertible modulo `p^E`; fix an inverse `u`.
  have hcop_pow : Nat.Coprime w.num.natAbs (p ^ E) :=
    hp.coprime_pow_of_not_dvd hnum_not_dvd
  have hIsCop : IsCoprime w.num ((p : ℤ) ^ E) := by
    have h := hcop_pow.cast (R := ℤ)
    simp only [Nat.cast_pow] at h
    exact h.of_isCoprime_of_dvd_left Int.dvd_natAbs_self
  obtain ⟨u, v, huv⟩ := hIsCop
  refine ⟨u * (-(w.den * a)), ?_⟩
  intro h' hcond
  -- The condition says `p^E ∣ den * a + num * h'`.
  set N : ℤ := w.den * a + w.num * h' with hN
  have hs_eq : (a : ℚ) + (h' : ℚ) * w = (N : ℚ) / (w.den : ℚ) := by
    have hden_ne : (w.den : ℚ) ≠ 0 := by exact_mod_cast w.den_pos.ne'
    conv_lhs => rw [hw_eq]
    rw [hN]
    push_cast
    field_simp
  have hNdvd : (p : ℤ) ^ E ∣ N := by
    rcases hcond with h0 | hge
    · rw [hs_eq] at h0
      have hN0 : N = 0 := by
        have h1 : (N : ℚ) = 0 := by
          rcases div_eq_zero_iff.mp h0 with h | h
          · exact h
          · exact absurd h (by exact_mod_cast w.den_pos.ne')
        exact_mod_cast h1
      rw [hN0]
      exact dvd_zero _
    · by_cases hN0 : N = 0
      · rw [hN0]
        exact dvd_zero _
      · rw [hs_eq, padicValRat_term hp hN0 w.den_pos,
          Nat.factorization_eq_zero_of_not_dvd hden_not_dvd] at hge
        simp only [Nat.cast_zero, sub_zero] at hge
        have hle : E ≤ padicValInt p N := by exact_mod_cast hge
        exact (padicValInt_dvd_iff E N).mpr (Or.inr hle)
  have hcong : w.num * h' ≡ -(w.den * a) [ZMOD (p : ℤ) ^ E] := by
    rw [Int.modEq_iff_dvd]
    have h1 : -(w.den * a) - w.num * h' = -N := by rw [hN]; ring
    rw [h1]
    exact dvd_neg.mpr hNdvd
  have hu : u * w.num ≡ 1 [ZMOD (p : ℤ) ^ E] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨v, by rw [← huv]; ring⟩
  calc h' = 1 * h' := (one_mul h').symm
    _ ≡ (u * w.num) * h' [ZMOD (p : ℤ) ^ E] := hu.symm.mul_right h'
    _ = u * (w.num * h') := by ring
    _ ≡ u * (-(w.den * a)) [ZMOD (p : ℤ) ^ E] := hcong.mul_left u

/-- **Residue-class interval count.** A set of naturals in `[lo, hi)` pairwise
congruent modulo `M` has at most `1 + (hi - lo) / M` elements. -/
theorem card_le_of_pairwise_dvd_sub {s : Finset ℕ} {M lo hi : ℕ} (hM : 0 < M)
    (hmem : ∀ h ∈ s, lo ≤ h ∧ h < hi)
    (hcong : ∀ h ∈ s, ∀ h' ∈ s, (M : ℤ) ∣ (h : ℤ) - h') :
    (s.card : ℝ) ≤ 1 + ((hi - lo : ℕ) : ℝ) / (M : ℝ) := by
  -- The map `h ↦ (h - lo) / M` is strictly monotone on `s`.
  have key : ∀ x ∈ s, ∀ y ∈ s, x < y → (x - lo) / M < (y - lo) / M := by
    intro x hx y hy hxy
    have hdvd : (M : ℤ) ∣ (y : ℤ) - x := by
      have h := hcong y hy x hx
      simpa using h
    obtain ⟨k, hk⟩ := hdvd
    have hkpos : 0 < k := by
      by_contra hcon
      have hcon : k ≤ 0 := not_lt.mp hcon
      have hle : (y : ℤ) ≤ x := by
        have hM' : (0 : ℤ) ≤ M := by exact_mod_cast hM.le
        have hprod : (M : ℤ) * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hM' hcon
        linarith [hk]
      exact absurd (by exact_mod_cast hle : y ≤ x) (not_le.mpr hxy)
    have hle : x + M ≤ y := by
      have h1 : (x : ℤ) + M ≤ y := by
        have hM'' : (0 : ℤ) < M := by exact_mod_cast hM
        have hprod : (M : ℤ) * 1 ≤ M * k :=
          mul_le_mul_of_nonneg_left hkpos hM''.le
        linarith [hk]
      exact_mod_cast h1
    rw [Nat.lt_div_iff_mul_lt hM]
    have hxlo : lo ≤ x := (hmem x hx).1
    have hdiv := Nat.div_mul_le_self (x - lo) M
    omega
  have hcard : s.card ≤ (hi - lo) / M + 1 := by
    have hle := Finset.card_le_card_of_injOn
      (s := s) (t := Finset.range ((hi - lo) / M + 1)) (fun h => (h - lo) / M)
      (by
        intro h hh
        rw [Finset.mem_coe] at hh
        simp only [Finset.coe_range, Set.mem_Iio]
        have h1 : (h - lo) / M ≤ (hi - lo) / M :=
          Nat.div_le_div_right (Nat.sub_le_sub_right (hmem h hh).2.le lo)
        omega)
      (by
        intro h hh h' hh' heq
        rw [Finset.mem_coe] at hh hh'
        rcases lt_trichotomy h h' with hlt | heq' | hgt
        · exact absurd heq (ne_of_lt (key h hh h' hh' hlt))
        · exact heq'
        · exact absurd heq.symm (ne_of_lt (key h' hh' h hh hgt)))
    rwa [Finset.card_range] at hle
  have h1 : (s.card : ℝ) ≤ ((hi - lo) / M + 1 : ℕ) := by exact_mod_cast hcard
  have h2 : (((hi - lo) / M : ℕ) : ℝ) ≤ ((hi - lo : ℕ) : ℝ) / (M : ℝ) :=
    Nat.cast_div_le
  push_cast at h1
  linarith

/-- The homomorphism `ℤ × ℤ →+ ZMod D`, `(x, y) ↦ βx - αy`. -/
def congHom (α β : ℤ) (D : ℕ) : (ℤ × ℤ) →+ ZMod D where
  toFun p := ((β * p.1 - α * p.2 : ℤ) : ZMod D)
  map_zero' := by simp
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add]
    push_cast
    ring

/-- The congruence subgroup `{(x, y) ∈ ℤ² : D ∣ βx - αy}`, as the kernel of
`congHom α β D`. -/
def congSubgroup (α β : ℤ) (D : ℕ) : AddSubgroup (ℤ × ℤ) :=
  AddMonoidHom.ker (congHom α β D)

/-- Membership in the congruence subgroup, for every `D` (including `D = 0`,
where both sides say `βx - αy = 0`). -/
lemma mem_congSubgroup {α β : ℤ} {D : ℕ} {z : ℤ × ℤ} :
    z ∈ congSubgroup α β D ↔ (D : ℤ) ∣ β * z.1 - α * z.2 := by
  show ((β * z.1 - α * z.2 : ℤ) : ZMod D) = 0 ↔ _
  exact ZMod.intCast_zmod_eq_zero_iff_dvd _ _

/-- **Index of the congruence subgroup.** If `α, β` are coprime and `D > 0`,
then `{(x, y) : D ∣ βx - αy}` has index `D` in `ℤ²`. -/
theorem congSubgroup_index {α β : ℤ} {D : ℕ} (hD : 0 < D)
    (hcop : Nat.Coprime α.natAbs β.natAbs) :
    (congSubgroup α β D).index = D := by
  have hcop' : IsCoprime α β := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact hcop
  obtain ⟨u, v, huv⟩ := hcop'
  -- `β * v - α * (-u) = u * α + v * β = 1`, so `congHom` is surjective.
  have hsurj : Function.Surjective (congHom α β D) := by
    intro t
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective t
    refine ⟨(k * v, -(k * u)), ?_⟩
    show ((β * (k * v) - α * (-(k * u)) : ℤ) : ZMod D) = (k : ZMod D)
    have heq : β * (k * v) - α * (-(k * u)) = k := by
      linear_combination k * huv
    rw [heq]
  haveI : NeZero D := ⟨hD.ne'⟩
  rw [congSubgroup, AddSubgroup.index_ker,
    AddMonoidHom.range_eq_top_of_surjective _ hsurj]
  rw [Nat.card_congr AddSubgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card,
    ZMod.card]

/-- **From p-adic congruences to one divisibility** (proof of Lemma 3.2).
If `u ∈ ℚ` is a `p`-adic unit at every prime `p ∣ D`, and `u * f ≡ a` modulo
`p ^ (D.factorization p)` at every such `p` (in valuation terms), then
`D ∣ den(u) * a - num(u) * f`. -/
theorem dvd_of_padic_congruences {u : ℚ} {a f : ℤ} {D : ℕ} (hD : 0 < D)
    (hu : ∀ p : ℕ, p.Prime → p ∣ D → padicValRat p u = 0)
    (hcong : ∀ p : ℕ, p.Prime → p ∣ D →
        (u * f - a = 0) ∨ ((D.factorization p : ℤ) ≤ padicValRat p (u * f - a))) :
    (D : ℤ) ∣ (u.den : ℤ) * a - u.num * f := by
  set W : ℤ := (u.den : ℤ) * a - u.num * f with hW
  by_cases hW0 : W = 0
  · rw [hW0]; exact dvd_zero _
  -- The key rational identity: `W = -(den(u) * (u * f - a))`.
  have hden_mul : (u.den : ℚ) * u = u.num := by
    have hu_eq : u = (u.num : ℚ) / u.den := (Rat.num_div_den u).symm
    nth_rewrite 2 [hu_eq]
    field_simp
  have hWQ : (W : ℚ) = -((u.den : ℚ) * (u * f - a)) := by
    rw [hW]
    push_cast
    linear_combination (f : ℚ) * hden_mul
  have hfact : D.factorization ≤ W.natAbs.factorization := by
    intro p
    by_cases hp : p.Prime
    · by_cases hpD : p ∣ D
      · -- Show `p ^ (D.factorization p) ∣ W.natAbs`.
        rw [← Nat.Prime.pow_dvd_iff_le_factorization hp
          (Int.natAbs_ne_zero.mpr hW0)]
        haveI : Fact p.Prime := ⟨hp⟩
        -- `p ∤ den(u)`: otherwise `val_p u < 0` by coprimality of num/den
        -- (this also covers `u = 0`, where `den(u) = 1`).
        have hden_not : ¬ p ∣ u.den := by
          intro hpd
          have hcop := u.reduced
          have hnum_not : ¬ p ∣ u.num.natAbs := by
            intro hpn
            have hgcd : p ∣ Nat.gcd u.num.natAbs u.den := Nat.dvd_gcd hpn hpd
            rw [hcop] at hgcd
            exact hp.not_dvd_one hgcd
          have hval_num : padicValInt p u.num = 0 := by
            apply padicValInt.eq_zero_of_not_dvd
            intro hpdvd
            apply hnum_not
            have h := Int.natAbs_dvd_natAbs.mpr hpdvd
            simpa using h
          have hmult_pos : 0 < multiplicity p u.den :=
            multiplicity_pos_of_dvd hpd
              (Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, u.den_pos⟩)
          have hu0 := hu p hp hpD
          rw [padicValRat_def, hval_num] at hu0
          simp only [Nat.cast_zero, zero_sub, neg_eq_zero] at hu0
          have : (multiplicity p u.den : ℤ) = 0 := hu0
          have hpos : (0 : ℤ) < multiplicity p u.den := by
            exact_mod_cast hmult_pos
          omega
        rcases hcong p hp hpD with hzero | hval
        · -- Then `W = 0`, contradiction.
          exfalso
          apply hW0
          have : (W : ℚ) = 0 := by rw [hWQ, hzero]; simp
          exact_mod_cast this
        · by_cases hzero : u * f - a = 0
          · exfalso
            apply hW0
            have : (W : ℚ) = 0 := by rw [hWQ, hzero]; simp
            exact_mod_cast this
          · have hval_den : padicValRat p (u.den : ℚ) = 0 := by
              rw [padicValRat.of_nat,
                multiplicity_eq_zero_of_not_dvd hden_not]
              simp
            have hvalW : (D.factorization p : ℤ) ≤ padicValRat p (W : ℚ) := by
              rw [hWQ, padicValRat.neg,
                padicValRat.mul (by exact_mod_cast u.den_pos.ne') hzero,
                hval_den, zero_add]
              exact hval
            rw [padicValRat.of_int] at hvalW
            have hle : D.factorization p ≤ padicValInt p W := by
              exact_mod_cast hvalW
            rw [padicValInt.of_ne_one_ne_zero] at hle
            have hdvd : ((p : ℤ)) ^ (D.factorization p) ∣ W :=
              pow_dvd_of_le_multiplicity hle
            have h := Int.natAbs_dvd_natAbs.mpr hdvd
            simpa using h
      · rw [Nat.factorization_eq_zero_of_not_dvd hpD]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime D hp]
      exact Nat.zero_le _
  have hdvd : D ∣ W.natAbs :=
    (Nat.factorization_le_iff_dvd hD.ne' (Int.natAbs_ne_zero.mpr hW0)).mp hfact
  exact Int.natAbs_dvd_natAbs.mp (by simpa using hdvd)

/-- **Lattice point count in a congruence subgroup.** Combining
`congSubgroup_index` with `lem_lattice` (Lemma 2.3): for coprime `α, β` and `D > 0`, the
coprime points `(x, y)` with `D ∣ βx - αy`, `|x| ≤ U`, `|y| ≤ V` number at most `2 + 8UV/D`. -/
theorem card_cong_points_le {α β : ℤ} {D : ℕ} (hD : 0 < D)
    (hcop : Nat.Coprime α.natAbs β.natAbs) {U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    {s : Finset (ℤ × ℤ)}
    (hs : ∀ z ∈ s, (D : ℤ) ∣ β * z.1 - α * z.2 ∧ |(z.1 : ℝ)| ≤ U ∧
        |(z.2 : ℝ)| ≤ V ∧ Nat.Coprime z.1.natAbs z.2.natAbs) :
    (s.card : ℝ) ≤ 2 + 8 * U * V / D := by
  have hsub : s ⊆ latticePoints (congSubgroup α β D) U V := by
    intro z hz
    rw [mem_latticePoints]
    obtain ⟨hdvd, hx, hy, hcopz⟩ := hs z hz
    exact ⟨mem_congSubgroup.mpr hdvd, hx, hy, hcopz⟩
  have hcard : (s.card : ℝ) ≤ ((latticePoints (congSubgroup α β D) U V).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact le_trans hcard
    (lem_lattice (congSubgroup α β D) D hD (congSubgroup_index hD hcop) U V hU hV)

/-! ### Boxes, partitions, cross and internal sets, peelings: basic facts and the coordinates
of a family -/

/-- Membership in `Sk k`: `2 ≤ S.card`. -/
lemma mem_Sk {S : Finset (Fin k)} : S ∈ Sk k ↔ 2 ≤ S.card := by
  simp [Sk]

namespace Box

variable (B : Box k)

lemma G_pos {S : Finset (Fin k)} (hS : S ∈ Sk k) : 0 < B.G S :=
  (B.hG S hS).2

lemma one_le_G {S : Finset (Fin k)} (hS : S ∈ Sk k) : 1 ≤ B.G S := B.G_pos hS

lemma Gamma_pos (i : Fin k) : 0 < Gamma B i := by
  unfold Gamma
  apply Finset.prod_pos
  intro S hS
  exact_mod_cast B.G_pos (Finset.mem_filter.mp hS).1

lemma one_le_Gamma (i : Fin k) : 1 ≤ Gamma B i := by
  unfold Gamma
  apply Finset.one_le_prod₀
  intro S hS
  exact_mod_cast B.one_le_G (Finset.mem_filter.mp hS).1

lemma varrho_pos (i : Fin k) : 0 < varrho B i :=
  div_pos (B.Gamma_pos i) (lt_of_lt_of_le one_pos (B.hn i))

lemma two_le_Y : 2 ≤ Ybox B := le_max_left _ _

lemma Gamma_le_Y (i : Fin k) : Gamma B i ≤ Ybox B := by
  have : Nonempty (Fin k) := ⟨i⟩
  unfold Ybox
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans ?_ (le_max_left _ _)
  exact le_ciSup (Set.finite_range _).bddAbove i

lemma n_le_Y (i : Fin k) : B.n i ≤ Ybox B := by
  have : Nonempty (Fin k) := ⟨i⟩
  unfold Ybox
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans ?_ (le_max_right _ _)
  exact le_ciSup (Set.finite_range _).bddAbove i

/-- `G_S ≤ Γ_i ≤ Y` for `i ∈ S ∈ 𝒮_k`. -/
lemma G_le_Y {S : Finset (Fin k)} (hS : S ∈ Sk k) {i : Fin k}
    (hi : i ∈ S) : (B.G S : ℝ) ≤ Ybox B := by
  refine le_trans ?_ (B.Gamma_le_Y i)
  have hmem : S ∈ (Sk k).filter (fun T => i ∈ T) := by simp [hS, hi]
  have h := Finset.le_prod_max_one hmem (fun T => (B.G T : ℝ))
  refine le_trans h ?_
  apply Finset.prod_le_prod₀
  · intro T hT
    simp only [Finset.mem_filter] at hT
    positivity
  · intro T hT
    simp only [Finset.mem_filter] at hT
    rw [max_eq_left]
    exact_mod_cast B.one_le_G hT.1

end Box

/-- Coordinates for families in §3: g-coordinates (subsets) and a-coordinates. -/
abbrev Coord (k : ℕ) := Finset (Fin k) ⊕ Fin k

/-- The g-value of a family at `S` (as a natural; families in our Finsets have
non-negative g-coordinates, zero outside the relevant set). -/
def gval (F : Coord k → ℤ) (S : Finset (Fin k)) : ℕ := (F (Sum.inl S)).toNat

/-- The a-value of a family at `b`. -/
def aval (F : Coord k → ℤ) (b : Fin k) : ℤ := F (Sum.inr b)


/-- A partition `[k] = X ⊔ Z` with `|X| = |Z| = r` (§3.1). -/
structure Partition (k r : ℕ) where
  X : Finset (Fin k)
  Z : Finset (Fin k)
  hdisj : Disjoint X Z
  hunion : X ∪ Z = Finset.univ
  hXcard : X.card = r
  hZcard : Z.card = r

namespace Partition

variable (P : Partition k r)

lemma Z_eq_compl : P.Z = P.Xᶜ := by
  ext b
  simp only [Finset.mem_compl]
  constructor
  · intro hb hbX
    exact Finset.disjoint_left.mp P.hdisj hbX hb
  · intro hb
    have : b ∈ P.X ∪ P.Z := by rw [P.hunion]; exact Finset.mem_univ b
    rcases Finset.mem_union.mp this with h | h
    · exact absurd h hb
    · exact h

lemma X_eq_compl : P.X = P.Zᶜ := by
  conv_rhs => rw [P.Z_eq_compl]
  simp

lemma mem_X_or_Z (b : Fin k) : b ∈ P.X ∨ b ∈ P.Z := by
  have : b ∈ P.X ∪ P.Z := by rw [P.hunion]; exact Finset.mem_univ b
  exact Finset.mem_union.mp this

lemma not_mem_X_iff {b : Fin k} : b ∉ P.X ↔ b ∈ P.Z := by
  rw [P.Z_eq_compl]; simp

lemma not_mem_Z_iff {b : Fin k} : b ∉ P.Z ↔ b ∈ P.X := by
  rw [P.X_eq_compl]; simp

end Partition

/-- Cross sets: the `S ∈ 𝒮_k` meeting both `X` and `Z` (§3.1), through the predicate `Cross`
of `Defs.lean`. -/
def crossSets (X Z : Finset (Fin k)) : Finset (Finset (Fin k)) :=
  (Sk k).filter (fun S => Cross X Z S)

lemma mem_crossSets {X Z S : Finset (Fin k)} :
    S ∈ crossSets X Z ↔ 2 ≤ S.card ∧ (S ∩ X).Nonempty ∧ (S ∩ Z).Nonempty := by
  simp only [crossSets, Finset.mem_filter, mem_Sk,
    ← Finset.ne_empty_iff_nonempty]

/-- Sets internal to `X`: `S ∈ 𝒮_k`, `S ⊆ X` (§3.1). -/
def internalSets (X : Finset (Fin k)) : Finset (Finset (Fin k)) :=
  (Sk k).filter (fun S => S ⊆ X)

lemma mem_internalSets {X S : Finset (Fin k)} :
    S ∈ internalSets X ↔ 2 ≤ S.card ∧ S ⊆ X := by
  simp [internalSets, mem_Sk]

lemma DX_pos (B : Box k) (X Z : Finset (Fin k)) : 0 < DX B X Z := by
  unfold DX
  apply Finset.prod_pos
  intro S hS
  exact_mod_cast B.G_pos (Finset.mem_filter.mp hS).1

namespace Peeling

variable {X : Finset (Fin k)} (P : Peeling k r X)

/-- `X_m ⊆ X_{m'}` for `2 ≤ m ≤ m' ≤ r`. -/
lemma stage_subset {m m' : ℕ} (hm : 2 ≤ m) (hmm' : m ≤ m') (hm' : m' ≤ r) :
    P.stage m ⊆ P.stage m' := by
  induction m' with
  | zero => omega
  | succ t ih =>
    rcases eq_or_lt_of_le hmm' with rfl | hlt
    · exact Finset.Subset.refl _
    · have ht : 2 ≤ t := by omega
      have hsub : P.stage m ⊆ P.stage t := ih (by omega) (by omega)
      have hstep := (P.step (t + 1) (by omega) hm').2
      have : P.stage t ⊆ P.stage (t + 1) := by
        rw [show t = t + 1 - 1 by omega, hstep]
        exact Finset.sdiff_subset
      exact Finset.Subset.trans hsub this

lemma stage_subset_X {m : ℕ} (hm : 2 ≤ m) (hmr : m ≤ r) : P.stage m ⊆ X := by
  have h := P.stage_subset hm hmr le_rfl
  rwa [P.stage_r] at h

/-- `i_m ∉ X_{m'}` for `m' < m` (it was peeled off at step `m`). -/
lemma peel_not_mem {m m' : ℕ} (hm : 3 ≤ m) (hmr : m ≤ r) (hm' : 2 ≤ m')
    (hlt : m' < m) : P.peel m ∉ P.stage m' := by
  have hsub : P.stage m' ⊆ P.stage (m - 1) := P.stage_subset hm' (by omega) (by omega)
  intro hmem
  have h2 := hsub hmem
  rw [(P.step m hm hmr).2] at h2
  simp at h2

end Peeling

lemma mem_Pm {X : Finset (Fin k)} {P : Peeling k r X} {m : ℕ}
    {J : Finset (Fin k)} :
    J ∈ Pm P m ↔ P.peel m ∈ J ∧ J ⊂ P.stage m ∧ 2 ≤ J.card := by
  simp [Pm]

lemma mem_Tm {X : Finset (Fin k)} {P : Peeling k r X} {m : ℕ}
    {T : Finset (Fin k)} :
    T ∈ Tm P m ↔ 2 ≤ T.card ∧ T ∩ P.stage m = {P.peel m} := by
  simp [Tm, mem_Sk]

lemma PiM_pos (B : Box k) {X : Finset (Fin k)} (P : Peeling k r X) (m : ℕ) :
    0 < PiM B P m := by
  unfold PiM
  apply Finset.prod_pos
  intro J hJ
  exact_mod_cast B.G_pos (mem_Sk.mpr (mem_Pm.mp hJ).2.2)

lemma CM_pos (B : Box k) {X : Finset (Fin k)} (P : Peeling k r X) (m : ℕ) :
    0 < CM B P m := by
  unfold CM
  apply Finset.prod_pos
  intro T hT
  exact_mod_cast B.G_pos (Finset.mem_filter.mp hT).1

/-! ### Orders of `Z`: helper lemmas about `OrderOf` and `Ztail`

The `*_fin` lemmas are the same facts at the counting index `s : Fin r`, which stands for the
paper's index `s.val + 1`. -/

namespace OrderOf

variable {Z : Finset (Fin k)} (o : OrderOf k r Z)

lemma mem_Ztail {s : ℕ} {b : Fin k} :
    b ∈ Ztail o s ↔ ∃ t, s ≤ t ∧ t ≤ r ∧ o.j t = b := by
  simp only [Ztail, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩; exact ⟨t, h1, h2, rfl⟩
  · rintro ⟨t, h1, h2, rfl⟩; exact ⟨t, ⟨h1, h2⟩, rfl⟩

lemma j_mem_Ztail {s : ℕ} (hsr : s ≤ r) : o.j s ∈ Ztail o s :=
  o.mem_Ztail.mpr ⟨s, le_rfl, hsr, rfl⟩

lemma Ztail_subset {s : ℕ} (hs : 1 ≤ s) : Ztail o s ⊆ Z := by
  intro b hb
  obtain ⟨t, ht1, htr, rfl⟩ := o.mem_Ztail.mp hb
  exact o.mem t (by omega) htr

lemma j_inj {s t : ℕ} (hs : 1 ≤ s) (hsr : s ≤ r) (ht : 1 ≤ t) (htr : t ≤ r)
    (h : o.j s = o.j t) : s = t :=
  o.inj ⟨hs, hsr⟩ ⟨ht, htr⟩ h

/-- Every `b ∈ Z` is `j s` for a unique `s` with `1 ≤ s ≤ r`. -/
lemma exists_unique_index {b : Fin k} (hb : b ∈ Z) :
    ∃! s, 1 ≤ s ∧ s ≤ r ∧ o.j s = b := by
  obtain ⟨s, hs1, hsr, hj⟩ := o.surj b hb
  exact ⟨s, ⟨hs1, hsr, hj⟩,
    fun t ht => o.j_inj ht.1 ht.2.1 hs1 hsr (ht.2.2.trans hj.symm)⟩

lemma mem_Ztail_fin {s : Fin r} {b : Fin k} :
    b ∈ Ztail o (s.val + 1) ↔ ∃ t : Fin r, s ≤ t ∧ o.j (t.val + 1) = b := by
  rw [o.mem_Ztail]
  constructor
  · rintro ⟨t, ht1, htr, rfl⟩
    refine ⟨⟨t - 1, by omega⟩, ?_, ?_⟩
    · show s.val ≤ t - 1; omega
    · show o.j (t - 1 + 1) = o.j t
      rw [Nat.sub_add_cancel (by omega)]
  · rintro ⟨t, hst, rfl⟩
    exact ⟨t.val + 1, by omega, by have := t.isLt; omega, rfl⟩

lemma j_mem_Ztail_fin (s : Fin r) : o.j (s.val + 1) ∈ Ztail o (s.val + 1) :=
  o.j_mem_Ztail (by have := s.isLt; omega)

lemma Ztail_subset_fin (s : Fin r) : Ztail o (s.val + 1) ⊆ Z :=
  o.Ztail_subset (by omega)

lemma j_mem_Z_fin (s : Fin r) : o.j (s.val + 1) ∈ Z :=
  o.mem _ (by omega) (by have := s.isLt; omega)

/-- Every `b ∈ Z` is `j (t.val + 1)` for a unique counting index `t`. -/
lemma exists_j_fin {b : Fin k} (hb : b ∈ Z) :
    ∃! t : Fin r, o.j (t.val + 1) = b := by
  obtain ⟨s, ⟨hs1, hsr, hj⟩, huniq⟩ := o.exists_unique_index hb
  refine ⟨⟨s - 1, by omega⟩, ?_, ?_⟩
  · show o.j (s - 1 + 1) = b
    rw [Nat.sub_add_cancel hs1]; exact hj
  · intro t ht
    have h1 : t.val + 1 = s :=
      huniq _ ⟨by omega, by have := t.isLt; omega, ht⟩
    apply Fin.ext
    show t.val = s - 1
    omega

lemma j_inj_fin {s t : Fin r} (h : o.j (s.val + 1) = o.j (t.val + 1)) :
    s = t := by
  have h1 : s.val + 1 = t.val + 1 :=
    o.j_inj (by omega) (by have := s.isLt; omega) (by omega)
      (by have := t.isLt; omega) h
  apply Fin.ext; omega

end OrderOf

lemma mem_Tprime {Z : Finset (Fin k)} {o : OrderOf k r Z} {s : Fin r}
    {T : Finset (Fin k)} :
    T ∈ Tprime o (s.val + 1) ↔
      2 ≤ T.card ∧ T ∩ Ztail o (s.val + 1) = {o.j (s.val + 1)} := by
  simp [Tprime, mem_Sk]

lemma Ks_pos (B : Box k) {Z : Finset (Fin k)} (o : OrderOf k r Z) (s : ℕ) :
    0 < Ks B o s := by
  unfold Ks
  apply Finset.prod_pos
  intro S hS
  exact_mod_cast B.G_pos (Finset.mem_filter.mp hS).1

lemma Cs_pos (B : Box k) {Z : Finset (Fin k)} (o : OrderOf k r Z) (s : ℕ) :
    0 < Cs B o s := by
  unfold Cs
  apply Finset.prod_pos
  intro T hT
  exact_mod_cast B.G_pos (Finset.mem_filter.mp hT).1

/-! ### Lemma 3.4: the exponents `e_L(S)` and the identity for `Θ_L` -/

/-- The exponent `e_L(S)` of Lemma 3.4, by the formula of the paper's proof:
`[S cross] - |A ∖ j(L)| + #{s∈L : S ⊆ Z_s, j_s ∈ S} - #{s∈L : S ∩ Z_s = {j_s}}`
where `A = S ∩ Z`. (The last two counts are `[S⊆Z, first(A)∈j(L)]` and
`[last(A)∈j(L)]` in the paper's notation.)  The lemma itself only says that such integers
exist. -/
def eL (X Z : Finset (Fin k)) (o : OrderOf k r Z) (L : Finset ℕ)
    (S : Finset (Fin k)) : ℤ :=
  (if S ∈ crossSets X Z then 1 else 0)
    - ((S ∩ Z) \ (L.image o.j)).card
    + (L.filter (fun s => S ⊆ Ztail o s ∧ o.j s ∈ S)).card
    - (L.filter (fun s => S ∩ Ztail o s = {o.j s})).card

section TermsAux

variable {X Z : Finset (Fin k)} {o : OrderOf k r Z} {L : Finset ℕ}
  {S : Finset (Fin k)}

/-- At most one `s` can satisfy `S ⊆ Z_s ∧ j_s ∈ S` (it is the first index). -/
lemma card_filter_K_le_one (hL : ∀ s ∈ L, 1 ≤ s ∧ s ≤ r) :
    (L.filter (fun s => S ⊆ Ztail o s ∧ o.j s ∈ S)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro s hs t ht
  simp only [Finset.mem_filter] at hs ht
  have h1 : o.j s ∈ Ztail o t := ht.2.1 hs.2.2
  have h2 : o.j t ∈ Ztail o s := hs.2.1 ht.2.2
  obtain ⟨u, hu, hur, huj⟩ := o.mem_Ztail.mp h1
  obtain ⟨v, hv, hvr, hvj⟩ := o.mem_Ztail.mp h2
  have hsu : u = s :=
    o.j_inj (by have := (hL t ht.1).1; omega) hur (hL s hs.1).1 (hL s hs.1).2 huj
  have htv : v = t :=
    o.j_inj (by have := (hL s hs.1).1; omega) hvr (hL t ht.1).1 (hL t ht.1).2 hvj
  omega

/-- If `S ∩ Z` is non-empty, `|(S∩Z) ∖ j(L)| + #{s∈L : S∩Z_s={j_s}} ≥ 1`:
the last element of `S ∩ Z` in the order either lies outside `j(L)` or is
counted in the second term. -/
lemma one_le_card_sdiff_add (hL : ∀ s ∈ L, 1 ≤ s ∧ s ≤ r)
    (hpart : ∀ b : Fin k, b ∈ X ∨ b ∈ Z)
    (hA : (S ∩ Z).Nonempty) :
    1 ≤ ((S ∩ Z) \ (L.image o.j)).card +
      (L.filter (fun s => S ∩ Ztail o s = {o.j s})).card := by
  -- indices of elements of S ∩ Z
  set T : Finset ℕ := (Finset.Icc 1 r).filter (fun t => o.j t ∈ S) with hT
  have hTne : T.Nonempty := by
    obtain ⟨b, hb⟩ := hA
    obtain ⟨hbS, hbZ⟩ := Finset.mem_inter.mp hb
    obtain ⟨t, ht1, htr, ht⟩ := o.surj b hbZ
    exact ⟨t, by simp [hT, ht1, htr, ht, hbS]⟩
  set t₀ := T.max' hTne with ht₀
  have ht₀T : t₀ ∈ T := Finset.max'_mem T hTne
  have ht₀bounds : 1 ≤ t₀ ∧ t₀ ≤ r ∧ o.j t₀ ∈ S := by
    have h := ht₀T
    simp only [hT, Finset.mem_filter, Finset.mem_Icc] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  have ht₀S : o.j t₀ ∈ S := ht₀bounds.2.2
  have ht₀Z : o.j t₀ ∈ Z := o.mem t₀ ht₀bounds.1 ht₀bounds.2.1
  by_cases ht₀L : t₀ ∈ L
  · -- t₀ is counted in the filter
    have hmem : t₀ ∈ L.filter (fun s => S ∩ Ztail o s = {o.j s}) := by
      simp only [Finset.mem_filter]
      refine ⟨ht₀L, ?_⟩
      ext b
      simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨hbS, hbZs⟩
        obtain ⟨t, ht, htr, rfl⟩ := o.mem_Ztail.mp hbZs
        have htT : t ∈ T := by
          simp only [hT, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨by omega, htr⟩, hbS⟩
        have hle : t ≤ t₀ := Finset.le_max' T t htT
        have : t = t₀ := le_antisymm hle ht
        rw [this]
      · intro rfl
        exact ⟨ht₀S, o.j_mem_Ztail ht₀bounds.2.1⟩
    have := Finset.card_pos.mpr ⟨t₀, hmem⟩
    omega
  · have hmem : o.j t₀ ∈ (S ∩ Z) \ (L.image o.j) := by
      simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_image]
      refine ⟨⟨ht₀S, ht₀Z⟩, ?_⟩
      rintro ⟨s, hsL, hsj⟩
      exact ht₀L (o.j_inj (hL s hsL).1 (hL s hsL).2 ht₀bounds.1
        ht₀bounds.2.1 hsj ▸ hsL)
    have := Finset.card_pos.mpr ⟨o.j t₀, hmem⟩
    omega

/-- Lemma 3.4: `e_L(S) ≤ 0`. -/
lemma eL_nonpos (hL : ∀ s ∈ L, 1 ≤ s ∧ s ≤ r)
    (hpart : ∀ b : Fin k, b ∈ X ∨ b ∈ Z)
    (hdisj : Disjoint X Z) : eL X Z o L S ≤ 0 := by
  unfold eL
  by_cases hA : (S ∩ Z).Nonempty
  · have hK := card_filter_K_le_one (o := o) (L := L) (S := S) hL
    have h1 := one_le_card_sdiff_add (o := o) (L := L) (S := S) hL hpart hA
    -- [cross] + #{K-count} ≤ 1: if the K-count is positive then S ⊆ Z,
    -- so S is not cross.
    have hcrossK : (if S ∈ crossSets X Z then (1 : ℤ) else 0) +
        (L.filter (fun s => S ⊆ Ztail o s ∧ o.j s ∈ S)).card ≤ 1 := by
      by_cases hc : S ∈ crossSets X Z
      · rw [if_pos hc]
        have hK0 : (L.filter (fun s => S ⊆ Ztail o s ∧ o.j s ∈ S)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro s hs hcon
          obtain ⟨hsub, hjs⟩ := hcon
          have hSZ : S ⊆ Z :=
            fun b hb => o.Ztail_subset (hL s hs).1 (hsub hb)
          obtain ⟨b, hb⟩ := (mem_crossSets.mp hc).2.1
          obtain ⟨hbS, hbX⟩ := Finset.mem_inter.mp hb
          exact Finset.disjoint_left.mp hdisj hbX (hSZ hbS)
        omega
      · rw [if_neg hc]
        have hK' : ((L.filter (fun s => S ⊆ Ztail o s ∧ o.j s ∈ S)).card : ℤ)
            ≤ 1 := by
          exact_mod_cast hK
        omega
    omega
  · -- S ∩ Z empty: cross term, K-count and C'-count all vanish.
    rw [Finset.not_nonempty_iff_eq_empty] at hA
    have hcross : S ∉ crossSets X Z := by
      intro hc
      obtain ⟨b, hb⟩ := (mem_crossSets.mp hc).2.2
      rw [hA] at hb
      simp at hb
    have hK0 : (L.filter (fun s => S ⊆ Ztail o s ∧ o.j s ∈ S)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro s hs hcon
      obtain ⟨hsub, hjs⟩ := hcon
      have : o.j s ∈ S ∩ Z :=
        Finset.mem_inter.mpr ⟨hjs, o.mem s (hL s hs).1 (hL s hs).2⟩
      rw [hA] at this
      simp at this
    have hC0 : (L.filter (fun s => S ∩ Ztail o s = {o.j s})).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro s hs hcon
      have : o.j s ∈ S ∩ Ztail o s := by
        rw [hcon]; exact Finset.mem_singleton_self _
      obtain ⟨hjs, -⟩ := Finset.mem_inter.mp this
      have hmem : o.j s ∈ S ∩ Z :=
        Finset.mem_inter.mpr ⟨hjs, o.mem s (hL s hs).1 (hL s hs).2⟩
      rw [hA] at hmem
      simp at hmem
    rw [if_neg hcross, hK0, hC0]
    simp [hA]

/-- Lemma 3.4: `e_∅(S) = -ω_Z(S)`. -/
lemma eL_empty (hpart : ∀ b : Fin k, b ∈ X ∨ b ∈ Z)
    (hdisj : Disjoint X Z) (hS : S ∈ Sk k) :
    eL X Z o ∅ S = -omega Z S := by
  unfold eL omega
  simp only [Finset.filter_empty, Finset.card_empty, Finset.image_empty,
    Finset.sdiff_empty, Nat.cast_zero, add_zero, sub_zero]
  by_cases hA : (S ∩ Z).Nonempty
  · rw [if_neg (Finset.ne_empty_iff_nonempty.mpr hA)]
    by_cases hSZ : S ⊆ Z
    · have hcross : S ∉ crossSets X Z := by
        intro hc
        obtain ⟨b, hb⟩ := (mem_crossSets.mp hc).2.1
        obtain ⟨hbS, hbX⟩ := Finset.mem_inter.mp hb
        exact Finset.disjoint_left.mp hdisj hbX (hSZ hbS)
      rw [if_neg hcross, if_pos hSZ]
      omega
    · have hcross : S ∈ crossSets X Z := by
        rw [mem_crossSets]
        refine ⟨mem_Sk.mp hS, ?_, hA⟩
        obtain ⟨b, hbS, hbZ⟩ : ∃ b ∈ S, b ∉ Z := by
          by_contra hcon
          push_neg at hcon
          exact hSZ hcon
        rcases hpart b with hbX | hbZ'
        · exact ⟨b, Finset.mem_inter.mpr ⟨hbS, hbX⟩⟩
        · exact absurd hbZ' hbZ
      rw [if_pos hcross, if_neg hSZ]
      omega
  · have hempty : S ∩ Z = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    rw [if_pos hempty]
    have hcross : S ∉ crossSets X Z := by
      intro hc
      exact hA (mem_crossSets.mp hc).2.2
    rw [if_neg hcross, hempty]
    simp

end TermsAux


section ThetaIdentity

variable (B : Box k) {X Z : Finset (Fin k)} {o : OrderOf k r Z}
  {L : Finset ℕ}

/-- Product of zpow-indicators is a zpow of the count. -/
lemma prod_zpow_indicator {ι : Type*} (s : Finset ι) (P : ι → Prop)
    [DecidablePred P] (x : ℝ) :
    (∏ i ∈ s, x ^ (if P i then (1 : ℤ) else 0)) =
      x ^ ((s.filter P).card : ℤ) := by
  have h : (∏ i ∈ s, x ^ (if P i then (1 : ℤ) else 0)) =
      ∏ i ∈ s, (if P i then x else 1) := by
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : P i <;> simp [hi]
  rw [h, ← Finset.prod_filter, Finset.prod_const, zpow_natCast]

/-- Product over a filtered subfamily as a zpow-indicator product. -/
lemma prod_G_filter_eq (𝒯 : Finset (Finset (Fin k)))
    (P : Finset (Fin k) → Prop) [DecidablePred P] :
    (∏ S ∈ 𝒯.filter P, (B.G S : ℝ)) =
      ∏ S ∈ 𝒯, (B.G S : ℝ) ^ (if P S then (1 : ℤ) else 0) := by
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro S _
  by_cases h : P S <;> simp [h]

/-- `Γ_b` as an indicator product over `𝒮_k`. -/
lemma Gamma_eq_prod_zpow (b : Fin k) :
    Gamma B b = ∏ S ∈ Sk k, (B.G S : ℝ) ^ (if b ∈ S then (1 : ℤ) else 0) := by
  unfold Gamma
  exact prod_G_filter_eq B (Sk k) (fun S => b ∈ S)

/-- `∏_{b∈Z} Γ_b = ∏_{S∈𝒮_k} G_S^{|S∩Z|}`. -/
lemma prod_Gamma_eq (Z : Finset (Fin k)) :
    (∏ b ∈ Z, Gamma B b) =
      ∏ S ∈ Sk k, (B.G S : ℝ) ^ ((S ∩ Z).card : ℤ) := by
  rw [Finset.prod_congr rfl (fun b _ => Gamma_eq_prod_zpow B b),
    Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro S _
  rw [prod_zpow_indicator]
  have hset : Z.filter (fun b => b ∈ S) = S ∩ Z := by
    ext b
    simp [Finset.mem_inter, and_comm]
  rw [hset]

/-- `∏_{s∈L} Γ_{j_s} = ∏_{S∈𝒮_k} G_S^{|S∩j(L)|}`. -/
lemma prod_Gamma_j_eq (hL : ∀ s ∈ L, 1 ≤ s ∧ s ≤ r) :
    (∏ s ∈ L, Gamma B (o.j s)) =
      ∏ S ∈ Sk k, (B.G S : ℝ) ^ ((S ∩ (L.image o.j)).card : ℤ) := by
  rw [Finset.prod_congr rfl (fun s _ => Gamma_eq_prod_zpow B (o.j s)),
    Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro S _
  rw [prod_zpow_indicator]
  congr 2
  have h1 : (L.filter (fun s => o.j s ∈ S)).card =
      ((L.filter (fun s => o.j s ∈ S)).image o.j).card :=
    (Finset.card_image_of_injOn
      (fun a ha b hb hab =>
        o.j_inj (hL a (Finset.mem_filter.mp ha).1).1
          (hL a (Finset.mem_filter.mp ha).1).2
          (hL b (Finset.mem_filter.mp hb).1).1
          (hL b (Finset.mem_filter.mp hb).1).2 hab)).symm
  rw [h1]
  congr 1
  ext b
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
  constructor
  · rintro ⟨s, ⟨hsL, hsS⟩, rfl⟩
    exact ⟨hsS, s, hsL, rfl⟩
  · rintro ⟨hbS, s, hsL, rfl⟩
    exact ⟨s, ⟨hsL, hbS⟩, rfl⟩

/-- `D_X` as an indicator product. -/
lemma DX_eq_prod_zpow :
    DX B X Z =
      ∏ S ∈ Sk k, (B.G S : ℝ) ^ (if S ∈ crossSets X Z then (1 : ℤ) else 0) := by
  have hsub : crossSets X Z ⊆ Sk k := Finset.filter_subset _ _
  have h := prod_G_filter_eq B (Sk k) (fun S => S ∈ crossSets X Z)
  rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub] at h
  exact h

/-- `∏_{s∈L} K_s` as an exponent product. -/
lemma prod_Ks_eq :
    (∏ s ∈ L, Ks B o s) =
      ∏ S ∈ Sk k, (B.G S : ℝ) ^
        ((L.filter (fun s => S ⊆ Ztail o s ∧ o.j s ∈ S)).card : ℤ) := by
  have hKs : ∀ s : ℕ, Ks B o s =
      ∏ S ∈ Sk k, (B.G S : ℝ) ^
        (if S ⊆ Ztail o s ∧ o.j s ∈ S then (1 : ℤ) else 0) := by
    intro s
    unfold Ks
    exact prod_G_filter_eq B (Sk k) _
  rw [Finset.prod_congr rfl (fun s _ => hKs s), Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro S _
  rw [prod_zpow_indicator]

/-- `∏_{s∈L} C'_s` as an exponent product. -/
lemma prod_Cs_eq :
    (∏ s ∈ L, Cs B o s) =
      ∏ S ∈ Sk k, (B.G S : ℝ) ^
        ((L.filter (fun s => S ∩ Ztail o s = {o.j s})).card : ℤ) := by
  have hC : ∀ s : ℕ, Cs B o s =
      ∏ S ∈ Sk k, (B.G S : ℝ) ^
        (if S ∩ Ztail o s = {o.j s} then (1 : ℤ) else 0) := by
    intro s
    unfold Cs Tprime
    exact prod_G_filter_eq B (Sk k) _
  rw [Finset.prod_congr rfl (fun s _ => hC s), Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro S _
  rw [prod_zpow_indicator]

/-- Lemma 3.4, the identity:
`Θ_L = ∏_{b∈Z∖j(L)} ϱ_b · ∏_{S∈𝒮_k} G_S^{e_L(S)}`. -/
theorem Theta_eq (hL : ∀ s ∈ L, 1 ≤ s ∧ s ≤ r) (hZcard : Z.card = r) :
    Theta B X Z o L =
      (∏ b ∈ Z \ (L.image o.j), varrho B b) *
        ∏ S ∈ Sk k, (B.G S : ℝ) ^ eL X Z o L S := by
  classical
  -- n_b = Γ_b / ϱ_b
  have hn : ∀ b : Fin k, B.n b = Gamma B b / varrho B b := by
    intro b
    unfold varrho
    rw [div_div_cancel₀]
    exact ne_of_gt (B.Gamma_pos b)
  have hprod_n_Z : (∏ b ∈ Z, B.n b) =
      (∏ b ∈ Z, Gamma B b) / (∏ b ∈ Z, varrho B b) := by
    rw [Finset.prod_congr rfl (fun b _ => hn b), Finset.prod_div_distrib]
  have hprod_n_L : (∏ s ∈ L, B.n (o.j s)) =
      (∏ s ∈ L, Gamma B (o.j s)) / (∏ b ∈ L.image o.j, varrho B b) := by
    rw [Finset.prod_congr rfl (fun s _ => hn (o.j s)), Finset.prod_div_distrib,
      Finset.prod_image (fun a ha b hb hab =>
        o.j_inj (hL a ha).1 (hL a ha).2 (hL b hb).1 (hL b hb).2 hab)]
  have hjL_sub : L.image o.j ⊆ Z := by
    intro b hb
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hb
    exact o.mem s (hL s hs).1 (hL s hs).2
  have hvarrho : (∏ b ∈ Z, varrho B b) =
      (∏ b ∈ L.image o.j, varrho B b) * (∏ b ∈ Z \ (L.image o.j), varrho B b) := by
    rw [mul_comm]
    exact (Finset.prod_sdiff hjL_sub).symm
  -- Expand Theta.
  unfold Theta
  rw [Finset.prod_congr rfl (g := fun s => B.n (o.j s) * (Ks B o s / Cs B o s))
      (fun s _ => by ring),
    Finset.prod_mul_distrib, Finset.prod_div_distrib]
  -- Now substitute the product identities and simplify the varrho part.
  rw [hprod_n_Z, hprod_n_L, hvarrho]
  have hGammaZ_pos : (0 : ℝ) < ∏ b ∈ Z, Gamma B b :=
    Finset.prod_pos (fun b _ => B.Gamma_pos b)
  have hvarrhoL_pos : (0 : ℝ) < ∏ b ∈ L.image o.j, varrho B b :=
    Finset.prod_pos (fun b _ => B.varrho_pos b)
  have hCpos : ∀ s ∈ L, (0 : ℝ) < Cs B o s := by
    intro s _
    exact Cs_pos B o s
  field_simp
  rw [DX_eq_prod_zpow B, prod_Gamma_eq B Z, prod_Gamma_j_eq B hL,
    prod_Ks_eq B, prod_Cs_eq B]
  have hCprod_ne : (∏ S ∈ Sk k, (B.G S : ℝ) ^
      ((L.filter (fun s => S ∩ Ztail o s = {o.j s})).card : ℤ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro S hS
    apply zpow_ne_zero
    exact_mod_cast (B.G_pos hS).ne'
  rw [div_eq_iff hCprod_ne]
  have key : (∏ S ∈ Sk k, (B.G S : ℝ) ^ (if S ∈ crossSets X Z then (1 : ℤ) else 0)) *
        (∏ S ∈ Sk k, (B.G S : ℝ) ^ ((S ∩ (L.image o.j)).card : ℤ)) *
        (∏ S ∈ Sk k, (B.G S : ℝ) ^
          ((L.filter (fun s => S ⊆ Ztail o s ∧ o.j s ∈ S)).card : ℤ)) =
      (∏ S ∈ Sk k, (B.G S : ℝ) ^ ((S ∩ Z).card : ℤ)) *
        (∏ S ∈ Sk k, (B.G S : ℝ) ^ eL X Z o L S) *
        (∏ S ∈ Sk k, (B.G S : ℝ) ^
          ((L.filter (fun s => S ∩ Ztail o s = {o.j s})).card : ℤ)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro S hS
    have hG : (B.G S : ℝ) ≠ 0 := by
      exact_mod_cast (B.G_pos hS).ne'
    rw [← zpow_add₀ hG, ← zpow_add₀ hG, ← zpow_add₀ hG, ← zpow_add₀ hG]
    congr 1
    unfold eL
    have hcard : ((S ∩ Z).card : ℤ) =
        ((S ∩ (L.image o.j)).card : ℤ) +
          (((S ∩ Z) \ (L.image o.j)).card : ℤ) := by
      have h1 : S ∩ (L.image o.j) ⊆ S ∩ Z := by
        intro b hb
        obtain ⟨hbS, hbL⟩ := Finset.mem_inter.mp hb
        exact Finset.mem_inter.mpr ⟨hbS, hjL_sub hbL⟩
      have h2 := Finset.card_sdiff_add_card_eq_card h1
      have h3 : (S ∩ Z) \ (S ∩ (L.image o.j)) = (S ∩ Z) \ (L.image o.j) := by
        ext b
        simp only [Finset.mem_sdiff, Finset.mem_inter]
        tauto
      rw [h3] at h2
      omega
    omega
  linear_combination (∏ b ∈ Z \ (L.image o.j), varrho B b) * key

/-- Lemma 3.4, last assertion: `Θ_L ≤ R^{r-|L|}` if `R ≥ 1` and
`ϱ_b ≤ R` for all `b`. -/
theorem Theta_le (hL : ∀ s ∈ L, 1 ≤ s ∧ s ≤ r)
    (hpart : ∀ b : Fin k, b ∈ X ∨ b ∈ Z)
    (hdisj : Disjoint X Z) (hZcard : Z.card = r)
    {R : ℝ} (hR : 1 ≤ R) (hvarrho : ∀ b, varrho B b ≤ R) :
    Theta B X Z o L ≤ R ^ (r - L.card) := by
  rw [Theta_eq B hL hZcard]
  have hjL_sub : L.image o.j ⊆ Z := by
    intro b hb
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hb
    exact o.mem s (hL s hs).1 (hL s hs).2
  have hcard_image : (L.image o.j).card = L.card :=
    Finset.card_image_of_injOn (fun a ha b hb hab =>
      o.j_inj (hL a ha).1 (hL a ha).2 (hL b hb).1 (hL b hb).2 hab)
  have hcard_sdiff : (Z \ (L.image o.j)).card = r - L.card := by
    rw [Finset.card_sdiff_of_subset hjL_sub, hZcard, hcard_image]
  have h1 : (∏ b ∈ Z \ (L.image o.j), varrho B b) ≤ R ^ (r - L.card) := by
    rw [← hcard_sdiff]
    calc (∏ b ∈ Z \ (L.image o.j), varrho B b)
        ≤ ∏ _b ∈ Z \ (L.image o.j), R := by
          apply Finset.prod_le_prod₀
          · intro b _
            exact le_of_lt (B.varrho_pos b)
          · intro b _
            exact hvarrho b
      _ = R ^ (Z \ (L.image o.j)).card := Finset.prod_const R
  have h2 : (∏ S ∈ Sk k, (B.G S : ℝ) ^ eL X Z o L S) ≤ 1 := by
    apply Finset.prod_le_one₀
    · intro S _
      positivity
    · intro S hS
      apply zpow_le_one_of_nonpos₀
      · exact_mod_cast B.one_le_G hS
      · exact eL_nonpos hL hpart hdisj
  have h3 : (0 : ℝ) ≤ ∏ b ∈ Z \ (L.image o.j), varrho B b :=
    Finset.prod_nonneg (fun b _ => le_of_lt (B.varrho_pos b))
  calc (∏ b ∈ Z \ (L.image o.j), varrho B b) *
        (∏ S ∈ Sk k, (B.G S : ℝ) ^ eL X Z o L S)
      ≤ (∏ b ∈ Z \ (L.image o.j), varrho B b) * 1 :=
        mul_le_mul_of_nonneg_left h2 h3
    _ = ∏ b ∈ Z \ (L.image o.j), varrho B b := mul_one _
    _ ≤ R ^ (r - L.card) := h1

end ThetaIdentity


/-! ### The families counted in Lemmas 3.1 and 3.2 -/

/-- Sets whose `g_S` occur in Lemma 3.1: cross or internal to `X`. -/
def relevantA (X Z : Finset (Fin k)) : Finset (Finset (Fin k)) :=
  (Sk k).filter (fun S => S ∈ crossSets X Z ∨ S ⊆ X)

lemma mem_relevantA {X Z S : Finset (Fin k)} :
    S ∈ relevantA X Z ↔ 2 ≤ S.card ∧ (S ∈ crossSets X Z ∨ S ⊆ X) := by
  simp [relevantA, mem_Sk]

/-- The conditions of Lemma 3.1 on a family `F`.
`q_b = ∏_{S∈𝒮_k, b∈S} g_S`; for `b ∈ X` every such `S` is cross or
internal to `X`, so the product over `relevantA` is the same. -/
def SideACond (B : Box k) (part : Partition k r) (F : Coord k → ℤ) : Prop :=
  (∀ S ∈ relevantA part.X part.Z,
      B.G S ≤ gval F S ∧ gval F S < 2 * B.G S) ∧
  (∀ S ∉ relevantA part.X part.Z, F (Sum.inl S) = 0) ∧
  (∀ b ∈ part.X, aval F b ≠ 0 ∧ |(aval F b : ℝ)| ≤ B.n b ∧
      Nat.Coprime (aval F b).natAbs
        (qOf (relevantA part.X part.Z) (gval F) b)) ∧
  (∀ b ∉ part.X, F (Sum.inr b) = 0) ∧
  (∀ S ∈ relevantA part.X part.Z, ∀ T ∈ relevantA part.X part.Z,
      ¬ S ⊆ T → ¬ T ⊆ S → Nat.Coprime (gval F S) (gval F T)) ∧
  ((∑ b ∈ part.X, (aval F b : ℚ) /
      qOf (relevantA part.X part.Z) (gval F) b).den ∣
    ∏ S ∈ crossSets part.X part.Z, gval F S) ∧
  (∀ A ⊆ part.X, A.Nonempty →
      ∑ b ∈ A, (aval F b : ℚ) /
        qOf (relevantA part.X part.Z) (gval F) b ≠ 0)

/-- The finite set of the families counted in Lemma 3.1. -/
noncomputable def sideAFamilies (B : Box k) (part : Partition k r) :
    Finset (Coord k → ℤ) := by
  classical
  exact (Fintype.piFinset (fun c : Coord k => (match c with
    | Sum.inl S => if S ∈ relevantA part.X part.Z
        then Finset.Icc (B.G S : ℤ) (2 * B.G S - 1) else {0}
    | Sum.inr b => if b ∈ part.X
        then Finset.Icc (-(⌈B.n b⌉₊ : ℤ)) (⌈B.n b⌉₊ : ℤ) else {0} : Finset ℤ))).filter
    (SideACond B part)

lemma mem_sideAFamilies {B : Box k} {part : Partition k r} {F : Coord k → ℤ} :
    F ∈ sideAFamilies B part ↔ SideACond B part F := by
  classical
  unfold sideAFamilies
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro hcond
    have hcond' := hcond
    obtain ⟨hg, hg0, ha, ha0, -, -, -⟩ := hcond
    apply Finset.mem_filter.mpr
    refine ⟨?_, hcond'⟩
    rw [Fintype.mem_piFinset]
    intro c
    cases c with
    | inl S =>
      by_cases hS : S ∈ relevantA part.X part.Z
      · simp only [hS, if_true, Finset.mem_Icc]
        obtain ⟨h1, h2⟩ := hg S hS
        have hG : 0 < B.G S := B.G_pos (Finset.mem_filter.mp hS).1
        have hF : F (Sum.inl S) = (gval F S : ℤ) := by
          unfold gval
          rw [Int.toNat_of_nonneg]
          by_contra hneg
          push_neg at hneg
          have hto : (F (Sum.inl S)).toNat = 0 := Int.toNat_of_nonpos hneg.le
          unfold gval at h1
          omega
        rw [hF]
        constructor
        · exact_mod_cast h1
        · have h2' : (gval F S : ℤ) < 2 * (B.G S : ℤ) := by
            exact_mod_cast h2
          omega
      · simp [hS, hg0 S hS]
    | inr b =>
      by_cases hb : b ∈ part.X
      · simp only [hb, if_true, Finset.mem_Icc]
        obtain ⟨-, hle, -⟩ := ha b hb
        have hceil : B.n b ≤ ⌈B.n b⌉₊ := Nat.le_ceil _
        have h1 : |(aval F b : ℝ)| ≤ (⌈B.n b⌉₊ : ℝ) := le_trans hle hceil
        rw [abs_le] at h1
        unfold aval at h1
        constructor
        · exact_mod_cast h1.1
        · exact_mod_cast h1.2
      · simp [hb, ha0 b hb]

/-- Sets whose `g_S` occur in the conditions of Lemma 3.2: cross or internal to `Z`. -/
def relevantB (X Z : Finset (Fin k)) : Finset (Finset (Fin k)) :=
  crossSets X Z ∪ internalSets Z

/-- The `g`-value in Lemma 3.2: given on cross sets, from the family on
internal-to-`Z` sets. -/
def gvalB (part : Partition k r) (gcross : Finset (Fin k) → ℕ)
    (F : Coord k → ℤ) (S : Finset (Fin k)) : ℕ :=
  if S ∈ crossSets part.X part.Z then gcross S else gval F S

/-- The conditions of Lemma 3.2 on a family `F`, given
cross values `gcross` and sum `s0`. `q_b = ∏_{S∈𝒮_k,b∈S} g_S`. -/
def SideBCond (B : Box k) (part : Partition k r)
    (gcross : Finset (Fin k) → ℕ) (s0 : ℚ) (F : Coord k → ℤ) : Prop :=
  (∀ S ∈ internalSets part.Z,
      B.G S ≤ gval F S ∧ gval F S < 2 * B.G S) ∧
  (∀ S ∉ internalSets part.Z, F (Sum.inl S) = 0) ∧
  (∀ b ∈ part.Z, aval F b ≠ 0 ∧ |(aval F b : ℝ)| ≤ B.n b ∧
      Nat.Coprime (aval F b).natAbs
        (qOf (Sk k) (gvalB part gcross F) b)) ∧
  (∀ b ∉ part.Z, F (Sum.inr b) = 0) ∧
  (∀ S ∈ relevantB part.X part.Z, ∀ T ∈ relevantB part.X part.Z,
      ¬ S ⊆ T → ¬ T ⊆ S →
      Nat.Coprime (gvalB part gcross F S) (gvalB part gcross F T)) ∧
  (∑ b ∈ part.Z, (aval F b : ℚ) / qOf (Sk k) (gvalB part gcross F) b = s0)

/-- The finite set of the families counted in Lemma 3.2. -/
noncomputable def sideBFamilies (B : Box k) (part : Partition k r)
    (gcross : Finset (Fin k) → ℕ) (s0 : ℚ) : Finset (Coord k → ℤ) := by
  classical
  exact (Fintype.piFinset (fun c : Coord k => (match c with
    | Sum.inl S => if S ∈ internalSets part.Z
        then Finset.Icc (B.G S : ℤ) (2 * B.G S - 1) else {0}
    | Sum.inr b => if b ∈ part.Z
        then Finset.Icc (-(⌈B.n b⌉₊ : ℤ)) (⌈B.n b⌉₊ : ℤ) else {0} : Finset ℤ))).filter
    (SideBCond B part gcross s0)

lemma mem_sideBFamilies {B : Box k} {part : Partition k r}
    {gcross : Finset (Fin k) → ℕ} {s0 : ℚ} {F : Coord k → ℤ} :
    F ∈ sideBFamilies B part gcross s0 ↔ SideBCond B part gcross s0 F := by
  classical
  unfold sideBFamilies
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro hcond
    have hcond' := hcond
    obtain ⟨hg, hg0, ha, ha0, -, -⟩ := hcond
    apply Finset.mem_filter.mpr
    refine ⟨?_, hcond'⟩
    rw [Fintype.mem_piFinset]
    intro c
    cases c with
    | inl S =>
      by_cases hS : S ∈ internalSets part.Z
      · simp only [hS, if_true, Finset.mem_Icc]
        obtain ⟨h1, h2⟩ := hg S hS
        have hG : 0 < B.G S := B.G_pos (Finset.mem_filter.mp hS).1
        have hF : F (Sum.inl S) = (gval F S : ℤ) := by
          unfold gval
          rw [Int.toNat_of_nonneg]
          by_contra hneg
          push_neg at hneg
          have hto : (F (Sum.inl S)).toNat = 0 := Int.toNat_of_nonpos hneg.le
          unfold gval at h1
          omega
        rw [hF]
        constructor
        · exact_mod_cast h1
        · have h2' : (gval F S : ℤ) < 2 * (B.G S : ℤ) := by
            exact_mod_cast h2
          omega
      · simp [hS, hg0 S hS]
    | inr b =>
      by_cases hb : b ∈ part.Z
      · simp only [hb, if_true, Finset.mem_Icc]
        obtain ⟨-, hle, -⟩ := ha b hb
        have hceil : B.n b ≤ ⌈B.n b⌉₊ := Nat.le_ceil _
        have h1 : |(aval F b : ℝ)| ≤ (⌈B.n b⌉₊ : ℝ) := le_trans hle hceil
        rw [abs_le] at h1
        unfold aval at h1
        constructor
        · exact_mod_cast h1.1
        · exact_mod_cast h1.2
      · simp [hb, ha0 b hb]

/-! ### The finite set `boxSolutions` of the solutions counted by `N(𝔅)` -/

/-- The solutions counted by `N(𝔅)` (§3.1): the non-degenerate rational solutions
`(a,q)` with `G_S ≤ g_S(q) < 2G_S` for all `S ∈ 𝒮_k` and `|a_i| ≤ n_i`,
as a `Finset` cut out of the box `|a_i| ≤ ⌈n_i⌉`, `q_i ≤ 2^{2^k} ⌈Y⌉`
(the latter from `q_i < 2^{2^k} Γ_i`, §3.1);
`mem_boxSolutions` below shows that it contains exactly these solutions. -/
noncomputable def boxSolutions (B : Box k) :
    Finset ((Fin k → ℤ) × (Fin k → ℕ)) := by
  classical
  exact ((Fintype.piFinset (fun i =>
      Finset.Icc (-(⌈B.n i⌉₊ : ℤ)) (⌈B.n i⌉₊ : ℤ))) ×ˢ
    (Fintype.piFinset (fun _ : Fin k =>
      Finset.Icc 1 (2 ^ (2 ^ k) * ⌈Ybox B⌉₊)))).filter
    (fun aq => RationalSolution aq.1 aq.2 ∧ NonDegenerate aq.1 aq.2 ∧
      (∀ S ∈ Sk k, B.G S ≤ gFactor aq.2 S ∧
        gFactor aq.2 S < 2 * B.G S) ∧
      ∀ i, |(aq.1 i : ℝ)| ≤ B.n i)

-- `boxCount B` (`Defs.lean`) is `Nat.card` of the subtype cut
-- out by exactly the predicate above; `boxCount_eq_card_boxSolutions`
-- below identifies it with `(boxSolutions B).card`.


/-! ### Proof of Lemma 3.1 -/




/-- Fibre counting: image card `≤ B`, each fibre card `≤ D`, `D ≥ 0`
implies total card `≤ B * D`. -/
private lemma sideA_card_le_of_fibers {α β : Type*} [DecidableEq β]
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

/-- Restriction of a family to a coordinate set. -/
private def sideA_restrict (coords : Finset (Coord k)) (F : Coord k → ℤ) :
    Coord k → ℤ :=
  fun c => if c ∈ coords then F c else 0

/-- Number of restrictions to `coords` is at most the product of the
numbers of allowed values at each coordinate. -/
private lemma sideA_card_image_restrict_le {s : Finset (Coord k → ℤ)}
    {coords : Finset (Coord k)} {V : Coord k → Finset ℤ}
    (hV : ∀ F ∈ s, ∀ c ∈ coords, F c ∈ V c) :
    ((s.image (sideA_restrict coords)).card : ℝ)
      ≤ ∏ c ∈ coords, ((V c).card : ℝ) := by
  classical
  have hmaps : ∀ R ∈ s.image (sideA_restrict coords),
      (fun c : coords => R c) ∈ Fintype.piFinset (fun c : coords => V c) := by
    intro R hR
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hR
    rw [Fintype.mem_piFinset]
    intro c
    have hc : (c : Coord k) ∈ coords := c.2
    show sideA_restrict coords F c ∈ V c
    unfold sideA_restrict
    rw [if_pos hc]
    exact hV F hF c hc
  have hinj : Set.InjOn (fun R : Coord k → ℤ => fun c : coords => R c)
      (s.image (sideA_restrict coords)) := by
    intro R hR R' hR' heq
    obtain ⟨F, -, rfl⟩ := Finset.mem_image.mp hR
    obtain ⟨F', -, rfl⟩ := Finset.mem_image.mp hR'
    funext c
    by_cases hc : c ∈ coords
    · have h := congr_fun heq ⟨c, hc⟩
      simpa [sideA_restrict, hc] using h
    · unfold sideA_restrict
      rw [if_neg hc, if_neg hc]
  have hcard : (s.image (sideA_restrict coords)).card
      ≤ (Fintype.piFinset (fun c : coords => V c)).card :=
    Finset.card_le_card_of_injOn _ hmaps hinj
  have hprod : (Fintype.piFinset (fun c : coords => V c)).card
      = ∏ c ∈ coords, (V c).card := by
    rw [Fintype.card_piFinset]
    exact Finset.prod_coe_sort coords (fun c => (V c).card)
  have h := (Nat.cast_le (α := ℝ)).mpr (hcard.trans_eq hprod)
  refine h.trans_eq ?_
  push_cast
  rfl

/-- Divisor bound in the form needed: `τ(z) ≤ C * Y ^ ε'` for
`1 ≤ z ≤ (2Y)^A`, `Y ≥ 2`, with `C` depending only on `A, ε'`. -/
private lemma sideA_exists_tau_le {ε' : ℝ} (hε' : 0 < ε') (A : ℕ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 2 ≤ Y → ∀ z : ℕ, 1 ≤ z →
      (z : ℝ) ≤ (2 * Y) ^ A → (z.divisors.card : ℝ) ≤ C * Y ^ ε' := by
  obtain ⟨C, hC, htau⟩ := divisor_card_le_rpow
    (show (0 : ℝ) < ε' / (2 * A) by positivity)
  refine ⟨C, hC, fun Y hY z hz hzle => ?_⟩
  refine (htau z hz).trans (mul_le_mul_of_nonneg_left ?_ hC)
  have hY0 : (0 : ℝ) ≤ Y := by linarith
  have h2Y : (0 : ℝ) ≤ 2 * Y := by linarith
  have hA' : (A : ℝ) ≠ 0 := by exact_mod_cast (by omega : A ≠ 0)
  calc (z : ℝ) ^ (ε' / (2 * A))
      ≤ ((2 * Y) ^ A) ^ (ε' / (2 * A)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg z) hzle (by positivity)
    _ = (2 * Y) ^ (ε' / 2) := by
        rw [← Real.rpow_natCast (2 * Y) A, ← Real.rpow_mul h2Y]
        congr 1
        field_simp
    _ ≤ (Y ^ 2) ^ (ε' / 2) := by
        apply Real.rpow_le_rpow h2Y _ (by positivity)
        nlinarith
    _ = Y ^ ε' := by
        rw [← Real.rpow_natCast Y 2, ← Real.rpow_mul hY0]
        congr 1
        ring

/-- Prefix coordinate sets: `init` together with steps `0, …, m-1`. -/
private def sideA_prefix (init : Finset (Coord k)) (step : ℕ → Finset (Coord k)) :
    ℕ → Finset (Coord k)
  | 0 => init
  | m + 1 => sideA_prefix init step m ∪ step m

private lemma sideA_mem_prefix {init : Finset (Coord k)}
    {step : ℕ → Finset (Coord k)} {m : ℕ} {c : Coord k} :
    c ∈ sideA_prefix init step m ↔ c ∈ init ∨ ∃ j < m, c ∈ step j := by
  induction m with
  | zero => simp [sideA_prefix]
  | succ m ih =>
      show c ∈ sideA_prefix init step m ∪ step m ↔ _
      rw [Finset.mem_union, ih]
      constructor
      · rintro ((h | ⟨j, hj, hcj⟩) | h)
        · exact Or.inl h
        · exact Or.inr ⟨j, by omega, hcj⟩
        · exact Or.inr ⟨m, by omega, h⟩
      · rintro (h | ⟨j, hj, hcj⟩)
        · exact Or.inl (Or.inl h)
        · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
          · exact Or.inl (Or.inr ⟨j, hlt, hcj⟩)
          · exact Or.inr hcj

/-- The data of Lemma 3.1 at `k = 2r`, `r ≥ 3`: a box, a partition and a peeling of `X`. -/
private structure SideACtx (r : ℕ) where
  B : Box (2 * r)
  part : Partition (2 * r) r
  peel : Peeling (2 * r) r part.X
  hr : 3 ≤ r

/-- Agreement of two families on a coordinate set. -/
private def sideA_agree (coords : Finset (Coord k)) (F G : Coord k → ℤ) : Prop :=
  ∀ c ∈ coords, F c = G c

namespace SideACtx

variable (ctx : SideACtx r)

/-- Relevant sets: cross or internal to `X`. -/
def rel : Finset (Finset (Fin (2 * r))) := relevantA ctx.part.X ctx.part.Z

/-- Stage sets `X_m`, `2 ≤ m ≤ r`. -/
def stages : Finset (Finset (Fin (2 * r))) :=
  (Finset.Icc 2 r).image ctx.peel.stage

/-- Union of the `𝒯_m`, `3 ≤ m ≤ r`. -/
def TmU : Finset (Finset (Fin (2 * r))) :=
  (Finset.Icc 3 r).biUnion (Tm ctx.peel)

/-- Initial sets: relevant, not a stage, in no `𝒯_m`. -/
def I0 : Finset (Finset (Fin (2 * r))) := ctx.rel \ (ctx.stages ∪ ctx.TmU)

def aCoords : Finset (Coord (2 * r)) := ctx.part.X.image Sum.inr

def initGCoords : Finset (Coord (2 * r)) := ctx.I0.image Sum.inl

def initCoords : Finset (Coord (2 * r)) := ctx.aCoords ∪ ctx.initGCoords

/-- Residue-step coordinates at step `m` (empty for `m < 3`). -/
def residueCoords (m : ℕ) : Finset (Coord (2 * r)) :=
  if 3 ≤ m then (Tm ctx.peel m).image Sum.inl else ∅

/-- All coordinates fixed at step `m` (residue then divisor). -/
def stepCoords (m : ℕ) : Finset (Coord (2 * r)) :=
  if 2 ≤ m then ctx.residueCoords m ∪ {Sum.inl (ctx.peel.stage m)} else ∅

/-- Coordinates known before step `m`. -/
def prefixCoords (m : ℕ) : Finset (Coord (2 * r)) :=
  sideA_prefix ctx.initCoords ctx.stepCoords m

/-- Agreement of two families on a coordinate set. -/
def Agree (coords : Finset (Coord (2 * r))) (F G : Coord (2 * r) → ℤ) : Prop :=
  ∀ c ∈ coords, F c = G c

lemma agree_union {coords₁ coords₂ : Finset (Coord (2 * r))}
    {F G : Coord (2 * r) → ℤ} :
    sideA_agree (coords₁ ∪ coords₂) F G ↔
      sideA_agree coords₁ F G ∧ sideA_agree coords₂ F G := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (Finset.mem_union_left _ hc),
      fun c hc => h c (Finset.mem_union_right _ hc)⟩
  · rintro ⟨h1, h2⟩ c hc
    rcases Finset.mem_union.mp hc with hc | hc
    · exact h1 c hc
    · exact h2 c hc

lemma agree_gval {coords : Finset (Coord (2 * r))} {F G : Coord (2 * r) → ℤ}
    {T : Finset (Fin (2 * r))} (h : sideA_agree coords F G)
    (hT : Sum.inl T ∈ coords) : gval F T = gval G T := by
  unfold gval
  rw [h _ hT]

lemma agree_aval {coords : Finset (Coord (2 * r))} {F G : Coord (2 * r) → ℤ}
    {b : Fin (2 * r)} (h : sideA_agree coords F G)
    (hb : Sum.inr b ∈ coords) : aval F b = aval G b :=
  h _ hb

lemma mem_rel {S : Finset (Fin (2 * r))} :
    S ∈ ctx.rel ↔ 2 ≤ S.card ∧ (S ∈ crossSets ctx.part.X ctx.part.Z ∨ S ⊆ ctx.part.X) :=
  mem_relevantA

lemma rel_card_le : ctx.rel.card ≤ 2 ^ (2 * r) := by
  have h : ctx.rel.card ≤ Fintype.card (Finset (Fin (2 * r))) :=
    Finset.card_le_univ _
  rwa [Fintype.card_finset, Fintype.card_fin] at h

lemma Tm_card_le (m : ℕ) : (Tm ctx.peel m).card ≤ 2 ^ (2 * r) := by
  have h : (Tm ctx.peel m).card ≤ Fintype.card (Finset (Fin (2 * r))) :=
    Finset.card_le_univ _
  rwa [Fintype.card_finset, Fintype.card_fin] at h

/-- Sets in `𝒯_m` are relevant. -/
lemma Tm_subset_rel {m : ℕ} (hm : 3 ≤ m) (hmr : m ≤ r) :
    Tm ctx.peel m ⊆ ctx.rel := by
  intro T hT
  rw [mem_Tm] at hT
  rw [ctx.mem_rel]
  refine ⟨hT.1, ?_⟩
  by_cases hZ : (T ∩ ctx.part.Z).Nonempty
  · left
    rw [mem_crossSets]
    refine ⟨hT.1, ?_, hZ⟩
    have him : ctx.peel.peel m ∈ T ∩ ctx.part.X := by
      have h1 : ctx.peel.peel m ∈ T ∩ ctx.peel.stage m := by
        rw [hT.2]; exact Finset.mem_singleton_self _
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h1).1,
        ctx.peel.stage_subset_X (by omega) hmr (Finset.mem_inter.mp h1).2⟩
    exact ⟨ctx.peel.peel m, him⟩
  · right
    intro b hb
    by_contra hbX
    apply hZ
    exact ⟨b, Finset.mem_inter.mpr ⟨hb,
      ctx.part.not_mem_X_iff.mp hbX⟩⟩

/-- Sets in `𝒫_m` are relevant. -/
lemma Pm_subset_rel {m : ℕ} (hm : 2 ≤ m) (hmr : m ≤ r) :
    Pm ctx.peel m ⊆ ctx.rel := by
  intro J hJ
  rw [mem_Pm] at hJ
  rw [ctx.mem_rel]
  exact ⟨hJ.2.2, Or.inr (hJ.2.1.subset.trans
    (ctx.peel.stage_subset_X hm hmr))⟩

/-- Stages are relevant. -/
lemma stage_mem_rel {m : ℕ} (hm : 2 ≤ m) (hmr : m ≤ r) :
    ctx.peel.stage m ∈ ctx.rel := by
  rw [ctx.mem_rel, ctx.peel.card_stage m hm hmr]
  exact ⟨hm, Or.inr (ctx.peel.stage_subset_X hm hmr)⟩

lemma mem_stages {S : Finset (Fin (2 * r))} :
    S ∈ ctx.stages ↔ ∃ m, 2 ≤ m ∧ m ≤ r ∧ ctx.peel.stage m = S := by
  simp [stages, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨m, ⟨h1, h2⟩, h3⟩; exact ⟨m, h1, h2, h3⟩
  · rintro ⟨m, h1, h2, h3⟩; exact ⟨m, ⟨h1, h2⟩, h3⟩

lemma mem_TmU {S : Finset (Fin (2 * r))} :
    S ∈ ctx.TmU ↔ ∃ m, 3 ≤ m ∧ m ≤ r ∧ S ∈ Tm ctx.peel m := by
  simp [TmU, Finset.mem_biUnion, Finset.mem_Icc]
  constructor
  · rintro ⟨m, ⟨h1, h2⟩, h3⟩; exact ⟨m, h1, h2, h3⟩
  · rintro ⟨m, h1, h2, h3⟩; exact ⟨m, ⟨h1, h2⟩, h3⟩

lemma mem_I0 {S : Finset (Fin (2 * r))} :
    S ∈ ctx.I0 ↔ S ∈ ctx.rel ∧ S ∉ ctx.stages ∧ S ∉ ctx.TmU := by
  simp [I0, Finset.mem_sdiff, Finset.mem_union, and_assoc]

lemma init_subset_prefix (m : ℕ) : ctx.initCoords ⊆ ctx.prefixCoords m := by
  intro c hc
  rw [prefixCoords, sideA_mem_prefix]
  exact Or.inl hc

lemma step_subset_prefix {j m : ℕ} (hj : j < m) :
    ctx.stepCoords j ⊆ ctx.prefixCoords m := by
  intro c hc
  rw [prefixCoords, sideA_mem_prefix]
  exact Or.inr ⟨j, hj, hc⟩

lemma prefixCoords_two : ctx.prefixCoords 2 = ctx.initCoords := by
  show sideA_prefix ctx.initCoords ctx.stepCoords 2 = ctx.initCoords
  show (sideA_prefix ctx.initCoords ctx.stepCoords 1 ∪ ctx.stepCoords 1) = _
  show ((sideA_prefix ctx.initCoords ctx.stepCoords 0 ∪ ctx.stepCoords 0)
    ∪ ctx.stepCoords 1) = _
  simp [sideA_prefix, stepCoords]

lemma prefixCoords_succ (m : ℕ) :
    ctx.prefixCoords (m + 1) = ctx.prefixCoords m ∪ ctx.stepCoords m := rfl

lemma stepCoords_of_ge {m : ℕ} (hm : 2 ≤ m) :
    ctx.stepCoords m = ctx.residueCoords m ∪ {Sum.inl (ctx.peel.stage m)} := by
  unfold stepCoords
  rw [if_pos hm]

lemma residueCoords_of_ge {m : ℕ} (hm : 3 ≤ m) :
    ctx.residueCoords m = (Tm ctx.peel m).image Sum.inl := by
  unfold residueCoords
  rw [if_pos hm]

/-- The paper's remark, divisor-step form: if `T` relevant meets `X_m`
in a nonempty set different from `X_m`, then `g_T` is known before the
divisor step `m` (i.e. its coordinate is in `prefixCoords m` or in the
residue coordinates of step `m`). -/
lemma known_divisor {m : ℕ} (hm : 2 ≤ m) (hmr : m ≤ r)
    {T : Finset (Fin (2 * r))} (hT : T ∈ ctx.rel)
    (hne : (T ∩ ctx.peel.stage m).Nonempty)
    (hneq : T ∩ ctx.peel.stage m ≠ ctx.peel.stage m) :
    Sum.inl T ∈ ctx.prefixCoords m ∪ ctx.residueCoords m := by
  by_cases hI0 : T ∈ ctx.I0
  · apply Finset.mem_union_left
    apply ctx.init_subset_prefix
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨T, hI0, rfl⟩
  have hclass : T ∈ ctx.stages ∨ T ∈ ctx.TmU := by
    by_contra hcon
    push_neg at hcon
    exact hI0 ((ctx.mem_I0).mpr ⟨hT, hcon.1, hcon.2⟩)
  rcases hclass with hstage | hTm
  · obtain ⟨j, hj2, hjr, rfl⟩ := ctx.mem_stages.mp hstage
    have hjm : j < m := by
      by_contra hcon
      push_neg at hcon
      apply hneq
      have hsub : ctx.peel.stage m ⊆ ctx.peel.stage j :=
        ctx.peel.stage_subset hm hcon hjr
      ext b
      simp only [Finset.mem_inter]
      exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
    apply Finset.mem_union_left
    apply ctx.step_subset_prefix hjm
    rw [ctx.stepCoords_of_ge hj2]
    exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  · obtain ⟨j, hj3, hjr, hTj⟩ := ctx.mem_TmU.mp hTm
    rw [mem_Tm] at hTj
    rcases lt_trichotomy j m with hjm | rfl | hjm
    · apply Finset.mem_union_left
      apply ctx.step_subset_prefix hjm
      rw [ctx.stepCoords_of_ge (by omega), ctx.residueCoords_of_ge hj3]
      exact Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨T, mem_Tm.mpr hTj, rfl⟩)
    · apply Finset.mem_union_right
      rw [ctx.residueCoords_of_ge hj3]
      exact Finset.mem_image.mpr ⟨T, mem_Tm.mpr hTj, rfl⟩
    · exfalso
      obtain ⟨b, hb⟩ := hne
      rw [Finset.mem_inter] at hb
      have hsub : ctx.peel.stage m ⊆ ctx.peel.stage (j - 1) :=
        ctx.peel.stage_subset hm (by omega) (by omega)
      have hb1 : b ∈ ctx.peel.stage (j - 1) := hsub hb.2
      rw [(ctx.peel.step j hj3 hjr).2] at hb1
      have hb2 : b ∈ ctx.peel.stage j := (Finset.mem_sdiff.mp hb1).1
      have hbne : b ≠ ctx.peel.peel j := by
        have h := (Finset.mem_sdiff.mp hb1).2
        simpa using h
      have hb3 : b ∈ T ∩ ctx.peel.stage j := Finset.mem_inter.mpr ⟨hb.1, hb2⟩
      rw [hTj.2] at hb3
      exact hbne (Finset.mem_singleton.mp hb3)

/-- The paper's remark, residue-step form: if moreover `m ≥ 3` and
`T ∩ X_m ≠ {i_m}`, then `g_T` is known before the residue step `m`. -/
lemma known_residue {m : ℕ} (hm : 3 ≤ m) (hmr : m ≤ r)
    {T : Finset (Fin (2 * r))} (hT : T ∈ ctx.rel)
    (hne : (T ∩ ctx.peel.stage m).Nonempty)
    (hneq : T ∩ ctx.peel.stage m ≠ ctx.peel.stage m)
    (hneq2 : T ∩ ctx.peel.stage m ≠ {ctx.peel.peel m}) :
    Sum.inl T ∈ ctx.prefixCoords m := by
  have h := ctx.known_divisor (by omega) hmr hT hne hneq
  rcases Finset.mem_union.mp h with h | h
  · exact h
  · exfalso
    rw [ctx.residueCoords_of_ge hm] at h
    obtain ⟨T', hT', hTT'⟩ := Finset.mem_image.mp h
    have : T' = T := Sum.inl.inj hTT'
    subst this
    exact hneq2 (mem_Tm.mp hT').2

/-- `a_b` for `b ∈ X` is known from the start. -/
lemma aval_known {b : Fin (2 * r)} (hb : b ∈ ctx.part.X) (m : ℕ) :
    Sum.inr b ∈ ctx.prefixCoords m := by
  apply ctx.init_subset_prefix
  apply Finset.mem_union_left
  exact Finset.mem_image.mpr ⟨b, hb, rfl⟩

/-- Determination: two families satisfying `SideACond` that agree on `prefixCoords (r+1)`
are equal. -/
lemma eq_of_agree_prefix_succ {F G : Coord (2 * r) → ℤ}
    (hF : SideACond ctx.B ctx.part F) (hG : SideACond ctx.B ctx.part G)
    (h : sideA_agree (ctx.prefixCoords (r + 1)) F G) : F = G := by
  funext c
  cases c with
  | inr b =>
      by_cases hb : b ∈ ctx.part.X
      · exact h _ (ctx.aval_known hb _)
      · rw [hF.2.2.2.1 b hb, hG.2.2.2.1 b hb]
  | inl S =>
      by_cases hS : S ∈ ctx.rel
      · by_cases hI0 : S ∈ ctx.I0
        · apply h
          apply ctx.init_subset_prefix
          apply Finset.mem_union_right
          exact Finset.mem_image.mpr ⟨S, hI0, rfl⟩
        have hclass : S ∈ ctx.stages ∨ S ∈ ctx.TmU := by
          by_contra hcon
          push_neg at hcon
          exact hI0 ((ctx.mem_I0).mpr ⟨hS, hcon.1, hcon.2⟩)
        rcases hclass with hstage | hTm
        · obtain ⟨j, hj2, hjr, rfl⟩ := ctx.mem_stages.mp hstage
          apply h
          apply ctx.step_subset_prefix (by omega : j < r + 1)
          rw [ctx.stepCoords_of_ge hj2]
          exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
        · obtain ⟨j, hj3, hjr, hSj⟩ := ctx.mem_TmU.mp hTm
          apply h
          apply ctx.step_subset_prefix (by omega : j < r + 1)
          rw [ctx.stepCoords_of_ge (by omega), ctx.residueCoords_of_ge hj3]
          exact Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨S, hSj, rfl⟩)
      · have hS' : S ∉ relevantA ctx.part.X ctx.part.Z := hS
        rw [hF.2.1 S hS', hG.2.1 S hS']

/-! ### Facts about a family satisfying `SideACond` -/

lemma gval_pos {F : Coord (2 * r) → ℤ} (hF : SideACond ctx.B ctx.part F)
    {S : Finset (Fin (2 * r))} (hS : S ∈ ctx.rel) : 0 < gval F S := by
  have h1 := (hF.1 S hS).1
  have h2 : 0 < ctx.B.G S :=
    ctx.B.G_pos (Finset.mem_filter.mp hS).1
  omega

lemma G_le_gval {F : Coord (2 * r) → ℤ} (hF : SideACond ctx.B ctx.part F)
    {S : Finset (Fin (2 * r))} (hS : S ∈ ctx.rel) :
    ctx.B.G S ≤ gval F S := (hF.1 S hS).1

lemma gval_lt {F : Coord (2 * r) → ℤ} (hF : SideACond ctx.B ctx.part F)
    {S : Finset (Fin (2 * r))} (hS : S ∈ ctx.rel) :
    gval F S < 2 * ctx.B.G S := (hF.1 S hS).2

lemma F_inl_eq_gval {F : Coord (2 * r) → ℤ} (hF : SideACond ctx.B ctx.part F)
    {S : Finset (Fin (2 * r))} (hS : S ∈ ctx.rel) :
    F (Sum.inl S) = (gval F S : ℤ) := by
  unfold gval
  rw [Int.toNat_of_nonneg]
  have hpos := ctx.gval_pos hF hS
  unfold gval at hpos
  omega

lemma gval_le_twoY {F : Coord (2 * r) → ℤ} (hF : SideACond ctx.B ctx.part F)
    {S : Finset (Fin (2 * r))} (hS : S ∈ ctx.rel) :
    (gval F S : ℝ) ≤ 2 * Ybox ctx.B := by
  have hcard : 2 ≤ S.card := (ctx.mem_rel.mp hS).1
  obtain ⟨i, hi⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  have hGY : (ctx.B.G S : ℝ) ≤ Ybox ctx.B :=
    ctx.B.G_le_Y (Finset.mem_filter.mp hS).1 hi
  have hlt : (gval F S : ℝ) < 2 * (ctx.B.G S : ℝ) := by
    exact_mod_cast ctx.gval_lt hF hS
  linarith

lemma qOf_pos {F : Coord (2 * r) → ℤ} (hF : SideACond ctx.B ctx.part F)
    (b : Fin (2 * r)) : 0 < qOf ctx.rel (gval F) b := by
  unfold qOf
  apply Finset.prod_pos
  intro S hS
  exact ctx.gval_pos hF (Finset.mem_filter.mp hS).1

/-- `σ_J ≠ 0` for nonempty `J ⊆ X`. -/
lemma sigma_ne {F : Coord (2 * r) → ℤ} (hF : SideACond ctx.B ctx.part F)
    {J : Finset (Fin (2 * r))} (hJX : J ⊆ ctx.part.X) (hJ : J.Nonempty) :
    (∑ b ∈ J, (aval F b : ℚ) / qOf ctx.rel (gval F) b) ≠ 0 :=
  hF.2.2.2.2.2.2 J hJX hJ

/-- The basic inequality, wrapped for this context. -/
lemma basic_ineq {F : Coord (2 * r) → ℤ} (hF : SideACond ctx.B ctx.part F)
    {J : Finset (Fin (2 * r))} (hJX : J ⊆ ctx.part.X) (hJ : J ∈ ctx.rel)
    {p : ℕ} (hp : p.Prime) (hpJ : p ∣ gval F J)
    (hσ : (∑ b ∈ J, (aval F b : ℚ) / qOf ctx.rel (gval F) b) ≠ 0) :
    -(∑ S ∈ ctx.rel.filter (fun S => J ⊂ S),
        ((gval F S).factorization p : ℤ)) ≤
      padicValRat p (∑ b ∈ J, (aval F b : ℚ) / qOf ctx.rel (gval F) b) := by
  apply basic_inequality (𝒮 := ctx.rel) (g := gval F) (X := ctx.part.X)
    (J := J) (a := aval F)
    (t := ∑ b ∈ ctx.part.X, (aval F b : ℚ) / qOf ctx.rel (gval F) b)
  · intro S hS
    exact ctx.gval_pos hF hS
  · intro S hS T hT h1 h2
    exact hF.2.2.2.2.1 S hS T hT h1 h2
  · exact hJX
  · exact hJ
  · rfl
  · have hfilter : ctx.rel.filter
        (fun S => (S ∩ ctx.part.X).Nonempty ∧ (S ∩ ctx.part.Xᶜ).Nonempty)
        = crossSets ctx.part.X ctx.part.Z := by
      ext S
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨-, hX, hXc⟩
        rw [mem_crossSets]
        refine ⟨?_, hX, ?_⟩
        · obtain ⟨b, hb⟩ := hX
          obtain ⟨c, hc⟩ := hXc
          rw [Finset.mem_inter] at hb hc
          have hbc : b ≠ c := by
            intro h
            subst h
            exact (Finset.mem_compl.mp hc.2) hb.2
          exact Finset.one_lt_card.mpr ⟨b, hb.1, c, hc.1, hbc⟩
        · rwa [ctx.part.Z_eq_compl]
      · intro hS
        rw [mem_crossSets] at hS
        refine ⟨?_, hS.2.1, ?_⟩
        · rw [ctx.mem_rel]
          exact ⟨hS.1, Or.inl (mem_crossSets.mpr hS)⟩
        · rw [← ctx.part.Z_eq_compl]
          exact hS.2.2
    rw [hfilter]
    exact hF.2.2.2.2.2.1
  · exact hp
  · exact hpJ
  · exact hσ

/-! ### Combinatorics of stages, `𝒫_m`, `𝒯_m` -/

lemma peel_mem_stage {m : ℕ} (hm : 3 ≤ m) (hmr : m ≤ r) :
    ctx.peel.peel m ∈ ctx.peel.stage m := (ctx.peel.step m hm hmr).1

lemma peel_mem_X {m : ℕ} (hm : 3 ≤ m) (hmr : m ≤ r) :
    ctx.peel.peel m ∈ ctx.part.X :=
  ctx.peel.stage_subset_X (by omega) hmr (ctx.peel_mem_stage hm hmr)

/-- No stage belongs to a `𝒯_m`. -/
lemma stage_not_mem_Tm {j m : ℕ} (hj : 2 ≤ j) (hjr : j ≤ r)
    (hm : 3 ≤ m) (hmr : m ≤ r) : ctx.peel.stage j ∉ Tm ctx.peel m := by
  intro h
  rw [mem_Tm] at h
  have hsub : ctx.peel.stage (min j m) ⊆ ctx.peel.stage j ∩ ctx.peel.stage m := by
    apply Finset.subset_inter
    · exact ctx.peel.stage_subset (by omega) (min_le_left j m) hjr
    · exact ctx.peel.stage_subset (by omega) (min_le_right j m) hmr
  have hcard := Finset.card_le_card hsub
  rw [h.2, Finset.card_singleton,
    ctx.peel.card_stage (min j m) (by omega) (by omega)] at hcard
  omega

/-- Sets in `𝒫_m` are not stages. -/
lemma Pm_not_stage {m : ℕ} (hm : 3 ≤ m) (hmr : m ≤ r)
    {J : Finset (Fin (2 * r))} (hJ : J ∈ Pm ctx.peel m) : J ∉ ctx.stages := by
  intro hstage
  obtain ⟨j, hj2, hjr, rfl⟩ := ctx.mem_stages.mp hstage
  rw [mem_Pm] at hJ
  by_cases hmj : m ≤ j
  · have hsub : ctx.peel.stage m ⊆ ctx.peel.stage j :=
      ctx.peel.stage_subset (by omega) hmj hjr
    have hcard : (ctx.peel.stage j).card < (ctx.peel.stage m).card :=
      Finset.card_lt_card hJ.2.1
    rw [ctx.peel.card_stage j hj2 hjr, ctx.peel.card_stage m (by omega) hmr] at hcard
    omega
  · have hjm : j < m := by omega
    have hsub : ctx.peel.stage j ⊆ ctx.peel.stage (m - 1) :=
      ctx.peel.stage_subset hj2 (by omega) (by omega)
    exact ctx.peel.peel_not_mem hm hmr (by omega) (by omega)
      (hsub hJ.1)

/-- Cross sets are not stages. -/
lemma cross_not_stage {S : Finset (Fin (2 * r))}
    (hS : S ∈ crossSets ctx.part.X ctx.part.Z) : S ∉ ctx.stages := by
  intro hstage
  obtain ⟨j, hj2, hjr, rfl⟩ := ctx.mem_stages.mp hstage
  rw [mem_crossSets] at hS
  obtain ⟨b, hb⟩ := hS.2.2
  rw [Finset.mem_inter] at hb
  exact Finset.disjoint_left.mp ctx.part.hdisj
    (ctx.peel.stage_subset_X hj2 hjr hb.1) hb.2

/-- Every internal non-stage set with at least two elements lies in
some `𝒫_m`, `3 ≤ m ≤ r` (least `m` with `J ⊆ X_m`). -/
lemma internal_mem_Pm {J : Finset (Fin (2 * r))} (hJX : J ⊆ ctx.part.X)
    (hcard : 2 ≤ J.card) (hstage : J ∉ ctx.stages) :
    ∃ m, 3 ≤ m ∧ m ≤ r ∧ J ∈ Pm ctx.peel m := by
  classical
  have hr := ctx.hr
  set s : Finset ℕ := (Finset.Icc 2 r).filter (fun m => J ⊆ ctx.peel.stage m)
    with hs
  have hne : s.Nonempty := by
    refine ⟨r, ?_⟩
    rw [hs, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, le_rfl⟩, by rw [ctx.peel.stage_r]; exact hJX⟩
  set m := s.min' hne with hm
  have hm_mem : m ∈ s := s.min'_mem hne
  rw [hs, Finset.mem_filter, Finset.mem_Icc] at hm_mem
  obtain ⟨⟨hm2, hmr⟩, hJm⟩ := hm_mem
  have hm3 : 3 ≤ m := by
    by_contra hcon
    have hm_eq : m = 2 := by omega
    apply hstage
    rw [hm_eq] at hJm
    have hJeq : J = ctx.peel.stage 2 := by
      apply Finset.eq_of_subset_of_card_le hJm
      rw [ctx.peel.card_stage 2 le_rfl (by omega)]
      exact hcard
    rw [ctx.mem_stages]
    exact ⟨2, le_rfl, by omega, hJeq.symm⟩
  have him : ctx.peel.peel m ∈ J := by
    by_contra hcon
    have hsub : J ⊆ ctx.peel.stage (m - 1) := by
      rw [(ctx.peel.step m hm3 hmr).2]
      intro b hb
      rw [Finset.mem_sdiff]
      exact ⟨hJm hb, by
        simp only [Finset.mem_singleton]
        intro h
        subst h
        exact hcon hb⟩
    have hmem : m - 1 ∈ s := by
      rw [hs, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, hsub⟩
    have hle := s.min'_le (m - 1) hmem
    omega
  refine ⟨m, hm3, hmr, mem_Pm.mpr ⟨him, ⟨hJm, ?_⟩, hcard⟩⟩
  intro hsub
  apply hstage
  rw [ctx.mem_stages]
  exact ⟨m, by omega, hmr, le_antisymm hsub hJm⟩

/-- The `𝒫_m` are pairwise disjoint. -/
lemma Pm_pairwise_disjoint :
    Set.PairwiseDisjoint (↑(Finset.Icc 3 r)) (Pm ctx.peel) := by
  have key : ∀ m m' : ℕ, 3 ≤ m → m ≤ r → 3 ≤ m' → m' ≤ r → m < m' →
      Disjoint (Pm ctx.peel m) (Pm ctx.peel m') := by
    intro m m' hm hmr hm' hm'r hlt
    rw [Finset.disjoint_left]
    intro J hJ hJ'
    rw [mem_Pm] at hJ hJ'
    have hsub : ctx.peel.stage m ⊆ ctx.peel.stage (m' - 1) :=
      ctx.peel.stage_subset (by omega) (by omega) (by omega)
    exact ctx.peel.peel_not_mem hm' hm'r (by omega) (by omega)
      (hsub (hJ.2.1.subset hJ'.1))
  intro m hm m' hm' hne
  simp only [Finset.coe_Icc, Set.mem_Icc] at hm hm'
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key m m' hm.1 hm.2 hm'.1 hm'.2 hlt
  · exact (key m' m hm'.1 hm'.2 hm.1 hm.2 hlt).symm

/-- The `𝒯_m` are pairwise disjoint. -/
lemma Tm_pairwise_disjoint :
    Set.PairwiseDisjoint (↑(Finset.Icc 3 r)) (Tm ctx.peel) := by
  have key : ∀ m m' : ℕ, 3 ≤ m → m ≤ r → 3 ≤ m' → m' ≤ r → m < m' →
      Disjoint (Tm ctx.peel m) (Tm ctx.peel m') := by
    intro m m' hm hmr hm' hm'r hlt
    rw [Finset.disjoint_left]
    intro T hT hT'
    rw [mem_Tm] at hT hT'
    have him : ctx.peel.peel m ∈ T ∩ ctx.peel.stage m := by
      rw [hT.2]; exact Finset.mem_singleton_self _
    rw [Finset.mem_inter] at him
    have hsub : ctx.peel.stage m ⊆ ctx.peel.stage (m' - 1) :=
      ctx.peel.stage_subset (by omega) (by omega) (by omega)
    have him2 : ctx.peel.peel m ∈ T ∩ ctx.peel.stage m' := by
      apply Finset.mem_inter.mpr
      refine ⟨him.1, ?_⟩
      have h := hsub him.2
      rw [(ctx.peel.step m' hm' hm'r).2] at h
      exact (Finset.mem_sdiff.mp h).1
    rw [hT'.2] at him2
    have heq : ctx.peel.peel m = ctx.peel.peel m' := Finset.mem_singleton.mp him2
    exact ctx.peel.peel_not_mem hm' hm'r (by omega) (by omega)
      (heq ▸ hsub him.2)
  intro m hm m' hm' hne
  simp only [Finset.coe_Icc, Set.mem_Icc] at hm hm'
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key m m' hm.1 hm.2 hm'.1 hm'.2 hlt
  · exact (key m' m hm'.1 hm'.2 hm.1 hm.2 hlt).symm

/-- Moved sets at step `m`: internal sets in `𝒯_m`. -/
def moved (m : ℕ) : Finset (Finset (Fin (2 * r))) :=
  Tm ctx.peel m ∩ internalSets ctx.part.X

/-- Free sets: in some `𝒫_m`, in no `𝒯_m`. -/
def free : Finset (Finset (Fin (2 * r))) :=
  (Finset.Icc 3 r).biUnion (Pm ctx.peel) \ ctx.TmU

lemma I0_eq : ctx.I0 = ctx.free ∪ (crossSets ctx.part.X ctx.part.Z \ ctx.TmU) := by
  ext S
  rw [ctx.mem_I0, Finset.mem_union]
  constructor
  · rintro ⟨hrel, hstage, hTmU⟩
    rcases (ctx.mem_rel.mp hrel).2 with hcross | hsub
    · right
      exact Finset.mem_sdiff.mpr ⟨hcross, hTmU⟩
    · left
      rw [free, Finset.mem_sdiff]
      refine ⟨?_, hTmU⟩
      obtain ⟨m, hm3, hmr, hPm⟩ :=
        ctx.internal_mem_Pm hsub (ctx.mem_rel.mp hrel).1 hstage
      exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm3, hmr⟩, hPm⟩
  · rintro (h | h)
    · rw [free, Finset.mem_sdiff, Finset.mem_biUnion] at h
      obtain ⟨⟨m, hm, hPm⟩, hTmU⟩ := h
      rw [Finset.mem_Icc] at hm
      exact ⟨ctx.Pm_subset_rel (by omega) hm.2 hPm,
        ctx.Pm_not_stage hm.1 hm.2 hPm, hTmU⟩
    · rw [Finset.mem_sdiff] at h
      refine ⟨?_, ctx.cross_not_stage h.1, h.2⟩
      rw [ctx.mem_rel]
      exact ⟨(mem_crossSets.mp h.1).1, Or.inl h.1⟩

lemma disjoint_free_cross :
    Disjoint ctx.free (crossSets ctx.part.X ctx.part.Z \ ctx.TmU) := by
  rw [Finset.disjoint_left]
  intro S hS hScross
  rw [free, Finset.mem_sdiff, Finset.mem_biUnion] at hS
  obtain ⟨⟨m, hm, hPm⟩, -⟩ := hS
  rw [Finset.mem_Icc] at hm
  rw [Finset.mem_sdiff, mem_crossSets] at hScross
  obtain ⟨b, hb⟩ := hScross.1.2.2
  rw [Finset.mem_inter] at hb
  have hsub : S ⊆ ctx.part.X :=
    (mem_Pm.mp hPm).2.1.subset.trans
      (ctx.peel.stage_subset_X (by omega) hm.2)
  exact Finset.disjoint_left.mp ctx.part.hdisj (hsub hb.1) hb.2

lemma biUnion_Pm_eq :
    (Finset.Icc 3 r).biUnion (Pm ctx.peel)
      = ctx.free ∪ (Finset.Icc 3 r).biUnion ctx.moved := by
  ext J
  rw [Finset.mem_union]
  constructor
  · intro hJ
    by_cases hTmU : J ∈ ctx.TmU
    · right
      rw [Finset.mem_biUnion] at hJ ⊢
      obtain ⟨m, hm, hPm⟩ := hJ
      rw [Finset.mem_Icc] at hm
      obtain ⟨j, hj3, hjr, hTj⟩ := ctx.mem_TmU.mp hTmU
      refine ⟨j, Finset.mem_Icc.mpr ⟨hj3, hjr⟩, ?_⟩
      rw [moved, Finset.mem_inter, mem_internalSets]
      exact ⟨hTj, (mem_Pm.mp hPm).2.2,
        (mem_Pm.mp hPm).2.1.subset.trans
          (ctx.peel.stage_subset_X (by omega) hm.2)⟩
    · left
      rw [free, Finset.mem_sdiff]
      exact ⟨hJ, hTmU⟩
  · rintro (h | h)
    · exact (Finset.mem_sdiff.mp h).1
    · rw [Finset.mem_biUnion] at h
      obtain ⟨m, hm, hmoved⟩ := h
      rw [Finset.mem_Icc] at hm
      rw [moved, Finset.mem_inter, mem_internalSets] at hmoved
      obtain ⟨j, hj3, hjr, hPj⟩ := ctx.internal_mem_Pm hmoved.2.2
        hmoved.2.1 (by
          intro hstage
          obtain ⟨i, hi2, hir, rfl⟩ := ctx.mem_stages.mp hstage
          exact ctx.stage_not_mem_Tm hi2 hir hm.1 hm.2 hmoved.1)
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj3, hjr⟩, hPj⟩

lemma disjoint_free_moved :
    Disjoint ctx.free ((Finset.Icc 3 r).biUnion ctx.moved) := by
  rw [Finset.disjoint_left]
  intro S hS hSmoved
  rw [free, Finset.mem_sdiff] at hS
  apply hS.2
  rw [Finset.mem_biUnion] at hSmoved
  obtain ⟨m, hm, hmoved⟩ := hSmoved
  rw [Finset.mem_Icc] at hm
  exact ctx.mem_TmU.mpr ⟨m, hm.1, hm.2,
    (Finset.mem_inter.mp hmoved).1⟩

lemma Tm_eq (m : ℕ) (hm : 3 ≤ m) (hmr : m ≤ r) :
    Tm ctx.peel m
      = (crossSets ctx.part.X ctx.part.Z ∩ Tm ctx.peel m) ∪ ctx.moved m := by
  ext T
  rw [Finset.mem_union]
  constructor
  · intro hT
    have hrel := ctx.Tm_subset_rel hm hmr hT
    rcases (ctx.mem_rel.mp hrel).2 with hcross | hsub
    · left
      exact Finset.mem_inter.mpr ⟨hcross, hT⟩
    · right
      rw [moved, Finset.mem_inter, mem_internalSets]
      exact ⟨hT, (mem_Tm.mp hT).1, hsub⟩
  · rintro (h | h)
    · exact (Finset.mem_inter.mp h).2
    · exact (Finset.mem_inter.mp h).1

lemma disjoint_crossTm_moved (m : ℕ) :
    Disjoint (crossSets ctx.part.X ctx.part.Z ∩ Tm ctx.peel m) (ctx.moved m) := by
  rw [Finset.disjoint_left]
  intro T hT hTmoved
  rw [Finset.mem_inter, mem_crossSets] at hT
  rw [moved, Finset.mem_inter, mem_internalSets] at hTmoved
  obtain ⟨b, hb⟩ := hT.1.2.2
  rw [Finset.mem_inter] at hb
  exact Finset.disjoint_left.mp ctx.part.hdisj (hTmoved.2.2 hb.1) hb.2

lemma cross_eq :
    crossSets ctx.part.X ctx.part.Z
      = (crossSets ctx.part.X ctx.part.Z \ ctx.TmU)
        ∪ (Finset.Icc 3 r).biUnion
          (fun m => crossSets ctx.part.X ctx.part.Z ∩ Tm ctx.peel m) := by
  ext S
  rw [Finset.mem_union]
  constructor
  · intro hS
    by_cases hTmU : S ∈ ctx.TmU
    · right
      obtain ⟨m, hm3, hmr, hTm⟩ := ctx.mem_TmU.mp hTmU
      exact Finset.mem_biUnion.mpr
        ⟨m, Finset.mem_Icc.mpr ⟨hm3, hmr⟩, Finset.mem_inter.mpr ⟨hS, hTm⟩⟩
    · left
      exact Finset.mem_sdiff.mpr ⟨hS, hTmU⟩
  · rintro (h | h)
    · exact (Finset.mem_sdiff.mp h).1
    · rw [Finset.mem_biUnion] at h
      obtain ⟨m, -, hm⟩ := h
      exact (Finset.mem_inter.mp hm).1

lemma disjoint_cross_sdiff_biUnion :
    Disjoint (crossSets ctx.part.X ctx.part.Z \ ctx.TmU)
      ((Finset.Icc 3 r).biUnion
        (fun m => crossSets ctx.part.X ctx.part.Z ∩ Tm ctx.peel m)) := by
  rw [Finset.disjoint_left]
  intro S hS hS2
  rw [Finset.mem_sdiff] at hS
  apply hS.2
  rw [Finset.mem_biUnion] at hS2
  obtain ⟨m, hm, hmS⟩ := hS2
  rw [Finset.mem_Icc] at hm
  exact ctx.mem_TmU.mpr ⟨m, hm.1, hm.2, (Finset.mem_inter.mp hmS).2⟩

lemma crossTm_pairwise_disjoint :
    Set.PairwiseDisjoint (↑(Finset.Icc 3 r))
      (fun m => crossSets ctx.part.X ctx.part.Z ∩ Tm ctx.peel m) := by
  intro m hm m' hm' hne
  have h := ctx.Tm_pairwise_disjoint hm hm' hne
  exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right h

lemma moved_pairwise_disjoint :
    Set.PairwiseDisjoint (↑(Finset.Icc 3 r)) ctx.moved := by
  intro m hm m' hm' hne
  have h := ctx.Tm_pairwise_disjoint hm hm' hne
  exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left h

/-- Product of `G_S` over a set of sets. -/
def Gprod (s : Finset (Finset (Fin (2 * r)))) : ℕ := ∏ S ∈ s, ctx.B.G S

lemma Gprod_pos {s : Finset (Finset (Fin (2 * r)))} (hs : s ⊆ ctx.rel) :
    0 < ctx.Gprod s := by
  apply Finset.prod_pos
  intro S hS
  exact ctx.B.G_pos (Finset.mem_filter.mp (hs hS)).1

lemma free_subset_rel : ctx.free ⊆ ctx.rel := by
  intro S hS
  rw [free, Finset.mem_sdiff, Finset.mem_biUnion] at hS
  obtain ⟨⟨m, hm, hPm⟩, -⟩ := hS
  rw [Finset.mem_Icc] at hm
  exact ctx.Pm_subset_rel (by omega) hm.2 hPm

lemma cross_sdiff_subset_rel :
    crossSets ctx.part.X ctx.part.Z \ ctx.TmU ⊆ ctx.rel := by
  intro S hS
  rw [ctx.mem_rel]
  have hcross := (Finset.mem_sdiff.mp hS).1
  exact ⟨(mem_crossSets.mp hcross).1, Or.inl hcross⟩

lemma crossTm_subset_rel {m : ℕ} (hm : 3 ≤ m) (hmr : m ≤ r) :
    crossSets ctx.part.X ctx.part.Z ∩ Tm ctx.peel m ⊆ ctx.rel :=
  Finset.inter_subset_right.trans (ctx.Tm_subset_rel hm hmr)

lemma moved_subset_rel {m : ℕ} (hm : 3 ≤ m) (hmr : m ≤ r) :
    ctx.moved m ⊆ ctx.rel :=
  Finset.inter_subset_left.trans (ctx.Tm_subset_rel hm hmr)

/-- The identity that ends the proof of Lemma 3.1, in real form:
`(∏_{I0} G) · ∏_m (1 + C_m/Π_m) = D_X · ∏_m (1 + Π_m/C_m)`. -/
lemma partition_identity :
    (ctx.Gprod ctx.I0 : ℝ)
        * ∏ m ∈ Finset.Icc 3 r,
            (1 + CM ctx.B ctx.peel m / PiM ctx.B ctx.peel m)
      = DX ctx.B ctx.part.X ctx.part.Z
        * ∏ m ∈ Finset.Icc 3 r,
            (1 + PiM ctx.B ctx.peel m / CM ctx.B ctx.peel m) := by
  have hI0 : ctx.Gprod ctx.I0
      = ctx.Gprod ctx.free
        * ctx.Gprod (crossSets ctx.part.X ctx.part.Z \ ctx.TmU) := by
    rw [ctx.I0_eq, Gprod, Finset.prod_union ctx.disjoint_free_cross]
    rfl
  have hDX : (∏ S ∈ crossSets ctx.part.X ctx.part.Z, ctx.B.G S)
      = ctx.Gprod (crossSets ctx.part.X ctx.part.Z \ ctx.TmU)
        * ∏ m ∈ Finset.Icc 3 r,
            ctx.Gprod (crossSets ctx.part.X ctx.part.Z ∩ Tm ctx.peel m) := by
    unfold Gprod
    conv_lhs => rw [ctx.cross_eq]
    rw [Finset.prod_union ctx.disjoint_cross_sdiff_biUnion,
      Finset.prod_biUnion ctx.crossTm_pairwise_disjoint]
  have hCM : ∀ m ∈ Finset.Icc 3 r,
      (∏ T ∈ Tm ctx.peel m, ctx.B.G T)
      = ctx.Gprod (crossSets ctx.part.X ctx.part.Z ∩ Tm ctx.peel m)
        * ctx.Gprod (ctx.moved m) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    unfold Gprod
    conv_lhs => rw [ctx.Tm_eq m hm.1 hm.2]
    rw [Finset.prod_union (ctx.disjoint_crossTm_moved m)]
  have hPi : ∏ m ∈ Finset.Icc 3 r, (∏ J ∈ Pm ctx.peel m, ctx.B.G J)
      = ctx.Gprod ctx.free
        * ∏ m ∈ Finset.Icc 3 r, ctx.Gprod (ctx.moved m) := by
    have h1 : ∏ m ∈ Finset.Icc 3 r, (∏ J ∈ Pm ctx.peel m, ctx.B.G J)
        = ctx.Gprod ((Finset.Icc 3 r).biUnion (Pm ctx.peel)) := by
      unfold Gprod
      rw [Finset.prod_biUnion ctx.Pm_pairwise_disjoint]
    rw [h1, ctx.biUnion_Pm_eq, Gprod,
      Finset.prod_union ctx.disjoint_free_moved,
      Finset.prod_biUnion ctx.moved_pairwise_disjoint]
    rfl
  -- Positivity facts for field simplification.
  have hF : (0 : ℝ) < ctx.Gprod ctx.free := by
    exact_mod_cast ctx.Gprod_pos ctx.free_subset_rel
  have hD0 : (0 : ℝ)
      < ctx.Gprod (crossSets ctx.part.X ctx.part.Z \ ctx.TmU) := by
    exact_mod_cast ctx.Gprod_pos ctx.cross_sdiff_subset_rel
  have hc : ∀ m ∈ Finset.Icc 3 r, (0 : ℝ)
      < ctx.Gprod (crossSets ctx.part.X ctx.part.Z ∩ Tm ctx.peel m) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    exact_mod_cast ctx.Gprod_pos (ctx.crossTm_subset_rel hm.1 hm.2)
  have hd : ∀ m ∈ Finset.Icc 3 r, (0 : ℝ) < ctx.Gprod (ctx.moved m) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    exact_mod_cast ctx.Gprod_pos (ctx.moved_subset_rel hm.1 hm.2)
  have hP : ∀ m ∈ Finset.Icc 3 r, (0 : ℝ) < PiM ctx.B ctx.peel m := by
    intro m _
    exact_mod_cast PiM_pos ctx.B ctx.peel m
  have hC : ∀ m ∈ Finset.Icc 3 r, (0 : ℝ) < CM ctx.B ctx.peel m := by
    intro m _
    exact_mod_cast CM_pos ctx.B ctx.peel m
  have hprodP : (0 : ℝ) < ∏ m ∈ Finset.Icc 3 r, PiM ctx.B ctx.peel m :=
    Finset.prod_pos hP
  have hprodC : (0 : ℝ) < ∏ m ∈ Finset.Icc 3 r, CM ctx.B ctx.peel m :=
    Finset.prod_pos hC
  have hprodc : (0 : ℝ) < ∏ m ∈ Finset.Icc 3 r,
      (ctx.Gprod (crossSets ctx.part.X ctx.part.Z ∩ Tm ctx.peel m) : ℝ) :=
    Finset.prod_pos hc
  have hprodd : (0 : ℝ) < ∏ m ∈ Finset.Icc 3 r,
      (ctx.Gprod (ctx.moved m) : ℝ) :=
    Finset.prod_pos hd
  have hL : ∏ m ∈ Finset.Icc 3 r,
        (1 + CM ctx.B ctx.peel m / PiM ctx.B ctx.peel m)
      = (∏ m ∈ Finset.Icc 3 r,
          (PiM ctx.B ctx.peel m + CM ctx.B ctx.peel m))
        / ∏ m ∈ Finset.Icc 3 r, PiM ctx.B ctx.peel m := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro m hm
    have hPne : PiM ctx.B ctx.peel m ≠ 0 := (hP m hm).ne'
    field_simp
  have hR : ∏ m ∈ Finset.Icc 3 r,
        (1 + PiM ctx.B ctx.peel m / CM ctx.B ctx.peel m)
      = (∏ m ∈ Finset.Icc 3 r,
          (PiM ctx.B ctx.peel m + CM ctx.B ctx.peel m))
        / ∏ m ∈ Finset.Icc 3 r, CM ctx.B ctx.peel m := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro m hm
    have hCne : CM ctx.B ctx.peel m ≠ 0 := (hC m hm).ne'
    field_simp
    ring
  have hPiR : ∏ m ∈ Finset.Icc 3 r, PiM ctx.B ctx.peel m
      = (ctx.Gprod ctx.free : ℝ)
        * ∏ m ∈ Finset.Icc 3 r, (ctx.Gprod (ctx.moved m) : ℝ) := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) hPi
    simpa only [PiM, SideACtx.Gprod, Nat.cast_prod, Nat.cast_mul] using h
  have hCR : ∏ m ∈ Finset.Icc 3 r, CM ctx.B ctx.peel m
      = (∏ m ∈ Finset.Icc 3 r,
          (ctx.Gprod (crossSets ctx.part.X ctx.part.Z ∩ Tm ctx.peel m) : ℝ))
        * ∏ m ∈ Finset.Icc 3 r, (ctx.Gprod (ctx.moved m) : ℝ) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro m hm
    have h := congrArg (fun n : ℕ => (n : ℝ)) (hCM m hm)
    simpa only [CM, SideACtx.Gprod, Nat.cast_prod, Nat.cast_mul] using h
  rw [hL, hR, hPiR, hCR]
  have hI0R : (ctx.Gprod ctx.I0 : ℝ) = (ctx.Gprod ctx.free : ℝ)
      * ctx.Gprod (crossSets ctx.part.X ctx.part.Z \ ctx.TmU) := by
    rw [hI0]; push_cast; ring
  have hDXR : DX ctx.B ctx.part.X ctx.part.Z
      = (ctx.Gprod (crossSets ctx.part.X ctx.part.Z \ ctx.TmU) : ℝ)
        * ∏ m ∈ Finset.Icc 3 r,
            (ctx.Gprod (crossSets ctx.part.X ctx.part.Z ∩ Tm ctx.peel m) : ℝ) := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) hDX
    simpa only [DX, crossSets, SideACtx.Gprod, Nat.cast_prod,
      Nat.cast_mul] using h
  rw [hI0R, hDXR]
  field_simp

/-! ### Initial coordinate bounds -/

lemma card_image_restrict_aCoords {s : Finset (Coord (2 * r) → ℤ)}
    (hs : s ⊆ sideAFamilies ctx.B ctx.part) :
    ((s.image (sideA_restrict ctx.aCoords)).card : ℝ)
      ≤ ∏ b ∈ ctx.part.X, 3 * ctx.B.n b := by
  classical
  set V : Coord (2 * r) → Finset ℤ := fun c => match c with
    | Sum.inr b => Finset.Icc (-(⌊ctx.B.n b⌋₊ : ℤ)) (⌊ctx.B.n b⌋₊ : ℤ)
    | Sum.inl _ => ∅ with hV
  have h1 := sideA_card_image_restrict_le (s := s) (coords := ctx.aCoords)
    (V := V) (by
      intro F hF c hc
      have hcond := mem_sideAFamilies.mp (hs hF)
      rw [aCoords, Finset.mem_image] at hc
      obtain ⟨b, hb, rfl⟩ := hc
      have hbound := (hcond.2.2.1 b hb).2.1
      have hn1 : 1 ≤ ctx.B.n b := ctx.B.hn b
      show F (Sum.inr b) ∈ V (Sum.inr b)
      rw [hV]
      simp only [Finset.mem_Icc]
      have habs : |(aval F b : ℝ)| ≤ ctx.B.n b := hbound
      rw [abs_le] at habs
      constructor
      · by_contra hcon
        push_neg at hcon
        have h1 : (⌊ctx.B.n b⌋₊ : ℝ) + 1 ≤ -(aval F b : ℝ) := by
          have h2 : (⌊ctx.B.n b⌋₊ : ℤ) + 1 ≤ -aval F b := by
            show (⌊ctx.B.n b⌋₊ : ℤ) + 1 ≤ -(F (Sum.inr b))
            omega
          have h3 : ((⌊ctx.B.n b⌋₊ : ℤ) + 1 : ℝ) ≤ (-aval F b : ℝ) := by
            exact_mod_cast h2
          push_cast at h3
          linarith
        have h4 : ctx.B.n b < (⌊ctx.B.n b⌋₊ : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        linarith [habs.1]
      · by_contra hcon
        push_neg at hcon
        have h1 : (⌊ctx.B.n b⌋₊ : ℝ) + 1 ≤ (aval F b : ℝ) := by
          have h2 : (⌊ctx.B.n b⌋₊ : ℤ) + 1 ≤ aval F b := by
            show (⌊ctx.B.n b⌋₊ : ℤ) + 1 ≤ F (Sum.inr b)
            omega
          have h3 : ((⌊ctx.B.n b⌋₊ : ℤ) + 1 : ℝ) ≤ (aval F b : ℝ) := by
            exact_mod_cast h2
          push_cast at h3
          linarith
        have h4 : ctx.B.n b < (⌊ctx.B.n b⌋₊ : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        linarith [habs.2])
  refine h1.trans ?_
  have hprod : ∏ c ∈ ctx.aCoords, ((V c).card : ℝ)
      = ∏ b ∈ ctx.part.X, ((V (Sum.inr b)).card : ℝ) := by
    rw [aCoords, Finset.prod_image]
    intro x _ y _ hxy
    exact Sum.inr.inj hxy
  rw [hprod]
  apply Finset.prod_le_prod₀
  · intro b _
    positivity
  · intro b hb
    have hn1 : 1 ≤ ctx.B.n b := ctx.B.hn b
    have hcard : (V (Sum.inr b)).card = 2 * ⌊ctx.B.n b⌋₊ + 1 := by
      rw [hV]
      simp [Int.card_Icc]
      omega
    rw [hcard]
    have hfloor : (⌊ctx.B.n b⌋₊ : ℝ) ≤ ctx.B.n b :=
      Nat.floor_le (by linarith)
    push_cast
    linarith

lemma card_image_restrict_initGCoords {s : Finset (Coord (2 * r) → ℤ)}
    (hs : s ⊆ sideAFamilies ctx.B ctx.part) :
    ((s.image (sideA_restrict ctx.initGCoords)).card : ℝ)
      ≤ ∏ S ∈ ctx.I0, (ctx.B.G S : ℝ) := by
  classical
  set V : Coord (2 * r) → Finset ℤ := fun c => match c with
    | Sum.inl S => Finset.Icc (ctx.B.G S : ℤ) (2 * ctx.B.G S - 1)
    | Sum.inr _ => ∅ with hV
  have h1 := sideA_card_image_restrict_le (s := s) (coords := ctx.initGCoords)
    (V := V) (by
      intro F hF c hc
      have hcond := mem_sideAFamilies.mp (hs hF)
      rw [initGCoords, Finset.mem_image] at hc
      obtain ⟨S, hS, rfl⟩ := hc
      have hSrel : S ∈ ctx.rel := (ctx.mem_I0.mp hS).1
      show F (Sum.inl S) ∈ V (Sum.inl S)
      rw [hV, ctx.F_inl_eq_gval hcond hSrel]
      simp only [Finset.mem_Icc]
      constructor
      · exact_mod_cast ctx.G_le_gval hcond hSrel
      · have hlt : gval F S < 2 * ctx.B.G S := ctx.gval_lt hcond hSrel
        have h2 : (gval F S : ℤ) < 2 * (ctx.B.G S : ℤ) := by
          exact_mod_cast hlt
        omega)
  refine h1.trans ?_
  have hprod : ∏ c ∈ ctx.initGCoords, ((V c).card : ℝ)
      = ∏ S ∈ ctx.I0, ((V (Sum.inl S)).card : ℝ) := by
    rw [initGCoords, Finset.prod_image]
    intro x _ y _ hxy
    exact Sum.inl.inj hxy
  rw [hprod]
  apply Finset.prod_le_prod₀
  · intro S _
    positivity
  · intro S hS
    have hG : 0 < ctx.B.G S :=
      ctx.B.G_pos (Finset.mem_filter.mp (ctx.mem_I0.mp hS).1).1
    have hcard : (V (Sum.inl S)).card = ctx.B.G S := by
      rw [hV]
      simp [Int.card_Icc]
      omega
    rw [hcard]


/-! ### The divisor step -/

/-- `q_b^J = ∏_{T ∈ rel, b ∈ T, J ⊄ T} g_T`. -/
def qJ (F : Coord (2 * r) → ℤ) (J : Finset (Fin (2 * r))) (b : Fin (2 * r)) :
    ℕ :=
  ∏ T ∈ ctx.rel.filter (fun T => b ∈ T ∧ ¬ J ⊆ T), gval F T

/-- `M_J = ∑_{b ∈ J} a_b ∏_{b' ∈ J \ {b}} q_{b'}^J`. -/
def MJ (F : Coord (2 * r) → ℤ) (J : Finset (Fin (2 * r))) : ℤ :=
  ∑ b ∈ J, aval F b * ∏ b' ∈ J \ {b}, (ctx.qJ F J b' : ℤ)

/-- `σ_J = ∑_{b ∈ J} a_b / q_b`. -/
def sigma (F : Coord (2 * r) → ℤ) (J : Finset (Fin (2 * r))) : ℚ :=
  ∑ b ∈ J, (aval F b : ℚ) / qOf ctx.rel (gval F) b

lemma qJ_pos {F : Coord (2 * r) → ℤ} (hF : SideACond ctx.B ctx.part F)
    (J : Finset (Fin (2 * r))) (b : Fin (2 * r)) : 0 < ctx.qJ F J b := by
  unfold qJ
  apply Finset.prod_pos
  intro T hT
  exact ctx.gval_pos hF (Finset.mem_filter.mp hT).1

lemma qOf_eq {F : Coord (2 * r) → ℤ} {J : Finset (Fin (2 * r))}
    {b : Fin (2 * r)} (hb : b ∈ J) :
    qOf ctx.rel (gval F) b
      = (∏ T ∈ ctx.rel.filter (fun T => J ⊆ T), gval F T) * ctx.qJ F J b := by
  unfold qOf qJ
  rw [← Finset.prod_filter_mul_prod_filter_not
    (ctx.rel.filter (fun T => b ∈ T)) (fun T => J ⊆ T)]
  congr 1
  · apply Finset.prod_congr _ (fun T _ => rfl)
    ext T
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hrel, -⟩, hJT⟩
      exact ⟨hrel, hJT⟩
    · rintro ⟨hrel, hJT⟩
      exact ⟨⟨hrel, hJT hb⟩, hJT⟩
  · apply Finset.prod_congr _ (fun T _ => rfl)
    ext T
    simp only [Finset.mem_filter]
    tauto

lemma sigma_eq_MJ_div {F : Coord (2 * r) → ℤ}
    (hF : SideACond ctx.B ctx.part F) {J : Finset (Fin (2 * r))} :
    ctx.sigma F J = (ctx.MJ F J : ℚ)
      / ((∏ T ∈ ctx.rel.filter (fun T => J ⊆ T), gval F T)
        * ∏ b ∈ J, ctx.qJ F J b : ℕ) := by
  classical
  set D1 : ℕ := ∏ T ∈ ctx.rel.filter (fun T => J ⊆ T), gval F T with hD1
  set D2 : ℕ := ∏ b ∈ J, ctx.qJ F J b with hD2
  have hD1pos : 0 < D1 := by
    apply Finset.prod_pos
    intro T hT
    exact ctx.gval_pos hF (Finset.mem_filter.mp hT).1
  have hD2pos : 0 < D2 := by
    apply Finset.prod_pos
    intro b _
    exact ctx.qJ_pos hF J b
  have hterm : ∀ b ∈ J, (aval F b : ℚ) / qOf ctx.rel (gval F) b
      = (aval F b * ∏ b' ∈ J \ {b}, (ctx.qJ F J b' : ℤ) : ℚ)
        / ((D1 * D2 : ℕ) : ℚ) := by
    intro b hb
    have hqJpos : 0 < ctx.qJ F J b := ctx.qJ_pos hF J b
    have hD2eq : D2 = ctx.qJ F J b * ∏ b' ∈ J \ {b}, ctx.qJ F J b' := by
      rw [hD2, ← Finset.mul_prod_erase J (fun b' => ctx.qJ F J b') hb]
      congr 1
      apply Finset.prod_congr _ (fun b' _ => rfl)
      ext b'
      simp [Finset.mem_erase, Finset.mem_sdiff]
      tauto
    rw [ctx.qOf_eq hb, ← hD1, hD2eq]
    have hD1ne : (D1 : ℚ) ≠ 0 := by exact_mod_cast hD1pos.ne'
    have hqJne : (ctx.qJ F J b : ℚ) ≠ 0 := by exact_mod_cast hqJpos.ne'
    have hprodne : ((∏ b' ∈ J \ {b}, ctx.qJ F J b' : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast (Finset.prod_pos (fun b' _ => ctx.qJ_pos hF J b')).ne'
    push_cast
    field_simp
    have hprodne' : (∏ b' ∈ J \ {b}, (ctx.qJ F J b' : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun b' _ => by
        exact_mod_cast (ctx.qJ_pos hF J b').ne')
    exact (mul_div_cancel_right₀ _ hprodne').symm
  unfold sigma MJ
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  congr 1
  push_cast
  rfl

lemma MJ_ne {F : Coord (2 * r) → ℤ} (hF : SideACond ctx.B ctx.part F)
    {J : Finset (Fin (2 * r))} (hJX : J ⊆ ctx.part.X) (hJ : J.Nonempty) :
    ctx.MJ F J ≠ 0 := by
  intro hM
  apply ctx.sigma_ne hF hJX hJ
  show ctx.sigma F J = 0
  rw [ctx.sigma_eq_MJ_div hF, hM]
  simp

/-- The divisibility (3.3): `g_J ∣ M_J`. -/
lemma gval_dvd_MJ {F : Coord (2 * r) → ℤ} (hF : SideACond ctx.B ctx.part F)
    {J : Finset (Fin (2 * r))} (hJX : J ⊆ ctx.part.X) (hJ : J ∈ ctx.rel)
    (hJne : J.Nonempty) :
    gval F J ∣ (ctx.MJ F J).natAbs := by
  classical
  set D1 : ℕ := ∏ T ∈ ctx.rel.filter (fun T => J ⊆ T), gval F T with hD1
  set D2 : ℕ := ∏ b ∈ J, ctx.qJ F J b with hD2
  have hD1pos : 0 < D1 := by
    apply Finset.prod_pos
    intro T hT
    exact ctx.gval_pos hF (Finset.mem_filter.mp hT).1
  have hD2pos : 0 < D2 := by
    apply Finset.prod_pos
    intro b _
    exact ctx.qJ_pos hF J b
  apply dvd_of_val_ge (ctx.gval_pos hF hJ) (Nat.mul_pos hD1pos hD2pos)
    (ctx.sigma_eq_MJ_div (J := J) hF) (ctx.sigma_ne hF hJX hJne)
  · intro p hp hpJ
    have h := ctx.basic_ineq hF hJX hJ hp hpJ (ctx.sigma_ne hF hJX hJne)
    have hcast : ((∑ S ∈ ctx.rel.filter (fun S => J ⊂ S),
        (gval F S).factorization p : ℕ) : ℤ)
        = ∑ S ∈ ctx.rel.filter (fun S => J ⊂ S),
          ((gval F S).factorization p : ℤ) := by
      push_cast
      rfl
    rw [hcast]
    exact h
  · intro p hp hpJ
    have hfacD1 : D1.factorization p
        = (gval F J).factorization p
          + ∑ S ∈ ctx.rel.filter (fun S => J ⊂ S),
            (gval F S).factorization p := by
      have hfilter : ctx.rel.filter (fun T => J ⊆ T)
          = insert J (ctx.rel.filter (fun S => J ⊂ S)) := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hrel, hJT⟩
          by_cases hTJ : T = J
          · exact Or.inl hTJ
          · exact Or.inr ⟨hrel, Finset.ssubset_iff_subset_ne.mpr
              ⟨hJT, fun h => hTJ h.symm⟩⟩
        · rintro (hTJ | ⟨hrel, hJT⟩)
          · subst hTJ
            exact ⟨hJ, Finset.Subset.refl _⟩
          · exact ⟨hrel, hJT.subset⟩
      rw [hD1, hfilter,
        factorization_prod_g (fun S hS => ctx.gval_pos hF hS) hp _
          (fun S hS => by
            rw [Finset.mem_insert] at hS
            rcases hS with rfl | hS
            · exact hJ
            · exact (Finset.mem_filter.mp hS).1),
        Finset.sum_insert (by
          simp only [Finset.mem_filter]
          rintro ⟨-, hJJ⟩
          exact (lt_irrefl J) hJJ)]
    have hfac : (D1 * D2).factorization p
        = D1.factorization p + D2.factorization p := by
      rw [Nat.factorization_mul hD1pos.ne' hD2pos.ne']
      rfl
    rw [hfac, hfacD1]
    omega

/-- `M_{X_m}` is determined before the divisor step `m`. -/
lemma MJ_eq_of_agree {m : ℕ} (hm : 2 ≤ m) (hmr : m ≤ r)
    {F G : Coord (2 * r) → ℤ}
    (h : sideA_agree (ctx.prefixCoords m ∪ ctx.residueCoords m) F G) :
    ctx.MJ F (ctx.peel.stage m) = ctx.MJ G (ctx.peel.stage m) := by
  unfold MJ
  apply Finset.sum_congr rfl
  intro b hb
  have hbX : b ∈ ctx.part.X :=
    ctx.peel.stage_subset_X hm hmr hb
  have haval : aval F b = aval G b :=
    agree_aval (fun c hc => h c (Finset.mem_union_left _ hc))
      (ctx.aval_known hbX m)
  rw [haval]
  congr 1
  apply Finset.prod_congr rfl
  intro b' hb'
  have hb'J : b' ∈ ctx.peel.stage m := (Finset.mem_sdiff.mp hb').1
  congr 1
  unfold qJ
  apply Finset.prod_congr rfl
  intro T hT
  rw [Finset.mem_filter] at hT
  obtain ⟨hTrel, hb'T, hnot⟩ := hT
  apply agree_gval h
  apply ctx.known_divisor hm hmr hTrel
  · exact ⟨b', Finset.mem_inter.mpr ⟨hb'T, hb'J⟩⟩
  · intro hinter
    apply hnot
    intro x hx
    have : x ∈ T ∩ ctx.peel.stage m := by
      rw [hinter]; exact hx
    exact (Finset.mem_inter.mp this).1

/-- Crude bound `|M_{X_m}| ≤ (2Y)^(2r·2^(2r)+1+r)`. -/
lemma MJ_natAbs_le {F : Coord (2 * r) → ℤ} (hF : SideACond ctx.B ctx.part F)
    {m : ℕ} (hm : 2 ≤ m) (hmr : m ≤ r) :
    ((ctx.MJ F (ctx.peel.stage m)).natAbs : ℝ)
      ≤ (2 * Ybox ctx.B) ^ (2 * r * 2 ^ (2 * r) + 1 + r) := by
  classical
  have hr := ctx.hr
  have hY : 2 ≤ Ybox ctx.B := ctx.B.two_le_Y
  have h2Y1 : (1 : ℝ) ≤ 2 * Ybox ctx.B := by linarith
  have h2Y4 : (4 : ℝ) ≤ 2 * Ybox ctx.B := by linarith
  set J := ctx.peel.stage m with hJ
  have hJcard : J.card = m := ctx.peel.card_stage m hm hmr
  have hJX : J ⊆ ctx.part.X := ctx.peel.stage_subset_X hm hmr
  -- Bound for `qJ`.
  have hqJ : ∀ b : Fin (2 * r), (ctx.qJ F J b : ℝ)
      ≤ (2 * Ybox ctx.B) ^ (2 ^ (2 * r)) := by
    intro b
    unfold qJ
    rw [Nat.cast_prod]
    calc ∏ T ∈ ctx.rel.filter (fun T => b ∈ T ∧ ¬ J ⊆ T), (gval F T : ℝ)
        ≤ ∏ _T ∈ ctx.rel.filter (fun T => b ∈ T ∧ ¬ J ⊆ T),
            (2 * Ybox ctx.B) := by
          apply Finset.prod_le_prod₀
          · intro T _
            positivity
          · intro T hT
            exact ctx.gval_le_twoY hF (Finset.mem_filter.mp hT).1
      _ = (2 * Ybox ctx.B)
            ^ (ctx.rel.filter (fun T => b ∈ T ∧ ¬ J ⊆ T)).card := by
          rw [Finset.prod_const]
      _ ≤ (2 * Ybox ctx.B) ^ (2 ^ (2 * r)) := by
          apply pow_le_pow_right₀ h2Y1
          exact (Finset.card_filter_le _ _).trans ctx.rel_card_le
  -- Bound for each summand.
  have hterm : ∀ b ∈ J,
      |(aval F b * ∏ b' ∈ J \ {b}, (ctx.qJ F J b' : ℤ) : ℝ)|
        ≤ (2 * Ybox ctx.B) ^ (2 * r * 2 ^ (2 * r) + 1) := by
    intro b hb
    have hbX : b ∈ ctx.part.X := hJX hb
    have haval : |(aval F b : ℝ)| ≤ 2 * Ybox ctx.B := by
      have h1 := (hF.2.2.1 b hbX).2.1
      have h2 : ctx.B.n b ≤ Ybox ctx.B := ctx.B.n_le_Y b
      linarith [abs_nonneg (aval F b : ℝ)]
    have hprod : (∏ b' ∈ J \ {b}, (ctx.qJ F J b' : ℝ))
        ≤ (2 * Ybox ctx.B) ^ (2 * r * 2 ^ (2 * r)) := by
      calc ∏ b' ∈ J \ {b}, (ctx.qJ F J b' : ℝ)
          ≤ ∏ _b' ∈ J \ {b}, (2 * Ybox ctx.B) ^ (2 ^ (2 * r)) := by
            apply Finset.prod_le_prod₀
            · intro b' _
              positivity
            · intro b' _
              exact hqJ b'
        _ = ((2 * Ybox ctx.B) ^ (2 ^ (2 * r))) ^ (J \ {b}).card := by
            rw [Finset.prod_const]
        _ ≤ ((2 * Ybox ctx.B) ^ (2 ^ (2 * r))) ^ (2 * r) := by
            apply pow_le_pow_right₀ _ _
            · exact one_le_pow₀ h2Y1
            · calc (J \ {b}).card ≤ J.card := Finset.card_le_card Finset.sdiff_subset
                _ = m := hJcard
                _ ≤ 2 * r := by omega
        _ = (2 * Ybox ctx.B) ^ (2 * r * 2 ^ (2 * r)) := by
            rw [← pow_mul]
            congr 1
            ring
    have hprod_nonneg : (0 : ℝ)
        ≤ ∏ b' ∈ J \ {b}, (ctx.qJ F J b' : ℝ) := by positivity
    calc |(aval F b * ∏ b' ∈ J \ {b}, (ctx.qJ F J b' : ℤ) : ℝ)|
        = |(aval F b : ℝ)| * ∏ b' ∈ J \ {b}, (ctx.qJ F J b' : ℝ) := by
          push_cast
          rw [abs_mul, abs_of_nonneg hprod_nonneg]
      _ ≤ (2 * Ybox ctx.B) * (2 * Ybox ctx.B) ^ (2 * r * 2 ^ (2 * r)) := by
          apply mul_le_mul haval hprod hprod_nonneg (by linarith)
      _ = (2 * Ybox ctx.B) ^ (2 * r * 2 ^ (2 * r) + 1) := by
          rw [pow_succ]
          ring
  calc ((ctx.MJ F J).natAbs : ℝ)
      = |(ctx.MJ F J : ℝ)| := by
        rw [Nat.cast_natAbs]
        push_cast
        rfl
    _ ≤ ∑ b ∈ J,
          |(aval F b * ∏ b' ∈ J \ {b}, (ctx.qJ F J b' : ℤ) : ℝ)| := by
        unfold MJ
        push_cast
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ J.card • (2 * Ybox ctx.B) ^ (2 * r * 2 ^ (2 * r) + 1) :=
        Finset.sum_le_card_nsmul J _ _ hterm
    _ = (J.card : ℝ) * (2 * Ybox ctx.B) ^ (2 * r * 2 ^ (2 * r) + 1) := by
        rw [nsmul_eq_mul]
    _ ≤ (2 * Ybox ctx.B) ^ r * (2 * Ybox ctx.B) ^ (2 * r * 2 ^ (2 * r) + 1) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc (J.card : ℝ) = m := by rw [hJcard]
          _ ≤ 2 * r := by exact_mod_cast (by omega : m ≤ 2 * r)
          _ ≤ (4 : ℝ) ^ r := by
              have h1 : 2 * r < 2 ^ (2 * r) := Nat.lt_two_pow_self
              have h2 : ((2 * r : ℕ) : ℝ) ≤ ((2 ^ (2 * r) : ℕ) : ℝ) := by
                exact_mod_cast h1.le
              have h3 : (2 : ℝ) ^ (2 * r) = (4 : ℝ) ^ r := by
                rw [pow_mul]
                norm_num
              push_cast at h2
              linarith [h2, h3.le]
          _ ≤ (2 * Ybox ctx.B) ^ r :=
              pow_le_pow_left₀ (by norm_num) h2Y4 r
    _ = (2 * Ybox ctx.B) ^ (2 * r * 2 ^ (2 * r) + 1 + r) := by
        rw [← pow_add]
        congr 1
        ring

/-- Divisor-step bound: given the prefix before divisor step `m`, the
number of possibilities for `g_{X_m}` is at most `C1 * Y ^ ε'`, for `C1`, `ε'` such that
`τ(z) ≤ C1 * Y ^ ε'` in the range of the hypothesis `htau`. -/
lemma divisor_image_bound {C1 ε' : ℝ}
    (htau : ∀ z : ℕ, 1 ≤ z →
      (z : ℝ) ≤ (2 * Ybox ctx.B) ^ (2 * r * 2 ^ (2 * r) + 1 + r) →
      (z.divisors.card : ℝ) ≤ C1 * Ybox ctx.B ^ ε')
    {m : ℕ} (hm : 2 ≤ m) (hmr : m ≤ r)
    {s' : Finset (Coord (2 * r) → ℤ)} (hs' : s' ⊆ sideAFamilies ctx.B ctx.part)
    {F0 : Coord (2 * r) → ℤ} (hF0 : F0 ∈ s')
    (hagree : ∀ F ∈ s',
      sideA_agree (ctx.prefixCoords m ∪ ctx.residueCoords m) F F0) :
    ((s'.image (sideA_restrict {Sum.inl (ctx.peel.stage m)})).card : ℝ)
      ≤ C1 * Ybox ctx.B ^ ε' := by
  classical
  have hF0cond := mem_sideAFamilies.mp (hs' hF0)
  set J := ctx.peel.stage m with hJ
  have hJrel : J ∈ ctx.rel := ctx.stage_mem_rel hm hmr
  have hJX : J ⊆ ctx.part.X := ctx.peel.stage_subset_X hm hmr
  have hJne : J.Nonempty := by
    rw [← Finset.card_pos, ctx.peel.card_stage m hm hmr]
    omega
  set M0 := ctx.MJ F0 J with hM0
  have hM0ne : M0 ≠ 0 := ctx.MJ_ne hF0cond hJX hJne
  have hmaps : ∀ R ∈ s'.image (sideA_restrict {Sum.inl J}),
      (R (Sum.inl J)).toNat ∈ M0.natAbs.divisors := by
    intro R hR
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hR
    have hFcond := mem_sideAFamilies.mp (hs' hF)
    have hval : sideA_restrict {Sum.inl J} F (Sum.inl J) = (gval F J : ℤ) := by
      unfold sideA_restrict
      rw [if_pos (Finset.mem_singleton_self _)]
      exact ctx.F_inl_eq_gval hFcond hJrel
    rw [hval, Int.toNat_natCast, Nat.mem_divisors]
    refine ⟨?_, Int.natAbs_ne_zero.mpr hM0ne⟩
    have hdvd := ctx.gval_dvd_MJ hFcond hJX hJrel hJne
    have hMJ : ctx.MJ F J = M0 := ctx.MJ_eq_of_agree hm hmr (hagree F hF)
    rwa [hMJ] at hdvd
  have hinj : Set.InjOn (fun R : Coord (2 * r) → ℤ => (R (Sum.inl J)).toNat)
      (s'.image (sideA_restrict {Sum.inl J})) := by
    intro R hR R' hR' heq
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hR
    obtain ⟨F', hF', rfl⟩ := Finset.mem_image.mp hR'
    have hFcond := mem_sideAFamilies.mp (hs' hF)
    have hF'cond := mem_sideAFamilies.mp (hs' hF')
    have hval : sideA_restrict {Sum.inl J} F (Sum.inl J) = (gval F J : ℤ) := by
      unfold sideA_restrict
      rw [if_pos (Finset.mem_singleton_self _)]
      exact ctx.F_inl_eq_gval hFcond hJrel
    have hval' : sideA_restrict {Sum.inl J} F' (Sum.inl J)
        = (gval F' J : ℤ) := by
      unfold sideA_restrict
      rw [if_pos (Finset.mem_singleton_self _)]
      exact ctx.F_inl_eq_gval hF'cond hJrel
    simp only [] at heq
    rw [hval, hval', Int.toNat_natCast, Int.toNat_natCast] at heq
    funext c
    by_cases hc : c = Sum.inl J
    · subst hc
      rw [hval, hval', heq]
    · have hc' : c ∉ ({Sum.inl J} : Finset (Coord (2 * r))) := by
        simp [hc]
      unfold sideA_restrict
      rw [if_neg hc', if_neg hc']
  have hcard : (s'.image (sideA_restrict {Sum.inl J})).card
      ≤ M0.natAbs.divisors.card :=
    Finset.card_le_card_of_injOn _ hmaps hinj
  refine (Nat.cast_le.mpr hcard).trans ?_
  apply htau
  · exact Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hM0ne)
  · exact ctx.MJ_natAbs_le hF0cond hm hmr


/-! ### The residue step -/

/-- `h_m = ∏_{T ∈ 𝒯_m} g_T`. -/
def hval (F : Coord (2 * r) → ℤ) (m : ℕ) : ℕ :=
  ∏ T ∈ Tm ctx.peel m, gval F T

/-- The rational `w_p` of step (3) of the proof of Lemma 3.1, for a given `Jp ∈ 𝒫_m`. -/
def wval (F : Coord (2 * r) → ℤ) (m : ℕ) (Jp : Finset (Fin (2 * r))) : ℚ :=
  ∑ b ∈ Jp \ {ctx.peel.peel m}, (aval F b : ℚ)
    * ((∏ T ∈ ctx.rel.filter
          (fun T => ctx.peel.peel m ∈ T ∧ b ∉ T ∧ T ∉ Tm ctx.peel m),
          gval F T : ℕ) : ℚ)
      / ((∏ T ∈ ctx.rel.filter (fun T => b ∈ T ∧ ctx.peel.peel m ∉ T),
          gval F T : ℕ) : ℚ)

/-- Splitting a filtered product by a second predicate. -/
private lemma prod_filter_and_split {s : Finset (Finset (Fin (2 * r)))}
    {p q : Finset (Fin (2 * r)) → Prop} [DecidablePred p] [DecidablePred q]
    {f : Finset (Fin (2 * r)) → ℕ} :
    ∏ T ∈ s.filter p, f T
      = (∏ T ∈ s.filter (fun T => p T ∧ q T), f T)
        * ∏ T ∈ s.filter (fun T => p T ∧ ¬ q T), f T := by
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not (s.filter p) q]
  congr 1 <;> apply Finset.prod_congr _ (fun T _ => rfl) <;>
    ext T <;> simp [Finset.mem_filter, and_assoc]

lemma hval_pos {F : Coord (2 * r) → ℤ} (hF : SideACond ctx.B ctx.part F)
    {m : ℕ} (hm : 3 ≤ m) (hmr : m ≤ r) : 0 < ctx.hval F m := by
  unfold hval
  apply Finset.prod_pos
  intro T hT
  exact ctx.gval_pos hF (ctx.Tm_subset_rel hm hmr hT)

lemma CM_le_hval {F : Coord (2 * r) → ℤ} (hF : SideACond ctx.B ctx.part F)
    {m : ℕ} (hm : 3 ≤ m) (hmr : m ≤ r) :
    (∏ T ∈ Tm ctx.peel m, ctx.B.G T) ≤ ctx.hval F m := by
  unfold hval
  apply Finset.prod_le_prod'
  intro T hT
  exact ctx.G_le_gval hF (ctx.Tm_subset_rel hm hmr hT)

lemma hval_le {F : Coord (2 * r) → ℤ} (hF : SideACond ctx.B ctx.part F)
    {m : ℕ} (hm : 3 ≤ m) (hmr : m ≤ r) :
    ctx.hval F m ≤ 2 ^ (Tm ctx.peel m).card
      * ∏ T ∈ Tm ctx.peel m, ctx.B.G T := by
  unfold hval
  calc ∏ T ∈ Tm ctx.peel m, gval F T
      ≤ ∏ T ∈ Tm ctx.peel m, (2 * ctx.B.G T) := by
        apply Finset.prod_le_prod'
        intro T hT
        exact (ctx.gval_lt hF (ctx.Tm_subset_rel hm hmr hT)).le
    _ = 2 ^ (Tm ctx.peel m).card * ∏ T ∈ Tm ctx.peel m, ctx.B.G T := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]

lemma hval_le_twoY {F : Coord (2 * r) → ℤ} (hF : SideACond ctx.B ctx.part F)
    {m : ℕ} (hm : 3 ≤ m) (hmr : m ≤ r) :
    (ctx.hval F m : ℝ) ≤ (2 * Ybox ctx.B) ^ (2 ^ (2 * r)) := by
  have hY : 2 ≤ Ybox ctx.B := ctx.B.two_le_Y
  unfold hval
  rw [Nat.cast_prod]
  calc ∏ T ∈ Tm ctx.peel m, (gval F T : ℝ)
      ≤ ∏ _T ∈ Tm ctx.peel m, (2 * Ybox ctx.B) := by
        apply Finset.prod_le_prod₀
        · intro T _
          positivity
        · intro T hT
          exact ctx.gval_le_twoY hF (ctx.Tm_subset_rel hm hmr hT)
    _ = (2 * Ybox ctx.B) ^ (Tm ctx.peel m).card := Finset.prod_const _
    _ ≤ (2 * Ybox ctx.B) ^ (2 ^ (2 * r)) :=
        pow_le_pow_right₀ (by linarith) (ctx.Tm_card_le m)

/-- The product identity behind `q_{i_m}/q_b = h_m · (quotient)`. -/
lemma qOf_mul_den {F : Coord (2 * r) → ℤ} {m : ℕ} (hm : 3 ≤ m) (hmr : m ≤ r)
    {b : Fin (2 * r)} (hb : b ∈ ctx.peel.stage m) (hbne : b ≠ ctx.peel.peel m) :
    qOf ctx.rel (gval F) (ctx.peel.peel m)
        * ∏ T ∈ ctx.rel.filter (fun T => b ∈ T ∧ ctx.peel.peel m ∉ T), gval F T
      = ctx.hval F m
        * (∏ T ∈ ctx.rel.filter
            (fun T => ctx.peel.peel m ∈ T ∧ b ∉ T ∧ T ∉ Tm ctx.peel m),
            gval F T)
        * qOf ctx.rel (gval F) b := by
  classical
  set im := ctx.peel.peel m with him
  -- `q_{i_m} = h_m * (common part) * (numerator)`.
  have hqim : qOf ctx.rel (gval F) im
      = ctx.hval F m
        * (∏ T ∈ ctx.rel.filter (fun T => im ∈ T ∧ b ∈ T), gval F T)
        * ∏ T ∈ ctx.rel.filter
            (fun T => im ∈ T ∧ b ∉ T ∧ T ∉ Tm ctx.peel m), gval F T := by
    unfold qOf
    rw [prod_filter_and_split (p := fun T => im ∈ T)
      (q := fun T => T ∈ Tm ctx.peel m)]
    have h1 : ctx.rel.filter (fun T => im ∈ T ∧ T ∈ Tm ctx.peel m)
        = Tm ctx.peel m := by
      ext T
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨-, -, hT⟩; exact hT
      · intro hT
        refine ⟨ctx.Tm_subset_rel hm hmr hT, ?_, hT⟩
        have h := (mem_Tm.mp hT).2
        have himT : im ∈ T ∩ ctx.peel.stage m := by
          rw [h]; exact Finset.mem_singleton_self _
        exact (Finset.mem_inter.mp himT).1
    rw [h1]
    have h2 : ∏ T ∈ ctx.rel.filter (fun T => im ∈ T ∧ T ∉ Tm ctx.peel m),
          gval F T
        = (∏ T ∈ ctx.rel.filter (fun T => im ∈ T ∧ b ∈ T), gval F T)
          * ∏ T ∈ ctx.rel.filter
              (fun T => im ∈ T ∧ b ∉ T ∧ T ∉ Tm ctx.peel m), gval F T := by
      rw [show ctx.rel.filter (fun T => im ∈ T ∧ T ∉ Tm ctx.peel m)
          = ctx.rel.filter (fun T => (im ∈ T ∧ T ∉ Tm ctx.peel m)) from rfl,
        prod_filter_and_split (p := fun T => im ∈ T ∧ T ∉ Tm ctx.peel m)
          (q := fun T => b ∈ T)]
      congr 1
      · apply Finset.prod_congr _ (fun T _ => rfl)
        ext T
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hrel, ⟨himT, -⟩, hbT⟩
          exact ⟨hrel, himT, hbT⟩
        · rintro ⟨hrel, himT, hbT⟩
          refine ⟨hrel, ⟨himT, ?_⟩, hbT⟩
          intro hTm
          have h := (mem_Tm.mp hTm).2
          have hbinter : b ∈ T ∩ ctx.peel.stage m :=
            Finset.mem_inter.mpr ⟨hbT, hb⟩
          rw [h] at hbinter
          exact hbne (Finset.mem_singleton.mp hbinter)
      · apply Finset.prod_congr _ (fun T _ => rfl)
        ext T
        simp only [Finset.mem_filter]
        tauto
    rw [h2]
    unfold hval
    ring
  -- `q_b = (common part) * (denominator)`.
  have hqb : qOf ctx.rel (gval F) b
      = (∏ T ∈ ctx.rel.filter (fun T => im ∈ T ∧ b ∈ T), gval F T)
        * ∏ T ∈ ctx.rel.filter (fun T => b ∈ T ∧ im ∉ T), gval F T := by
    unfold qOf
    rw [prod_filter_and_split (p := fun T => b ∈ T)
      (q := fun T => im ∈ T)]
    congr 1
    apply Finset.prod_congr _ (fun T _ => rfl)
    ext T
    simp only [Finset.mem_filter]
    tauto
  rw [hqim, hqb]
  ring

/-- The identity of step (3) of the proof of Lemma 3.1: `q_{i_m} σ_{Jp} = a_{i_m} + h_m w`. -/
lemma key_identity {F : Coord (2 * r) → ℤ} (hF : SideACond ctx.B ctx.part F)
    {m : ℕ} (hm : 3 ≤ m) (hmr : m ≤ r)
    {Jp : Finset (Fin (2 * r))} (hJp : Jp ∈ Pm ctx.peel m) :
    (qOf ctx.rel (gval F) (ctx.peel.peel m) : ℚ) * ctx.sigma F Jp
      = (aval F (ctx.peel.peel m) : ℚ) + (ctx.hval F m : ℚ) * ctx.wval F m Jp := by
  classical
  obtain ⟨himJp, hJpXm, -⟩ := mem_Pm.mp hJp
  have hqim_pos : 0 < qOf ctx.rel (gval F) (ctx.peel.peel m) :=
    ctx.qOf_pos hF _
  unfold sigma
  rw [Finset.mul_sum, ← Finset.add_sum_erase Jp _ himJp]
  have hterm_im : (qOf ctx.rel (gval F) (ctx.peel.peel m) : ℚ)
        * ((aval F (ctx.peel.peel m) : ℚ)
          / qOf ctx.rel (gval F) (ctx.peel.peel m))
      = (aval F (ctx.peel.peel m) : ℚ) := by
    field_simp
  rw [hterm_im]
  congr 1
  unfold wval
  rw [Finset.sdiff_singleton_eq_erase, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [Finset.mem_erase] at hb
  obtain ⟨hbne, hbJp⟩ := hb
  have hbXm : b ∈ ctx.peel.stage m := hJpXm.subset hbJp
  have hqb_pos : 0 < qOf ctx.rel (gval F) b := ctx.qOf_pos hF b
  have hden_pos : 0 < ∏ T ∈ ctx.rel.filter
      (fun T => b ∈ T ∧ ctx.peel.peel m ∉ T), gval F T := by
    apply Finset.prod_pos
    intro T hT
    exact ctx.gval_pos hF (Finset.mem_filter.mp hT).1
  have hid := ctx.qOf_mul_den (F := F) hm hmr hbXm hbne
  have hidQ : (qOf ctx.rel (gval F) (ctx.peel.peel m) : ℚ)
        * (∏ T ∈ ctx.rel.filter (fun T => b ∈ T ∧ ctx.peel.peel m ∉ T),
            gval F T : ℕ)
      = (ctx.hval F m : ℚ)
        * (∏ T ∈ ctx.rel.filter
            (fun T => ctx.peel.peel m ∈ T ∧ b ∉ T ∧ T ∉ Tm ctx.peel m),
            gval F T : ℕ)
        * qOf ctx.rel (gval F) b := by
    exact_mod_cast hid
  have h1 : (qOf ctx.rel (gval F) b : ℚ) ≠ 0 := by
    exact_mod_cast hqb_pos.ne'
  have h2 : ((∏ T ∈ ctx.rel.filter
      (fun T => b ∈ T ∧ ctx.peel.peel m ∉ T), gval F T : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast hden_pos.ne'
  field_simp
  linear_combination (aval F b : ℚ) * hidQ

/-- `g_J` for `J ∈ 𝒫_m` is known before the residue step `m`. -/
lemma gval_Pm_eq_of_agree {m : ℕ} (hm : 3 ≤ m) (hmr : m ≤ r)
    {F G : Coord (2 * r) → ℤ}
    (h : sideA_agree (ctx.prefixCoords m) F G)
    {J : Finset (Fin (2 * r))} (hJ : J ∈ Pm ctx.peel m) :
    gval F J = gval G J := by
  obtain ⟨himJ, hJXm, hcard⟩ := mem_Pm.mp hJ
  apply agree_gval h
  apply ctx.known_residue hm hmr (ctx.Pm_subset_rel (by omega) hmr hJ)
  · exact ⟨ctx.peel.peel m, Finset.mem_inter.mpr
      ⟨himJ, ctx.peel_mem_stage hm hmr⟩⟩
  · intro hinter
    have hJeq : J = ctx.peel.stage m := by
      have h1 : J ∩ ctx.peel.stage m = J :=
        Finset.inter_eq_left.mpr hJXm.subset
      rw [h1] at hinter
      exact hinter
    exact hJXm.ne hJeq
  · intro hinter
    have h1 : J ∩ ctx.peel.stage m = J :=
      Finset.inter_eq_left.mpr hJXm.subset
    rw [h1] at hinter
    rw [hinter, Finset.card_singleton] at hcard
    omega

/-- `w` is known before the residue step `m`. -/
lemma wval_eq_of_agree {m : ℕ} (hm : 3 ≤ m) (hmr : m ≤ r)
    {F G : Coord (2 * r) → ℤ}
    (h : sideA_agree (ctx.prefixCoords m) F G)
    {Jp : Finset (Fin (2 * r))} (hJp : Jp ∈ Pm ctx.peel m) :
    ctx.wval F m Jp = ctx.wval G m Jp := by
  obtain ⟨himJp, hJpXm, -⟩ := mem_Pm.mp hJp
  unfold wval
  apply Finset.sum_congr rfl
  intro b hb
  rw [Finset.mem_sdiff] at hb
  obtain ⟨hbJp, hbne⟩ := hb
  have hbne' : b ≠ ctx.peel.peel m := by
    simpa using hbne
  have hbXm : b ∈ ctx.peel.stage m := hJpXm.subset hbJp
  have hbX : b ∈ ctx.part.X := ctx.peel.stage_subset_X (by omega) hmr hbXm
  have haval : aval F b = aval G b :=
    agree_aval h (ctx.aval_known hbX m)
  rw [haval]
  congr 1
  · congr 1
    rw [Nat.cast_inj]
    apply Finset.prod_congr rfl
    intro T hT
    rw [Finset.mem_filter] at hT
    obtain ⟨hTrel, himT, hbT, hTm⟩ := hT
    apply agree_gval h
    apply ctx.known_residue hm hmr hTrel
    · exact ⟨ctx.peel.peel m, Finset.mem_inter.mpr
        ⟨himT, ctx.peel_mem_stage hm hmr⟩⟩
    · intro hinter
      have : b ∈ T ∩ ctx.peel.stage m := by
        rw [hinter]; exact hbXm
      exact hbT (Finset.mem_inter.mp this).1
    · intro hinter
      exact hTm (mem_Tm.mpr ⟨(ctx.mem_rel.mp hTrel).1, hinter⟩)
  · congr 1
    apply Finset.prod_congr rfl
    intro T hT
    rw [Finset.mem_filter] at hT
    obtain ⟨hTrel, hbT, himT⟩ := hT
    apply agree_gval h
    apply ctx.known_residue hm hmr hTrel
    · exact ⟨b, Finset.mem_inter.mpr ⟨hbT, hbXm⟩⟩
    · intro hinter
      have : ctx.peel.peel m ∈ T ∩ ctx.peel.stage m := by
        rw [hinter]; exact ctx.peel_mem_stage hm hmr
      exact himT (Finset.mem_inter.mp this).1
    · intro hinter
      have : b ∈ T ∩ ctx.peel.stage m :=
        Finset.mem_inter.mpr ⟨hbT, hbXm⟩
      rw [hinter] at this
      exact hbne' (Finset.mem_singleton.mp this)


private lemma exists_mem_dvd_of_prime_dvd_prod {p : ℕ} (hp : p.Prime)
    {s : Finset (Finset (Fin (2 * r)))} {f : Finset (Fin (2 * r)) → ℕ}
    (h : p ∣ ∏ T ∈ s, f T) : ∃ T ∈ s, p ∣ f T := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp at h
      exact absurd h hp.ne_one
  | insert T s hT ih =>
      rw [Finset.prod_insert hT, hp.dvd_mul] at h
      rcases h with h | h
      · exact ⟨T, Finset.mem_insert_self T s, h⟩
      · obtain ⟨T', hT', hpT'⟩ := ih h
        exact ⟨T', Finset.mem_insert_of_mem hT', hpT'⟩

private lemma padicValRat_natCast_eq {p n : ℕ} (hp : p.Prime) :
    padicValRat p (n : ℚ) = (n.factorization p : ℤ) := by
  rw [padicValRat.of_nat, ← Nat.factorization_def n hp]

/-- Residue step (3): given the prefix before step `m`, `h_m` lies in a
fixed residue class modulo `p ^ E_p` for each prime `p ∣ ∏_{J∈𝒫_m} g_J`
(values at the reference family `F0`). -/
lemma hval_exists_modEq {m : ℕ} (hm : 3 ≤ m) (hmr : m ≤ r)
    {F0 : Coord (2 * r) → ℤ} (hF0 : SideACond ctx.B ctx.part F0)
    {p : ℕ} (hp : p.Prime)
    (hpM0 : p ∣ ∏ J ∈ Pm ctx.peel m, gval F0 J) :
    ∃ r0 : ℤ, ∀ F : Coord (2 * r) → ℤ, SideACond ctx.B ctx.part F →
      sideA_agree (ctx.prefixCoords m) F F0 →
      (ctx.hval F m : ℤ) ≡ r0
        [ZMOD (p : ℤ) ^ ((∏ J ∈ Pm ctx.peel m, gval F0 J).factorization p)] := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  set M0 : ℕ := ∏ J ∈ Pm ctx.peel m, gval F0 J with hM0
  have hM0pos : 0 < M0 := by
    apply Finset.prod_pos
    intro J hJ
    exact ctx.gval_pos hF0 (ctx.Pm_subset_rel (by omega) hmr hJ)
  set E : ℕ := ∑ J ∈ Pm ctx.peel m, (gval F0 J).factorization p with hE
  have hEeq : E = M0.factorization p := by
    rw [hE, hM0,
      factorization_prod_g (fun S hS => ctx.gval_pos hF0 hS) hp _
        (fun J hJ => ctx.Pm_subset_rel (by omega) hmr hJ)]
  have hE1 : 1 ≤ E := by
    rw [hEeq]
    exact (hp.pow_dvd_iff_le_factorization hM0pos.ne').mp (by simpa using hpM0)
  -- Choose `Jp`, the largest set in `𝒫_m` with `p ∣ g_J` at `F0`.
  have hnonempty : (Pm ctx.peel m |>.filter
      (fun J => p ∣ gval F0 J)).Nonempty := by
    rw [← Finset.nonempty_coe_sort] at *
    have h := exists_mem_dvd_of_prime_dvd_prod hp hpM0
    obtain ⟨J, hJ, hpJ⟩ := h
    exact ⟨J, Finset.mem_filter.mpr ⟨hJ, hpJ⟩⟩
  obtain ⟨Jp, hJp_mem, hJp_max⟩ := Finset.exists_max_image
    (Pm ctx.peel m |>.filter (fun J => p ∣ gval F0 J))
    (fun J => J.card) hnonempty
  rw [Finset.mem_filter] at hJp_mem
  obtain ⟨hJp, hpJp0⟩ := hJp_mem
  have hJp_max' : ∀ J ∈ Pm ctx.peel m, p ∣ gval F0 J → J.card ≤ Jp.card := by
    intro J hJ hpJ
    exact hJp_max J (Finset.mem_filter.mpr ⟨hJ, hpJ⟩)
  obtain ⟨himJp, hJpXm, hJpcard⟩ := mem_Pm.mp hJp
  have hJprel : Jp ∈ ctx.rel := ctx.Pm_subset_rel (by omega) hmr hJp
  have hJpX : Jp ⊆ ctx.part.X :=
    hJpXm.subset.trans (ctx.peel.stage_subset_X (by omega) hmr)
  set w : ℚ := ctx.wval F0 m Jp with hw
  set a : ℤ := aval F0 (ctx.peel.peel m) with ha
  -- Valuation lower bound for every family agreeing on the prefix.
  have hval_ge : ∀ F : Coord (2 * r) → ℤ, SideACond ctx.B ctx.part F →
      sideA_agree (ctx.prefixCoords m) F F0 →
      (E : ℤ) ≤ padicValRat p ((a : ℚ) + (ctx.hval F m : ℚ) * w) := by
    intro F hF hagree
    have hwF : ctx.wval F m Jp = w := ctx.wval_eq_of_agree hm hmr hagree hJp
    have haF : aval F (ctx.peel.peel m) = a :=
      agree_aval hagree (ctx.aval_known (ctx.peel_mem_X hm hmr) m)
    have hpJp : p ∣ gval F Jp := by
      rw [ctx.gval_Pm_eq_of_agree hm hmr hagree hJp]
      exact hpJp0
    -- `v_p(q_{i_m}) = E + A`.
    set A : ℕ := ∑ S ∈ ctx.rel.filter (fun S => Jp ⊂ S),
      (gval F S).factorization p with hA
    have hqfac : (qOf ctx.rel (gval F) (ctx.peel.peel m)).factorization p
        = E + A := by
      have h1 : (qOf ctx.rel (gval F) (ctx.peel.peel m)).factorization p
          = ∑ S ∈ ctx.rel.filter (fun S => ctx.peel.peel m ∈ S),
            (gval F S).factorization p := by
        unfold qOf
        exact factorization_prod_g (fun S hS => ctx.gval_pos hF hS) hp _
          (fun S hS => (Finset.mem_filter.mp hS).1)
      have hE' : E = ∑ J ∈ Pm ctx.peel m, (gval F J).factorization p := by
        rw [hE]
        apply Finset.sum_congr rfl
        intro J hJ
        rw [ctx.gval_Pm_eq_of_agree hm hmr hagree hJ]
      rw [h1, hE', hA]
      -- Sum over the filter equals sum over `𝒫_m ∪ {S : Jp ⊊ S}`.
      have hUsub : Pm ctx.peel m ∪ ctx.rel.filter (fun S => Jp ⊂ S)
          ⊆ ctx.rel.filter (fun S => ctx.peel.peel m ∈ S) := by
        intro S hS
        rw [Finset.mem_union] at hS
        rw [Finset.mem_filter]
        rcases hS with hS | hS
        · exact ⟨ctx.Pm_subset_rel (by omega) hmr hS,
            (mem_Pm.mp hS).1⟩
        · obtain ⟨hrel, hJpS⟩ := Finset.mem_filter.mp hS
          exact ⟨hrel, hJpS.subset himJp⟩
      have hzero : ∀ S ∈ ctx.rel.filter (fun S => ctx.peel.peel m ∈ S),
          S ∉ Pm ctx.peel m ∪ ctx.rel.filter (fun S => Jp ⊂ S) →
          (gval F S).factorization p = 0 := by
        intro S hS hSnot
        rw [Finset.mem_filter] at hS
        obtain ⟨hSrel, himS⟩ := hS
        rw [Finset.mem_union] at hSnot
        push_neg at hSnot
        obtain ⟨hSPm, hSnotsub⟩ := hSnot
        by_contra hne
        have hpS : p ∣ gval F S := Nat.dvd_of_factorization_pos hne
        rcases chain_of_dvd_g
            (fun S hS T hT h1 h2 => hF.2.2.2.2.1 S hS T hT h1 h2)
            hp hJprel hSrel hpJp hpS with hsub | hsub
        · -- `Jp ⊆ S`: then `Jp ⊊ S` or `S = Jp ∈ 𝒫_m`.
          by_cases hSJp : S = Jp
          · exact hSPm (hSJp ▸ hJp)
          · exact hSnotsub (Finset.mem_filter.mpr
              ⟨hSrel, Finset.ssubset_iff_subset_ne.mpr
                ⟨hsub, fun h => hSJp h.symm⟩⟩)
        · -- `S ⊆ Jp`: then `S ∈ 𝒫_m`.
          exact hSPm (mem_Pm.mpr ⟨himS,
            Finset.ssubset_iff_subset_ne.mpr
              ⟨hsub.trans hJpXm.subset, fun h => by
                have hcard : S.card ≤ Jp.card := Finset.card_le_card hsub
                rw [h, ctx.peel.card_stage m (by omega) hmr] at hcard
                have hcard2 : Jp.card < m := by
                  have h := Finset.card_lt_card hJpXm
                  rwa [ctx.peel.card_stage m (by omega) hmr] at h
                omega⟩,
            (ctx.mem_rel.mp hSrel).1⟩)
      have hsumU : ∑ S ∈ Pm ctx.peel m ∪ ctx.rel.filter (fun S => Jp ⊂ S),
            (gval F S).factorization p
          = ∑ S ∈ ctx.rel.filter (fun S => ctx.peel.peel m ∈ S),
            (gval F S).factorization p :=
        Finset.sum_subset hUsub hzero
      have hinter : ∑ S ∈ Pm ctx.peel m ∩ ctx.rel.filter (fun S => Jp ⊂ S),
          (gval F S).factorization p = 0 := by
        apply Finset.sum_eq_zero
        intro S hS
        rw [Finset.mem_inter, Finset.mem_filter] at hS
        obtain ⟨hSPm, -, hJpS⟩ := hS
        by_contra hne
        have hpS : p ∣ gval F0 S := by
          have h1 : p ∣ gval F S := Nat.dvd_of_factorization_pos hne
          rwa [ctx.gval_Pm_eq_of_agree hm hmr hagree hSPm] at h1
        have hcard1 : S.card ≤ Jp.card := hJp_max' S hSPm hpS
        have hcard2 : Jp.card < S.card := Finset.card_lt_card hJpS
        omega
      have h := Finset.sum_union_inter (s₁ := Pm ctx.peel m)
        (s₂ := ctx.rel.filter (fun S => Jp ⊂ S))
        (f := fun S => (gval F S).factorization p)
      rw [hinter, add_zero, hsumU] at h
      omega
    -- Basic inequality for `Jp`.
    have hσne : ctx.sigma F Jp ≠ 0 :=
      ctx.sigma_ne hF hJpX ⟨ctx.peel.peel m, himJp⟩
    have hbasic : -(A : ℤ) ≤ padicValRat p (ctx.sigma F Jp) := by
      have h := ctx.basic_ineq hF hJpX hJprel hp hpJp hσne
      have hcast : ((A : ℕ) : ℤ)
          = ∑ S ∈ ctx.rel.filter (fun S => Jp ⊂ S),
            ((gval F S).factorization p : ℤ) := by
        rw [hA]; push_cast; rfl
      rw [hcast]
      exact h
    have hqne : (qOf ctx.rel (gval F) (ctx.peel.peel m) : ℚ) ≠ 0 := by
      exact_mod_cast (ctx.qOf_pos hF _).ne'
    have hvalq : padicValRat p (qOf ctx.rel (gval F) (ctx.peel.peel m) : ℚ)
        = (E : ℤ) + A := by
      rw [padicValRat_natCast_eq hp, hqfac]
      push_cast
      ring
    have hid := ctx.key_identity hF hm hmr hJp
    rw [hwF, haF] at hid
    rw [← hid, padicValRat.mul hqne hσne, hvalq]
    linarith
  -- Facts about `w` and `a`, from the reference family `F0`.
  have hagree0 : sideA_agree (ctx.prefixCoords m) F0 F0 :=
    fun c _ => rfl
  have hge0 := hval_ge F0 hF0 hagree0
  have hsum_ne : (a : ℚ) + (ctx.hval F0 m : ℚ) * w ≠ 0 := by
    intro h0
    rw [h0, padicValRat.zero] at hge0
    have : (E : ℤ) ≤ 0 := hge0
    omega
  have hpq0 : p ∣ qOf ctx.rel (gval F0) (ctx.peel.peel m) := by
    unfold qOf
    exact dvd_trans hpJp0 (Finset.dvd_prod_of_mem _
      (Finset.mem_filter.mpr ⟨hJprel, himJp⟩))
  have hpa : ¬ p ∣ a.natAbs := by
    intro hpdvd
    have hcop := (hF0.2.2.1 (ctx.peel.peel m) (ctx.peel_mem_X hm hmr)).2.2
    rw [Nat.coprime_iff_gcd_eq_one] at hcop
    have hdvd : p ∣ Nat.gcd a.natAbs
        (qOf ctx.rel (gval F0) (ctx.peel.peel m)) :=
      Nat.dvd_gcd hpdvd hpq0
    rw [ha] at hdvd
    unfold rel at hdvd
    rw [hcop] at hdvd
    exact hp.not_dvd_one hdvd
  have ha_ne : a ≠ 0 := by
    intro h0
    apply hpa
    rw [h0]
    simp
  have hval_a : padicValRat p (a : ℚ) = 0 := by
    rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd (by
      intro hdvd
      apply hpa
      have h := Int.natAbs_dvd_natAbs.mpr hdvd
      simpa using h)]
    simp
  have hph0 : ¬ p ∣ ctx.hval F0 m := by
    intro hpdvd
    unfold hval at hpdvd
    obtain ⟨T, hT, hpT⟩ := exists_mem_dvd_of_prime_dvd_prod hp hpdvd
    have hTrel : T ∈ ctx.rel := ctx.Tm_subset_rel hm hmr hT
    rcases chain_of_dvd_g
        (fun S hS T hT h1 h2 => hF0.2.2.2.2.1 S hS T hT h1 h2)
        hp hJprel hTrel hpJp0 hpT with hsub | hsub
    · -- `Jp ⊆ T`: then `Jp ⊆ T ∩ X_m = {i_m}`, impossible as `|Jp| ≥ 2`.
      have h1 : Jp ⊆ T ∩ ctx.peel.stage m :=
        Finset.subset_inter hsub hJpXm.subset
      rw [(mem_Tm.mp hT).2] at h1
      have hcard : Jp.card ≤ 1 := by
        have h := Finset.card_le_card h1
        rwa [Finset.card_singleton] at h
      omega
    · -- `T ⊆ Jp ⊆ X_m`: `T = T ∩ X_m = {i_m}`, impossible.
      have h1 : T ∩ ctx.peel.stage m = T :=
        Finset.inter_eq_left.mpr (hsub.trans hJpXm.subset)
      rw [(mem_Tm.mp hT).2] at h1
      have hcard : T.card = 1 := by
        rw [← h1, Finset.card_singleton]
      have := (mem_Tm.mp hT).1
      omega
  have hw_ne : w ≠ 0 := by
    intro h0
    rw [h0, mul_zero, add_zero, hval_a] at hge0
    omega
  have hval_w : padicValRat p w = 0 := by
    by_contra hne
    have hh0ne : (ctx.hval F0 m : ℚ) ≠ 0 := by
      exact_mod_cast (ctx.hval_pos hF0 hm hmr).ne'
    have hval_h0 : padicValRat p (ctx.hval F0 m : ℚ) = 0 := by
      rw [padicValRat_natCast_eq hp,
        Nat.factorization_eq_zero_of_not_dvd hph0]
      simp
    have hval_hw : padicValRat p ((ctx.hval F0 m : ℚ) * w)
        = padicValRat p w := by
      rw [padicValRat.mul hh0ne hw_ne, hval_h0, zero_add]
    have h := padicValRat.add_eq_min hsum_ne (by exact_mod_cast ha_ne)
      (mul_ne_zero hh0ne hw_ne) (by rw [hval_a, hval_hw]; exact Ne.symm hne)
    rw [hval_a, hval_hw] at h
    have hle : padicValRat p ((a : ℚ) + (ctx.hval F0 m : ℚ) * w) ≤ 0 := by
      rw [h]
      exact min_le_left _ _
    omega
  obtain ⟨r0, hr0⟩ := residue_congruence_of_val_ge hp hw_ne hval_w
  refine ⟨r0, fun F hF hagree => ?_⟩
  have h := hr0 (ctx.hval F m : ℤ) (Or.inr (hval_ge F hF hagree))
  rwa [hEeq] at h


/-- Residue-step bound: given the prefix before step `m`, the number of
possibilities for the `g_T`, `T ∈ 𝒯_m`, is at most
`2^(2^(2r)) * C1 * Y ^ ε' * (1 + C_m/Π_m)`, for `C1 ≥ 0`, `ε'` such that
`τ(z)^(2^(2r)) ≤ C1 * Y ^ ε'` in the range of the hypothesis `htauR`. -/
lemma residue_image_bound {C1 ε' : ℝ} (hC1 : 0 ≤ C1)
    (htauR : ∀ z : ℕ, 1 ≤ z →
      (z : ℝ) ≤ (2 * Ybox ctx.B) ^ (2 ^ (2 * r)) →
      (z.divisors.card : ℝ) ^ (2 ^ (2 * r)) ≤ C1 * Ybox ctx.B ^ ε')
    {m : ℕ} (hm : 3 ≤ m) (hmr : m ≤ r)
    {s' : Finset (Coord (2 * r) → ℤ)} (hs' : s' ⊆ sideAFamilies ctx.B ctx.part)
    {F0 : Coord (2 * r) → ℤ} (hF0 : F0 ∈ s')
    (hagree : ∀ F ∈ s', sideA_agree (ctx.prefixCoords m) F F0) :
    ((s'.image (sideA_restrict (ctx.residueCoords m))).card : ℝ)
      ≤ ((2 : ℝ) ^ (2 ^ (2 * r)) * C1) * Ybox ctx.B ^ ε'
        * (1 + CM ctx.B ctx.peel m / PiM ctx.B ctx.peel m) := by
  classical
  have hF0cond := mem_sideAFamilies.mp (hs' hF0)
  set t : Finset (Coord (2 * r) → ℤ) :=
    s'.image (sideA_restrict (ctx.residueCoords m)) with ht
  set proj2 : (Coord (2 * r) → ℤ) → ℕ :=
    fun R => ∏ T ∈ Tm ctx.peel m, (R (Sum.inl T)).toNat with hproj2
  have hrep : ∀ R ∈ t, ∃ F ∈ s',
      (∀ T ∈ Tm ctx.peel m, R (Sum.inl T) = (gval F T : ℤ))
        ∧ proj2 R = ctx.hval F m := by
    intro R hR
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hR
    have hFcond := mem_sideAFamilies.mp (hs' hF)
    refine ⟨F, hF, fun T hT => ?_, ?_⟩
    · unfold sideA_restrict
      rw [if_pos (by
        rw [ctx.residueCoords_of_ge hm]
        exact Finset.mem_image.mpr ⟨T, hT, rfl⟩)]
      exact ctx.F_inl_eq_gval hFcond (ctx.Tm_subset_rel hm hmr hT)
    · unfold proj2 hval
      apply Finset.prod_congr rfl
      intro T hT
      have h1 : sideA_restrict (ctx.residueCoords m) F (Sum.inl T)
          = (gval F T : ℤ) := by
        unfold sideA_restrict
        rw [if_pos (by
          rw [ctx.residueCoords_of_ge hm]
          exact Finset.mem_image.mpr ⟨T, hT, rfl⟩)]
        exact ctx.F_inl_eq_gval hFcond (ctx.Tm_subset_rel hm hmr hT)
      rw [h1, Int.toNat_natCast]
  set M0 : ℕ := ∏ J ∈ Pm ctx.peel m, gval F0 J with hM0
  have hM0pos : 0 < M0 := by
    apply Finset.prod_pos
    intro J hJ
    exact ctx.gval_pos hF0cond (ctx.Pm_subset_rel (by omega) hmr hJ)
  have hPiM_le_M0 : (∏ J ∈ Pm ctx.peel m, ctx.B.G J) ≤ M0 := by
    apply Finset.prod_le_prod'
    intro J hJ
    exact ctx.G_le_gval hF0cond (ctx.Pm_subset_rel (by omega) hmr hJ)
  -- Bound on the number of values of `h_m`.
  have himage_bound : ((t.image proj2).card : ℝ)
      ≤ 1 + (2 : ℝ) ^ (Tm ctx.peel m).card
          * CM ctx.B ctx.peel m / PiM ctx.B ctx.peel m := by
    have hCMeq : CM ctx.B ctx.peel m
        = ((∏ T ∈ Tm ctx.peel m, ctx.B.G T : ℕ) : ℝ) := by
      unfold CM
      rw [Nat.cast_prod]
    have hPiMeq : PiM ctx.B ctx.peel m
        = ((∏ J ∈ Pm ctx.peel m, ctx.B.G J : ℕ) : ℝ) := by
      unfold PiM
      rw [Nat.cast_prod]
    have hcard := card_le_of_pairwise_dvd_sub (s := t.image proj2)
      (M := M0) (lo := ∏ T ∈ Tm ctx.peel m, ctx.B.G T)
      (hi := 2 ^ (Tm ctx.peel m).card
        * (∏ T ∈ Tm ctx.peel m, ctx.B.G T) + 1)
      hM0pos
      (by
        intro h hh
        obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hh
        obtain ⟨F, hF, -, hproj⟩ := hrep R hR
        have hFcond := mem_sideAFamilies.mp (hs' hF)
        rw [hproj]
        exact ⟨ctx.CM_le_hval hFcond hm hmr,
          Nat.lt_succ_of_le (ctx.hval_le hFcond hm hmr)⟩)
      (by
        intro h hh h' hh'
        obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hh
        obtain ⟨R', hR', rfl⟩ := Finset.mem_image.mp hh'
        obtain ⟨F, hF, -, hproj⟩ := hrep R hR
        obtain ⟨F', hF', -, hproj'⟩ := hrep R' hR'
        rw [hproj, hproj']
        by_cases heq : ctx.hval F m = ctx.hval F' m
        · rw [heq]
          simp
        · apply Int.natCast_dvd.mpr
          rw [← Nat.factorization_le_iff_dvd hM0pos.ne'
            (by
              simp only [ne_eq, Int.natAbs_eq_zero]
              intro h0
              apply heq
              have h1 : (ctx.hval F m : ℤ) = ctx.hval F' m := by
                have := sub_eq_zero.mp h0
                exact this
              exact_mod_cast h1), Finsupp.le_def]
          intro p
          by_cases hp : p.Prime ∧ p ∣ M0
          · obtain ⟨hp, hpM0⟩ := hp
            obtain ⟨r0, hr0⟩ := ctx.hval_exists_modEq hm hmr hF0cond hp hpM0
            have hmod := hr0 F (mem_sideAFamilies.mp (hs' hF)) (hagree F hF)
            have hmod' := hr0 F' (mem_sideAFamilies.mp (hs' hF'))
              (hagree F' hF')
            have hcong : (ctx.hval F m : ℤ) ≡ (ctx.hval F' m : ℤ)
                [ZMOD (p : ℤ) ^ (M0.factorization p)] :=
              hmod.trans hmod'.symm
            have hdvd : (p : ℤ) ^ (M0.factorization p)
                ∣ (ctx.hval F' m : ℤ) - ctx.hval F m :=
              Int.modEq_iff_dvd.mp hcong
            have hdvd' : p ^ (M0.factorization p)
                ∣ ((ctx.hval F m : ℤ) - ctx.hval F' m).natAbs := by
              have h1 : (p : ℤ) ^ (M0.factorization p)
                  ∣ (ctx.hval F m : ℤ) - ctx.hval F' m := by
                have := dvd_neg.mpr hdvd
                rwa [neg_sub] at this
              have h2 := Int.natAbs_dvd_natAbs.mpr h1
              simpa using h2
            exact (hp.pow_dvd_iff_le_factorization (by
              simp only [ne_eq, Int.natAbs_eq_zero]
              intro h0
              apply heq
              have h1 : (ctx.hval F m : ℤ) = ctx.hval F' m :=
                sub_eq_zero.mp h0
              exact_mod_cast h1)).mp hdvd'
          · have h0 : M0.factorization p = 0 := by
              rw [Nat.factorization_eq_zero_iff]
              by_cases hpp : p.Prime
              · exact Or.inr (Or.inl (fun hdvd => hp ⟨hpp, hdvd⟩))
              · exact Or.inl hpp
            rw [h0]
            exact Nat.zero_le _)
    refine hcard.trans ?_
    have hPpos : 0 < ∏ T ∈ Tm ctx.peel m, ctx.B.G T :=
      Finset.prod_pos (fun T hT =>
        ctx.B.G_pos (Finset.mem_filter.mp hT).1)
    have hsub : ((2 ^ (Tm ctx.peel m).card
            * (∏ T ∈ Tm ctx.peel m, ctx.B.G T) + 1
        - (∏ T ∈ Tm ctx.peel m, ctx.B.G T) : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ (Tm ctx.peel m).card * CM ctx.B ctx.peel m := by
      have h1 : 2 ^ (Tm ctx.peel m).card
            * (∏ T ∈ Tm ctx.peel m, ctx.B.G T) + 1
          - (∏ T ∈ Tm ctx.peel m, ctx.B.G T)
          ≤ 2 ^ (Tm ctx.peel m).card
            * (∏ T ∈ Tm ctx.peel m, ctx.B.G T) := by
        have h3 : (∏ T ∈ Tm ctx.peel m, ctx.B.G T)
            ≤ 2 ^ (Tm ctx.peel m).card
              * (∏ T ∈ Tm ctx.peel m, ctx.B.G T) :=
          Nat.le_mul_of_pos_left _ (pow_pos (by norm_num) _)
        omega
      have h3 : ((2 ^ (Tm ctx.peel m).card
              * (∏ T ∈ Tm ctx.peel m, ctx.B.G T) + 1
          - (∏ T ∈ Tm ctx.peel m, ctx.B.G T) : ℕ) : ℝ)
          ≤ ((2 ^ (Tm ctx.peel m).card
              * (∏ T ∈ Tm ctx.peel m, ctx.B.G T) : ℕ) : ℝ) := by
        exact_mod_cast h1
      refine h3.trans_eq ?_
      rw [hCMeq]
      push_cast
      ring
    have hdiv : ((2 ^ (Tm ctx.peel m).card
            * (∏ T ∈ Tm ctx.peel m, ctx.B.G T) + 1
        - (∏ T ∈ Tm ctx.peel m, ctx.B.G T) : ℕ) : ℝ) / M0
        ≤ (2 : ℝ) ^ (Tm ctx.peel m).card * CM ctx.B ctx.peel m
          / PiM ctx.B ctx.peel m := by
      exact div_le_div₀
        (mul_nonneg (by positivity) (CM_pos ctx.B ctx.peel m).le) hsub
        (PiM_pos ctx.B ctx.peel m)
        (by rw [hPiMeq]; exact_mod_cast hPiM_le_M0)
    linarith [hdiv]
  -- Bound on fibres over a value of `h_m`.
  have hfiber_bound : ∀ h ∈ t.image proj2,
      ((t.filter (fun R => proj2 R = h)).card : ℝ) ≤ C1 * Ybox ctx.B ^ ε' := by
    intro h hh
    obtain ⟨R0, hR0, hproj0⟩ := Finset.mem_image.mp hh
    obtain ⟨Fh, hFh, -, hprojFh⟩ := hrep R0 hR0
    have hFhcond := mem_sideAFamilies.mp (hs' hFh)
    have hh_eq : h = ctx.hval Fh m := by rw [← hproj0, hprojFh]
    have hh1 : 1 ≤ h := by
      rw [hh_eq]
      exact ctx.hval_pos hFhcond hm hmr
    set φ : (Coord (2 * r) → ℤ) → (Tm ctx.peel m → ℕ) :=
      fun R T => (R (Sum.inl T)).toNat with hφ
    have hinj : Set.InjOn φ (t.filter (fun R => proj2 R = h)) := by
      intro R hR R' hR' heq
      rw [Finset.mem_coe, Finset.mem_filter] at hR hR'
      obtain ⟨F, hF, hRF, -⟩ := hrep R hR.1
      obtain ⟨F', hF', hRF', -⟩ := hrep R' hR'.1
      obtain ⟨F1, hF1, rfl⟩ := Finset.mem_image.mp hR.1
      obtain ⟨F1', hF1', rfl⟩ := Finset.mem_image.mp hR'.1
      funext c
      by_cases hc : c ∈ ctx.residueCoords m
      · rw [ctx.residueCoords_of_ge hm, Finset.mem_image] at hc
        obtain ⟨T, hT, rfl⟩ := hc
        have h1 := congr_fun heq ⟨T, hT⟩
        simp only [hφ] at h1
        have h2 : sideA_restrict (ctx.residueCoords m) F1 (Sum.inl T)
            = (gval F T : ℤ) := hRF T hT
        have h3 : sideA_restrict (ctx.residueCoords m) F1' (Sum.inl T)
            = (gval F' T : ℤ) := hRF' T hT
        rw [h2, h3, Int.toNat_natCast, Int.toNat_natCast] at h1
        rw [h2, h3, h1]
      · unfold sideA_restrict
        rw [if_neg hc, if_neg hc]
    have hcard_image : (t.filter (fun R => proj2 R = h)).card
        = ((t.filter (fun R => proj2 R = h)).image φ).card :=
      (Finset.card_image_of_injOn hinj).symm
    have htuple : ∀ g ∈ (t.filter (fun R => proj2 R = h)).image φ,
        (∀ T : Tm ctx.peel m, 1 ≤ g T) ∧ ∏ T : Tm ctx.peel m, g T = h := by
      intro g hg
      obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hg
      rw [Finset.mem_filter] at hR
      obtain ⟨F, hF, hRF, hprojF⟩ := hrep R hR.1
      have hFcond := mem_sideAFamilies.mp (hs' hF)
      constructor
      · intro T
        show 1 ≤ (R (Sum.inl T)).toNat
        rw [hRF T T.2, Int.toNat_natCast]
        exact ctx.gval_pos hFcond (ctx.Tm_subset_rel hm hmr T.2)
      · have h1 : ∏ T : Tm ctx.peel m, φ R T = proj2 R := by
          unfold proj2 φ
          exact Finset.prod_coe_sort (Tm ctx.peel m)
            (fun T => (R (Sum.inl T)).toNat)
        rw [h1, hR.2]
    have hcard_le : (t.filter (fun R => proj2 R = h)).card
        ≤ h.divisors.card ^ (Tm ctx.peel m).card := by
      rw [hcard_image]
      have h := card_le_divisor_pow_of_prod_eq htuple
      rwa [Fintype.card_coe] at h
    refine (Nat.cast_le.mpr hcard_le).trans ?_
    have htau1 : (1 : ℝ) ≤ h.divisors.card := by
      have h1 : 1 ≤ h.divisors.card :=
        Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
      exact_mod_cast h1
    calc ((h.divisors.card ^ (Tm ctx.peel m).card : ℕ) : ℝ)
        = (h.divisors.card : ℝ) ^ (Tm ctx.peel m).card := by
          push_cast
          ring
      _ ≤ (h.divisors.card : ℝ) ^ (2 ^ (2 * r)) :=
          pow_le_pow_right₀ htau1 (ctx.Tm_card_le m)
      _ ≤ C1 * Ybox ctx.B ^ ε' := by
          apply htauR h hh1
          rw [hh_eq]
          exact ctx.hval_le_twoY hFhcond hm hmr
  have hD_nonneg : 0 ≤ C1 * Ybox ctx.B ^ ε' :=
    mul_nonneg hC1 (Real.rpow_nonneg (by
      have := ctx.B.two_le_Y; linarith) ε')
  have hcard_t : (t.card : ℝ)
      ≤ (1 + (2 : ℝ) ^ (Tm ctx.peel m).card
          * CM ctx.B ctx.peel m / PiM ctx.B ctx.peel m)
        * (C1 * Ybox ctx.B ^ ε') :=
    sideA_card_le_of_fibers hD_nonneg himage_bound hfiber_bound
  refine hcard_t.trans ?_
  have hx_nonneg : (0 : ℝ)
      ≤ CM ctx.B ctx.peel m / PiM ctx.B ctx.peel m :=
    div_nonneg (CM_pos ctx.B ctx.peel m).le (PiM_pos ctx.B ctx.peel m).le
  have hK : (2 : ℝ) ^ (Tm ctx.peel m).card ≤ (2 : ℝ) ^ (2 ^ (2 * r)) :=
    pow_le_pow_right₀ (by norm_num) (ctx.Tm_card_le m)
  have hK1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 ^ (2 * r)) :=
    one_le_pow₀ (by norm_num)
  have hfactor : 1 + (2 : ℝ) ^ (Tm ctx.peel m).card
        * CM ctx.B ctx.peel m / PiM ctx.B ctx.peel m
      ≤ (2 : ℝ) ^ (2 ^ (2 * r))
        * (1 + CM ctx.B ctx.peel m / PiM ctx.B ctx.peel m) := by
    have h1 : (2 : ℝ) ^ (Tm ctx.peel m).card
          * CM ctx.B ctx.peel m / PiM ctx.B ctx.peel m
        ≤ (2 : ℝ) ^ (2 ^ (2 * r))
          * (CM ctx.B ctx.peel m / PiM ctx.B ctx.peel m) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right hK hx_nonneg
    nlinarith [h1, hK1, hx_nonneg]
  calc (1 + (2 : ℝ) ^ (Tm ctx.peel m).card
        * CM ctx.B ctx.peel m / PiM ctx.B ctx.peel m)
        * (C1 * Ybox ctx.B ^ ε')
      ≤ ((2 : ℝ) ^ (2 ^ (2 * r))
          * (1 + CM ctx.B ctx.peel m / PiM ctx.B ctx.peel m))
        * (C1 * Ybox ctx.B ^ ε') :=
        mul_le_mul_of_nonneg_right hfactor hD_nonneg
    _ = ((2 : ℝ) ^ (2 ^ (2 * r)) * C1) * Ybox ctx.B ^ ε'
          * (1 + CM ctx.B ctx.peel m / PiM ctx.B ctx.peel m) := by
        ring


end SideACtx


/-! ### Lemma 3.1 -/

/-- **Lemma 3.1.** For `r ≥ 3` and `ε > 0` there is `C ≥ 0` such that for every box, every
partition `[2r] = X ⊔ Z` into `r`-sets and every peeling of `X`, the number of the families of the
lemma (the families satisfying `SideACond`, counted as `sideAFamilies`) is at most
`C · Y^ε · D_X · ∏_{b ∈ X} n_b · ∏_{m=3}^r max(1, Π_m/C_m)`. -/
theorem lem_sideA (hr : 3 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : Box (2 * r)) (part : Partition (2 * r) r)
      (peel : Peeling (2 * r) r part.X),
      ((sideAFamilies B part).card : ℝ) ≤
        C * Ybox B ^ ε * (DX B part.X part.Z * (∏ b ∈ part.X, B.n b) *
          ∏ m ∈ Finset.Icc 3 r, max 1 (PiM B peel m / CM B peel m)) := by
  classical
  set ε' : ℝ := ε / (2 * r) with hε'
  have hε'pos : 0 < ε' := by
    rw [hε']
    positivity
  obtain ⟨Cdiv, hCdiv, htauDiv0⟩ := sideA_exists_tau_le hε'pos
    (2 * r * 2 ^ (2 * r) + 1 + r) (by
      have h1 : 0 < 2 ^ (2 * r) := pow_pos (by norm_num) _
      omega)
  obtain ⟨Cres, hCres, htauRes0⟩ := sideA_exists_tau_le
    (ε' := ε' / (2 ^ (2 * r)))
    (div_pos hε'pos (by positivity))
    (2 ^ (2 * r)) (pow_pos (show (0 : ℕ) < 2 by norm_num) _)
  set C1 : ℝ := max Cdiv ((max 1 Cres) ^ (2 ^ (2 * r))) with hC1def
  have hCdiv_le_C1 : Cdiv ≤ C1 := by
    rw [hC1def]; exact le_max_left _ _
  have hCrespow_le_C1 : (max 1 Cres) ^ (2 ^ (2 * r)) ≤ C1 := by
    rw [hC1def]; exact le_max_right _ _
  have hC1 : 0 ≤ C1 := le_trans hCdiv hCdiv_le_C1
  set D : ℝ := max 1 ((2 : ℝ) ^ (2 ^ (2 * r)) * C1) with hDdef
  have hD1 : 1 ≤ D := by rw [hDdef]; exact le_max_left _ _
  have hDge : (2 : ℝ) ^ (2 ^ (2 * r)) * C1 ≤ D := by
    rw [hDdef]; exact le_max_right _ _
  have hC1_le_D : C1 ≤ D := by
    refine le_trans ?_ hDge
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 ^ (2 * r)) := one_le_pow₀ (by norm_num)
    nlinarith [hC1, h1]
  refine ⟨3 ^ r * D ^ (2 * r) * 2 ^ r, by
      apply mul_nonneg (mul_nonneg (by positivity) (by positivity))
      positivity,
    fun B part peel => ?_⟩
  set ctx : SideACtx r := ⟨B, part, peel, hr⟩ with hctx
  have hY2 : 2 ≤ Ybox B := B.two_le_Y
  have hY0 : (0 : ℝ) ≤ Ybox B := by linarith
  have hYε' : 0 ≤ Ybox B ^ ε' := Real.rpow_nonneg hY0 ε'
  have hYε'1 : 1 ≤ Ybox B ^ ε' :=
    Real.one_le_rpow (by linarith) hε'pos.le
  -- Divisor bound in the form needed.
  have htauD : ∀ z : ℕ, 1 ≤ z →
      (z : ℝ) ≤ (2 * Ybox B) ^ (2 * r * 2 ^ (2 * r) + 1 + r) →
      (z.divisors.card : ℝ) ≤ C1 * Ybox B ^ ε' := by
    intro z hz hzle
    refine (htauDiv0 (Ybox B) hY2 z hz hzle).trans ?_
    exact mul_le_mul_of_nonneg_right hCdiv_le_C1 hYε'
  -- Residue factorisation bound in the form needed.
  have htauR : ∀ z : ℕ, 1 ≤ z →
      (z : ℝ) ≤ (2 * Ybox B) ^ (2 ^ (2 * r)) →
      (z.divisors.card : ℝ) ^ (2 ^ (2 * r)) ≤ C1 * Ybox B ^ ε' := by
    intro z hz hzle
    have hτ := htauRes0 (Ybox B) hY2 z hz hzle
    have hδ : 0 ≤ Ybox B ^ (ε' / (2 ^ (2 * r))) :=
      Real.rpow_nonneg hY0 _
    have hpow : (Ybox B ^ (ε' / (2 ^ (2 * r)))) ^ (2 ^ (2 * r)) = Ybox B ^ ε' := by
      rw [← Real.rpow_natCast _ (2 ^ (2 * r)), ← Real.rpow_mul hY0]
      congr 1
      push_cast
      field_simp
    calc (z.divisors.card : ℝ) ^ (2 ^ (2 * r))
        ≤ (Cres * Ybox B ^ (ε' / (2 ^ (2 * r)))) ^ (2 ^ (2 * r)) :=
          pow_le_pow_left₀ (by positivity) hτ _
      _ = Cres ^ (2 ^ (2 * r)) * Ybox B ^ ε' := by
          rw [mul_pow, hpow]
      _ ≤ (max 1 Cres) ^ (2 ^ (2 * r)) * Ybox B ^ ε' := by
          apply mul_le_mul_of_nonneg_right _ hYε'
          exact pow_le_pow_left₀ hCres (le_max_right _ _) _
      _ ≤ C1 * Ybox B ^ ε' :=
          mul_le_mul_of_nonneg_right hCrespow_le_C1 hYε'
  -- Step bound function.
  set stepBound : ℕ → ℝ := fun j => (D * Ybox B ^ ε') ^ 2
    * (if 3 ≤ j then 1 + CM B peel j / PiM B peel j else 1) with hstepBound
  have hstepBound_nonneg : ∀ j, 0 ≤ stepBound j := by
    intro j
    rw [hstepBound]
    apply mul_nonneg (by positivity)
    by_cases hj : 3 ≤ j
    · rw [if_pos hj]
      have : (0 : ℝ) ≤ CM B peel j / PiM B peel j :=
        div_nonneg (CM_pos B peel j).le (PiM_pos B peel j).le
      linarith
    · rw [if_neg hj]
      norm_num
  -- Induction over steps `m = 2, …, r`.
  have step_ind : ∀ d m : ℕ, m + d = r + 1 → 2 ≤ m →
      ∀ s' : Finset (Coord (2 * r) → ℤ), s' ⊆ sideAFamilies B part →
      (∀ F ∈ s', ∀ G ∈ s', sideA_agree (ctx.prefixCoords m) F G) →
      (s'.card : ℝ) ≤ ∏ j ∈ Finset.Icc m r, stepBound j := by
    intro d
    induction d with
    | zero =>
        intro m hm _ s' hs' hagree
        have hm_eq : m = r + 1 := by omega
        subst hm_eq
        rw [Finset.Icc_eq_empty (by omega), Finset.prod_empty]
        by_cases hs'empty : s' = ∅
        · simp [hs'empty]
        · obtain ⟨F0, hF0⟩ := Finset.nonempty_of_ne_empty hs'empty
          have hsub : s' ⊆ {F0} := by
            intro F hF
            rw [Finset.mem_singleton]
            exact ctx.eq_of_agree_prefix_succ
              (mem_sideAFamilies.mp (hs' hF))
              (mem_sideAFamilies.mp (hs' hF0)) (hagree F hF F0 hF0)
          have h := Finset.card_le_card hsub
          simp at h
          exact_mod_cast h
    | succ d ih =>
        intro m hm hm2 s' hs' hagree
        have hmr : m ≤ r := by omega
        by_cases hs'empty : s' = ∅
        · rw [hs'empty]
          simp only [Finset.card_empty, Nat.cast_zero]
          exact Finset.prod_nonneg (fun j _ => hstepBound_nonneg j)
        obtain ⟨F0, hF0⟩ := Finset.nonempty_of_ne_empty hs'empty
        -- Residue decomposition.
        have hres_image : ((s'.image
              (sideA_restrict (ctx.residueCoords m))).card : ℝ)
            ≤ D * Ybox B ^ ε'
              * (if 3 ≤ m then 1 + CM B peel m / PiM B peel m
                else 1) := by
          by_cases hm3 : 3 ≤ m
          · rw [if_pos hm3]
            refine (ctx.residue_image_bound hC1 htauR hm3 hmr hs' hF0
              (fun F hF => hagree F hF F0 hF0)).trans ?_
            have hx : (0 : ℝ) ≤ Ybox B ^ ε'
                * (1 + CM B peel m / PiM B peel m) := by
              apply mul_nonneg hYε'
              have : (0 : ℝ) ≤ CM B peel m / PiM B peel m :=
                div_nonneg (CM_pos B peel m).le (PiM_pos B peel m).le
              linarith
            calc ((2 : ℝ) ^ (2 ^ (2 * r)) * C1) * Ybox B ^ ε'
                  * (1 + CM B peel m / PiM B peel m)
                = ((2 : ℝ) ^ (2 ^ (2 * r)) * C1)
                  * (Ybox B ^ ε'
                    * (1 + CM B peel m / PiM B peel m)) := by ring
              _ ≤ D * (Ybox B ^ ε'
                    * (1 + CM B peel m / PiM B peel m)) :=
                  mul_le_mul_of_nonneg_right hDge hx
              _ = D * Ybox B ^ ε'
                    * (1 + CM B peel m / PiM B peel m) := by ring
          · rw [if_neg hm3, mul_one]
            have hcoords : ctx.residueCoords m = ∅ := by
              unfold SideACtx.residueCoords
              rw [if_neg hm3]
            have himage_sub : s'.image (sideA_restrict (ctx.residueCoords m))
                ⊆ {fun _ => 0} := by
              intro R hR
              obtain ⟨F, -, rfl⟩ := Finset.mem_image.mp hR
              rw [Finset.mem_singleton]
              funext c
              unfold sideA_restrict
              rw [hcoords]
              simp
            have hcard := Finset.card_le_card himage_sub
            simp at hcard
            have h1 : ((s'.image
                (sideA_restrict (ctx.residueCoords m))).card : ℝ) ≤ 1 := by
              exact_mod_cast hcard
            refine h1.trans ?_
            nlinarith [hD1, hYε'1, hYε']
        -- Fibres over the residue step.
        have hfiber : ∀ t ∈ s'.image (sideA_restrict (ctx.residueCoords m)),
            ((s'.filter (fun F =>
              sideA_restrict (ctx.residueCoords m) F = t)).card : ℝ)
            ≤ (D * Ybox B ^ ε') * ∏ j ∈ Finset.Icc (m + 1) r, stepBound j := by
          intro t ht
          obtain ⟨F1, hF1, hF1t⟩ := Finset.mem_image.mp ht
          set s1 := s'.filter (fun F =>
            sideA_restrict (ctx.residueCoords m) F = t) with hs1
          have hF1s1 : F1 ∈ s1 :=
            Finset.mem_filter.mpr ⟨hF1, hF1t⟩
          have hs1sub : s1 ⊆ sideAFamilies B part :=
            fun F hF => hs' (Finset.mem_filter.mp hF).1
          have hagree1 : ∀ F ∈ s1, sideA_agree
              (ctx.prefixCoords m ∪ ctx.residueCoords m) F F1 := by
            intro F hF
            rw [SideACtx.agree_union]
            refine ⟨hagree F (Finset.mem_filter.mp hF).1 F1 hF1, ?_⟩
            intro c hc
            have h1 : sideA_restrict (ctx.residueCoords m) F
                = sideA_restrict (ctx.residueCoords m) F1 := by
              rw [(Finset.mem_filter.mp hF).2, hF1t]
            have h2 := congr_fun h1 c
            unfold sideA_restrict at h2
            rwa [if_pos hc, if_pos hc] at h2
          -- Divisor decomposition of the fibre.
          have hdiv_image : ((s1.image
                (sideA_restrict {Sum.inl (peel.stage m)})).card : ℝ)
              ≤ D * Ybox B ^ ε' := by
            refine (ctx.divisor_image_bound htauD hm2 hmr hs1sub hF1s1
              hagree1).trans ?_
            exact mul_le_mul_of_nonneg_right hC1_le_D hYε'
          have hfiber2 : ∀ t2 ∈ s1.image
                (sideA_restrict {Sum.inl (peel.stage m)}),
              ((s1.filter (fun F =>
                sideA_restrict {Sum.inl (peel.stage m)} F = t2)).card : ℝ)
              ≤ ∏ j ∈ Finset.Icc (m + 1) r, stepBound j := by
            intro t2 ht2
            obtain ⟨F2, hF2, hF2t⟩ := Finset.mem_image.mp ht2
            apply ih (m + 1) (by omega) (by omega)
            · intro F hF
              exact hs1sub (Finset.mem_filter.mp hF).1
            · intro F hF G hG
              rw [Finset.mem_filter] at hF hG
              have hF1' : F ∈ s1 := hF.1
              have hG1' : G ∈ s1 := hG.1
              rw [ctx.prefixCoords_succ, ctx.stepCoords_of_ge hm2,
                SideACtx.agree_union]
              refine ⟨hagree F (Finset.mem_filter.mp hF1').1
                G (Finset.mem_filter.mp hG1').1, ?_⟩
              rw [SideACtx.agree_union]
              constructor
              · intro c hc
                have h1 : sideA_restrict (ctx.residueCoords m) F
                    = sideA_restrict (ctx.residueCoords m) G := by
                  rw [(Finset.mem_filter.mp hF1').2,
                    (Finset.mem_filter.mp hG1').2]
                have h2 := congr_fun h1 c
                unfold sideA_restrict at h2
                rwa [if_pos hc, if_pos hc] at h2
              · intro c hc
                rw [Finset.mem_singleton] at hc
                subst hc
                have h1 : sideA_restrict {Sum.inl (peel.stage m)} F
                    = sideA_restrict {Sum.inl (peel.stage m)} G := by
                  rw [hF.2, hG.2]
                have h2 := congr_fun h1 (Sum.inl (peel.stage m))
                unfold sideA_restrict at h2
                rwa [if_pos (Finset.mem_singleton_self _),
                  if_pos (Finset.mem_singleton_self _)] at h2
          exact sideA_card_le_of_fibers
            (Finset.prod_nonneg (fun j _ => hstepBound_nonneg j))
            hdiv_image hfiber2
        have hcard := sideA_card_le_of_fibers
          (mul_nonneg (by nlinarith [hD1, hYε']) 
            (Finset.prod_nonneg (fun j _ => hstepBound_nonneg j)))
          hres_image hfiber
        refine hcard.trans_eq ?_
        have hIcc : Finset.Icc m r = insert m (Finset.Icc (m + 1) r) := by
          ext j
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hIcc, Finset.prod_insert (by
          simp only [Finset.mem_Icc]
          omega)]
        rw [hstepBound]
        ring
  -- Initial decomposition.
  have hinit : ((sideAFamilies B part).card : ℝ)
      ≤ (∏ b ∈ part.X, 3 * B.n b)
        * ((∏ S ∈ ctx.I0, (B.G S : ℝ))
          * ∏ j ∈ Finset.Icc 2 r, stepBound j) := by
    have hprod_nonneg : 0 ≤ ∏ j ∈ Finset.Icc 2 r, stepBound j :=
      Finset.prod_nonneg (fun j _ => hstepBound_nonneg j)
    have hI0_nonneg : (0 : ℝ) ≤ ∏ S ∈ ctx.I0, (B.G S : ℝ) := by
      apply Finset.prod_nonneg
      intro S _
      positivity
    apply sideA_card_le_of_fibers (mul_nonneg hI0_nonneg hprod_nonneg)
      (ctx.card_image_restrict_aCoords (Finset.Subset.refl _))
    intro t ht
    obtain ⟨F1, hF1, hF1t⟩ := Finset.mem_image.mp ht
    set s1 := (sideAFamilies B part).filter (fun F =>
      sideA_restrict ctx.aCoords F = t) with hs1
    apply sideA_card_le_of_fibers hprod_nonneg
      (ctx.card_image_restrict_initGCoords
        (fun F hF => (Finset.mem_filter.mp hF).1))
    intro t2 ht2
    apply step_ind (r - 1) 2 (by omega) le_rfl
    · intro F hF
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hF).1).1
    · intro F hF G hG
      rw [Finset.mem_filter] at hF hG
      have hpre : ctx.prefixCoords 2 = ctx.initCoords :=
        ctx.prefixCoords_two
      rw [hpre]
      show sideA_agree (ctx.aCoords ∪ ctx.initGCoords) F G
      rw [SideACtx.agree_union]
      constructor
      · intro c hc
        have h1 : sideA_restrict ctx.aCoords F
            = sideA_restrict ctx.aCoords G := by
          rw [(Finset.mem_filter.mp hF.1).2,
            (Finset.mem_filter.mp hG.1).2]
        have h2 := congr_fun h1 c
        unfold sideA_restrict at h2
        rwa [if_pos hc, if_pos hc] at h2
      · intro c hc
        have h1 : sideA_restrict ctx.initGCoords F
            = sideA_restrict ctx.initGCoords G := by
          rw [hF.2, hG.2]
        have h2 := congr_fun h1 c
        unfold sideA_restrict at h2
        rwa [if_pos hc, if_pos hc] at h2
  -- Bound the step product.
  have hstep_prod : ∏ j ∈ Finset.Icc 2 r, stepBound j
      ≤ D ^ (2 * r) * Ybox B ^ ε
        * ∏ m ∈ Finset.Icc 3 r, (1 + CM B peel m / PiM B peel m) := by
    have hsplit : ∏ j ∈ Finset.Icc 2 r, stepBound j
        = ((D * Ybox B ^ ε') ^ 2) ^ (r - 1)
          * ∏ m ∈ Finset.Icc 3 r, (1 + CM B peel m / PiM B peel m) := by
      have hcard : (Finset.Icc 2 r).card = r - 1 := by
        rw [Nat.card_Icc]; omega
      rw [hstepBound, Finset.prod_mul_distrib, Finset.prod_const, hcard]
      congr 1
      have hIcc : Finset.Icc 2 r = insert 2 (Finset.Icc 3 r) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.prod_insert (by
        simp only [Finset.mem_Icc]
        omega), if_neg (by norm_num), one_mul]
      apply Finset.prod_congr rfl
      intro m hm
      rw [Finset.mem_Icc] at hm
      rw [if_pos hm.1]
    rw [hsplit]
    have hbase : ((D * Ybox B ^ ε') ^ 2) ^ (r - 1)
        ≤ D ^ (2 * r) * Ybox B ^ ε := by
      have h1 : ((D * Ybox B ^ ε') ^ 2) ^ (r - 1)
          = D ^ (2 * (r - 1)) * (Ybox B ^ ε') ^ (2 * (r - 1)) := by
        rw [← pow_mul, mul_pow]
      rw [h1]
      apply mul_le_mul
      · exact pow_le_pow_right₀ hD1 (by omega)
      · rw [← Real.rpow_natCast _ (2 * (r - 1)), ← Real.rpow_mul hY0]
        apply Real.rpow_le_rpow_of_exponent_le (by linarith)
        have hε'2r : ε' * (2 * r) = ε := by
          rw [hε']
          field_simp
        have hle : ε' * ((2 * (r - 1) : ℕ) : ℝ) ≤ ε' * (2 * r) := by
          apply mul_le_mul_of_nonneg_left _ hε'pos.le
          have h2 : 2 * (r - 1) ≤ 2 * r := by omega
          calc ((2 * (r - 1) : ℕ) : ℝ) ≤ ((2 * r : ℕ) : ℝ) := by
                exact_mod_cast h2
            _ = 2 * r := by push_cast; ring
        linarith [hle, hε'2r.le]
      · positivity
      · positivity
    have hprod_nonneg : (0 : ℝ)
        ≤ ∏ m ∈ Finset.Icc 3 r, (1 + CM B peel m / PiM B peel m) := by
      apply Finset.prod_nonneg
      intro m _
      have : (0 : ℝ) ≤ CM B peel m / PiM B peel m :=
        div_nonneg (CM_pos B peel m).le (PiM_pos B peel m).le
      linarith
    calc ((D * Ybox B ^ ε') ^ 2) ^ (r - 1)
          * ∏ m ∈ Finset.Icc 3 r, (1 + CM B peel m / PiM B peel m)
        ≤ (D ^ (2 * r) * Ybox B ^ ε)
          * ∏ m ∈ Finset.Icc 3 r, (1 + CM B peel m / PiM B peel m) :=
          mul_le_mul_of_nonneg_right hbase hprod_nonneg
      _ = D ^ (2 * r) * Ybox B ^ ε
          * ∏ m ∈ Finset.Icc 3 r, (1 + CM B peel m / PiM B peel m) := by
          ring
  -- Assemble.
  have h3n : ∏ b ∈ part.X, 3 * B.n b = 3 ^ r * ∏ b ∈ part.X, B.n b := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, part.hXcard]
  have hmax : ∏ m ∈ Finset.Icc 3 r, (1 + PiM B peel m / CM B peel m)
      ≤ 2 ^ r * ∏ m ∈ Finset.Icc 3 r,
          max 1 (PiM B peel m / CM B peel m) := by
    calc ∏ m ∈ Finset.Icc 3 r, (1 + PiM B peel m / CM B peel m)
        ≤ ∏ m ∈ Finset.Icc 3 r,
            (2 * max 1 (PiM B peel m / CM B peel m)) := by
          apply Finset.prod_le_prod₀
          · intro m _
            have : (0 : ℝ) ≤ PiM B peel m / CM B peel m :=
              div_nonneg (PiM_pos B peel m).le (CM_pos B peel m).le
            linarith
          · intro m _
            have h1 : (1 : ℝ) ≤ max 1 (PiM B peel m / CM B peel m) :=
              le_max_left _ _
            have h2 : PiM B peel m / CM B peel m
                ≤ max 1 (PiM B peel m / CM B peel m) :=
              le_max_right _ _
            linarith
      _ = 2 ^ (r - 2) * ∏ m ∈ Finset.Icc 3 r,
            max 1 (PiM B peel m / CM B peel m) := by
          have hcard3 : (Finset.Icc 3 r).card = r - 2 := by
            rw [Nat.card_Icc]; omega
          rw [Finset.prod_mul_distrib, Finset.prod_const, hcard3]
      _ ≤ 2 ^ r * ∏ m ∈ Finset.Icc 3 r,
            max 1 (PiM B peel m / CM B peel m) := by
          apply mul_le_mul_of_nonneg_right
          · exact pow_le_pow_right₀ (by norm_num) (by omega)
          · apply Finset.prod_nonneg
            intro m _
            exact le_trans (by norm_num) (le_max_left _ _)
  have hpart_id := ctx.partition_identity
  -- `ctx.Gprod ctx.I0 = ∏ S ∈ ctx.I0, B.G S` by definition.
  have hGprod : (ctx.Gprod ctx.I0 : ℝ) = ∏ S ∈ ctx.I0, (B.G S : ℝ) := by
    unfold SideACtx.Gprod
    rw [Nat.cast_prod]
  rw [hGprod] at hpart_id
  have hnonneg1 : (0 : ℝ) ≤ ∏ b ∈ part.X, B.n b := by
    apply Finset.prod_nonneg
    intro b _
    have := B.hn b
    linarith
  have hnonneg2 : (0 : ℝ) ≤ ∏ S ∈ ctx.I0, (B.G S : ℝ) := by
    apply Finset.prod_nonneg
    intro S _
    positivity
  have hnonneg3 : (0 : ℝ)
      ≤ ∏ m ∈ Finset.Icc 3 r, (1 + CM B peel m / PiM B peel m) := by
    apply Finset.prod_nonneg
    intro m _
    have : (0 : ℝ) ≤ CM B peel m / PiM B peel m :=
        div_nonneg (CM_pos B peel m).le (PiM_pos B peel m).le
    linarith
  calc ((sideAFamilies B part).card : ℝ)
      ≤ (∏ b ∈ part.X, 3 * B.n b)
        * ((∏ S ∈ ctx.I0, (B.G S : ℝ))
          * ∏ j ∈ Finset.Icc 2 r, stepBound j) := hinit
    _ ≤ (3 ^ r * ∏ b ∈ part.X, B.n b)
        * ((∏ S ∈ ctx.I0, (B.G S : ℝ))
          * (D ^ (2 * r) * Ybox B ^ ε
            * ∏ m ∈ Finset.Icc 3 r,
              (1 + CM B peel m / PiM B peel m))) := by
        rw [h3n]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hstep_prod hnonneg2
    _ = (3 ^ r * D ^ (2 * r) * Ybox B ^ ε * ∏ b ∈ part.X, B.n b)
        * ((∏ S ∈ ctx.I0, (B.G S : ℝ))
          * ∏ m ∈ Finset.Icc 3 r,
            (1 + CM B peel m / PiM B peel m)) := by ring
    _ = (3 ^ r * D ^ (2 * r) * Ybox B ^ ε * ∏ b ∈ part.X, B.n b)
        * (DX B part.X part.Z
          * ∏ m ∈ Finset.Icc 3 r,
            (1 + PiM B peel m / CM B peel m)) := by
        rw [hpart_id]
    _ ≤ (3 ^ r * D ^ (2 * r) * Ybox B ^ ε * ∏ b ∈ part.X, B.n b)
        * (DX B part.X part.Z
          * (2 ^ r * ∏ m ∈ Finset.Icc 3 r,
            max 1 (PiM B peel m / CM B peel m))) := by
        apply mul_le_mul_of_nonneg_left _
          (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
            (pow_nonneg (by linarith [hD1]) _))
            (Real.rpow_nonneg hY0 ε))
            (Finset.prod_nonneg (fun b _ =>
              le_trans zero_le_one (B.hn b))))
        apply mul_le_mul_of_nonneg_left hmax (DX_pos B part.X part.Z).le
    _ = (3 ^ r * D ^ (2 * r) * 2 ^ r) * Ybox B ^ ε
        * (DX B part.X part.Z * (∏ b ∈ part.X, B.n b) *
          ∏ m ∈ Finset.Icc 3 r,
            max 1 (PiM B peel m / CM B peel m)) := by ring

/-! ### Proof of Lemma 3.2

The proof follows the paper's (§3.3): choose `(a_{j_s}, f_s)` in turn for `s = 1, …, r-1`,
with the congruence modulo `D = ∏_{T ∈ 𝒯'_s} g_T ≥ C'_s` coming from the
p-adic chain argument, count the primitive lattice points by
`card_cong_points_le`, split `f_s` into its factors in `≪ Y^{ε/r}` ways by
the divisor bound, and note `a_{j_r}` is then determined.
-/




/-! ### Generic helpers -/

/-- Sequential counting over blocks indexed by `Fin r`, in order: if the
values on all blocks determine an element of `s`, and the number of
possibilities for block `i` given the previous blocks is at most
`bounds i`, then `|s| ≤ ∏ i, bounds i`.  (Tailored variant of
`card_le_prod_block_bounds`, avoiding list destructuring.) -/
theorem card_le_prod_bounds_fin {Coord : Type*} [DecidableEq Coord]
    [DecidableEq (Coord → ℤ)]
    {s : Finset (Coord → ℤ)} {blocks : Fin r → Finset Coord}
    {bounds : Fin r → ℝ}
    (hbounds : ∀ i, 0 ≤ bounds i)
    (hdet : ∀ f ∈ s, ∀ g ∈ s, (∀ i, ∀ c ∈ blocks i, f c = g c) → f = g)
    (hbound : ∀ i : Fin r, ∀ f ∈ s, ∃ t : Finset (Coord → ℤ),
        (∀ g ∈ s, (∀ i' : Fin r, i'.val < i.val →
            ∀ c ∈ blocks i', g c = f c) →
          (fun c => if c ∈ blocks i then g c else 0) ∈ t) ∧
        (t.card : ℝ) ≤ bounds i) :
    (s.card : ℝ) ≤ ∏ i : Fin r, bounds i := by
  classical
  -- Prefix projection: values on blocks `i` with `i.val < m`.
  set proj : ℕ → (Coord → ℤ) → (Coord → ℤ) :=
    fun m F c => if (∃ i : Fin r, i.val < m ∧ c ∈ blocks i) then F c else 0
    with hproj
  have hproj_apply : ∀ (m : ℕ) (F : Coord → ℤ) (c : Coord),
      proj m F c = if (∃ i : Fin r, i.val < m ∧ c ∈ blocks i) then F c else 0 :=
    fun _ _ _ => rfl
  -- Agreement on the prefix blocks is equality of prefix projections.
  have hagree_iff : ∀ (m : ℕ) (F G : Coord → ℤ),
      (∀ i : Fin r, i.val < m → ∀ c ∈ blocks i, F c = G c) ↔
        proj m F = proj m G := by
    intro m F G
    constructor
    · intro h
      funext c
      rw [hproj_apply, hproj_apply]
      by_cases hc : ∃ i : Fin r, i.val < m ∧ c ∈ blocks i
      · obtain ⟨i, hi, hci⟩ := hc
        have hc' : ∃ i : Fin r, i.val < m ∧ c ∈ blocks i := ⟨i, hi, hci⟩
        rw [if_pos hc', if_pos hc']
        exact h i hi c hci
      · rw [if_neg hc, if_neg hc]
    · intro h i hi c hci
      have hc : ∃ i' : Fin r, i'.val < m ∧ c ∈ blocks i' := ⟨i, hi, hci⟩
      have := congrFun h c
      rwa [hproj_apply, hproj_apply, if_pos hc, if_pos hc] at this
  -- Induction on the prefix length.
  have key : ∀ m : ℕ, m ≤ r →
      ((s.image (proj m)).card : ℝ) ≤
        ∏ i ∈ Finset.univ.filter (fun i : Fin r => i.val < m), bounds i := by
    intro m
    induction m with
    | zero =>
        intro _
        have hproj0 : ∀ F : Coord → ℤ, proj 0 F = 0 := by
          intro F
          funext c
          rw [hproj_apply]
          simp
        have hsub : s.image (proj 0) ⊆ {0} := by
          intro h hh
          obtain ⟨F, -, rfl⟩ := Finset.mem_image.mp hh
          simp [hproj0 F]
        have hcard := Finset.card_le_card hsub
        simp at hcard ⊢
        exact_mod_cast hcard
    | succ m ih =>
        intro hm
        have hmr : m < r := hm
        set i0 : Fin r := ⟨m, hmr⟩ with hi0
        -- Restriction map from `(m+1)`-prefix values to `m`-prefix values.
        set restr : (Coord → ℤ) → (Coord → ℤ) :=
          fun h c => if (∃ i : Fin r, i.val < m ∧ c ∈ blocks i) then h c else 0
          with hrestr
        have hrestr_proj : ∀ F : Coord → ℤ, restr (proj (m + 1) F) = proj m F := by
          intro F
          funext c
          by_cases hc : ∃ i : Fin r, i.val < m ∧ c ∈ blocks i
          · have hc' : ∃ i : Fin r, i.val < m + 1 ∧ c ∈ blocks i := by
              obtain ⟨i, hi, hci⟩ := hc
              exact ⟨i, by omega, hci⟩
            simp only [hrestr, hc, if_true, hproj_apply, hc', if_true]
          · simp only [hrestr, hc, if_false, hproj_apply]
        -- Each fibre of `restr` over an `m`-prefix value has card
        -- `≤ bounds i0` (as a real; first bound it by the block image).
        have hfiber : ∀ y ∈ s.image (proj m),
            (((s.image (proj (m + 1))).filter
                (fun h => restr h = y)).card : ℝ) ≤ bounds i0 := by
          intro y hy
          obtain ⟨f₀, hf₀, rfl⟩ := Finset.mem_image.mp hy
          -- The block-projection image for the fibre over `f₀`.
          set blk : (Coord → ℤ) → (Coord → ℤ) :=
            fun h c => if c ∈ blocks i0 then h c else 0 with hblk
          have hblk_proj : ∀ F : Coord → ℤ,
              blk (proj (m + 1) F) =
                (fun c => if c ∈ blocks i0 then F c else 0) := by
            intro F
            funext c
            by_cases hc : c ∈ blocks i0
            · have hc' : ∃ i : Fin r, i.val < m + 1 ∧ c ∈ blocks i :=
                ⟨i0, by simp [hi0], hc⟩
              simp only [hblk, hc, if_true, hproj_apply, hc']
            · simp only [hblk, hc, if_false]
          -- `blk` is injective on the fibre: an element is determined by
          -- `y = proj m f₀` (prefix `< m`) and its block-`i0` values.
          have hinj : Set.InjOn blk
              ((s.image (proj (m + 1))).filter
                (fun h => restr h = proj m f₀) : Set (Coord → ℤ)) := by
            intro h hh h' hh' hblk_eq
            simp only [Finset.coe_filter, Finset.mem_image, Set.mem_setOf_eq]
              at hh hh'
            obtain ⟨⟨F, hF, rfl⟩, hrestrF⟩ := hh
            obtain ⟨⟨G, hG, rfl⟩, hrestrG⟩ := hh'
            rw [hrestr_proj] at hrestrF hrestrG
            funext c
            by_cases hc : c ∈ blocks i0
            · have hc' : ∃ i : Fin r, i.val < m + 1 ∧ c ∈ blocks i :=
                ⟨i0, by simp [hi0], hc⟩
              have h1 := congrFun hblk_eq c
              simp only [hblk, hc, if_true] at h1
              rw [hproj_apply, hproj_apply, if_pos hc', if_pos hc'] at h1
              rw [hproj_apply, hproj_apply, if_pos hc', if_pos hc']
              exact h1
            · by_cases hcpre : ∃ i : Fin r, i.val < m ∧ c ∈ blocks i
              · have hc' : ∃ i : Fin r, i.val < m + 1 ∧ c ∈ blocks i := by
                  obtain ⟨i, hi, hci⟩ := hcpre
                  exact ⟨i, by omega, hci⟩
                have hF' : F c = f₀ c := by
                  have := congrFun hrestrF c
                  rwa [hproj_apply, hproj_apply, if_pos hcpre,
                    if_pos hcpre] at this
                have hG' : G c = f₀ c := by
                  have := congrFun hrestrG c
                  rwa [hproj_apply, hproj_apply, if_pos hcpre,
                    if_pos hcpre] at this
                rw [hproj_apply, hproj_apply, if_pos hc', if_pos hc',
                  hF', hG']
              · have hc' : ¬ ∃ i : Fin r, i.val < m + 1 ∧ c ∈ blocks i := by
                  rintro ⟨i, hi, hci⟩
                  by_cases him : i.val < m
                  · exact hcpre ⟨i, him, hci⟩
                  · have : i = i0 := by
                      apply Fin.ext
                      simp only [hi0]
                      omega
                    exact hc (this ▸ hci)
                rw [hproj_apply, hproj_apply, if_neg hc', if_neg hc']
          -- The image under `blk` of the fibre is contained in the set
          -- `t` supplied by `hbound`.
          obtain ⟨t, htmem, htcard⟩ := hbound i0 f₀ hf₀
          have hmaps : Set.MapsTo blk
              ((s.image (proj (m + 1))).filter
                (fun h => restr h = proj m f₀) : Set (Coord → ℤ))
              (t : Set (Coord → ℤ)) := by
            intro h hh
            simp only [Finset.coe_filter, Finset.mem_image, Set.mem_setOf_eq]
              at hh
            obtain ⟨⟨F, hF, rfl⟩, hrestrF⟩ := hh
            rw [hrestr_proj] at hrestrF
            rw [hblk_proj]
            exact htmem F hF ((hagree_iff m F f₀).mpr hrestrF)
          have hcard := Finset.card_le_card_of_injOn blk hmaps hinj
          exact le_trans (by exact_mod_cast hcard) htcard
        -- Assemble.
        have hmaps : ∀ h ∈ s.image (proj (m + 1)), restr h ∈ s.image (proj m) := by
          intro h hh
          obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hh
          rw [hrestr_proj]
          exact Finset.mem_image_of_mem _ hF
        have hcard : (s.image (proj (m + 1))).card
            = ∑ y ∈ s.image (proj m),
              ((s.image (proj (m + 1))).filter (fun h => restr h = y)).card :=
          Finset.card_eq_sum_card_fiberwise hmaps
        have hprod : (∏ i ∈ Finset.univ.filter (fun i : Fin r => i.val < m + 1),
              bounds i)
            = (∏ i ∈ Finset.univ.filter (fun i : Fin r => i.val < m), bounds i)
              * bounds i0 := by
          have hset : Finset.univ.filter (fun i : Fin r => i.val < m + 1)
              = insert i0 (Finset.univ.filter (fun i : Fin r => i.val < m)) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert]
            constructor
            · intro hi
              by_cases him : i.val < m
              · exact Or.inr him
              · left
                apply Fin.ext
                simp only [hi0]
                omega
            · rintro (rfl | hi)
              · simp [hi0]
              · omega
          rw [hset, Finset.prod_insert]
          · rw [mul_comm]
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hi0]
            omega
        rw [hprod]
        calc ((s.image (proj (m + 1))).card : ℝ)
            = ∑ y ∈ s.image (proj m),
                (((s.image (proj (m + 1))).filter
                  (fun h => restr h = y)).card : ℝ) := by
              rw [hcard]; push_cast; rfl
          _ ≤ ∑ _y ∈ s.image (proj m), bounds i0 :=
              Finset.sum_le_sum hfiber
          _ = ((s.image (proj m)).card : ℝ) * bounds i0 := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (∏ i ∈ Finset.univ.filter (fun i : Fin r => i.val < m), bounds i)
                * bounds i0 := by
              exact mul_le_mul_of_nonneg_right (ih (by omega)) (hbounds i0)
  -- Final prefix `m = r`: projection is injective on `s`.
  have hfinal := key r le_rfl
  have hfilter : Finset.univ.filter (fun i : Fin r => i.val < r) = Finset.univ := by
    apply Finset.filter_true_of_mem
    intro i _
    exact i.isLt
  rw [hfilter] at hfinal
  refine le_trans ?_ hfinal
  have hinj : Set.InjOn (proj r) s := by
    intro F hF G hG hFG
    apply hdet F hF G hG
    intro i c hci
    have hc : ∃ i' : Fin r, i'.val < r ∧ c ∈ blocks i' := ⟨i, i.isLt, hci⟩
    have := congrFun hFG c
    rwa [hproj_apply, hproj_apply, if_pos hc, if_pos hc] at this
  have hcard : s.card = (s.image (proj r)).card :=
    (Finset.card_image_of_injOn hinj).symm
  rw [hcard]

/-- Divisor bound in the form needed for splitting `f_s`:
`τ(z)^B ≪_{ε,A,B} Y^ε` when `1 ≤ z ≤ Y^A`, `Y ≥ 2`. -/
theorem divisor_pow_le_rpow {ε : ℝ} (hε : 0 < ε) (A B : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Y : ℝ) (z : ℕ), 2 ≤ Y → 1 ≤ z → (z : ℝ) ≤ Y ^ A →
      ((z.divisors.card : ℝ)) ^ B ≤ C * Y ^ ε := by
  set δ : ℝ := ε / ((A + 1) * (B + 1)) with hdeltadef
  have hdelta : 0 < δ := by
    rw [hdeltadef]
    positivity
  obtain ⟨C₀, hC₀, hdiv⟩ := divisor_card_le_rpow hdelta
  refine ⟨max 1 (C₀ ^ B), le_max_left _ _, fun Y z hY hz hzY => ?_⟩
  have hY1 : (1 : ℝ) ≤ Y := by linarith
  have hYε : (1 : ℝ) ≤ Y ^ ε :=
    Real.one_le_rpow hY1 hε.le
  have htau : (z.divisors.card : ℝ) ≤ C₀ * (z : ℝ) ^ δ := hdiv z hz
  have hzpos : (0 : ℝ) ≤ z := Nat.cast_nonneg z
  -- `(τ z)^B ≤ C₀^B * z^(δ*B) ≤ C₀^B * Y^(A*δ*B) ≤ max 1 (C₀^B) * Y^ε`
  have h1 : ((z.divisors.card : ℝ)) ^ B ≤ (C₀ * (z : ℝ) ^ δ) ^ B :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) htau B
  have h2 : (C₀ * (z : ℝ) ^ δ) ^ B = C₀ ^ B * (z : ℝ) ^ (δ * B) := by
    rw [mul_pow, ← Real.rpow_natCast ((z : ℝ) ^ δ) B,
      ← Real.rpow_mul hzpos]
  have h3 : (z : ℝ) ^ (δ * B) ≤ Y ^ (A * δ * B) := by
    have hdeltaB : (0 : ℝ) ≤ δ * B := mul_nonneg hdelta.le (Nat.cast_nonneg B)
    calc (z : ℝ) ^ (δ * B) ≤ (Y ^ A) ^ (δ * B) :=
          Real.rpow_le_rpow hzpos hzY hdeltaB
      _ = Y ^ (A * δ * B) := by
          rw [← Real.rpow_natCast Y A, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ Y)]
          congr 1
          ring
  have hexp : A * δ * B ≤ ε := by
    have hAB : (A : ℝ) * B ≤ (A + 1) * (B + 1) := by
      have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg A
      have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
      nlinarith
    have hfrac : ((A : ℝ) * B) / ((A + 1) * (B + 1)) ≤ 1 :=
      div_le_one_of_le₀ hAB (by positivity)
    have heq : (A : ℝ) * δ * B
        = ε * (((A : ℝ) * B) / ((A + 1) * (B + 1))) := by
      rw [hdeltadef]
      field_simp
    rw [heq]
    calc ε * (((A : ℝ) * B) / ((A + 1) * (B + 1))) ≤ ε * 1 :=
          mul_le_mul_of_nonneg_left hfrac hε.le
      _ = ε := mul_one ε
  have h4 : Y ^ (A * δ * B) ≤ Y ^ ε :=
    Real.rpow_le_rpow_of_exponent_le hY1 hexp
  calc ((z.divisors.card : ℝ)) ^ B
      ≤ C₀ ^ B * Y ^ ε := by
        rw [h2] at h1
        refine le_trans h1 ?_
        apply mul_le_mul_of_nonneg_left (le_trans h3 h4)
        exact pow_nonneg hC₀ B
    _ ≤ max 1 (C₀ ^ B) * Y ^ ε :=
        mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.rpow_nonneg (by linarith) ε)


/-! ### Lemma 3.2: notation and what is known before step `s` -/

section SideB

variable {B : Box k} {part : Partition k r} {o : OrderOf k r part.Z}
  {gcross : Finset (Fin k) → ℕ} {s0 : ℚ} {F G : Coord k → ℤ}

/-- Block sets at step `s`: internal-to-`Z` sets `S ⊆ Z_s` with `j_s ∈ S`
(the factors of `f_s` and of `K_s`).  For the last index this is empty. -/
def blockSets (part : Partition k r) (o : OrderOf k r part.Z) (s : Fin r) :
    Finset (Finset (Fin k)) :=
  (internalSets part.Z).filter (fun S => S ⊆ Ztail o (s.val + 1) ∧ o.j (s.val + 1) ∈ S)

/-- Coordinates chosen at step `s`: `a_{j_s}` and the `g_S`, `S` a block set. -/
def blockCoords (part : Partition k r) (o : OrderOf k r part.Z) (s : Fin r) :
    Finset (Coord k) :=
  insert (Sum.inr (o.j (s.val + 1))) ((blockSets part o s).image Sum.inl)

/-- `q_b = ∏_{S ∈ 𝒮_k, b ∈ S} g_S` with cross values given. -/
def qvalB (part : Partition k r) (gcross : Finset (Fin k) → ℕ)
    (F : Coord k → ℤ) (b : Fin k) : ℕ :=
  qOf (Sk k) (gvalB part gcross F) b

/-- `f_s = ∏_{S ⊆ Z_s, j_s ∈ S} g_S`. -/
def fvalB (part : Partition k r) (o : OrderOf k r part.Z)
    (gcross : Finset (Fin k) → ℕ) (F : Coord k → ℤ) (s : Fin r) : ℕ :=
  ∏ S ∈ blockSets part o s, gvalB part gcross F S

/-- `c = q_{j_s} / f_s`, as the product over relevant `S ∋ j_s`, `S ⊄ Z_s`. -/
def cvalB (part : Partition k r) (o : OrderOf k r part.Z)
    (gcross : Finset (Fin k) → ℕ) (F : Coord k → ℤ) (s : Fin r) : ℕ :=
  ∏ S ∈ (relevantB part.X part.Z).filter
      (fun S => o.j (s.val + 1) ∈ S ∧ ¬ S ⊆ Ztail o (s.val + 1)), gvalB part gcross F S

/-- `D = ∏_{T ∈ 𝒯'_s} g_T`. -/
def DvalB (part : Partition k r) (o : OrderOf k r part.Z)
    (gcross : Finset (Fin k) → ℕ) (F : Coord k → ℤ) (s : Fin r) : ℕ :=
  ∏ T ∈ Tprime o (s.val + 1), gvalB part gcross F T

/-- `σ_s = ∑_{b ∈ Z_s} a_b / q_b`. -/
def sigmavalB (part : Partition k r) (o : OrderOf k r part.Z)
    (gcross : Finset (Fin k) → ℕ) (F : Coord k → ℤ) (s : Fin r) : ℚ :=
  ∑ b ∈ Ztail o (s.val + 1), (aval F b : ℚ) / qvalB part gcross F b

lemma mem_relevantB {S : Finset (Fin k)} :
    S ∈ relevantB part.X part.Z ↔
      2 ≤ S.card ∧ (S ∈ crossSets part.X part.Z ∨ S ⊆ part.Z) := by
  unfold relevantB
  rw [Finset.mem_union]
  constructor
  · rintro (h | h)
    · exact ⟨(mem_crossSets.mp h).1, Or.inl h⟩
    · obtain ⟨hcard, hsub⟩ := mem_internalSets.mp h
      exact ⟨hcard, Or.inr hsub⟩
  · rintro ⟨hcard, h | h⟩
    · exact Or.inl h
    · exact Or.inr (mem_internalSets.mpr ⟨hcard, h⟩)

lemma relevantB_subset_Sk {S : Finset (Fin k)}
    (hS : S ∈ relevantB part.X part.Z) : S ∈ Sk k :=
  mem_Sk.mpr (mem_relevantB.mp hS).1

lemma internal_not_cross {S : Finset (Fin k)} (hS : S ⊆ part.Z) :
    S ∉ crossSets part.X part.Z := by
  intro hcross
  obtain ⟨-, ⟨b, hb⟩, -⟩ := mem_crossSets.mp hcross
  obtain ⟨hbS, hbX⟩ := Finset.mem_inter.mp hb
  exact Finset.disjoint_left.mp part.hdisj hbX (hS hbS)

lemma cross_not_subset_Ztail {S : Finset (Fin k)} {s : Fin r}
    (hS : S ∈ crossSets part.X part.Z) : ¬ S ⊆ Ztail o (s.val + 1) := by
  intro hsub
  obtain ⟨-, ⟨b, hb⟩, -⟩ := mem_crossSets.mp hS
  obtain ⟨hbS, hbX⟩ := Finset.mem_inter.mp hb
  exact Finset.disjoint_left.mp part.hdisj hbX
    (o.Ztail_subset_fin s (hsub hbS))

lemma mem_blockSets {s : Fin r} {S : Finset (Fin k)} :
    S ∈ blockSets part o s ↔
      2 ≤ S.card ∧ S ⊆ part.Z ∧ S ⊆ Ztail o (s.val + 1) ∧ o.j (s.val + 1) ∈ S := by
  unfold blockSets
  rw [Finset.mem_filter, mem_internalSets]
  tauto

lemma blockSets_subset_relevantB {s : Fin r} :
    blockSets part o s ⊆ relevantB part.X part.Z := by
  intro S hS
  obtain ⟨hcard, hZ, -, -⟩ := mem_blockSets.mp hS
  exact mem_relevantB.mpr ⟨hcard, Or.inr hZ⟩

/-- The block sets are exactly the index set of `K_s`. -/
lemma blockSets_eq_Ks_filter (s : Fin r) :
    blockSets part o s
      = (Sk k).filter (fun S => S ⊆ Ztail o (s.val + 1) ∧ o.j (s.val + 1) ∈ S) := by
  ext S
  rw [mem_blockSets, Finset.mem_filter, mem_Sk]
  constructor
  · rintro ⟨hcard, -, hZs, hj⟩
    exact ⟨hcard, hZs, hj⟩
  · rintro ⟨hcard, hZs, hj⟩
    exact ⟨hcard, fun b hb => o.Ztail_subset_fin s (hZs hb), hZs, hj⟩

lemma Tprime_subset_relevantB {s : Fin r} :
    Tprime o (s.val + 1) ⊆ relevantB part.X part.Z := by
  intro T hT
  obtain ⟨hcard, hTinter⟩ := mem_Tprime.mp hT
  apply mem_relevantB.mpr
  refine ⟨hcard, ?_⟩
  by_cases hcross : (T ∩ part.X).Nonempty
  · left
    apply mem_crossSets.mpr
    refine ⟨hcard, hcross, ?_⟩
    have hjT : o.j (s.val + 1) ∈ T := by
      have hmem : o.j (s.val + 1) ∈ T ∩ Ztail o (s.val + 1) := by rw [hTinter]; simp
      exact (Finset.mem_inter.mp hmem).1
    exact ⟨o.j (s.val + 1), Finset.mem_inter.mpr ⟨hjT, o.j_mem_Z_fin s⟩⟩
  · right
    intro b hb
    by_contra hbZ
    have hbX : b ∈ part.X := by
      rcases part.mem_X_or_Z b with h | h
      · exact h
      · exact absurd h hbZ
    exact hcross ⟨b, Finset.mem_inter.mpr ⟨hb, hbX⟩⟩

lemma gvalB_range (hgcross : ∀ S ∈ crossSets part.X part.Z,
      B.G S ≤ gcross S ∧ gcross S < 2 * B.G S)
    (hF : SideBCond B part gcross s0 F) {S : Finset (Fin k)}
    (hS : S ∈ relevantB part.X part.Z) :
    B.G S ≤ gvalB part gcross F S ∧ gvalB part gcross F S < 2 * B.G S := by
  obtain ⟨hcard, hcross | hZ⟩ := mem_relevantB.mp hS
  · unfold gvalB
    rw [if_pos hcross]
    exact hgcross S hcross
  · have hnotcross : S ∉ crossSets part.X part.Z := internal_not_cross hZ
    unfold gvalB
    rw [if_neg hnotcross]
    exact hF.1 S (mem_internalSets.mpr ⟨hcard, hZ⟩)

lemma gvalB_pos (hgcross : ∀ S ∈ crossSets part.X part.Z,
      B.G S ≤ gcross S ∧ gcross S < 2 * B.G S)
    (hF : SideBCond B part gcross s0 F) {S : Finset (Fin k)}
    (hS : S ∈ relevantB part.X part.Z) :
    0 < gvalB part gcross F S :=
  lt_of_lt_of_le (B.G_pos (relevantB_subset_Sk hS))
    (gvalB_range hgcross hF hS).1

/-- For `b ∈ Z`, `q_b` is the product over relevant sets containing `b`:
a set in `𝒮_k` containing `b` is cross or internal to `Z`. -/
lemma qvalB_eq (hF : SideBCond B part gcross s0 F) {b : Fin k}
    (hb : b ∈ part.Z) :
    qvalB part gcross F b
      = ∏ S ∈ (relevantB part.X part.Z).filter (fun S => b ∈ S),
          gvalB part gcross F S := by
  unfold qvalB qOf
  congr 1
  ext S
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hS, hbS⟩
    refine ⟨?_, hbS⟩
    rw [mem_Sk] at hS
    apply mem_relevantB.mpr
    refine ⟨hS, ?_⟩
    by_cases hcross : (S ∩ part.X).Nonempty
    · left
      exact mem_crossSets.mpr ⟨hS, hcross,
        ⟨b, Finset.mem_inter.mpr ⟨hbS, hb⟩⟩⟩
    · right
      intro x hx
      by_contra hxZ
      have hxX : x ∈ part.X := by
        rcases part.mem_X_or_Z x with h | h
        · exact h
        · exact absurd h hxZ
      exact hcross ⟨x, Finset.mem_inter.mpr ⟨hx, hxX⟩⟩
  · rintro ⟨hS, hbS⟩
    exact ⟨relevantB_subset_Sk hS, hbS⟩

lemma qvalB_pos (hgcross : ∀ S ∈ crossSets part.X part.Z,
      B.G S ≤ gcross S ∧ gcross S < 2 * B.G S)
    (hF : SideBCond B part gcross s0 F) {b : Fin k} (hb : b ∈ part.Z) :
    0 < qvalB part gcross F b := by
  rw [qvalB_eq hF hb]
  apply Finset.prod_pos
  intro S hS
  exact gvalB_pos hgcross hF (Finset.mem_filter.mp hS).1

/-- `j_t ∉ Z_s` for `t < s`. -/
lemma j_not_mem_Ztail_of_lt {s t : Fin r} (h : t.val < s.val) :
    o.j (t.val + 1) ∉ Ztail o (s.val + 1) := by
  intro hmem
  obtain ⟨u, hu, huj⟩ := o.mem_Ztail_fin.mp hmem
  have : u = t := o.j_inj_fin huj
  subst this
  exact absurd hu (by simp; omega)

/-- First index of a nonempty `S ⊆ Z`: some `t` with `j_t ∈ S`, `S ⊆ Z_t`,
and no earlier `j_{t'} ∈ S`. -/
lemma exists_first_index {S : Finset (Fin k)} (hS : S ⊆ part.Z)
    (hne : S.Nonempty) :
    ∃ t : Fin r, o.j (t.val + 1) ∈ S ∧ S ⊆ Ztail o (t.val + 1) ∧
      ∀ t' : Fin r, t'.val < t.val → o.j (t'.val + 1) ∉ S := by
  classical
  set T : Finset (Fin r) := Finset.univ.filter (fun t => o.j (t.val + 1) ∈ S) with hT
  have hTne : T.Nonempty := by
    obtain ⟨b, hb⟩ := hne
    obtain ⟨t, ht, -⟩ := o.exists_j_fin (hS hb)
    exact ⟨t, by simp [hT, ht, hb]⟩
  set t := T.min' hTne with ht
  have htT : t ∈ T := T.min'_mem hTne
  have hjt : o.j (t.val + 1) ∈ S := by
    have := htT
    simp [hT] at this
    exact this
  refine ⟨t, hjt, ?_, ?_⟩
  · intro b hb
    obtain ⟨u, hu, -⟩ := o.exists_j_fin (hS hb)
    rw [o.mem_Ztail_fin]
    refine ⟨u, ?_, hu⟩
    have huT : u ∈ T := by simp [hT, hu, hb]
    have hle : t ≤ u := T.min'_le u huT
    exact hle
  · intro t' ht' hjt'
    have ht'T : t' ∈ T := by simp [hT, hjt']
    have hle : t ≤ t' := T.min'_le t' ht'T
    have hle' : t.val ≤ t'.val := hle
    omega


lemma exists_ne_of_two_le_card {S : Finset (Fin k)} (hcard : 2 ≤ S.card)
    (a : Fin k) : ∃ b ∈ S, b ≠ a := by
  by_contra hcon
  push_neg at hcon
  have hsub : S ⊆ {a} := fun b hb => Finset.mem_singleton.mpr (hcon b hb)
  have := Finset.card_le_card hsub
  simp at this
  omega

/-- `F` and `G` agree on all blocks before step `s` (the known prefix). -/
def prefixAgree (part : Partition k r) (o : OrderOf k r part.Z) (s : Fin r)
    (F G : Coord k → ℤ) : Prop :=
  ∀ t : Fin r, t.val < s.val → ∀ c ∈ blockCoords part o t, F c = G c

/-- A relevant `g_S` is known before step `s` if `S` is cross (given) or
contains an earlier `j_t`, `t < s` (then `S` lies in an earlier block). -/
lemma gvalB_eq_of_prefix {s : Fin r} (hpre : prefixAgree part o s F G)
    {S : Finset (Fin k)} (hS : S ∈ relevantB part.X part.Z)
    (hknown : S ∈ crossSets part.X part.Z ∨
      ∃ t : Fin r, t.val < s.val ∧ o.j (t.val + 1) ∈ S) :
    gvalB part gcross F S = gvalB part gcross G S := by
  rcases hknown with hcross | ⟨t, ht, hjt⟩
  · unfold gvalB
    rw [if_pos hcross, if_pos hcross]
  · by_cases hcross : S ∈ crossSets part.X part.Z
    · unfold gvalB
      rw [if_pos hcross, if_pos hcross]
    · have hZ : S ⊆ part.Z := by
        rcases (mem_relevantB.mp hS).2 with h | h
        · exact absurd h hcross
        · exact h
      obtain ⟨t₀, hjt₀, hZs₀, hmin⟩ :=
        exists_first_index hZ ⟨o.j (t.val + 1), hjt⟩
      have ht₀ : t₀.val < s.val := by
        by_contra hcon
        push_neg at hcon
        exact hmin t (by omega) hjt
      have hblock : S ∈ blockSets part o t₀ :=
        mem_blockSets.mpr ⟨(mem_relevantB.mp hS).1, hZ, hZs₀, hjt₀⟩
      have hcoord : Sum.inl S ∈ blockCoords part o t₀ := by
        unfold blockCoords
        exact Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨S, hblock, rfl⟩)
      have hagree := hpre t₀ ht₀ (Sum.inl S) hcoord
      unfold gvalB gval
      rw [if_neg hcross, if_neg hcross, hagree]

lemma aval_eq_of_prefix {s t : Fin r} (hpre : prefixAgree part o s F G)
    (ht : t.val < s.val) : aval F (o.j (t.val + 1)) = aval G (o.j (t.val + 1)) := by
  unfold aval
  apply hpre t ht
  unfold blockCoords
  exact Finset.mem_insert_self _ _

/-- `q_{j_t}` is known before step `s` for `t < s`. -/
lemma qvalB_eq_of_prefix {s t : Fin r} (hpre : prefixAgree part o s F G)
    (hF : SideBCond B part gcross s0 F) (hG : SideBCond B part gcross s0 G)
    (ht : t.val < s.val) :
    qvalB part gcross F (o.j (t.val + 1)) = qvalB part gcross G (o.j (t.val + 1)) := by
  rw [qvalB_eq hF (o.j_mem_Z_fin t), qvalB_eq hG (o.j_mem_Z_fin t)]
  apply Finset.prod_congr rfl
  intro S hS
  obtain ⟨hSrel, hjt⟩ := Finset.mem_filter.mp hS
  apply gvalB_eq_of_prefix hpre hSrel
  by_cases hcross : S ∈ crossSets part.X part.Z
  · exact Or.inl hcross
  · exact Or.inr ⟨t, ht, hjt⟩

/-- `c = q_{j_s}/f_s` is known before step `s`: a non-cross factor
`S ∋ j_s`, `S ⊄ Z_s`, contains an earlier `j_t`. -/
lemma cvalB_eq_of_prefix {s : Fin r} (hpre : prefixAgree part o s F G) :
    cvalB part o gcross F s = cvalB part o gcross G s := by
  unfold cvalB
  apply Finset.prod_congr rfl
  intro S hS
  obtain ⟨hSrel, hjs, hnsub⟩ := Finset.mem_filter.mp hS
  apply gvalB_eq_of_prefix hpre hSrel
  by_cases hcross : S ∈ crossSets part.X part.Z
  · exact Or.inl hcross
  · right
    have hZ : S ⊆ part.Z := by
      rcases (mem_relevantB.mp hSrel).2 with h | h
      · exact absurd h hcross
      · exact h
    obtain ⟨b, hbS, hbZs⟩ : ∃ b ∈ S, b ∉ Ztail o (s.val + 1) := by
      by_contra hcon
      push_neg at hcon
      exact hnsub hcon
    obtain ⟨t, ht, -⟩ := o.exists_j_fin (hZ hbS)
    refine ⟨t, ?_, ht ▸ hbS⟩
    by_contra hts
    push_neg at hts
    exact hbZs (o.mem_Ztail_fin.mpr ⟨t, hts, ht⟩)

/-- `D = ∏_{T ∈ 𝒯'_s} g_T` is known before step `s`: a non-cross
`T ∈ 𝒯'_s` contains an earlier `j_t` (its other element). -/
lemma DvalB_eq_of_prefix {s : Fin r} (hpre : prefixAgree part o s F G) :
    DvalB part o gcross F s = DvalB part o gcross G s := by
  unfold DvalB
  apply Finset.prod_congr rfl
  intro T hT
  have hTrel : T ∈ relevantB part.X part.Z := Tprime_subset_relevantB hT
  obtain ⟨hcard, hTinter⟩ := mem_Tprime.mp hT
  apply gvalB_eq_of_prefix hpre hTrel
  by_cases hcross : T ∈ crossSets part.X part.Z
  · exact Or.inl hcross
  · right
    have hZ : T ⊆ part.Z := by
      rcases (mem_relevantB.mp hTrel).2 with h | h
      · exact absurd h hcross
      · exact h
    have hjsT : o.j (s.val + 1) ∈ T := by
      have hmem : o.j (s.val + 1) ∈ T ∩ Ztail o (s.val + 1) := by rw [hTinter]; simp
      exact (Finset.mem_inter.mp hmem).1
    obtain ⟨b, hbT, hbne⟩ := exists_ne_of_two_le_card hcard (o.j (s.val + 1))
    have hbZs : b ∉ Ztail o (s.val + 1) := by
      intro hb
      have hmem : b ∈ T ∩ Ztail o (s.val + 1) := Finset.mem_inter.mpr ⟨hbT, hb⟩
      rw [hTinter] at hmem
      exact hbne (Finset.mem_singleton.mp hmem)
    obtain ⟨t, ht, -⟩ := o.exists_j_fin (hZ hbT)
    refine ⟨t, ?_, ht ▸ hbT⟩
    by_contra hts
    push_neg at hts
    exact hbZs (o.mem_Ztail_fin.mpr ⟨t, hts, ht⟩)

/-- `σ_s = s_0 - ∑_{t < s} a_{j_t}/q_{j_t}` (so `σ_s` is known before step `s`). -/
lemma sigmavalB_eq (hF : SideBCond B part gcross s0 F) (s : Fin r) :
    sigmavalB part o gcross F s
      = s0 - ∑ t ∈ Finset.univ.filter (fun t : Fin r => t.val < s.val),
          (aval F (o.j (t.val + 1)) : ℚ) / qvalB part gcross F (o.j (t.val + 1)) := by
  classical
  have hZeq : part.Z = Ztail o (s.val + 1) ∪
      (Finset.univ.filter (fun t : Fin r => t.val < s.val)).image
        (fun t : Fin r => o.j (t.val + 1)) := by
    ext b
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro hb
      obtain ⟨t, ht, -⟩ := o.exists_j_fin hb
      by_cases hts : t.val < s.val
      · exact Or.inr ⟨t, hts, ht⟩
      · exact Or.inl (o.mem_Ztail_fin.mpr ⟨t, by omega, ht⟩)
    · rintro (hb | ⟨t, -, rfl⟩)
      · exact o.Ztail_subset_fin s hb
      · exact o.j_mem_Z_fin t
  have hdisj : Disjoint (Ztail o (s.val + 1))
      ((Finset.univ.filter (fun t : Fin r => t.val < s.val)).image
        (fun t : Fin r => o.j (t.val + 1))) := by
    rw [Finset.disjoint_left]
    intro b hbZs hbim
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hbim
    rw [Finset.mem_filter] at ht
    exact j_not_mem_Ztail_of_lt ht.2 hbZs
  have hsum := hF.2.2.2.2.2
  have hsplit : (∑ b ∈ part.Z, (aval F b : ℚ) / qvalB part gcross F b)
      = sigmavalB part o gcross F s +
        ∑ t ∈ Finset.univ.filter (fun t : Fin r => t.val < s.val),
          (aval F (o.j (t.val + 1)) : ℚ) / qvalB part gcross F (o.j (t.val + 1)) := by
    rw [Finset.sum_congr hZeq (fun b _ => rfl), Finset.sum_union hdisj,
      Finset.sum_image (fun t _ t' _ htt' => o.j_inj_fin htt')]
    rfl
  have hsum' : (∑ b ∈ part.Z, (aval F b : ℚ) / qvalB part gcross F b) = s0 :=
    hsum
  rw [hsplit] at hsum'
  linarith

lemma sigmavalB_eq_of_prefix {s : Fin r} (hpre : prefixAgree part o s F G)
    (hF : SideBCond B part gcross s0 F) (hG : SideBCond B part gcross s0 G) :
    sigmavalB part o gcross F s = sigmavalB part o gcross G s := by
  rw [sigmavalB_eq hF, sigmavalB_eq hG]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.mem_filter] at ht
  rw [aval_eq_of_prefix hpre ht.2, qvalB_eq_of_prefix hpre hF hG ht.2]

/-- At the last index, `q_{j_s}` is known from the prefix: every internal
set containing `j_s` has another, earlier element. -/
lemma qvalB_eq_of_prefix_last {s : Fin r} (hs : s.val + 1 = r)
    (hpre : prefixAgree part o s F G)
    (hF : SideBCond B part gcross s0 F) (hG : SideBCond B part gcross s0 G) :
    qvalB part gcross F (o.j (s.val + 1)) = qvalB part gcross G (o.j (s.val + 1)) := by
  rw [qvalB_eq hF (o.j_mem_Z_fin s), qvalB_eq hG (o.j_mem_Z_fin s)]
  apply Finset.prod_congr rfl
  intro S hS
  obtain ⟨hSrel, hjs⟩ := Finset.mem_filter.mp hS
  apply gvalB_eq_of_prefix hpre hSrel
  by_cases hcross : S ∈ crossSets part.X part.Z
  · exact Or.inl hcross
  · right
    have hZ : S ⊆ part.Z := by
      rcases (mem_relevantB.mp hSrel).2 with h | h
      · exact absurd h hcross
      · exact h
    obtain ⟨b, hbS, hbne⟩ :=
      exists_ne_of_two_le_card (mem_relevantB.mp hSrel).1 (o.j (s.val + 1))
    obtain ⟨t, ht, -⟩ := o.exists_j_fin (hZ hbS)
    refine ⟨t, ?_, ht ▸ hbS⟩
    have hts : t ≠ s := by
      intro h
      subst h
      exact hbne ht.symm
    have : t.val < r := t.isLt
    omega

lemma Ztail_last {s : Fin r} (hs : s.val + 1 = r) : Ztail o (s.val + 1) = {o.j (s.val + 1)} := by
  ext b
  constructor
  · intro hb
    obtain ⟨t, ht, rfl⟩ := o.mem_Ztail_fin.mp hb
    have hts : t = s := by
      apply Fin.ext
      have h1 : s.val ≤ t.val := ht
      have h2 : t.val < r := t.isLt
      omega
    rw [hts]
    exact Finset.mem_singleton_self _
  · intro hb
    rw [Finset.mem_singleton] at hb
    rw [hb]
    exact o.j_mem_Ztail_fin s

lemma sigmavalB_sub (s : Fin r) :
    sigmavalB part o gcross F s
        - (aval F (o.j (s.val + 1)) : ℚ) / qvalB part gcross F (o.j (s.val + 1))
      = ∑ b ∈ Ztail o (s.val + 1) \ {o.j (s.val + 1)}, (aval F b : ℚ) / qvalB part gcross F b := by
  unfold sigmavalB
  have h : Ztail o (s.val + 1) = insert (o.j (s.val + 1)) (Ztail o (s.val + 1) \ {o.j (s.val + 1)}) :=
    (Finset.insert_sdiff_self_of_mem (o.j_mem_Ztail_fin s)).symm
  conv_lhs => rw [h]
  rw [Finset.sum_insert (by simp)]
  ring

/-- `q_{j_s} = c * f_s`. -/
lemma qvalB_eq_c_mul_f (hF : SideBCond B part gcross s0 F) (s : Fin r) :
    qvalB part gcross F (o.j (s.val + 1))
      = cvalB part o gcross F s * fvalB part o gcross F s := by
  classical
  rw [qvalB_eq hF (o.j_mem_Z_fin s)]
  have hsplit := Finset.prod_filter_mul_prod_filter_not
    ((relevantB part.X part.Z).filter (fun S => o.j (s.val + 1) ∈ S))
    (fun S => S ⊆ Ztail o (s.val + 1)) (gvalB part gcross F)
  rw [← hsplit]
  have hblock : ((relevantB part.X part.Z).filter (fun S => o.j (s.val + 1) ∈ S)).filter
        (fun S => S ⊆ Ztail o (s.val + 1)) = blockSets part o s := by
    ext S
    simp only [Finset.mem_filter]
    rw [mem_blockSets]
    constructor
    · rintro ⟨⟨hSrel, hjs⟩, hZs⟩
      have hnotcross : S ∉ crossSets part.X part.Z := by
        intro hcross
        exact cross_not_subset_Ztail hcross hZs
      have hZ : S ⊆ part.Z := by
        rcases (mem_relevantB.mp hSrel).2 with h | h
        · exact absurd h hnotcross
        · exact h
      exact ⟨(mem_relevantB.mp hSrel).1, hZ, hZs, hjs⟩
    · rintro ⟨hcard, hZ, hZs, hjs⟩
      exact ⟨⟨mem_relevantB.mpr ⟨hcard, Or.inr hZ⟩, hjs⟩, hZs⟩
  have hc : ((relevantB part.X part.Z).filter (fun S => o.j (s.val + 1) ∈ S)).filter
        (fun S => ¬ S ⊆ Ztail o (s.val + 1))
      = (relevantB part.X part.Z).filter
          (fun S => o.j (s.val + 1) ∈ S ∧ ¬ S ⊆ Ztail o (s.val + 1)) := by
    ext S
    simp only [Finset.mem_filter]
    tauto
  rw [hblock, hc]
  unfold cvalB fvalB
  rw [mul_comm]

lemma fvalB_pos (hgcross : ∀ S ∈ crossSets part.X part.Z,
      B.G S ≤ gcross S ∧ gcross S < 2 * B.G S)
    (hF : SideBCond B part gcross s0 F) (s : Fin r) :
    0 < fvalB part o gcross F s := by
  unfold fvalB
  apply Finset.prod_pos
  intro S hS
  exact gvalB_pos hgcross hF (blockSets_subset_relevantB hS)

lemma cvalB_pos (hgcross : ∀ S ∈ crossSets part.X part.Z,
      B.G S ≤ gcross S ∧ gcross S < 2 * B.G S)
    (hF : SideBCond B part gcross s0 F) (s : Fin r) :
    0 < cvalB part o gcross F s := by
  unfold cvalB
  apply Finset.prod_pos
  intro S hS
  exact gvalB_pos hgcross hF (Finset.mem_filter.mp hS).1

lemma DvalB_pos (hgcross : ∀ S ∈ crossSets part.X part.Z,
      B.G S ≤ gcross S ∧ gcross S < 2 * B.G S)
    (hF : SideBCond B part gcross s0 F) (s : Fin r) :
    0 < DvalB part o gcross F s := by
  unfold DvalB
  apply Finset.prod_pos
  intro T hT
  exact gvalB_pos hgcross hF (Tprime_subset_relevantB hT)

/-- `D ≥ C'_s`. -/
lemma Cs_le_DvalB (hgcross : ∀ S ∈ crossSets part.X part.Z,
      B.G S ≤ gcross S ∧ gcross S < 2 * B.G S)
    (hF : SideBCond B part gcross s0 F) (s : Fin r) :
    Cs B o (s.val + 1) ≤ (DvalB part o gcross F s : ℝ) := by
  unfold Cs DvalB
  rw [Nat.cast_prod]
  apply Finset.prod_le_prod₀
  · intro T _
    positivity
  · intro T hT
    exact_mod_cast (gvalB_range hgcross hF (Tprime_subset_relevantB hT)).1

/-- `f_s ≤ 2^{#block} K_s`. -/
lemma fvalB_le (hgcross : ∀ S ∈ crossSets part.X part.Z,
      B.G S ≤ gcross S ∧ gcross S < 2 * B.G S)
    (hF : SideBCond B part gcross s0 F) (s : Fin r) :
    (fvalB part o gcross F s : ℝ)
      ≤ (2 : ℝ) ^ (blockSets part o s).card * Ks B o (s.val + 1) := by
  have hnat : fvalB part o gcross F s
      ≤ 2 ^ (blockSets part o s).card
        * ∏ S ∈ blockSets part o s, B.G S := by
    unfold fvalB
    calc ∏ S ∈ blockSets part o s, gvalB part gcross F S
        ≤ ∏ S ∈ blockSets part o s, (2 * B.G S) := by
          apply Finset.prod_le_prod'
          intro S hS
          exact (gvalB_range hgcross hF (blockSets_subset_relevantB hS)).2.le
      _ = 2 ^ (blockSets part o s).card
            * ∏ S ∈ blockSets part o s, B.G S := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hKs : Ks B o (s.val + 1)
      = ((∏ S ∈ blockSets part o s, B.G S : ℕ) : ℝ) := by
    unfold Ks
    rw [← blockSets_eq_Ks_filter, Nat.cast_prod]
  rw [hKs]
  exact_mod_cast hnat

lemma blockSets_card_le (s : Fin r) :
    (blockSets part o s).card ≤ 2 ^ k := by
  calc (blockSets part o s).card
      ≤ (Finset.univ : Finset (Finset (Fin k))).card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = 2 ^ k := by simp

/-- `f_s ≤ Y^{2·2^k}` (crude, for the divisor bound). -/
lemma fvalB_le_Y (hgcross : ∀ S ∈ crossSets part.X part.Z,
      B.G S ≤ gcross S ∧ gcross S < 2 * B.G S)
    (hF : SideBCond B part gcross s0 F) (s : Fin r) :
    (fvalB part o gcross F s : ℝ) ≤ Ybox B ^ (2 * 2 ^ k) := by
  have hY2 : 2 ≤ Ybox B := B.two_le_Y
  have hY1 : (1 : ℝ) ≤ Ybox B := by linarith
  set m := (blockSets part o s).card with hm
  have hmle : m ≤ 2 ^ k := blockSets_card_le s
  have hKs : Ks B o (s.val + 1) ≤ Ybox B ^ m := by
    unfold Ks
    rw [← blockSets_eq_Ks_filter]
    calc ∏ S ∈ blockSets part o s, (B.G S : ℝ)
        ≤ ∏ _S ∈ blockSets part o s, Ybox B := by
          apply Finset.prod_le_prod₀
          · intro S _
            positivity
          · intro S hS
            obtain ⟨hcard, -, -, hjs⟩ := mem_blockSets.mp hS
            exact B.G_le_Y (mem_Sk.mpr hcard) hjs
      _ = Ybox B ^ m := by rw [Finset.prod_const]
  calc (fvalB part o gcross F s : ℝ)
      ≤ (2 : ℝ) ^ m * Ks B o (s.val + 1) := fvalB_le hgcross hF s
    _ ≤ Ybox B ^ m * Ybox B ^ m := by
        apply mul_le_mul _ hKs (Ks_pos B o (s.val + 1)).le (pow_nonneg (le_trans zero_le_one hY1) m)
        exact pow_le_pow_left₀ (by norm_num) hY2 m
    _ = Ybox B ^ (2 * m) := by rw [← pow_add]; ring_nf
    _ ≤ Ybox B ^ (2 * 2 ^ k) :=
        pow_le_pow_right₀ hY1 (by omega)


/-! ### Lemma 3.2: the congruence at step `s` and the bound for one step -/

/-- **The congruence at step `s`** (proof of Lemma 3.2).  With
`u = σ_s * c`, `D = ∏_{T ∈ 𝒯'_s} g_T`, for every prime `p ∣ D`:
`v_p(u) = 0` and `u * f_s ≡ a_{j_s}` modulo `p^{v_p(D)}` in valuation
terms.  Here `T_0` is the smallest set of `𝒞_p ∩ 𝒯'_s`. -/
lemma sideB_congruence (hgcross : ∀ S ∈ crossSets part.X part.Z,
      B.G S ≤ gcross S ∧ gcross S < 2 * B.G S)
    (hF : SideBCond B part gcross s0 F) (s : Fin r)
    {p : ℕ} (hp : p.Prime) (hpD : p ∣ DvalB part o gcross F s) :
    padicValRat p (sigmavalB part o gcross F s * (cvalB part o gcross F s : ℚ)) = 0 ∧
    ((sigmavalB part o gcross F s * (cvalB part o gcross F s : ℚ))
        * (fvalB part o gcross F s : ℚ) - (aval F (o.j (s.val + 1)) : ℚ) = 0 ∨
      ((DvalB part o gcross F s).factorization p : ℤ) ≤
        padicValRat p ((sigmavalB part o gcross F s
          * cvalB part o gcross F s) * (fvalB part o gcross F s : ℚ)
          - (aval F (o.j (s.val + 1)) : ℚ))) := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  set e : Finset (Fin k) → ℕ :=
    fun S => (gvalB part gcross F S).factorization p with hedef
  set D : ℕ := DvalB part o gcross F s with hDdef
  set fv : ℕ := fvalB part o gcross F s with hfvdef
  set cv : ℕ := cvalB part o gcross F s with hcvdef
  set q : ℕ := qvalB part gcross F (o.j (s.val + 1)) with hqdef
  set a : ℤ := aval F (o.j (s.val + 1)) with hadef
  set σ : ℚ := sigmavalB part o gcross F s with hσdef
  have hgpos : ∀ S ∈ relevantB part.X part.Z, 0 < gvalB part gcross F S :=
    fun S hS => gvalB_pos hgcross hF hS
  have hDpos : 0 < D := DvalB_pos hgcross hF s
  have hfpos : 0 < fv := fvalB_pos hgcross hF s
  have hcpos : 0 < cv := cvalB_pos hgcross hF s
  have hqpos : 0 < q := qvalB_pos hgcross hF (o.j_mem_Z_fin s)
  have ha := hF.2.2.1 (o.j (s.val + 1)) (o.j_mem_Z_fin s)
  have ha0 : a ≠ 0 := ha.1
  have hcop_aq : Nat.Coprime a.natAbs q := ha.2.2
  have hqcf : q = cv * fv := qvalB_eq_c_mul_f hF s
  -- Factorizations as sums of `e`.
  have hdelta : D.factorization p = ∑ T ∈ Tprime o (s.val + 1), e T := by
    rw [hDdef]
    unfold DvalB
    exact factorization_prod_g hgpos hp (Tprime o (s.val + 1))
      (fun T hT => Tprime_subset_relevantB hT)
  have hlam : q.factorization p
      = ∑ S ∈ (relevantB part.X part.Z).filter (fun S => o.j (s.val + 1) ∈ S), e S := by
    rw [hqdef, qvalB_eq hF (o.j_mem_Z_fin s)]
    exact factorization_prod_g hgpos hp _
      (fun S hS => (Finset.mem_filter.mp hS).1)
  have hdelta_pos : 0 < D.factorization p :=
    hp.factorization_pos_of_dvd hDpos.ne' hpD
  -- `T_0`: smallest set of `𝒞_p ∩ 𝒯'_s`.
  have hexT : ∃ T ∈ Tprime o (s.val + 1), p ∣ gvalB part gcross F T := by
    by_contra hcon
    push_neg at hcon
    rw [hdelta] at hdelta_pos
    have : ∑ T ∈ Tprime o (s.val + 1), e T = 0 := by
      apply Finset.sum_eq_zero
      intro T hT
      exact Nat.factorization_eq_zero_of_not_dvd (hcon T hT)
    omega
  obtain ⟨T₀, hT₀mem, hT₀min⟩ := Finset.exists_min_image
    ((Tprime o (s.val + 1)).filter (fun T => p ∣ gvalB part gcross F T))
    Finset.card (by
      obtain ⟨T, hT, hpT⟩ := hexT
      exact ⟨T, Finset.mem_filter.mpr ⟨hT, hpT⟩⟩)
  obtain ⟨hT₀, hpT₀⟩ := Finset.mem_filter.mp hT₀mem
  have hT₀rel : T₀ ∈ relevantB part.X part.Z :=
    Tprime_subset_relevantB hT₀
  obtain ⟨hT₀card, hT₀inter⟩ := mem_Tprime.mp hT₀
  have hjsT₀ : o.j (s.val + 1) ∈ T₀ := by
    have hmem : o.j (s.val + 1) ∈ T₀ ∩ Ztail o (s.val + 1) := by rw [hT₀inter]; simp
    exact (Finset.mem_inter.mp hmem).1
  have hchain : ∀ S ∈ relevantB part.X part.Z, p ∣ gvalB part gcross F S →
      S ⊆ T₀ ∨ T₀ ⊆ S :=
    fun S hS hpS => chain_of_dvd_g hF.2.2.2.2.1 hp hS hT₀rel hpS hpT₀
  -- A relevant `S ∋ j_s` with `p ∣ g_S` contains `T_0`.
  have hT₀sub : ∀ S ∈ relevantB part.X part.Z, o.j (s.val + 1) ∈ S →
      p ∣ gvalB part gcross F S → T₀ ⊆ S := by
    intro S hS hjs hpS
    rcases hchain S hS hpS with hsub | hsub
    · have hSinter : S ∩ Ztail o (s.val + 1) = {o.j (s.val + 1)} := by
        apply Finset.Subset.antisymm
        · intro b hb
          obtain ⟨hbS, hbZs⟩ := Finset.mem_inter.mp hb
          have hbT₀ : b ∈ T₀ ∩ Ztail o (s.val + 1) :=
            Finset.mem_inter.mpr ⟨hsub hbS, hbZs⟩
          rw [hT₀inter] at hbT₀
          exact hbT₀
        · intro b hb
          rw [Finset.mem_singleton] at hb
          rw [hb]
          exact Finset.mem_inter.mpr ⟨hjs, o.j_mem_Ztail_fin s⟩
      have hSTprime : S ∈ Tprime o (s.val + 1) :=
        mem_Tprime.mpr ⟨(mem_relevantB.mp hS).1, hSinter⟩
      have hcardle : T₀.card ≤ S.card :=
        hT₀min S (Finset.mem_filter.mpr ⟨hSTprime, hpS⟩)
      have heq : S = T₀ := Finset.eq_of_subset_of_card_le hsub hcardle
      rw [heq]
    · exact hsub
  -- `p ∤ f_s`.
  have hf_fact : fv.factorization p = 0 := by
    rw [hfvdef]
    unfold fvalB
    rw [factorization_prod_g hgpos hp _
      (fun S hS => blockSets_subset_relevantB hS)]
    apply Finset.sum_eq_zero
    intro S hS
    obtain ⟨hcard, hZ, hZs, hjs⟩ := mem_blockSets.mp hS
    by_contra he
    have hpS : p ∣ gvalB part gcross F S :=
      Nat.dvd_of_factorization_pos he
    have hT₀S : T₀ ⊆ S :=
      hT₀sub S (blockSets_subset_relevantB hS) hjs hpS
    have hT₀Zs : T₀ ⊆ Ztail o (s.val + 1) := fun b hb => hZs (hT₀S hb)
    have hT₀eq : T₀ = {o.j (s.val + 1)} := by
      have h := hT₀inter
      rw [Finset.inter_eq_left.mpr hT₀Zs] at h
      exact h
    rw [hT₀eq] at hT₀card
    simp at hT₀card
  -- `δ ≤ λ`.
  have hTprime_sub : Tprime o (s.val + 1) ⊆
      (relevantB part.X part.Z).filter (fun S => o.j (s.val + 1) ∈ S) := by
    intro T hT
    obtain ⟨hcard, hTinter⟩ := mem_Tprime.mp hT
    apply Finset.mem_filter.mpr
    refine ⟨Tprime_subset_relevantB hT, ?_⟩
    have hmem : o.j (s.val + 1) ∈ T ∩ Ztail o (s.val + 1) := by rw [hTinter]; simp
    exact (Finset.mem_inter.mp hmem).1
  have hdelta_le_lam : D.factorization p ≤ q.factorization p := by
    rw [hdelta, hlam]
    exact Finset.sum_le_sum_of_subset_of_nonneg hTprime_sub
      (fun S _ _ => Nat.zero_le _)
  have hpq : p ∣ q :=
    Nat.dvd_of_factorization_pos (by omega : q.factorization p ≠ 0)
  -- `a` and `f_s` are prime to `p`.
  have hpa : ¬ (p : ℤ) ∣ a := by
    intro hpd
    have hpd' : p ∣ a.natAbs := by
      have h := Int.natAbs_dvd_natAbs.mpr hpd
      simpa using h
    have hgcd : p ∣ Nat.gcd a.natAbs q := Nat.dvd_gcd hpd' hpq
    rw [hcop_aq] at hgcd
    exact hp.not_dvd_one hgcd
  have hval_a : padicValRat p (a : ℚ) = 0 := by
    rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hpa]
    simp
  have hpf : ¬ p ∣ fv := by
    intro hpd
    have := hp.factorization_pos_of_dvd hfpos.ne' hpd
    omega
  have hval_f : padicValRat p (fv : ℚ) = 0 := by
    rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hpf]
    simp
  -- For `b ∈ Z_s`, `b ≠ j_s`: `v_p(q_b) ≤ λ - δ`.
  have hfact_b : ∀ b ∈ Ztail o (s.val + 1), b ≠ o.j (s.val + 1) →
      (qvalB part gcross F b).factorization p
        ≤ q.factorization p - D.factorization p := by
    intro b hbZs hbne
    have hfact : (qvalB part gcross F b).factorization p
        = ∑ S ∈ (relevantB part.X part.Z).filter (fun S => b ∈ S), e S := by
      rw [qvalB_eq hF (o.Ztail_subset_fin s hbZs)]
      exact factorization_prod_g hgpos hp _
        (fun S hS => (Finset.mem_filter.mp hS).1)
    have hsdiff : (∑ S ∈ ((relevantB part.X part.Z).filter
            (fun S => o.j (s.val + 1) ∈ S)) \ Tprime o (s.val + 1), e S)
        = q.factorization p - D.factorization p := by
      have h := Finset.sum_sdiff (f := e) hTprime_sub
      rw [← hdelta, ← hlam] at h
      omega
    rw [hfact, ← hsdiff]
    have hsum_eq : (∑ S ∈ (relevantB part.X part.Z).filter (fun S => b ∈ S),
          e S)
        = ∑ S ∈ ((relevantB part.X part.Z).filter (fun S => b ∈ S)).filter
            (fun S => e S ≠ 0), e S :=
      (Finset.sum_filter_of_ne (fun S _ he => he)).symm
    rw [hsum_eq]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun S _ _ => Nat.zero_le _)
    intro S hS
    obtain ⟨hmem, heS⟩ := Finset.mem_filter.mp hS
    obtain ⟨hSrel, hbS⟩ := Finset.mem_filter.mp hmem
    have hpS : p ∣ gvalB part gcross F S := Nat.dvd_of_factorization_pos heS
    -- `S ⊄ T_0` (else `b ∈ T_0 ∩ Z_s = {j_s}`), so `T_0 ⊆ S`, `j_s ∈ S`,
    -- and `S ∉ 𝒯'_s` (as `b, j_s ∈ S ∩ Z_s`).
    have hnsub : ¬ S ⊆ T₀ := by
      intro hsub
      have hmem : b ∈ T₀ ∩ Ztail o (s.val + 1) :=
        Finset.mem_inter.mpr ⟨hsub hbS, hbZs⟩
      rw [hT₀inter] at hmem
      exact hbne (Finset.mem_singleton.mp hmem)
    have hT₀S : T₀ ⊆ S := by
      rcases hchain S hSrel hpS with h | h
      · exact absurd h hnsub
      · exact h
    have hjsS : o.j (s.val + 1) ∈ S := hT₀S hjsT₀
    have hSnotT : S ∉ Tprime o (s.val + 1) := by
      intro hST
      obtain ⟨-, hSinter⟩ := mem_Tprime.mp hST
      have hmem : b ∈ S ∩ Ztail o (s.val + 1) := Finset.mem_inter.mpr ⟨hbS, hbZs⟩
      rw [hSinter] at hmem
      exact hbne (Finset.mem_singleton.mp hmem)
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨hSrel, hjsS⟩, hSnotT⟩
  -- The key identity `u * f_s - a = q * (σ_s - a / q)`.
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hqpos.ne'
  have hf0 : (fv : ℚ) ≠ 0 := by exact_mod_cast hfpos.ne'
  have ha0' : (a : ℚ) ≠ 0 := by exact_mod_cast ha0
  have hcf : (cv : ℚ) * (fv : ℚ) = (q : ℚ) := by
    have h : ((cv * fv : ℕ) : ℚ) = (q : ℚ) := by rw [← hqcf]
    push_cast at h
    exact h
  have hident : (σ * (cv : ℚ)) * (fv : ℚ) - (a : ℚ)
      = (q : ℚ) * (σ - (a : ℚ) / q) := by
    calc (σ * (cv : ℚ)) * (fv : ℚ) - (a : ℚ)
        = σ * ((cv : ℚ) * (fv : ℚ)) - (a : ℚ) := by ring
      _ = σ * (q : ℚ) - (a : ℚ) := by rw [hcf]
      _ = (q : ℚ) * (σ - (a : ℚ) / q) := by field_simp
  have hσ' : σ - (a : ℚ) / q
      = ∑ b ∈ Ztail o (s.val + 1) \ {o.j (s.val + 1)}, (aval F b : ℚ) / qvalB part gcross F b :=
    sigmavalB_sub s
  -- Valuation of the congruence expression.
  have hcong_or : (σ * (cv : ℚ)) * (fv : ℚ) - (a : ℚ) = 0 ∨
      (D.factorization p : ℤ) ≤
        padicValRat p ((σ * (cv : ℚ)) * (fv : ℚ) - (a : ℚ)) := by
    by_cases hσ'0 : σ - (a : ℚ) / q = 0
    · left
      rw [hident, hσ'0, mul_zero]
    · right
      have hval_q : padicValRat p (q : ℚ) = (q.factorization p : ℤ) := by
        rw [padicValRat.of_nat, Nat.multiplicity_eq_factorization hp]
      have hval_σ' : -(((q.factorization p - D.factorization p : ℕ) : ℤ))
          ≤ padicValRat p (σ - (a : ℚ) / q) := by
        rw [hσ']
        apply padicValRat_sum_ge hp _ _
          (Int.natCast_nonneg _)
        · intro b hb
          obtain ⟨hbZs, hbne⟩ := Finset.mem_sdiff.mp hb
          rw [Finset.mem_singleton] at hbne
          rcases term_eq_zero_or_val_ge hp
              (qvalB_pos hgcross hF (o.Ztail_subset_fin s hbZs)) with h | h
          · exact Or.inl h
          · right
            have hle := hfact_b b hbZs hbne
            have hcast : ((qvalB part gcross F b).factorization p : ℤ)
                ≤ ((q.factorization p - D.factorization p : ℕ) : ℤ) := by
              exact_mod_cast hle
            omega
        · rw [← hσ']
          exact hσ'0
      rw [hident, padicValRat.mul hq0 hσ'0, hval_q]
      have hcast : ((q.factorization p - D.factorization p : ℕ) : ℤ)
          = (q.factorization p : ℤ) - (D.factorization p : ℤ) :=
        Nat.cast_sub hdelta_le_lam
      omega
  -- `v_p(u) = 0`.
  have hval_u : padicValRat p (σ * (cv : ℚ)) = 0 := by
    by_cases hzero : (σ * (cv : ℚ)) * (fv : ℚ) - (a : ℚ) = 0
    · have hu_eq : σ * (cv : ℚ) = (a : ℚ) / fv := by
        rw [eq_div_iff hf0]
        have h : (σ * (cv : ℚ)) * (fv : ℚ) = (a : ℚ) := by
          have := hzero
          rwa [sub_eq_zero] at this
        exact h
      rw [hu_eq, padicValRat.div ha0' hf0, hval_a, hval_f, sub_zero]
    · have hval_ge : (1 : ℤ) ≤
          padicValRat p ((σ * (cv : ℚ)) * (fv : ℚ) - (a : ℚ)) := by
        rcases hcong_or with h | h
        · exact absurd h hzero
        · have : (1 : ℤ) ≤ (D.factorization p : ℤ) := by
            exact_mod_cast hdelta_pos
          omega
      have hne : (σ * (cv : ℚ)) * (fv : ℚ) ≠ 0 := by
        intro h0
        rw [h0, zero_sub, padicValRat.neg, hval_a] at hval_ge
        omega
      have hval_uf : padicValRat p ((σ * (cv : ℚ)) * (fv : ℚ)) = 0 := by
        have hsum : ((σ * (cv : ℚ)) * (fv : ℚ) - (a : ℚ)) + (a : ℚ)
            = (σ * (cv : ℚ)) * (fv : ℚ) := by ring
        have h := padicValRat.add_eq_min (p := p)
          (by rw [hsum]; exact hne) hzero ha0'
          (by rw [hval_a]; omega)
        rw [hsum, hval_a, min_eq_right (by omega)] at h
        exact h
      have hu0 : σ * (cv : ℚ) ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hne
        exact hne rfl
      rw [padicValRat.mul hu0 hf0, hval_f, add_zero] at hval_uf
      exact hval_uf
  exact ⟨hval_u, hcong_or⟩


lemma gvalB_eq_gval_internal {S : Finset (Fin k)} (hS : S ⊆ part.Z) :
    gvalB part gcross F S = gval F S := by
  unfold gvalB
  rw [if_neg (internal_not_cross hS)]

/-- For internal `S`, the coordinate `F (inl S)` is `g_S` itself (it is positive, so `toNat`
loses nothing). -/
lemma coord_inl_eq_gval (hF : SideBCond B part gcross s0 F)
    {S : Finset (Fin k)} (hS : S ∈ internalSets part.Z) :
    F (Sum.inl S) = (gval F S : ℤ) := by
  obtain ⟨h1, -⟩ := hF.1 S hS
  have hG : 0 < B.G S :=
    B.G_pos (mem_Sk.mpr (mem_internalSets.mp hS).1)
  unfold gval
  rw [Int.toNat_of_nonneg]
  by_contra hneg
  push_neg at hneg
  have hto : (F (Sum.inl S)).toNat = 0 := Int.toNat_of_nonpos hneg.le
  rw [show gval F S = (F (Sum.inl S)).toNat from rfl, hto] at h1
  omega

end SideB

/-- Bound for one block given the prefix (proof of Lemma 3.2): at a step `s ≤ r - 1` of the
paper (here `s.val + 1 < r`) the pairs `(a_{j_s}, f_s)` lie in the congruence subgroup of
index `D ≥ C'_s` and `f_s` splits in `≪ Y^{ε/r}` ways; at the last step
`a_{j_r}` is determined. -/
lemma sideB_block_bound {ε : ℝ} {Cdiv Cpair : ℝ}
    (hCdiv1 : 1 ≤ Cdiv) (hCpair2 : 2 ≤ Cpair)
    (hCpair8 : 8 * (2 : ℝ) ^ (2 ^ (2 * r)) ≤ Cpair)
    (hdiv : ∀ (Y : ℝ) (z : ℕ), 2 ≤ Y → 1 ≤ z →
      (z : ℝ) ≤ Y ^ (2 * 2 ^ (2 * r)) →
      ((z.divisors.card : ℝ)) ^ (2 ^ (2 * r)) ≤ Cdiv * Y ^ (ε / r))
    (B : Box (2 * r)) (part : Partition (2 * r) r)
    (o : OrderOf (2 * r) r part.Z) (gcross : Finset (Fin (2 * r)) → ℕ)
    (hgcross : ∀ S ∈ crossSets part.X part.Z,
      B.G S ≤ gcross S ∧ gcross S < 2 * B.G S) (s0 : ℚ)
    (s : Fin r) (f₀ : Coord (2 * r) → ℤ)
    (hf₀mem : f₀ ∈ sideBFamilies B part gcross s0) :
    ((sideBFamilies B part gcross s0 |>.filter
        (fun g => ∀ i' : Fin r, i'.val < s.val →
          ∀ c ∈ blockCoords part o i', g c = f₀ c)).image
      (fun g c => if c ∈ blockCoords part o s then g c else 0)).card ≤
      if s.val + 1 < r then
        Cdiv * Cpair * Ybox B ^ (ε / r)
          * (1 + B.n (o.j (s.val + 1)) * Ks B o (s.val + 1) / Cs B o (s.val + 1))
      else 1 := by
  classical
  have hY2 : 2 ≤ Ybox B := B.two_le_Y
  have hY1 : (1 : ℝ) ≤ Ybox B := by linarith
  have hterm_nonneg :
      0 ≤ 1 + B.n (o.j (s.val + 1)) * Ks B o (s.val + 1) / Cs B o (s.val + 1) := by
    have hn : 0 ≤ B.n (o.j (s.val + 1)) := le_trans zero_le_one (B.hn _)
    have hdiv' : 0 ≤ B.n (o.j (s.val + 1)) * Ks B o (s.val + 1) / Cs B o (s.val + 1) :=
      div_nonneg (mul_nonneg hn (Ks_pos B o (s.val + 1)).le)
        (Cs_pos B o (s.val + 1)).le
    linarith
  set bounds : Fin r → ℝ := fun s =>
    if s.val + 1 < r then
      Cdiv * Cpair * Ybox B ^ (ε / r)
        * (1 + B.n (o.j (s.val + 1)) * Ks B o (s.val + 1) / Cs B o (s.val + 1))
    else 1 with hboundsdef
  have bounds_apply : ∀ s : Fin r, bounds s =
      if s.val + 1 < r then
        Cdiv * Cpair * Ybox B ^ (ε / r)
          * (1 + B.n (o.j (s.val + 1)) * Ks B o (s.val + 1) / Cs B o (s.val + 1))
      else 1 := fun s => rfl
  show _ ≤ bounds s
  have hf₀ : SideBCond B part gcross s0 f₀ :=
    mem_sideBFamilies.mp hf₀mem
  set ℱ : Finset (Coord (2 * r) → ℤ) :=
    (sideBFamilies B part gcross s0).filter
      (fun g => ∀ i' : Fin r, i'.val < s.val →
        ∀ c ∈ blockCoords part o i', g c = f₀ c) with hℱdef
  set ℐ : Finset (Coord (2 * r) → ℤ) :=
    ℱ.image (fun g c => if c ∈ blockCoords part o s then g c else 0) with hℐdef
  have hpre_of_mem : ∀ g ∈ ℱ, prefixAgree part o s g f₀ :=
    fun g hg => (Finset.mem_filter.mp hg).2
  have hcond_of_mem : ∀ g ∈ ℱ, SideBCond B part gcross s0 g :=
    fun g hg => mem_sideBFamilies.mp (Finset.mem_filter.mp hg).1
  have hinr_coord : Sum.inr (o.j (s.val + 1)) ∈ blockCoords part o s := by
    unfold blockCoords
    exact Finset.mem_insert_self _ _
  have hinl_coord : ∀ S ∈ blockSets part o s, Sum.inl S ∈ blockCoords part o s := by
    intro S hS
    unfold blockCoords
    exact Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨S, hS, rfl⟩)
  by_cases hs : s.val + 1 < r
  · -- Main step, paper index `s ≤ r - 1` (`s.val + 1 < r`): count pairs `(a_{j_s}, f_s)` and splittings.
    set pairMap : (Coord (2 * r) → ℤ) → ℤ × ℤ := fun h =>
      (h (Sum.inr (o.j (s.val + 1))),
        ((∏ S ∈ blockSets part o s, (h (Sum.inl S)).toNat : ℕ) : ℤ))
      with hpairdef
    have hpair_eq : ∀ g ∈ ℱ,
        pairMap (fun c => if c ∈ blockCoords part o s then g c else 0)
          = (aval g (o.j (s.val + 1)), (fvalB part o gcross g s : ℤ)) := by
      intro g _
      apply Prod.ext
      · show (if Sum.inr (o.j (s.val + 1)) ∈ blockCoords part o s then g (Sum.inr (o.j (s.val + 1)))
            else 0) = aval g (o.j (s.val + 1))
        rw [if_pos hinr_coord]
        rfl
      · show ((∏ S ∈ blockSets part o s,
            ((if Sum.inl S ∈ blockCoords part o s then g (Sum.inl S) else 0).toNat)
            : ℕ) : ℤ) = (fvalB part o gcross g s : ℤ)
        congr 1
        unfold fvalB
        apply Finset.prod_congr rfl
        intro S hS
        rw [if_pos (hinl_coord S hS)]
        obtain ⟨-, hZ, -, -⟩ := mem_blockSets.mp hS
        rw [gvalB_eq_gval_internal hZ]
        rfl
    set u0 : ℚ := sigmavalB part o gcross f₀ s
      * (cvalB part o gcross f₀ s : ℚ) with hu0def
    set D0 : ℕ := DvalB part o gcross f₀ s with hD0def
    have hD0pos : 0 < D0 := DvalB_pos hgcross hf₀ s
    -- Number of pairs `(a_{j_s}, f_s)`.
    have hpairs : ((ℐ.image pairMap).card : ℝ)
        ≤ Cpair * (1 + B.n (o.j (s.val + 1)) * Ks B o (s.val + 1) / Cs B o (s.val + 1)) := by
      have hprops : ∀ z ∈ ℐ.image pairMap,
          (D0 : ℤ) ∣ (u0.den : ℤ) * z.1 - u0.num * z.2 ∧
          |(z.1 : ℝ)| ≤ B.n (o.j (s.val + 1)) ∧
          |(z.2 : ℝ)| ≤ (2 : ℝ) ^ (2 ^ (2 * r)) * Ks B o (s.val + 1) ∧
          Nat.Coprime z.1.natAbs z.2.natAbs := by
        intro z hz
        obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hh
        rw [hpair_eq g hg]
        have hgcond := hcond_of_mem g hg
        have hpre := hpre_of_mem g hg
        have ha := hgcond.2.2.1 (o.j (s.val + 1)) (o.j_mem_Z_fin s)
        have hu_eq : sigmavalB part o gcross g s
              * (cvalB part o gcross g s : ℚ) = u0 := by
          rw [sigmavalB_eq_of_prefix hpre hgcond hf₀,
            cvalB_eq_of_prefix hpre]
        have hD_eq : DvalB part o gcross g s = D0 :=
          DvalB_eq_of_prefix hpre
        refine ⟨?_, ha.2.1, ?_, ?_⟩
        · -- Congruence, from `sideB_congruence` for `g` and known `u, D`.
          apply dvd_of_padic_congruences (u := u0) (a := aval g (o.j (s.val + 1)))
            (f := (fvalB part o gcross g s : ℤ)) (D := D0) hD0pos
          · intro p hp hpD
            have hpDg : p ∣ DvalB part o gcross g s := by
              rw [hD_eq]; exact hpD
            have h := (sideB_congruence hgcross hgcond s hp hpDg).1
            rwa [hu_eq] at h
          · intro p hp hpD
            have hpDg : p ∣ DvalB part o gcross g s := by
              rw [hD_eq]; exact hpD
            have h := (sideB_congruence hgcross hgcond s hp hpDg).2
            rw [hu_eq, hD_eq] at h
            exact h
        · -- `|f_s| ≤ 2^{2^{2r}} K_s`.
          rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤
            ((fvalB part o gcross g s : ℤ) : ℝ))]
          push_cast
          calc (fvalB part o gcross g s : ℝ)
              ≤ (2 : ℝ) ^ (blockSets part o s).card * Ks B o (s.val + 1) :=
                fvalB_le hgcross hgcond s
            _ ≤ (2 : ℝ) ^ (2 ^ (2 * r)) * Ks B o (s.val + 1) :=
                mul_le_mul_of_nonneg_right
                  (pow_le_pow_right₀ (by norm_num) (blockSets_card_le s))
                  (Ks_pos B o (s.val + 1)).le
        · -- Primitivity: `f_s ∣ q_{j_s}` and `(a_{j_s}, q_{j_s}) = 1`.
          simp only [Int.natAbs_cast]
          have hdvd : fvalB part o gcross g s
              ∣ qvalB part gcross g (o.j (s.val + 1)) :=
            ⟨cvalB part o gcross g s, by
              rw [qvalB_eq_c_mul_f hgcond s]; ring⟩
          exact Nat.Coprime.coprime_dvd_right hdvd ha.2.2
      have hcong := card_cong_points_le (α := u0.num)
        (β := (u0.den : ℤ)) (D := D0) hD0pos
        (by simpa using u0.reduced)
        (U := B.n (o.j (s.val + 1)))
        (V := (2 : ℝ) ^ (2 ^ (2 * r)) * Ks B o (s.val + 1))
        (lt_of_lt_of_le one_pos (B.hn _))
        (mul_pos (by positivity)
          (by exact_mod_cast Ks_pos B o (s.val + 1)))
        (s := ℐ.image pairMap) hprops
      have hx_nonneg : 0 ≤ B.n (o.j (s.val + 1)) * Ks B o (s.val + 1) / Cs B o (s.val + 1) := by
        have h := hterm_nonneg
        have hn : 0 ≤ B.n (o.j (s.val + 1)) := le_trans zero_le_one (B.hn _)
        have hdiv' : 0 ≤ B.n (o.j (s.val + 1)) * Ks B o (s.val + 1) / Cs B o (s.val + 1) :=
          div_nonneg (mul_nonneg hn (Ks_pos B o (s.val + 1)).le)
            (Cs_pos B o (s.val + 1)).le
        exact hdiv'
      have hD0ge : Cs B o (s.val + 1) ≤ D0 := Cs_le_DvalB hgcross hf₀ s
      have hCs_pos : (0 : ℝ) < Cs B o (s.val + 1) := by
        exact_mod_cast Cs_pos B o (s.val + 1)
      calc ((ℐ.image pairMap).card : ℝ)
          ≤ 2 + 8 * B.n (o.j (s.val + 1))
              * ((2 : ℝ) ^ (2 ^ (2 * r)) * Ks B o (s.val + 1)) / D0 := hcong
        _ ≤ 2 + (8 * (2 : ℝ) ^ (2 ^ (2 * r)))
              * (B.n (o.j (s.val + 1)) * Ks B o (s.val + 1) / Cs B o (s.val + 1)) := by
            apply add_le_add le_rfl
            have heq1 : 8 * B.n (o.j (s.val + 1))
                  * ((2 : ℝ) ^ (2 ^ (2 * r)) * Ks B o (s.val + 1)) / D0
                = ((8 * (2 : ℝ) ^ (2 ^ (2 * r)))
                    * (B.n (o.j (s.val + 1)) * Ks B o (s.val + 1))) / D0 := by ring
            have heq2 : (8 * (2 : ℝ) ^ (2 ^ (2 * r)))
                  * (B.n (o.j (s.val + 1)) * Ks B o (s.val + 1) / Cs B o (s.val + 1))
                = ((8 * (2 : ℝ) ^ (2 ^ (2 * r)))
                    * (B.n (o.j (s.val + 1)) * Ks B o (s.val + 1))) / Cs B o (s.val + 1) := by
              ring
            rw [heq1, heq2]
            apply div_le_div_of_nonneg_left _ hCs_pos hD0ge
            have hn : 0 ≤ B.n (o.j (s.val + 1)) := le_trans zero_le_one (B.hn _)
            exact mul_nonneg (by positivity)
              (mul_nonneg hn (Ks_pos B o (s.val + 1)).le)
        _ ≤ Cpair * (1 + B.n (o.j (s.val + 1)) * Ks B o (s.val + 1) / Cs B o (s.val + 1)) := by
            have hmul := mul_le_mul_of_nonneg_right hCpair8 hx_nonneg
            nlinarith
    -- Each pair splits into `g_S` in `≪ Y^{ε/r}` ways.
    have hfiber : ∀ z ∈ ℐ.image pairMap,
        ((ℐ.filter (fun h => pairMap h = z)).card : ℝ)
          ≤ Cdiv * Ybox B ^ (ε / r) := by
      intro z hz
      obtain ⟨h0, hh0, hz0⟩ := Finset.mem_image.mp hz
      obtain ⟨g0, hg0, rfl⟩ := Finset.mem_image.mp hh0
      rw [hpair_eq g0 hg0] at hz0
      set f0pair : ℕ := fvalB part o gcross g0 s with hf0def
      have hz2 : z.2 = (f0pair : ℤ) := by rw [← hz0]
      set ℋ : Finset (Coord (2 * r) → ℤ) :=
        ℐ.filter (fun h => pairMap h = z) with hℋdef
      set tup : (Coord (2 * r) → ℤ) →
          ({S // S ∈ blockSets part o s} → ℕ) :=
        fun h S => (h (Sum.inl S.1)).toNat with htupdef
      have hℋcard : ℋ.card ≤ (ℋ.image tup).card := by
        apply Finset.card_le_card_of_injOn tup
          (fun h hh => Finset.mem_image_of_mem tup hh)
        intro h hh h' hh' htup
        obtain ⟨hhℐ, hpairh⟩ := Finset.mem_filter.mp hh
        obtain ⟨hh'ℐ, hpairh'⟩ := Finset.mem_filter.mp hh'
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hhℐ
        obtain ⟨g', hg', rfl⟩ := Finset.mem_image.mp hh'ℐ
        funext c
        by_cases hc : c ∈ blockCoords part o s
        · rw [if_pos hc, if_pos hc]
          cases c with
          | inl S =>
              have hS : S ∈ blockSets part o s := by
                have hcmem := hc
                simp only [blockCoords, Finset.mem_insert,
                  Finset.mem_image] at hcmem
                rcases hcmem with h | ⟨T, hT, hTeq⟩
                · cases h
                · have hST : S = T := (Sum.inl.inj hTeq).symm
                  rw [hST]; exact hT
              have htupS := congrFun htup ⟨S, hS⟩
              simp only [htupdef] at htupS
              rw [if_pos hc, if_pos hc] at htupS
              obtain ⟨hcard, hZ, -, -⟩ := mem_blockSets.mp hS
              have hcoord_g := coord_inl_eq_gval (hcond_of_mem g hg)
                (mem_internalSets.mpr ⟨hcard, hZ⟩)
              have hcoord_g' := coord_inl_eq_gval (hcond_of_mem g' hg')
                (mem_internalSets.mpr ⟨hcard, hZ⟩)
              rw [hcoord_g, hcoord_g']
              congr 1
          | inr b =>
              have hb : b = o.j (s.val + 1) := by
                have hcmem := hc
                simp only [blockCoords, Finset.mem_insert,
                  Finset.mem_image] at hcmem
                rcases hcmem with h | ⟨T, -, hTeq⟩
                · exact Sum.inr.inj h
                · cases hTeq
              subst hb
              have h1 := hpairh
              rw [hpair_eq g hg] at h1
              have h1' := hpairh'
              rw [hpair_eq g' hg'] at h1'
              have heq : aval g (o.j (s.val + 1)) = aval g' (o.j (s.val + 1)) := by
                have e1 := congrArg Prod.fst h1
                have e2 := congrArg Prod.fst h1'
                simpa using e1.trans e2.symm
              exact heq
        · rw [if_neg hc, if_neg hc]
      have himage_card : (ℋ.image tup).card
          ≤ f0pair.divisors.card ^ (2 ^ (2 * r)) := by
        refine le_trans (card_le_divisor_pow_of_prod_eq (h := f0pair) ?_) ?_
        · intro tuple htuple
          obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp htuple
          obtain ⟨hhℐ, hpairh⟩ := Finset.mem_filter.mp hh
          obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hhℐ
          have hgcond := hcond_of_mem g hg
          constructor
          · intro i
            obtain ⟨S, hS⟩ := i
            show 1 ≤ tup (fun c => if c ∈ blockCoords part o s then g c else 0) ⟨S, hS⟩
            simp only [htupdef]
            rw [if_pos (hinl_coord S hS)]
            obtain ⟨hcard, hZ, -, -⟩ := mem_blockSets.mp hS
            have hrange := gvalB_range hgcross hgcond
              (blockSets_subset_relevantB hS)
            rw [gvalB_eq_gval_internal hZ] at hrange
            have hG : 1 ≤ B.G S :=
              B.one_le_G (mem_Sk.mpr hcard)
            show 1 ≤ (g (Sum.inl S)).toNat
            have : (g (Sum.inl S)).toNat = gval g S := rfl
            omega
          · have hprod : ∏ i : {S // S ∈ blockSets part o s},
                  tup (fun c => if c ∈ blockCoords part o s then g c else 0) i
                = fvalB part o gcross g s := by
              calc ∏ i : {S // S ∈ blockSets part o s},
                    tup (fun c => if c ∈ blockCoords part o s then g c else 0) i
                  = ∏ i ∈ (blockSets part o s).attach,
                      ((fun c => if c ∈ blockCoords part o s then g c else 0)
                        (Sum.inl i.1)).toNat :=
                    Finset.prod_congr (Finset.univ_eq_attach (blockSets part o s))
                      (fun i _ => rfl)
                _ = ∏ S ∈ blockSets part o s,
                      ((fun c => if c ∈ blockCoords part o s then g c else 0)
                        (Sum.inl S)).toNat :=
                    Finset.prod_attach (blockSets part o s)
                      (fun S => ((fun c => if c ∈ blockCoords part o s then g c else 0)
                        (Sum.inl S)).toNat)
                _ = fvalB part o gcross g s := by
                    unfold fvalB
                    apply Finset.prod_congr rfl
                    intro S hS
                    show (if Sum.inl S ∈ blockCoords part o s
                        then g (Sum.inl S) else 0).toNat
                      = gvalB part gcross g S
                    rw [if_pos (hinl_coord S hS)]
                    obtain ⟨-, hZ, -, -⟩ := mem_blockSets.mp hS
                    rw [gvalB_eq_gval_internal hZ]
                    rfl
            rw [hprod]
            have h1 := hpairh
            rw [hpair_eq g hg] at h1
            have h2 := congrArg Prod.snd h1
            rw [hz2] at h2
            exact Int.ofNat.inj h2
        · have htau1 : 1 ≤ f0pair.divisors.card := by
            rw [Nat.one_le_iff_ne_zero]
            intro h0
            have hmem : 1 ∈ f0pair.divisors :=
              Nat.one_mem_divisors.mpr
                (fvalB_pos hgcross (hcond_of_mem g0 hg0) s).ne'
            rw [Finset.card_eq_zero] at h0
            rw [h0] at hmem
            simp at hmem
          have hcard_eq : Fintype.card {S // S ∈ blockSets part o s}
              = (blockSets part o s).card := Fintype.card_coe _
          rw [hcard_eq]
          exact pow_le_pow_right₀ htau1 (blockSets_card_le s)
      calc (ℋ.card : ℝ)
          ≤ ((f0pair.divisors.card ^ (2 ^ (2 * r)) : ℕ) : ℝ) := by
            exact_mod_cast le_trans hℋcard himage_card
        _ = ((f0pair.divisors.card : ℝ)) ^ (2 ^ (2 * r)) := by
            push_cast; ring
        _ ≤ Cdiv * Ybox B ^ (ε / r) :=
            hdiv (Ybox B) f0pair hY2
              (fvalB_pos hgcross (hcond_of_mem g0 hg0) s)
              (fvalB_le_Y hgcross (hcond_of_mem g0 hg0) s)
    -- Assemble the block bound.
    have hcardℐ : (ℐ.card : ℝ)
        ≤ ((ℐ.image pairMap).card : ℝ) * (Cdiv * Ybox B ^ (ε / r)) := by
      have h := Finset.card_eq_sum_card_fiberwise
        (s := ℐ) (t := ℐ.image pairMap) (f := pairMap)
        (fun h hh => Finset.mem_image_of_mem pairMap hh)
      calc (ℐ.card : ℝ)
          = ∑ z ∈ ℐ.image pairMap,
              ((ℐ.filter (fun h => pairMap h = z)).card : ℝ) := by
            rw [h]; push_cast; rfl
        _ ≤ ∑ _z ∈ ℐ.image pairMap, Cdiv * Ybox B ^ (ε / r) :=
            Finset.sum_le_sum hfiber
        _ = ((ℐ.image pairMap).card : ℝ) * (Cdiv * Ybox B ^ (ε / r)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    calc (ℐ.card : ℝ)
        ≤ ((ℐ.image pairMap).card : ℝ) * (Cdiv * Ybox B ^ (ε / r)) :=
          hcardℐ
      _ ≤ (Cpair * (1 + B.n (o.j (s.val + 1)) * Ks B o (s.val + 1) / Cs B o (s.val + 1)))
            * (Cdiv * Ybox B ^ (ε / r)) :=
          mul_le_mul_of_nonneg_right hpairs
            (mul_nonneg (by linarith)
              (Real.rpow_nonneg (by linarith) _))
      _ = bounds s := by
          rw [bounds_apply, if_pos hs]
          ring
  · -- Final block: `a_{j_r}` is determined by the prefix.
    have hs_eq : s.val + 1 = r := by
      have hlt := s.isLt
      omega
    rw [bounds_apply, if_neg hs]
    have hblock_empty : blockSets part o s = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro S hS
      obtain ⟨hcard, -, hZs, -⟩ := mem_blockSets.mp hS
      rw [Ztail_last hs_eq] at hZs
      have hle := Finset.card_le_card hZs
      simp at hle
      omega
    have hsub : ℐ ⊆ {fun c => if c ∈ blockCoords part o s then f₀ c else 0} := by
      intro h hh
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hh
      rw [Finset.mem_singleton]
      funext c
      by_cases hc : c ∈ blockCoords part o s
      · rw [if_pos hc, if_pos hc]
        have hc' : c = Sum.inr (o.j (s.val + 1)) := by
          have hcmem := hc
          simp only [blockCoords, Finset.mem_insert,
            Finset.mem_image] at hcmem
          rcases hcmem with h | ⟨T, hT, -⟩
          · exact h
          · rw [hblock_empty] at hT
            simp at hT
        rw [hc']
        have hgcond := hcond_of_mem g hg
        have hpre := hpre_of_mem g hg
        have hσ := sigmavalB_eq_of_prefix hpre hgcond hf₀
        have hq := qvalB_eq_of_prefix_last hs_eq hpre hgcond hf₀
        have hσg : sigmavalB part o gcross g s
            = (aval g (o.j (s.val + 1)) : ℚ) / qvalB part gcross g (o.j (s.val + 1)) := by
          unfold sigmavalB
          rw [Ztail_last hs_eq, Finset.sum_singleton]
        have hσf : sigmavalB part o gcross f₀ s
            = (aval f₀ (o.j (s.val + 1)) : ℚ) / qvalB part gcross f₀ (o.j (s.val + 1)) := by
          unfold sigmavalB
          rw [Ztail_last hs_eq, Finset.sum_singleton]
        rw [hσg, hσf, hq] at hσ
        have hqpos : 0 < qvalB part gcross f₀ (o.j (s.val + 1)) :=
          qvalB_pos hgcross hf₀ (o.j_mem_Z_fin s)
        have hq0 : ((qvalB part gcross f₀ (o.j (s.val + 1)) : ℕ) : ℚ) ≠ 0 := by
          exact_mod_cast hqpos.ne'
        have heq : (aval g (o.j (s.val + 1)) : ℚ) = (aval f₀ (o.j (s.val + 1)) : ℚ) := by
          have h := congrArg
            (· * ((qvalB part gcross f₀ (o.j (s.val + 1)) : ℕ) : ℚ)) hσ
          rwa [div_mul_cancel₀ _ hq0, div_mul_cancel₀ _ hq0] at h
        have heq' : aval g (o.j (s.val + 1)) = aval f₀ (o.j (s.val + 1)) := by
          exact_mod_cast heq
        exact heq'
      · rw [if_neg hc, if_neg hc]
    have hcardle := Finset.card_le_card hsub
    simp at hcardle
    exact_mod_cast hcardle

/-! ### Lemma 3.2 -/

/-- **Lemma 3.2.** For `r ≥ 3` and `ε > 0` there is `C ≥ 0` such that for every box, every
partition, every order of `Z`, all given `g_S ∈ [G_S, 2G_S)` for the cross sets `S` and every
rational `s0`, the number of the families of the lemma (the families satisfying `SideBCond`,
counted as `sideBFamilies`) is at most `C · Y^ε · ∏_{s=1}^{r-1} (1 + n_{j_s} K_s / C'_s)`.
The constant does not depend on `s0` or on the given `g_S`. -/
theorem lem_sideB (hr : 3 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : Box (2 * r)) (part : Partition (2 * r) r)
      (o : OrderOf (2 * r) r part.Z) (gcross : Finset (Fin (2 * r)) → ℕ)
      (hgcross : ∀ S ∈ crossSets part.X part.Z,
        B.G S ≤ gcross S ∧ gcross S < 2 * B.G S) (s0 : ℚ),
      ((sideBFamilies B part gcross s0).card : ℝ) ≤
        C * Ybox B ^ ε *
          ∏ s ∈ Finset.Icc 1 (r - 1),
            (1 + B.n (o.j s) * Ks B o s / Cs B o s) := by
  classical
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  obtain ⟨Cdiv, hCdiv1, hdiv⟩ := divisor_pow_le_rpow
    (ε := ε / r) (div_pos hε hrpos) (2 * 2 ^ (2 * r)) (2 ^ (2 * r))
  set Cpair : ℝ := max 2 (8 * (2 : ℝ) ^ (2 ^ (2 * r))) with hCpairdef
  have hCpair2 : 2 ≤ Cpair := le_max_left _ _
  have hCpair8 : 8 * (2 : ℝ) ^ (2 ^ (2 * r)) ≤ Cpair := le_max_right _ _
  set C1 : ℝ := Cdiv * Cpair with hC1def
  have hC1ge1 : 1 ≤ C1 := by
    rw [hC1def]
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ Cdiv * Cpair :=
          mul_le_mul hCdiv1 (by linarith) (by norm_num) (by linarith)
  refine ⟨C1 ^ r, pow_nonneg (by linarith) r,
    fun B part o gcross hgcross s0 => ?_⟩
  have hY2 : 2 ≤ Ybox B := B.two_le_Y
  have hY1 : (1 : ℝ) ≤ Ybox B := by linarith
  -- Blocks and bounds for sequential counting.
  set blocks : Fin r → Finset (Coord (2 * r)) :=
    fun s => blockCoords part o s with hblocksdef
  set bounds : Fin r → ℝ := fun s =>
    if s.val + 1 < r then
      C1 * Ybox B ^ (ε / r) * (1 + B.n (o.j (s.val + 1)) * Ks B o (s.val + 1) / Cs B o (s.val + 1))
    else 1 with hboundsdef
  have bounds_apply : ∀ s : Fin r, bounds s =
      if s.val + 1 < r then
        C1 * Ybox B ^ (ε / r) * (1 + B.n (o.j (s.val + 1)) * Ks B o (s.val + 1) / Cs B o (s.val + 1))
      else 1 := fun s => rfl
  have hterm_nonneg : ∀ s : Fin r,
      0 ≤ 1 + B.n (o.j (s.val + 1)) * Ks B o (s.val + 1) / Cs B o (s.val + 1) := by
    intro s
    have hn : 0 ≤ B.n (o.j (s.val + 1)) := le_trans zero_le_one (B.hn _)
    have hdiv' : 0 ≤ B.n (o.j (s.val + 1)) * Ks B o (s.val + 1) / Cs B o (s.val + 1) := by
      apply div_nonneg _ (Cs_pos B o (s.val + 1)).le
      exact mul_nonneg hn (Ks_pos B o (s.val + 1)).le
    linarith
  have hbounds_nonneg : ∀ s, 0 ≤ bounds s := by
    intro s
    rw [bounds_apply]
    by_cases hs : s.val + 1 < r
    · rw [if_pos hs]
      exact mul_nonneg (mul_nonneg (by linarith)
        (Real.rpow_nonneg (by linarith) _)) (hterm_nonneg s)
    · rw [if_neg hs]
      norm_num
  -- Determination by all blocks.
  have hdet : ∀ F ∈ sideBFamilies B part gcross s0,
      ∀ G ∈ sideBFamilies B part gcross s0,
      (∀ i, ∀ c ∈ blocks i, F c = G c) → F = G := by
    intro F hF G hG hagree
    rw [mem_sideBFamilies] at hF hG
    funext c
    cases c with
    | inl S =>
        by_cases hS : S ∈ internalSets part.Z
        · obtain ⟨hcard, hZ⟩ := mem_internalSets.mp hS
          obtain ⟨t, hjt, hZs, -⟩ := exists_first_index hZ
            (Finset.card_pos.mp (by omega : 0 < S.card))
          have hcoord : Sum.inl S ∈ blocks t := by
            rw [hblocksdef]
            simp only [blockCoords]
            exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
              ⟨S, mem_blockSets.mpr ⟨hcard, hZ, hZs, hjt⟩, rfl⟩)
          exact hagree t (Sum.inl S) hcoord
        · rw [hF.2.1 S hS, hG.2.1 S hS]
    | inr b =>
        by_cases hb : b ∈ part.Z
        · obtain ⟨t, ht, -⟩ := o.exists_j_fin hb
          have hcoord : Sum.inr b ∈ blocks t := by
            rw [hblocksdef]
            simp only [blockCoords]
            rw [← ht]
            exact Finset.mem_insert_self _ _
          exact hagree t (Sum.inr b) hcoord
        · rw [hF.2.2.2.1 b hb, hG.2.2.2.1 b hb]
  have hbound : ∀ s : Fin r, ∀ f₀ ∈ sideBFamilies B part gcross s0,
      ∃ t : Finset (Coord (2 * r) → ℤ),
        (∀ g ∈ sideBFamilies B part gcross s0,
          (∀ i' : Fin r, i'.val < s.val →
            ∀ c ∈ blocks i', g c = f₀ c) →
          (fun c => if c ∈ blocks s then g c else 0) ∈ t) ∧
        (t.card : ℝ) ≤ bounds s := by
    intro s f₀ hf₀mem
    refine ⟨((sideBFamilies B part gcross s0).filter
        (fun g => ∀ i' : Fin r, i'.val < s.val →
          ∀ c ∈ blocks i', g c = f₀ c)).image
        (fun g c => if c ∈ blocks s then g c else 0), ?_, ?_⟩
    · intro g hg hagree
      exact Finset.mem_image.mpr
        ⟨g, Finset.mem_filter.mpr ⟨hg, hagree⟩, rfl⟩
    have h := sideB_block_bound hCdiv1 hCpair2 hCpair8 hdiv B part o gcross
      hgcross s0 s f₀ hf₀mem
    rw [bounds_apply]
    by_cases hs : s.val + 1 < r
    · rw [if_pos hs] at h ⊢
      refine le_trans h (le_of_eq ?_)
      rw [hC1def]
    · rwa [if_neg hs] at h ⊢
  -- Sequential counting and the product estimate.
  haveI : DecidableEq (Coord (2 * r) → ℤ) := Classical.decEq _
  have hcard := card_le_prod_bounds_fin (Coord := Coord (2 * r))
    (s := sideBFamilies B part gcross s0) (blocks := blocks)
    (bounds := bounds) hbounds_nonneg hdet hbound
  have hfilter_card : (Finset.univ.filter
      (fun s : Fin r => s.val + 1 < r)).card ≤ r := by
    calc (Finset.univ.filter (fun s : Fin r => s.val + 1 < r)).card
        ≤ Finset.univ.card := Finset.card_filter_le _ _
      _ = r := by simp
  -- The product over the counting index is the product over `Icc 1 (r - 1)` of the statement.
  have hprod_eq : ∏ s ∈ Finset.univ.filter (fun s : Fin r => s.val + 1 < r),
        (1 + B.n (o.j (s.val + 1)) * Ks B o (s.val + 1) / Cs B o (s.val + 1))
      = ∏ s ∈ Finset.Icc 1 (r - 1),
          (1 + B.n (o.j s) * Ks B o s / Cs B o s) := by
    have himage : Finset.Icc 1 (r - 1)
        = (Finset.univ.filter (fun s : Fin r => s.val + 1 < r)).image
            (fun s : Fin r => s.val + 1) := by
      ext s
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨s - 1, by omega⟩, by show s - 1 + 1 < r; omega,
          by show s - 1 + 1 = s; omega⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨by omega, by omega⟩
    rw [himage, Finset.prod_image]
    intro a _ b _ hab
    change a.val + 1 = b.val + 1 at hab
    apply Fin.ext
    omega
  calc ((sideBFamilies B part gcross s0).card : ℝ)
      ≤ ∏ s : Fin r, bounds s := hcard
    _ = ∏ s ∈ Finset.univ.filter (fun s : Fin r => s.val + 1 < r),
          (C1 * Ybox B ^ (ε / r))
            * (1 + B.n (o.j (s.val + 1)) * Ks B o (s.val + 1) / Cs B o (s.val + 1)) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun s : Fin r => s.val + 1 < r) bounds]
        have hnot : ∏ s ∈ Finset.univ.filter
              (fun s : Fin r => ¬ s.val + 1 < r), bounds s = 1 := by
          apply Finset.prod_eq_one
          intro s hsmem
          rw [Finset.mem_filter] at hsmem
          rw [bounds_apply, if_neg hsmem.2]
        rw [hnot, mul_one]
        apply Finset.prod_congr rfl
        intro s hsmem
        rw [Finset.mem_filter] at hsmem
        rw [bounds_apply, if_pos hsmem.2]
    _ = (C1 * Ybox B ^ (ε / r)) ^ (Finset.univ.filter
            (fun s : Fin r => s.val + 1 < r)).card
          * ∏ s ∈ Finset.univ.filter (fun s : Fin r => s.val + 1 < r),
            (1 + B.n (o.j (s.val + 1)) * Ks B o (s.val + 1) / Cs B o (s.val + 1)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ ≤ (C1 ^ r * Ybox B ^ ε)
          * ∏ s ∈ Finset.univ.filter (fun s : Fin r => s.val + 1 < r),
            (1 + B.n (o.j (s.val + 1)) * Ks B o (s.val + 1) / Cs B o (s.val + 1)) := by
        apply mul_le_mul_of_nonneg_right _ _
        · rw [mul_pow]
          apply mul_le_mul (pow_le_pow_right₀ hC1ge1 hfilter_card) _ _
            (pow_nonneg (by linarith) r)
          · calc (Ybox B ^ (ε / r)) ^ (Finset.univ.filter
                    (fun s : Fin r => s.val + 1 < r)).card
                ≤ (Ybox B ^ (ε / r)) ^ r :=
                  pow_le_pow_right₀
                    (Real.one_le_rpow hY1
                      (div_nonneg hε.le hrpos.le)) hfilter_card
              _ = Ybox B ^ ε := by
                  rw [← Real.rpow_natCast _ r,
                    ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ Ybox B)]
                  congr 1
                  exact div_mul_cancel₀ ε hrpos.ne'
          · exact pow_nonneg (Real.rpow_nonneg (by linarith) _) _
        · apply Finset.prod_nonneg
          intro s _
          exact hterm_nonneg s
    _ = C1 ^ r * Ybox B ^ ε
          * ∏ s ∈ Finset.Icc 1 (r - 1),
            (1 + B.n (o.j s) * Ks B o s / Cs B o s) := by
        rw [hprod_eq]

/-! ### Proof of Proposition 3.3 -/





/-- `q_i = ∏_{S∈𝒮_k, i∈S} g_S(q)` for a rational solution (singleton
factors are 1 by Lemma 2.1 (iii)). -/
lemma q_eq_prod_Sk {a : Fin k → ℤ} {q : Fin k → ℕ}
    (hsol : RationalSolution a q) (i : Fin k) :
    q i = ∏ S ∈ (Sk k).filter (fun S => i ∈ S), gFactor q S := by
  classical
  have hsol' := hsol
  obtain ⟨hq, -, -⟩ := hsol
  rw [lem_factors_i hq i, eq_comm]
  apply Finset.prod_subset
  · intro S hS
    obtain ⟨-, hiS⟩ := Finset.mem_filter.mp hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ S), hiS⟩
  · intro S hS hSnot
    have hiS : i ∈ S := (Finset.mem_filter.mp hS).2
    have hcard : S.card = 1 := by
      by_contra hne
      apply hSnot
      refine Finset.mem_filter.mpr ⟨mem_Sk.mpr ?_, hiS⟩
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i, hiS⟩
      omega
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard
    rw [hj] at hiS
    simp only [Finset.mem_singleton] at hiS
    subst hiS
    rw [hj]
    exact lem_factors_iii hsol' i

/-- `boxSolutions B` contains exactly the solutions counted by `N(𝔅)`. -/
lemma mem_boxSolutions {B : Box k} {aq : (Fin k → ℤ) × (Fin k → ℕ)} :
    aq ∈ boxSolutions B ↔
      RationalSolution aq.1 aq.2 ∧ NonDegenerate aq.1 aq.2 ∧
      (∀ S ∈ Sk k, B.G S ≤ gFactor aq.2 S ∧
        gFactor aq.2 S < 2 * B.G S) ∧
      ∀ i, |(aq.1 i : ℝ)| ≤ B.n i := by
  classical
  unfold boxSolutions
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro hcond
    have hcond' := hcond
    have hbox := hcond.2.2.1
    have ha := hcond.2.2.2
    apply Finset.mem_filter.mpr
    refine ⟨?_, hcond'⟩
    rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
    constructor
    · intro i
      simp only [Finset.mem_Icc]
      have hceil : B.n i ≤ ⌈B.n i⌉₊ := Nat.le_ceil _
      have h1 : |(aq.1 i : ℝ)| ≤ (⌈B.n i⌉₊ : ℝ) := le_trans (ha i) hceil
      rw [abs_le] at h1
      constructor
      · exact_mod_cast h1.1
      · exact_mod_cast h1.2
    · intro i
      simp only [Finset.mem_Icc]
      obtain ⟨hqpos, -, -⟩ := hcond.1
      refine ⟨hqpos i, ?_⟩
      -- q_i ≤ 2^{2^k} Γ_i ≤ 2^{2^k} Y ≤ 2^{2^k} ⌈Y⌉
      have hq_eq := q_eq_prod_Sk hcond.1 i
      have hle_nat : aq.2 i ≤
          ∏ S ∈ (Sk k).filter (fun S => i ∈ S), (2 * B.G S) := by
        rw [hq_eq]
        apply Finset.prod_le_prod'
        intro S hS
        exact le_of_lt (hbox S (Finset.mem_filter.mp hS).1).2
      have hprod_eq : (∏ S ∈ (Sk k).filter (fun S => i ∈ S), (2 * B.G S) : ℕ) =
          2 ^ ((Sk k).filter (fun S => i ∈ S)).card *
            ∏ S ∈ (Sk k).filter (fun S => i ∈ S), B.G S := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]
      have hcard_le : ((Sk k).filter (fun S => i ∈ S)).card ≤ 2 ^ k := by
        calc ((Sk k).filter (fun S => i ∈ S)).card
            ≤ (Sk k).card := Finset.card_filter_le _ _
          _ ≤ (Finset.univ.powerset).card :=
              Finset.card_le_card (Finset.filter_subset _ _)
          _ = 2 ^ k := by simp
      have hGamma : (∏ S ∈ (Sk k).filter (fun S => i ∈ S), (B.G S : ℝ)) =
          Gamma B i := rfl
      have hle_real : (aq.2 i : ℝ) ≤ 2 ^ (2 ^ k) * Ybox B := by
        calc (aq.2 i : ℝ)
            ≤ ((∏ S ∈ (Sk k).filter (fun S => i ∈ S), (2 * B.G S) : ℕ) : ℝ) := by
              exact_mod_cast hle_nat
          _ = 2 ^ ((Sk k).filter (fun S => i ∈ S)).card *
              (∏ S ∈ (Sk k).filter (fun S => i ∈ S), (B.G S : ℝ)) := by
              rw [hprod_eq]
              push_cast
              ring
          _ ≤ 2 ^ (2 ^ k) * Ybox B := by
              apply mul_le_mul
              · apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hcard_le
              · rw [hGamma]
                exact B.Gamma_le_Y i
              · exact Finset.prod_nonneg (fun S _ => by positivity)
              · positivity
      have hceil : Ybox B ≤ ⌈Ybox B⌉₊ := Nat.le_ceil _
      have : (aq.2 i : ℝ) ≤ (2 ^ (2 ^ k) * ⌈Ybox B⌉₊ : ℕ) := by
        push_cast
        refine le_trans hle_real ?_
        apply mul_le_mul_of_nonneg_left hceil (by positivity)
      exact_mod_cast this


/-- `boxCount B` is the cardinality of `boxSolutions B`. -/
lemma boxCount_eq_card_boxSolutions (B : Box k) :
    boxCount B = (boxSolutions B).card := by
  unfold boxCount
  rw [Nat.card_congr
      (Equiv.subtypeEquivRight (fun aq => mem_boxSolutions.symm)),
    Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Encoding of a solution as a sideA family. -/
noncomputable def encX (part : Partition k r) (a : Fin k → ℤ) (q : Fin k → ℕ) :
    Coord k → ℤ
  | Sum.inl S => if S ∈ relevantA part.X part.Z then gFactor q S else 0
  | Sum.inr b => if b ∈ part.X then a b else 0

/-- Encoding of a solution as a sideB family. -/
noncomputable def encZ (part : Partition k r) (a : Fin k → ℤ) (q : Fin k → ℕ) :
    Coord k → ℤ
  | Sum.inl S => if S ∈ internalSets part.Z then gFactor q S else 0
  | Sum.inr b => if b ∈ part.Z then a b else 0

lemma gval_encX {part : Partition k r} {a : Fin k → ℤ} {q : Fin k → ℕ}
    {S : Finset (Fin k)} (hS : S ∈ relevantA part.X part.Z) :
    gval (encX part a q) S = gFactor q S := by
  simp [gval, encX, hS]

lemma aval_encX {part : Partition k r} {a : Fin k → ℤ} {q : Fin k → ℕ}
    {b : Fin k} (hb : b ∈ part.X) : aval (encX part a q) b = a b := by
  simp [aval, encX, hb]

lemma gval_encZ {part : Partition k r} {a : Fin k → ℤ} {q : Fin k → ℕ}
    {S : Finset (Fin k)} (hS : S ∈ internalSets part.Z) :
    gval (encZ part a q) S = gFactor q S := by
  simp [gval, encZ, hS]

lemma aval_encZ {part : Partition k r} {a : Fin k → ℤ} {q : Fin k → ℕ}
    {b : Fin k} (hb : b ∈ part.Z) : aval (encZ part a q) b = a b := by
  simp [aval, encZ, hb]

section BlockAux

variable {B : Box (2 * r)} {part : Partition (2 * r) r}
  {a : Fin (2 * r) → ℤ} {q : Fin (2 * r) → ℕ}

/-- For `b ∈ X`, the relevantA sets containing `b` are exactly the `𝒮_k`
sets containing `b`. -/
lemma relevantA_filter_eq (hb : b ∈ part.X) :
    (relevantA part.X part.Z).filter (fun S => b ∈ S) =
      (Sk (2 * r)).filter (fun S => b ∈ S) := by
  ext S
  simp only [Finset.mem_filter, mem_relevantA, mem_Sk, mem_crossSets]
  constructor
  · rintro ⟨⟨hcard, -⟩, hbS⟩
    exact ⟨hcard, hbS⟩
  · rintro ⟨hcard, hbS⟩
    refine ⟨⟨hcard, ?_⟩, hbS⟩
    by_cases hZ : (S ∩ part.Z).Nonempty
    · exact Or.inl ⟨hcard, ⟨b, Finset.mem_inter.mpr ⟨hbS, hb⟩⟩, hZ⟩
    · right
      intro x hx
      rcases part.mem_X_or_Z x with hxX | hxZ
      · exact hxX
      · exact absurd ⟨x, Finset.mem_inter.mpr ⟨hx, hxZ⟩⟩ hZ

lemma qOf_encX (hsol : RationalSolution a q) {b : Fin (2 * r)}
    (hb : b ∈ part.X) :
    qOf (relevantA part.X part.Z) (gval (encX part a q)) b = q b := by
  unfold qOf
  rw [relevantA_filter_eq hb, q_eq_prod_Sk hsol b]
  apply Finset.prod_congr rfl
  intro S hS
  obtain ⟨hSk, hbS⟩ := Finset.mem_filter.mp hS
  apply gval_encX
  rw [mem_relevantA]
  refine ⟨mem_Sk.mp hSk, ?_⟩
  by_cases hZ : (S ∩ part.Z).Nonempty
  · exact Or.inl (mem_crossSets.mpr ⟨mem_Sk.mp hSk, ⟨b, Finset.mem_inter.mpr ⟨hbS, hb⟩⟩, hZ⟩)
  · right
    intro x hx
    rcases part.mem_X_or_Z x with hxX | hxZ
    · exact hxX
    · exact absurd ⟨x, Finset.mem_inter.mpr ⟨hx, hxZ⟩⟩ hZ

lemma a_ne_zero_of_nondeg (hr : 3 ≤ r)
    (hnondeg : RationalSolution a q ∧ NonDegenerate a q) (b : Fin (2 * r)) : a b ≠ 0 := by
  intro hab
  have hne : ({b} : Finset (Fin (2 * r))) ≠ Finset.univ := by
    intro h
    have hcard := congrArg Finset.card h
    simp at hcard
    omega
  have h := hnondeg.2 {b} (Finset.singleton_nonempty b) hne
  simp [fracSum, hab] at h

lemma encX_mem (hr : 3 ≤ r) (hnondeg : RationalSolution a q ∧ NonDegenerate a q)
    (hbox : ∀ S ∈ Sk (2 * r), B.G S ≤ gFactor q S ∧
      gFactor q S < 2 * B.G S)
    (ha : ∀ i, |(a i : ℝ)| ≤ B.n i) :
    encX part a q ∈ sideAFamilies B part := by
  classical
  rw [mem_sideAFamilies]
  obtain ⟨hqpos, hcop, hsum⟩ := hnondeg.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S hS
    rw [gval_encX hS]
    exact hbox S (Finset.mem_filter.mp hS).1
  · intro S hS
    simp [encX, hS]
  · intro b hb
    refine ⟨?_, ?_, ?_⟩
    · rw [aval_encX hb]
      exact a_ne_zero_of_nondeg hr hnondeg b
    · rw [aval_encX hb]
      exact ha b
    · rw [aval_encX hb, qOf_encX hnondeg.1 hb]
      exact hcop b
  · intro b hb
    simp [encX, hb]
  · intro S hS T hT hST hTS
    rw [gval_encX hS, gval_encX hT]
    apply lem_factors_ii_coprime hqpos _ _ hST hTS
    · exact Finset.nonempty_of_ne_empty (by
        intro hempty
        have := (mem_relevantA.mp hS).1
        rw [hempty] at this
        simp at this)
    · exact Finset.nonempty_of_ne_empty (by
        intro hempty
        have := (mem_relevantA.mp hT).1
        rw [hempty] at this
        simp at this)
  · -- denominator condition by Lemma 2.2 (`lem_crossden`) with A = X
    have hXne : part.X.Nonempty := by
      rw [← Finset.card_pos, part.hXcard]
      omega
    have hXne_univ : part.X ≠ Finset.univ := by
      intro h
      have hcard := congrArg Finset.card h
      rw [part.hXcard] at hcard
      simp at hcard
      omega
    have hcross := lem_crossden hnondeg.1 hXne hXne_univ
    have hsum_eq : (∑ b ∈ part.X, (aval (encX part a q) b : ℚ) /
        qOf (relevantA part.X part.Z) (gval (encX part a q)) b) =
        ∑ b ∈ part.X, (a b : ℚ) / q b := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [aval_encX hb, qOf_encX hnondeg.1 hb]
    rw [hsum_eq]
    have hprod_eq : (∏ S ∈ crossSets part.X part.Z,
        gval (encX part a q) S) =
        ∏ S ∈ Finset.univ.powerset.filter
          (fun S => (S ∩ part.X).Nonempty ∧ (S ∩ part.Xᶜ).Nonempty),
          gFactor q S := by
      have hset : crossSets part.X part.Z =
          Finset.univ.powerset.filter
            (fun S => (S ∩ part.X).Nonempty ∧ (S ∩ part.Xᶜ).Nonempty) := by
        ext S
        simp only [mem_crossSets, Finset.mem_filter, Finset.mem_powerset,
          Finset.subset_univ, true_and]
        rw [part.Z_eq_compl]
        constructor
        · rintro ⟨-, h1, h2⟩
          exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          have h1' := h1
          have h2' := h2
          obtain ⟨x, hx⟩ := h1
          obtain ⟨y, hy⟩ := h2
          have hxy : x ≠ y := by
            intro hxy
            subst hxy
            obtain ⟨-, hxX⟩ := Finset.mem_inter.mp hx
            obtain ⟨-, hxC⟩ := Finset.mem_inter.mp hy
            rw [Finset.mem_compl] at hxC
            exact hxC hxX
          refine ⟨?_, h1', h2'⟩
          have : ({x, y} : Finset (Fin (2 * r))) ⊆ S := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact (Finset.mem_inter.mp hx).1
            · exact (Finset.mem_inter.mp hy).1
          calc 2 = ({x, y} : Finset (Fin (2 * r))).card := by
                rw [Finset.card_pair hxy]
            _ ≤ S.card := Finset.card_le_card this
      rw [hset]
      apply Finset.prod_congr rfl
      intro S hS
      apply gval_encX
      rw [mem_relevantA]
      have hScross : S ∈ crossSets part.X part.Z := by
        rw [hset]
        exact hS
      exact ⟨(mem_crossSets.mp hScross).1, Or.inl hScross⟩
    rw [hprod_eq]
    exact hcross
  · intro A hAX hAne
    have hAne_univ : A ≠ Finset.univ := by
      intro h
      have hZne : part.Z.Nonempty := by
        rw [← Finset.card_pos, part.hZcard]
        omega
      obtain ⟨z, hz⟩ := hZne
      have hzA : z ∈ A := by rw [h]; exact Finset.mem_univ z
      exact Finset.disjoint_left.mp part.hdisj (hAX hzA) hz
    have hsum_eq : (∑ b ∈ A, (aval (encX part a q) b : ℚ) /
        qOf (relevantA part.X part.Z) (gval (encX part a q)) b) =
        ∑ b ∈ A, (a b : ℚ) / q b := by
      apply Finset.sum_congr rfl
      intro b hb
      have hbX : b ∈ part.X := hAX hb
      rw [aval_encX hbX, qOf_encX hnondeg.1 hbX]
    rw [hsum_eq]
    exact hnondeg.2 A hAne hAne_univ

/-- For `b ∈ Z`, `qOf (Sk) (gvalB part gcross (encZ ..)) b = q b` when
`gcross` agrees with `gFactor q` on cross sets. -/
lemma qOf_encZ (hsol : RationalSolution a q)
    {gcross : Finset (Fin (2 * r)) → ℕ}
    (hgcross : ∀ S ∈ crossSets part.X part.Z, gcross S = gFactor q S)
    {b : Fin (2 * r)} (hb : b ∈ part.Z) :
    qOf (Sk (2 * r)) (gvalB part gcross (encZ part a q)) b = q b := by
  unfold qOf
  rw [q_eq_prod_Sk hsol b]
  apply Finset.prod_congr rfl
  intro S hS
  obtain ⟨hSk, hbS⟩ := Finset.mem_filter.mp hS
  unfold gvalB
  by_cases hcross : S ∈ crossSets part.X part.Z
  · rw [if_pos hcross, hgcross S hcross]
  · rw [if_neg hcross]
    apply gval_encZ
    rw [mem_internalSets]
    refine ⟨mem_Sk.mp hSk, ?_⟩
    intro x hx
    rcases part.mem_X_or_Z x with hxX | hxZ
    · exfalso
      apply hcross
      rw [mem_crossSets]
      exact ⟨mem_Sk.mp hSk, ⟨x, Finset.mem_inter.mpr ⟨hx, hxX⟩⟩,
        ⟨b, Finset.mem_inter.mpr ⟨hbS, hb⟩⟩⟩
    · exact hxZ

lemma encZ_mem (hr : 3 ≤ r) (hnondeg : RationalSolution a q ∧ NonDegenerate a q)
    (hbox : ∀ S ∈ Sk (2 * r), B.G S ≤ gFactor q S ∧
      gFactor q S < 2 * B.G S)
    (ha : ∀ i, |(a i : ℝ)| ≤ B.n i)
    {gcross : Finset (Fin (2 * r)) → ℕ}
    (hgcross : ∀ S ∈ crossSets part.X part.Z, gcross S = gFactor q S)
    {s0 : ℚ}
    (hs0 : s0 = -∑ b ∈ part.X, (a b : ℚ) / q b) :
    encZ part a q ∈ sideBFamilies B part gcross s0 := by
  classical
  rw [mem_sideBFamilies]
  obtain ⟨hqpos, hcop, hsum⟩ := hnondeg.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S hS
    rw [gval_encZ hS]
    exact hbox S (Finset.mem_filter.mp hS).1
  · intro S hS
    simp [encZ, hS]
  · intro b hb
    refine ⟨?_, ?_, ?_⟩
    · rw [aval_encZ hb]
      exact a_ne_zero_of_nondeg hr hnondeg b
    · rw [aval_encZ hb]
      exact ha b
    · rw [aval_encZ hb, qOf_encZ hnondeg.1 hgcross hb]
      exact hcop b
  · intro b hb
    simp [encZ, hb]
  · intro S hS T hT hST hTS
    have hgvalB : ∀ U ∈ relevantB part.X part.Z,
        gvalB part gcross (encZ part a q) U = gFactor q U := by
      intro U hU
      unfold relevantB at hU
      unfold gvalB
      rcases Finset.mem_union.mp hU with hcross | hint
      · rw [if_pos hcross, hgcross U hcross]
      · have hnotcross : U ∉ crossSets part.X part.Z := by
          intro hc
          obtain ⟨x, hx⟩ := (mem_crossSets.mp hc).2.1
          obtain ⟨hxU, hxX⟩ := Finset.mem_inter.mp hx
          exact Finset.disjoint_left.mp part.hdisj hxX
            ((mem_internalSets.mp hint).2 hxU)
        rw [if_neg hnotcross]
        exact gval_encZ hint
    rw [hgvalB S hS, hgvalB T hT]
    apply lem_factors_ii_coprime hqpos _ _ hST hTS
    · apply Finset.nonempty_of_ne_empty
      intro hempty
      have hcard : 2 ≤ S.card := by
        unfold relevantB at hS
        rcases Finset.mem_union.mp hS with hc | hi
        · exact (mem_crossSets.mp hc).1
        · exact (mem_internalSets.mp hi).1
      rw [hempty] at hcard
      simp at hcard
    · apply Finset.nonempty_of_ne_empty
      intro hempty
      have hcard : 2 ≤ T.card := by
        unfold relevantB at hT
        rcases Finset.mem_union.mp hT with hc | hi
        · exact (mem_crossSets.mp hc).1
        · exact (mem_internalSets.mp hi).1
      rw [hempty] at hcard
      simp at hcard
  · have hsum_eq : (∑ b ∈ part.Z, (aval (encZ part a q) b : ℚ) /
        qOf (Sk (2 * r)) (gvalB part gcross (encZ part a q)) b) =
        ∑ b ∈ part.Z, (a b : ℚ) / q b := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [aval_encZ hb, qOf_encZ hnondeg.1 hgcross hb]
    rw [hsum_eq, hs0]
    have hsplit : (∑ b ∈ part.X, (a b : ℚ) / q b) +
        (∑ b ∈ part.Z, (a b : ℚ) / q b) = 0 := by
      have h := hsum
      unfold fracSum at h
      rw [← part.hunion, Finset.sum_union part.hdisj] at h
      exact h
    linarith

end BlockAux


/-- **Proposition 3.3.** For `r ≥ 3` and `ε > 0` there is `C ≥ 0` such that for every box, every
partition `[2r] = X ⊔ Z` into `r`-sets, every peeling of `X` and every order of `Z`,
`N(𝔅) ≤ C · Y^ε · Ξ · ∏_b n_b`. The quantity `Ξ` is written out in the statement: the three
factors before `∏ b, B.n b` are, term for term, the definition `Xi` of `Defs.lean`. Proved from
`lem_sideA` and `lem_sideB`. -/
theorem prop_block (hr : 3 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : Box (2 * r)) (part : Partition (2 * r) r)
      (peel : Peeling (2 * r) r part.X) (o : OrderOf (2 * r) r part.Z),
      (boxCount B : ℝ) ≤
        C * Ybox B ^ ε *
          ((∏ m ∈ Finset.Icc 3 r, max 1 (PiM B peel m / CM B peel m)) *
            (DX B part.X part.Z / ∏ b ∈ part.Z, B.n b) *
            (∏ s ∈ Finset.Icc 1 (r - 1),
              (1 + B.n (o.j s) * Ks B o s / Cs B o s)) *
            ∏ b, B.n b) := by
  classical
  obtain ⟨CA, hCA, hA⟩ := lem_sideA hr (show (0 : ℝ) < ε / 2 by linarith)
  obtain ⟨CB, hCB, hB⟩ := lem_sideB hr (show (0 : ℝ) < ε / 2 by linarith)
  refine ⟨CA * CB, mul_nonneg hCA hCB, fun B part peel o => ?_⟩
  -- The bound of Lemma 3.1 (the bound of Lemma 3.2 is used fibre by fibre below).
  have hAbound := hA B part peel
  -- Fiber counting over the projection aq ↦ encX.
  set π : (Fin (2 * r) → ℤ) × (Fin (2 * r) → ℕ) → Coord (2 * r) → ℤ :=
    fun aq : (Fin (2 * r) → ℤ) × (Fin (2 * r) → ℕ) => encX part aq.1 aq.2 with hπ
  have hπmem : ∀ aq ∈ boxSolutions B, π aq ∈ sideAFamilies B part := by
    intro aq haq
    rw [mem_boxSolutions] at haq
    exact encX_mem hr ⟨haq.1, haq.2.1⟩ haq.2.2.1 haq.2.2.2
  -- For each sideA family F, the fiber injects into a sideB family set.
  have hfiber : ∀ F ∈ sideAFamilies B part,
      ((boxSolutions B).filter (fun aq => π aq = F)).card ≤
        CB * Ybox B ^ (ε / 2) *
          ∏ s ∈ Finset.Icc 1 (r - 1),
            (1 + B.n (o.j s) * Ks B o s / Cs B o s) := by
    intro F hF
    rw [mem_sideAFamilies] at hF
    set gcrossF : Finset (Fin (2 * r)) → ℕ := gval F with hgcrossF
    set s0F : ℚ := -∑ b ∈ part.X, (aval F b : ℚ) /
      qOf (relevantA part.X part.Z) (gval F) b with hs0F
    have hgcross_range : ∀ S ∈ crossSets part.X part.Z,
        B.G S ≤ gcrossF S ∧ gcrossF S < 2 * B.G S := by
      intro S hS
      apply hF.1
      rw [mem_relevantA]
      exact ⟨(mem_crossSets.mp hS).1, Or.inl hS⟩
    have hBbound := hB B part o gcrossF hgcross_range s0F
    refine le_trans ?_ hBbound
    -- Injectivity of aq ↦ encZ on the fiber.
    have hinj : Set.InjOn (fun aq : (Fin (2 * r) → ℤ) × (Fin (2 * r) → ℕ) => encZ part aq.1 aq.2)
        ((boxSolutions B).filter (fun aq => π aq = F)) := by
      intro aq haq aq' haq' henc
      change encZ part aq.1 aq.2 = encZ part aq'.1 aq'.2 at henc
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at haq haq'
      obtain ⟨haq_sol, haqF⟩ := haq
      obtain ⟨haq'_sol, haq'F⟩ := haq'
      rw [mem_boxSolutions] at haq_sol haq'_sol
      -- Recover a.
      have ha_eq : aq.1 = aq'.1 := by
        funext b
        rcases part.mem_X_or_Z b with hb | hb
        · have h1 : aval F b = aq.1 b := by
            rw [← haqF]
            exact aval_encX hb
          have h2 : aval F b = aq'.1 b := by
            rw [← haq'F]
            exact aval_encX hb
          rw [← h1, h2]
        · have h1 : aval (encZ part aq.1 aq.2) b = aq.1 b := aval_encZ hb
          have h2 : aval (encZ part aq'.1 aq'.2) b = aq'.1 b := aval_encZ hb
          rw [henc] at h1
          rw [← h1, h2]
      -- Recover q via level factors.
      have hq_eq : aq.2 = aq'.2 := by
        funext b
        rw [q_eq_prod_Sk haq_sol.1 b, q_eq_prod_Sk haq'_sol.1 b]
        apply Finset.prod_congr rfl
        intro S hS
        obtain ⟨hSk, hbS⟩ := Finset.mem_filter.mp hS
        by_cases hSrel : S ∈ relevantA part.X part.Z
        · have h1 : gval F S = gFactor aq.2 S := by
            rw [← haqF]
            exact gval_encX hSrel
          have h2 : gval F S = gFactor aq'.2 S := by
            rw [← haq'F]
            exact gval_encX hSrel
          rw [← h1, h2]
        · -- S internal to Z
          have hSint : S ∈ internalSets part.Z := by
            rw [mem_internalSets]
            refine ⟨mem_Sk.mp hSk, ?_⟩
            intro x hx
            rcases part.mem_X_or_Z x with hxX | hxZ
            · exfalso
              apply hSrel
              rw [mem_relevantA]
              refine ⟨mem_Sk.mp hSk, ?_⟩
              by_cases hZ : (S ∩ part.Z).Nonempty
              · exact Or.inl (mem_crossSets.mpr
                  ⟨mem_Sk.mp hSk, ⟨x, Finset.mem_inter.mpr ⟨hx, hxX⟩⟩, hZ⟩)
              · exact Or.inr (fun y hy => by
                  rcases part.mem_X_or_Z y with hyX | hyZ
                  · exact hyX
                  · exact absurd ⟨y, Finset.mem_inter.mpr ⟨hy, hyZ⟩⟩ hZ)
            · exact hxZ
          have h1 : gval (encZ part aq.1 aq.2) S = gFactor aq.2 S :=
            gval_encZ hSint
          have h2 : gval (encZ part aq'.1 aq'.2) S = gFactor aq'.2 S :=
            gval_encZ hSint
          rw [henc] at h1
          rw [← h1, h2]
      exact Prod.ext ha_eq hq_eq
    have hmaps : ∀ aq ∈ (boxSolutions B).filter (fun aq => π aq = F),
        encZ part aq.1 aq.2 ∈ sideBFamilies B part gcrossF s0F := by
      intro aq haq
      obtain ⟨haq_sol, haqF⟩ := Finset.mem_filter.mp haq
      rw [mem_boxSolutions] at haq_sol
      apply encZ_mem hr ⟨haq_sol.1, haq_sol.2.1⟩ haq_sol.2.2.1 haq_sol.2.2.2
      · intro S hS
        have hSrel : S ∈ relevantA part.X part.Z := by
          rw [mem_relevantA]
          exact ⟨(mem_crossSets.mp hS).1, Or.inl hS⟩
        show gval F S = gFactor aq.2 S
        rw [← haqF]
        exact gval_encX hSrel
      · -- s0F = -∑_{b∈X} a_b/q_b
        unfold s0F
        congr 1
        apply Finset.sum_congr rfl
        intro b hb
        have h1 : aval F b = aq.1 b := by
          rw [← haqF]
          exact aval_encX hb
        have h2 : qOf (relevantA part.X part.Z) (gval F) b = aq.2 b := by
          rw [← haqF]
          exact qOf_encX haq_sol.1 hb
        rw [h1, h2]
    have hcard := Finset.card_le_card_of_injOn
      (fun aq : (Fin (2 * r) → ℤ) × (Fin (2 * r) → ℕ) =>
        encZ part aq.1 aq.2) hmaps hinj
    exact_mod_cast hcard
  -- Sum over fibers.
  have hcount : (boxCount B : ℝ) ≤
      (sideAFamilies B part).card *
        (CB * Ybox B ^ (ε / 2) *
          ∏ s ∈ Finset.Icc 1 (r - 1),
            (1 + B.n (o.j s) * Ks B o s / Cs B o s)) := by
    rw [boxCount_eq_card_boxSolutions]
    have hsum := Finset.card_eq_sum_card_fiberwise
      (s := boxSolutions B) (t := sideAFamilies B part) (f := π)
      (fun aq haq => hπmem aq haq)
    rw [hsum]
    push_cast
    calc (∑ F ∈ sideAFamilies B part,
          ((boxSolutions B).filter (fun aq => π aq = F)).card : ℝ)
        ≤ ∑ _F ∈ sideAFamilies B part,
            CB * Ybox B ^ (ε / 2) *
              ∏ s ∈ Finset.Icc 1 (r - 1),
                (1 + B.n (o.j s) * Ks B o s / Cs B o s) := by
          apply Finset.sum_le_sum
          intro F hF
          exact hfiber F hF
      _ = (sideAFamilies B part).card *
            (CB * Ybox B ^ (ε / 2) *
              ∏ s ∈ Finset.Icc 1 (r - 1),
                (1 + B.n (o.j s) * Ks B o s / Cs B o s)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  -- Combine with sideA bound and rearrange.
  have hYpos : (0 : ℝ) < Ybox B := lt_of_lt_of_le (by norm_num) B.two_le_Y
  have hBfactor_nonneg : 0 ≤ CB * Ybox B ^ (ε / 2) *
      ∏ s ∈ Finset.Icc 1 (r - 1),
        (1 + B.n (o.j s) * Ks B o s / Cs B o s) := by
    apply mul_nonneg (mul_nonneg hCB (Real.rpow_nonneg hYpos.le _))
    apply Finset.prod_nonneg
    intro s _
    have hn : 0 < B.n (o.j s) := lt_of_lt_of_le one_pos (B.hn _)
    have hK : (0 : ℝ) < Ks B o s := Ks_pos B o s
    have hC : (0 : ℝ) < Cs B o s := Cs_pos B o s
    have hdiv : 0 ≤ B.n (o.j s) * Ks B o s / Cs B o s :=
      div_nonneg (mul_nonneg hn.le hK.le) hC.le
    linarith
  refine le_trans hcount ?_
  refine le_trans (mul_le_mul_of_nonneg_right hAbound hBfactor_nonneg) ?_
  -- Algebra: CA Y^{ε/2} (DX ∏_X n ∏max) * (CB Y^{ε/2} ∏(1+..))
  --   = CA CB Y^ε (∏max * (DX/∏_Z n) * ∏(1+..) * ∏_univ n)
  have hprod_n : (∏ b, B.n b) = (∏ b ∈ part.X, B.n b) * (∏ b ∈ part.Z, B.n b) := by
    rw [← part.hunion, Finset.prod_union part.hdisj]
  have hprodZ_pos : (0 : ℝ) < ∏ b ∈ part.Z, B.n b :=
    Finset.prod_pos (fun b _ => lt_of_lt_of_le one_pos (B.hn b))
  have hYeps : Ybox B ^ (ε / 2) * Ybox B ^ (ε / 2) = Ybox B ^ ε := by
    rw [← Real.rpow_add hYpos]
    ring_nf
  rw [hprod_n]
  field_simp
  linear_combination
    (CA * CB * DX B part.X part.Z * (∏ b ∈ part.X, B.n b) *
      (∏ s ∈ Finset.Icc 1 (r - 1),
        (1 + B.n (o.j s) * Ks B o s / Cs B o s))) * hYeps

/-! ### Lemma 3.4 -/

/-- **Lemma 3.4.** For every box, partition, order of `Z` and `L ⊆ [r-1]` (here `L : Finset ℕ`
with `1 ≤ s < r` for `s ∈ L`), `Θ_L = ∏_{b∈Z∖j(L)} ϱ_b · ∏_{S∈𝒮_k} G_S^{e_L(S)}` with
`e_L(S) ≤ 0`, `e_∅(S) = -ω_Z(S)`, and `Θ_L ≤ R^{r-|L|}` if `R ≥ 1` and
`ϱ_b ≤ R` for all `b`. The integers `e_L(S)`, which the paper says exist, are `eL`, the formula
of the paper's proof. -/
theorem lem_terms (B : Box (2 * r)) (part : Partition (2 * r) r)
    (o : OrderOf (2 * r) r part.Z) (L : Finset ℕ)
    (hL : ∀ s ∈ L, 1 ≤ s ∧ s < r) :
    Theta B part.X part.Z o L =
        (∏ b ∈ part.Z \ (L.image o.j), varrho B b) *
          ∏ S ∈ Sk (2 * r), (B.G S : ℝ) ^ eL part.X part.Z o L S ∧
    (∀ S ∈ Sk (2 * r), eL part.X part.Z o L S ≤ 0) ∧
    (∀ S ∈ Sk (2 * r), eL part.X part.Z o ∅ S = -omega part.Z S) ∧
    ∀ R : ℝ, 1 ≤ R → (∀ b, varrho B b ≤ R) →
      Theta B part.X part.Z o L ≤ R ^ (r - L.card) := by
  have hpart : ∀ b : Fin (2 * r), b ∈ part.X ∨ b ∈ part.Z :=
    part.mem_X_or_Z
  have hL' : ∀ s ∈ L, 1 ≤ s ∧ s ≤ r :=
    fun s hs => ⟨(hL s hs).1, (hL s hs).2.le⟩
  refine ⟨Theta_eq B hL' part.hZcard,
    fun S _ => eL_nonpos hL' hpart part.hdisj,
    fun S hS => eL_empty hpart part.hdisj hS, fun R hR hvarrho => ?_⟩
  exact Theta_le B hL' hpart part.hdisj part.hZcard hR hvarrho

end SumsFractions
