import NondegenerateSums.Section3
import NondegenerateSums.Section4
import NondegenerateSums.Section5
import NondegenerateSums.AssemblyFractions

/-!
# The results of the paper without the intermediate hypotheses

Sections 4 and 5 were formalized without importing the sections on which they depend: each takes
the results it needs as hypotheses (`BlockHypothesis`, `TermsHypothesis` in `Section4.lean` and
`AssemblyFractions.lean`, `FractionsHypothesis` in `Section5.lean`). This file proves these
hypotheses from the sections that contain the results, and states the results of the paper
(see `Defs.lean` for the reference) with no hypothesis other than the two cited theorems.

* `blockHypothesis_of_section3`: `BlockHypothesis r` for every `r`, from `prop_block`
  (Proposition 3.3). The proof packs `X`, `Z` and the hypotheses that they are disjoint, cover
  `[2r]` and have `r` elements into the structure `Partition` of `Section3.lean`, and unfolds
  `Xi`, whose definition is the product written out in the conclusion of `prop_block`.
* `termsHypothesis_of_section3`: `TermsHypothesis r` for every `r`, from `lem_terms` (Lemma 3.4),
  with the exponents `eL X Z o` of `Section3.lean`.
* `prop_blockh_unconditional`: Proposition 4.7.
* `fractionsHypothesis_of_section3`, `thm_fractions`, `thm_fractions_equal`: Theorem 1.3. The
  first two are its first assertion, with the count named `fracCount` and written out; the third
  is its second assertion ("In particular").
* `assembly_lem_counts`: Lemma 5.2.
* `assembly_thm_equation`, `assembly_cor_equation`: Theorem 1.1 and Corollary 1.2, with the two
  hypotheses `hBK : BKHypothesis` and `hHB : HBHypothesis` of `Defs.lean`, which are the two cited
  theorems in the form in which the paper uses them.
* `BKHypothesisCited`, `HBHypothesisCited`, `bkHypothesis_of_cited`, `hbHypothesis_of_cited`,
  `assembly_thm_equation_cited`, `assembly_cor_equation_cited`: the two cited theorems in the
  form in which they are cited, the two forms used derived from them, and Theorem 1.1 and
  Corollary 1.2 with the cited forms as hypotheses.
* `thm_fractions_finite`, `Ir_finite`, `Fr_finite`, `Jr_finite`, `nu_finite`: the sets counted in
  these results are finite.

No axiom is declared in this file.
-/

namespace SumsFractions

open Finset

/-- `BlockHypothesis r` (the hypothesis of `prop_blockh` that stands for Proposition 3.3) from
`prop_block`.  `Xi` is unfolded: its definition is the product written out in the conclusion of
`prop_block`. -/
theorem blockHypothesis_of_section3 (r : ℕ) : BlockHypothesis r := by
  intro hr ε hε
  obtain ⟨C, hC, hbound⟩ := prop_block hr hε
  refine ⟨C, hC, fun B X Z peel o hdisj hunion hXcard hZcard => ?_⟩
  have h := hbound B ⟨X, Z, hdisj, hunion, hXcard, hZcard⟩ peel o
  unfold Xi
  refine h.trans_eq ?_
  ring

/-- `TermsHypothesis r` (the hypothesis of `prop_blockh` that stands for Lemma 3.4) from
`lem_terms`, with the exponents `eL X Z o`. -/
theorem termsHypothesis_of_section3 (r : ℕ) : TermsHypothesis r := by
  intro B X Z o hdisj hunion hXcard hZcard
  exact ⟨eL X Z o, fun L hL =>
    lem_terms B ⟨X, Z, hdisj, hunion, hXcard, hZcard⟩ o L hL⟩

/-- **Proposition 4.7.** For `r ≥ 3` and `ε > 0` there is `C > 0` such that for every
box `𝔅` and every `R ≥ 1` with `ϱ_b ≤ R` for all `b`,
`N(𝔅) ≤ C · Y^ε · R^{r-1} · ∏ n_b` (`k = 2r`, so `R^{r-1} = R^{k/2-1}`). -/
theorem prop_blockh_unconditional {r : ℕ} (hr : 3 ≤ r) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (B : Box (2 * r)),
      ∀ R : ℝ, 1 ≤ R → (∀ b, varrho B b ≤ R) →
      (boxCount B : ℝ) ≤ C * Ybox B ^ ε * R ^ (r - 1) * ∏ b, B.n b :=
  prop_blockh hr (blockHypothesis_of_section3 r)
    (termsHypothesis_of_section3 r)

/-- **Theorem 1.3**, first assertion, in the form `FractionsHypothesis` of `Section5.lean`
(the statement written out is `thm_fractions` below): `fractionsHypothesis_of_block_terms`
(`AssemblyFractions.lean`) applied to the two results above, for every `r`. -/
theorem fractionsHypothesis_of_section3 : FractionsHypothesis :=
  fractionsHypothesis_of_block_terms
    (fun r => blockHypothesis_of_section3 r)
    (fun r => termsHypothesis_of_section3 r)

/-- **Theorem 1.1.** For `r ≥ 2` and `ε > 0`,
`⌊N/6⌋ N^{r-2} ≤ F_r(N)` for `N ≥ 1`, and there is `C ≥ 0`, depending on `r` and `ε` only, with
`F_r(N) ≤ C N^{r-1+ε}` for `N ≥ 1`. The hypotheses are the two cited theorems, `hBK` and `hHB`,
and nothing else. -/
theorem assembly_thm_equation (hBK : BKHypothesis) (hHB : HBHypothesis) :
    ∀ r : ℕ, 2 ≤ r → ∀ ε : ℝ, 0 < ε →
      (∀ N : ℕ, 1 ≤ N → (N / 6) * N ^ (r - 2) ≤ Fr r N) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
        (Fr r N : ℝ) ≤ C * (N : ℝ) ^ ((r : ℝ) - 1 + ε) :=
  thm_equation hBK hHB fractionsHypothesis_of_section3

/-- **Corollary 1.2.** For `r ≥ 2` and `ε > 0`:
(i) `J_r(N) ≤ C N^{r-1+ε}` for `N ≥ 1`;
(ii) `⌊N/2⌋(⌊N/2⌋-1) ≤ J_3(N)` for all `N`, and `J_3(N) ≤ C N^{2+ε}` for `N ≥ 1`;
(iii) `|I_r(N) - r! N^r| ≤ C N^{r-1+ε}` for `N ≥ 1`;
with constants `C ≥ 0` depending on `r` and `ε` only. The hypotheses are the two cited theorems,
`hBK` and `hHB`, and nothing else. -/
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

/-! ## The statements of the paper, written out

The theorems below restate results proved above in the form in which the paper states them, so
that each can be compared with the paper without opening another file. Two short derivations are
new: the second assertion of Theorem 1.3 from the first (`thm_fractions_equal`), and the forms of
the two cited theorems that are used from the forms that are cited (`bkHypothesis_of_cited`,
`hbHypothesis_of_cited`). -/

/-- Theorem 1.3, first assertion, with the count and the two quantities `ρ*`, `Y*` written out
(`fracCount`, `RationalSolution`, `NonDegenerate`, `fracSum`, `rhoStar` and `YStar` unfolded): for
even `k ≥ 6` and `ε > 0` there is `C`, depending on `k` and `ε` only, such that for all real
`n_i ≥ 1`, `Q_i ≥ 1` the number of pairs `(a, q) ∈ ℤ^k × ℕ^k` with `q_i ≥ 1`, `(a_i, q_i) = 1`,
`∑_i a_i/q_i = 0`, no vanishing non-empty proper subsum, `0 < |a_i| ≤ n_i` and `q_i ≤ Q_i` is at
most `C (Y*)^ε (ρ*)^{k/2-1} ∏_i n_i`. -/
theorem thm_fractions {k : ℕ} (hk : Even k) (hk6 : 6 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ n Q : Fin k → ℝ, (∀ i, 1 ≤ n i) → (∀ i, 1 ≤ Q i) →
        (Nat.card {p : (Fin k → ℤ) × (Fin k → ℕ) //
          ((∀ i, 1 ≤ p.2 i) ∧ (∀ i, Nat.Coprime (p.1 i).natAbs (p.2 i)) ∧
            ∑ i, (p.1 i : ℚ) / (p.2 i : ℚ) = 0) ∧
          (∀ I : Finset (Fin k), I.Nonempty → I ≠ Finset.univ →
            ∑ i ∈ I, (p.1 i : ℚ) / (p.2 i : ℚ) ≠ 0) ∧
          ∀ i, 0 < |p.1 i| ∧ |(p.1 i : ℝ)| ≤ n i ∧ (p.2 i : ℝ) ≤ Q i} : ℝ) ≤
        C * (max 2 (max (⨆ i, Q i) (⨆ i, n i))) ^ ε *
          (max 1 (⨆ i, Q i / n i)) ^ ((k : ℝ) / 2 - 1) * ∏ i, n i :=
  fractionsHypothesis_of_section3 k hk hk6 ε hε

/-- Theorem 1.3, second assertion ("In particular"): for even `k ≥ 6` and `ε > 0` there is `C`,
depending on `k` and `ε` only, such that for all real `1 ≤ n ≤ Q` the number of pairs
`(a, q) ∈ ℤ^k × ℕ^k` with `q_i ≥ 1`, `(a_i, q_i) = 1`, `∑_i a_i/q_i = 0`, no vanishing non-empty
proper subsum, `0 < |a_i| ≤ n` and `q_i ≤ Q` is at most `C n^{k/2+1} Q^{k/2-1+ε}`. The count is
the one of `thm_fractions` with `n_i = n` and `Q_i = Q` for all `i`. -/
theorem thm_fractions_equal {k : ℕ} (hk : Even k) (hk6 : 6 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ n Q : ℝ, 1 ≤ n → n ≤ Q →
        (Nat.card {p : (Fin k → ℤ) × (Fin k → ℕ) //
          ((∀ i, 1 ≤ p.2 i) ∧ (∀ i, Nat.Coprime (p.1 i).natAbs (p.2 i)) ∧
            ∑ i, (p.1 i : ℚ) / (p.2 i : ℚ) = 0) ∧
          (∀ I : Finset (Fin k), I.Nonempty → I ≠ Finset.univ →
            ∑ i ∈ I, (p.1 i : ℚ) / (p.2 i : ℚ) ≠ 0) ∧
          ∀ i, 0 < |p.1 i| ∧ |(p.1 i : ℝ)| ≤ n ∧ (p.2 i : ℝ) ≤ Q} : ℝ) ≤
        C * n ^ ((k : ℝ) / 2 + 1) * Q ^ ((k : ℝ) / 2 - 1 + ε) := by
  obtain ⟨C, hC, h⟩ := thm_fractions hk hk6 hε
  refine ⟨C * 2 ^ ε, by positivity, fun n Q hn hnQ => ?_⟩
  have hQ : 1 ≤ Q := hn.trans hnQ
  have hn0 : 0 < n := by linarith
  have hQ0 : 0 < Q := by linarith
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hb := h (fun _ => n) (fun _ => Q) (fun _ => hn) (fun _ => hQ)
  have hrho : max 1 (⨆ _i : Fin k, Q / n) = Q / n := by
    rw [ciSup_const]
    exact max_eq_right ((one_le_div hn0).mpr hnQ)
  have hY : max 2 (max (⨆ _i : Fin k, Q) (⨆ _i : Fin k, n)) ≤ 2 * Q := by
    rw [ciSup_const, ciSup_const]
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  have hYpos : (0 : ℝ) < max 2 (max (⨆ _i : Fin k, Q) (⨆ _i : Fin k, n)) :=
    lt_of_lt_of_le two_pos (le_max_left _ _)
  have hYε : (max 2 (max (⨆ _i : Fin k, Q) (⨆ _i : Fin k, n))) ^ ε ≤ 2 ^ ε * Q ^ ε := by
    rw [← Real.mul_rpow (by norm_num) hQ0.le]
    exact Real.rpow_le_rpow hYpos.le hY hε.le
  have hprod : ∏ _i : Fin k, n = n ^ (k : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.rpow_natCast]
  rw [hrho, hprod] at hb
  have hnk : n ^ (k : ℝ) = n ^ ((k : ℝ) / 2 + 1) * n ^ ((k : ℝ) / 2 - 1) := by
    rw [← Real.rpow_add hn0]
    congr 1
    ring
  have hnpos : 0 < n ^ ((k : ℝ) / 2 - 1) := Real.rpow_pos_of_pos hn0 _
  refine hb.trans ?_
  calc C * (max 2 (max (⨆ _i : Fin k, Q) (⨆ _i : Fin k, n))) ^ ε *
          (Q / n) ^ ((k : ℝ) / 2 - 1) * n ^ (k : ℝ)
      ≤ C * (2 ^ ε * Q ^ ε) * (Q / n) ^ ((k : ℝ) / 2 - 1) * n ^ (k : ℝ) := by
        gcongr
    _ = C * 2 ^ ε * n ^ ((k : ℝ) / 2 + 1) * Q ^ ((k : ℝ) / 2 - 1 + ε) := by
        rw [Real.div_rpow hQ0.le hn0.le, Real.rpow_add hQ0, hnk]
        field_simp

/-- **Lemma 5.2.** For every `j ≥ 2` and `ε > 0` there is `C ≥ 0`, depending on `j` and `ε` only,
with `ν_j(N) ≤ C N^{θ_j+ε}` for `N ≥ 1`. The hypotheses are the two cited theorems, `hBK` and
`hHB`, and nothing else. -/
theorem assembly_lem_counts (hBK : BKHypothesis) (hHB : HBHypothesis) :
    ∀ j : ℕ, 2 ≤ j → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 1 ≤ N → (nu j N : ℝ) ≤ C * (N : ℝ) ^ (theta j + ε) :=
  lem_counts hBK hHB fractionsHypothesis_of_section3

/-! ## The two cited theorems in the form in which they are cited -/

/-- [BK, Theorem 3] as its source states it: for integers `Q ≥ 2` and `1 ≤ n ≤ Q` and odd
`k ≥ 3`, the number of solutions of `∑_i a_i/q_i ∈ ℤ` with `(a_i, q_i) = 1`, `|a_i| ≤ n` and
`q_i ≤ Q` is `≪ (log Q)^{O(1)} n^{(k+1)/2} Q^{(k-1)/2}`, the implied constants depending on `k`.
The hypothesis `BKHypothesis` of `Defs.lean` is the same bound for real `n`, `Q`;
`bkHypothesis_of_cited` derives it from this one. -/
def BKHypothesisCited : Prop :=
  ∀ j : ℕ, Odd j → 3 ≤ j →
    ∃ C : ℝ, ∃ A : ℕ, 0 ≤ C ∧
      ∀ n Q : ℕ, 1 ≤ n → n ≤ Q → 2 ≤ Q →
        (bkCount j (n : ℝ) (Q : ℝ) : ℝ) ≤
          C * (Real.log Q) ^ A * (n : ℝ) ^ ((j + 1) / 2) * (Q : ℝ) ^ ((j - 1) / 2)

/-- The count of [BK, Theorem 3] for real `n, Q ≥ 0` is the count for their integer parts: the
conditions `|a_i| ≤ n` and `q_i ≤ Q` on integers do not change. -/
theorem bkCount_floor (j : ℕ) {n Q : ℝ} (hn : 0 ≤ n) (hQ : 0 ≤ Q) :
    bkCount j n Q = bkCount j (⌊n⌋₊ : ℝ) (⌊Q⌋₊ : ℝ) := by
  unfold bkCount
  refine Nat.card_congr (Equiv.subtypeEquivRight fun p => ?_)
  have ha : ∀ i, |(p.1 i : ℝ)| ≤ n ↔ |(p.1 i : ℝ)| ≤ (⌊n⌋₊ : ℝ) := by
    intro i
    have h : |(p.1 i : ℝ)| = ((p.1 i).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      simp
    rw [h, Nat.cast_le, Nat.le_floor_iff hn]
  have hq : ∀ i, (p.2 i : ℝ) ≤ Q ↔ (p.2 i : ℝ) ≤ (⌊Q⌋₊ : ℝ) := by
    intro i
    rw [Nat.cast_le, Nat.le_floor_iff hQ]
  simp only [ha, hq]

/-- [BK, Theorem 3] for integers `n`, `Q` gives the same bound for real `n`, `Q` with
`1 ≤ n ≤ Q` and `Q ≥ 2`, with the same constants: pass to the integer parts. -/
theorem bkHypothesis_of_cited (h : BKHypothesisCited) : BKHypothesis := by
  intro j hodd hj
  obtain ⟨C, A, hC, hb⟩ := h j hodd hj
  refine ⟨C, A, hC, fun n Q hn hnQ hQ => ?_⟩
  have hn0 : 0 ≤ n := by linarith
  have hQ0 : 0 ≤ Q := by linarith
  have hfn : 1 ≤ ⌊n⌋₊ := Nat.le_floor (by simpa using hn)
  have hfQ : 2 ≤ ⌊Q⌋₊ := Nat.le_floor (by simpa using hQ)
  have hfnQ : ⌊n⌋₊ ≤ ⌊Q⌋₊ := Nat.floor_le_floor hnQ
  have h1 := hb ⌊n⌋₊ ⌊Q⌋₊ hfn hfnQ hfQ
  rw [bkCount_floor j hn0 hQ0]
  have hnle : (⌊n⌋₊ : ℝ) ≤ n := Nat.floor_le hn0
  have hQle : (⌊Q⌋₊ : ℝ) ≤ Q := Nat.floor_le hQ0
  have hfQr : (2 : ℝ) ≤ (⌊Q⌋₊ : ℝ) := by exact_mod_cast hfQ
  have hlog0 : 0 ≤ Real.log (⌊Q⌋₊ : ℝ) := Real.log_nonneg (by linarith)
  have hlog : Real.log (⌊Q⌋₊ : ℝ) ≤ Real.log Q := Real.log_le_log (by linarith) hQle
  have hlogQ : 0 ≤ Real.log Q := hlog0.trans hlog
  have h2 : Real.log (⌊Q⌋₊ : ℝ) ^ A ≤ Real.log Q ^ A := pow_le_pow_left₀ hlog0 hlog A
  have h3 : (⌊n⌋₊ : ℝ) ^ ((j + 1) / 2) ≤ n ^ ((j + 1) / 2) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hnle _
  have h4 : (⌊Q⌋₊ : ℝ) ^ ((j - 1) / 2) ≤ Q ^ ((j - 1) / 2) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hQle _
  have hA : 0 ≤ Real.log Q ^ A := pow_nonneg hlogQ A
  have hN : 0 ≤ n ^ ((j + 1) / 2) := pow_nonneg hn0 _
  refine h1.trans ?_
  exact mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left h2 hC) h3 (pow_nonneg (Nat.cast_nonneg _) _)
      (mul_nonneg hC hA))
    h4 (pow_nonneg (Nat.cast_nonneg _) _) (mul_nonneg (mul_nonneg hC hA) hN)

/-- The theorem of Heath-Brown [HB] in the form in which the proof of Lemma 5.2 cites it: the
number of integer points with coprime coordinates and `max_i |ξ_i| ≤ B` on Cayley's cubic surface
that lie on none of its lines is `≪ B (log B)^6`. It is stated for integers `B ≥ 2`, where
`log B > 0`. The hypothesis `HBHypothesis` of `Defs.lean` is the form `≪ B (log 2B)^6` for
`B ≥ 1`, which the paper derives from this one; `hbHypothesis_of_cited` is that derivation. -/
def HBHypothesisCited : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ B : ℕ, 2 ≤ B →
      (hbCount B : ℝ) ≤ C * (B : ℝ) * (Real.log B) ^ 6

/-- The step of the proof of Lemma 5.2 "as this number is bounded for bounded `B`, it is
`≪ B (log 2B)^6` for all `B ≥ 1`": the cited form of the theorem of Heath-Brown gives the form
used. Only the value `B = 1` is not covered by the cited form, and the constant is enlarged by
`hbCount 1 / (log 2)^6`. -/
theorem hbHypothesis_of_cited (h : HBHypothesisCited) : HBHypothesis := by
  obtain ⟨C, hC, hb⟩ := h
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl6 : 0 < Real.log 2 ^ 6 := by positivity
  refine ⟨C + hbCount 1 / Real.log 2 ^ 6, by positivity, fun B hB => ?_⟩
  rcases Nat.lt_or_ge B 2 with h1 | h2
  · have hB1 : B = 1 := by omega
    subst hB1
    have hmul : ((hbCount 1 : ℝ) / Real.log 2 ^ 6) * Real.log 2 ^ 6 = hbCount 1 := by
      field_simp
    have hnn : 0 ≤ C * Real.log 2 ^ 6 := by positivity
    have hexp : (C + (hbCount 1 : ℝ) / Real.log 2 ^ 6) * ((1 : ℕ) : ℝ) *
        Real.log (2 * ((1 : ℕ) : ℝ)) ^ 6 =
        C * Real.log 2 ^ 6 + ((hbCount 1 : ℝ) / Real.log 2 ^ 6) * Real.log 2 ^ 6 := by
      push_cast
      ring_nf
    rw [hexp, hmul]
    linarith
  · have hBr : (2 : ℝ) ≤ B := by exact_mod_cast h2
    have hlogB : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
    have hle : Real.log B ≤ Real.log (2 * B) :=
      Real.log_le_log (by linarith) (by linarith)
    have hpow : Real.log B ^ 6 ≤ Real.log (2 * B) ^ 6 := pow_le_pow_left₀ hlogB hle 6
    have hC' : C ≤ C + (hbCount 1 : ℝ) / Real.log 2 ^ 6 :=
      le_add_of_nonneg_right (by positivity)
    calc (hbCount B : ℝ) ≤ C * (B : ℝ) * Real.log B ^ 6 := hb B h2
      _ ≤ (C + (hbCount 1 : ℝ) / Real.log 2 ^ 6) * (B : ℝ) * Real.log (2 * B) ^ 6 := by
          gcongr

/-- **Theorem 1.1** with the two cited theorems in the form in which they are cited
(`BKHypothesisCited`, `HBHypothesisCited`): the same statement as `assembly_thm_equation`. -/
theorem assembly_thm_equation_cited (hBK : BKHypothesisCited) (hHB : HBHypothesisCited) :
    ∀ r : ℕ, 2 ≤ r → ∀ ε : ℝ, 0 < ε →
      (∀ N : ℕ, 1 ≤ N → (N / 6) * N ^ (r - 2) ≤ Fr r N) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
        (Fr r N : ℝ) ≤ C * (N : ℝ) ^ ((r : ℝ) - 1 + ε) :=
  assembly_thm_equation (bkHypothesis_of_cited hBK) (hbHypothesis_of_cited hHB)

/-- **Corollary 1.2** with the two cited theorems in the form in which they are cited
(`BKHypothesisCited`, `HBHypothesisCited`): the same statement as `assembly_cor_equation`. -/
theorem assembly_cor_equation_cited (hBK : BKHypothesisCited) (hHB : HBHypothesisCited) :
    ∀ r : ℕ, 2 ≤ r → ∀ ε : ℝ, 0 < ε →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
        (Jr r N : ℝ) ≤ C * (N : ℝ) ^ ((r : ℝ) - 1 + ε)) ∧
      ((∀ N : ℕ, (N / 2) * ((N / 2) - 1) ≤ Jr 3 N) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
          (Jr 3 N : ℝ) ≤ C * (N : ℝ) ^ (2 + ε)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
        |(Ir r N : ℝ) - (r.factorial : ℝ) * (N : ℝ) ^ r| ≤
          C * (N : ℝ) ^ ((r : ℝ) - 1 + ε)) :=
  assembly_cor_equation (bkHypothesis_of_cited hBK) (hbHypothesis_of_cited hHB)

/-! ## The sets counted are finite

`Nat.card` of an infinite type is `0`, so an upper bound for a count written with `Nat.card` would
say nothing if the type counted were infinite. The types counted in the results above are finite. -/

/-- The set counted in Theorem 1.3 (`thm_fractions`, `thm_fractions_equal`, `fracCount`) is finite,
for all real `n_i`, `Q_i`. -/
theorem thm_fractions_finite {k : ℕ} (n Q : Fin k → ℝ) :
    Finite {p : (Fin k → ℤ) × (Fin k → ℕ) //
      ((∀ i, 1 ≤ p.2 i) ∧ (∀ i, Nat.Coprime (p.1 i).natAbs (p.2 i)) ∧
          ∑ i, (p.1 i : ℚ) / (p.2 i : ℚ) = 0) ∧
        (∀ I : Finset (Fin k), I.Nonempty → I ≠ Finset.univ →
          ∑ i ∈ I, (p.1 i : ℚ) / (p.2 i : ℚ) ≠ 0) ∧
        ∀ i, 0 < |p.1 i| ∧ |(p.1 i : ℝ)| ≤ n i ∧ (p.2 i : ℝ) ≤ Q i} := by
  have hfin : ({p : (Fin k → ℤ) × (Fin k → ℕ) |
      ∀ i, |(p.1 i : ℝ)| ≤ n i ∧ (p.2 i : ℝ) ≤ Q i}).Finite := by
    refine Set.Finite.subset
      ((Fintype.piFinset fun i => Finset.Icc (-(⌊n i⌋₊ : ℤ)) (⌊n i⌋₊ : ℤ)) ×ˢ
        (Fintype.piFinset fun i => Finset.range (⌊Q i⌋₊ + 1))).finite_toSet ?_
    intro p hp
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Fintype.mem_piFinset,
      Finset.mem_Icc, Finset.mem_range]
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have h := (hp i).1
      have h2 : ((p.1 i).natAbs : ℝ) ≤ n i := by
        rw [Nat.cast_natAbs, Int.cast_abs]
        exact h
      have h3 : (p.1 i).natAbs ≤ ⌊n i⌋₊ := Nat.le_floor h2
      have h4 : |p.1 i| ≤ (⌊n i⌋₊ : ℤ) := by
        rw [Int.abs_eq_natAbs]
        exact_mod_cast h3
      exact abs_le.mp h4
    · exact Nat.lt_succ_of_le (Nat.le_floor (hp i).2)
  have := hfin.to_subtype
  refine Finite.of_injective
    (fun p => (⟨p.1, fun i => ⟨(p.2.2.2 i).2.1, (p.2.2.2 i).2.2⟩⟩ :
      {p : (Fin k → ℤ) × (Fin k → ℕ) | ∀ i, |(p.1 i : ℝ)| ≤ n i ∧ (p.2 i : ℝ) ≤ Q i})) ?_
  intro a b h
  have h' := congrArg Subtype.val h
  exact Subtype.ext h'

/-- The set counted by `I_r(N)` is finite. -/
theorem Ir_finite (r N : ℕ) :
    Finite {p : (Fin r → ℕ) × (Fin r → ℕ) // EqSolution r N p.1 p.2} :=
  s5_finite_solutions fun _ hp => hp

/-- The set counted by `F_r(N)` is finite. -/
theorem Fr_finite (r N : ℕ) :
    Finite {p : (Fin r → ℕ) × (Fin r → ℕ) // EqSolution r N p.1 p.2 ∧ ¬Trivial p.1 p.2} :=
  s5_finite_solutions fun _ hp => hp.1

/-- The set counted by `J_r(N)` is finite. -/
theorem Jr_finite (r N : ℕ) :
    Finite {p : (Fin r → ℕ) × (Fin r → ℕ) // EqSolution r N p.1 p.2 ∧ Irreducible p.1 p.2} :=
  s5_finite_solutions fun _ hp => hp.1

/-- The set counted by `ν_j(N)` is finite. -/
theorem nu_finite (j N : ℕ) :
    Finite {p : (Fin j → ℤ) × (Fin j → ℕ) //
      (∀ i, p.1 i = 1 ∨ p.1 i = -1) ∧ (∀ i, 1 ≤ p.2 i ∧ p.2 i ≤ N) ∧
      NonDegenerate p.1 p.2 ∧ fracSum p.1 p.2 Finset.univ = 0} :=
  s5c_finite_nu j N

end SumsFractions
