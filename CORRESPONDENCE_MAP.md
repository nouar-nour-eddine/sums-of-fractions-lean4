# Correspondence between the paper and its Lean formalization

**Paper.** Nour Eddine Nouar, *Non-degenerate sums of fractions and a symmetric equation with reciprocals*, [doi:10.5281/zenodo.25550487](https://doi.org/10.5281/zenodo.25550487), version 1. The numbers of sections, results and equations below are those of this version.

**Formalization.** https://github.com/nouar-nour-eddine/sums-of-fractions-lean4 at commit `8230272c72c5613d4e8fd12d51316178af6d63ee`. This is version 0.1.0 of the formalization. This version is archived at [doi:10.5281/zenodo.25564677](https://doi.org/10.5281/zenodo.25564677). Lean toolchain `leanprover/lean4:v4.37.0-rc1`, Mathlib at the tag `v4.37.0-rc1`. All declarations are in the namespace `SumsFractions`. Every link below points to a line of this commit.

## 1. What the formalization establishes, and what it does not

Each theorem listed in this document is proved in Lean 4 with Mathlib from the hypotheses written in its statement. The proofs are checked by Lean when the project is built.

Theorem 1.3 and all the results of Sections 2 to 4 of the paper are proved without hypotheses. Theorem 1.1, Corollary 1.2 and Lemma 5.2 are proved under two hypotheses, `BKHypothesis` and `HBHypothesis`. These are the two theorems of other authors that the paper cites in the proof of Lemma 5.2: [BK, Theorem 3] of Bloom and Kuperberg, and the theorem of Heath-Brown on Cayley's cubic surface. They are hypotheses written in the statements, not axioms (Section 5). The paper states the three results without hypotheses; in Lean they are implications.

The formalization does not establish:

- that the Lean statements say what the paper says. This is a matter of reading; Sections 3 to 5 put the two texts side by side to make that reading short;
- the two cited theorems;
- the proofs as they are written in the paper. The formal proof follows the same route (Section 7 lists the intermediate statements; Section 8 says where it departs from it), but what Lean checks is the formal proof;
- the parts of the paper listed in Section 8;
- anything about the novelty of the results.

## 2. How to read this document

To be convinced that the main results hold as they are stated in the paper, it suffices to compare:

- the 4 statements of Section 3 (36 lines of Lean);
- the 11 definitions of Section 4 (40 lines of Lean), which are all the definitions of the project on which those statements depend;
- the two hypotheses of Section 5.

The other 15 numbered results, in 19 declarations, and the other 39 definitions of `Defs.lean` (Section 7) are intermediate. Their agreement with the paper is not needed for the correctness of the main results, because the proofs are checked by Lean; they are listed to show that the formalization follows the paper.

Reading the Lean text:

- "X ≪\_{r,ε} Y" is written `∀ r, … → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ N, … → X ≤ C * Y`: the constant `C` comes after the parameters on which it may depend and before all the other variables.
- `(N : ℝ)` is the natural number `N` regarded as a real number; `(p.1 i : ℚ)` is the integer `p.1 i` regarded as a rational number.
- `Fin k` is the set {0, …, k − 1}, which stands for the paper's [k] = {1, …, k}; a k-tuple is a function on `Fin k`, and `∑ i, f i` and `∏ i, f i` are the sum and the product over all i.
- `Finset (Fin k)` is the type of the subsets of [k].
- `Nat.card {p : T // P p}` is the number of the `p` of type `T` with the property `P p`.
- `x ^ y` with a real exponent is the real power; `Real.log` is the natural logarithm; `r.factorial` is r!.

## 3. The main statements

### Theorem 1.1

**Paper.**

> For every integer r ≥ 2 and every ε > 0,
>
> &nbsp;&nbsp;&nbsp;&nbsp;⌊N/6⌋·N^(r−2) ≤ F\_r(N) ≪\_{r,ε} N^(r−1+ε) &nbsp; (N ≥ 1).

**Lean.** [`assembly_thm_equation`][assembly_thm_equation] (`Assembly.lean`, line 84)

```lean
theorem assembly_thm_equation (hBK : BKHypothesis) (hHB : HBHypothesis) :
    ∀ r : ℕ, 2 ≤ r → ∀ ε : ℝ, 0 < ε →
      (∀ N : ℕ, 1 ≤ N → (N / 6) * N ^ (r - 2) ≤ Fr r N) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
        (Fr r N : ℝ) ≤ C * (N : ℝ) ^ ((r : ℝ) - 1 + ε)
```

**Reading notes.**

- Two clauses joined by `∧`: the lower bound, an inequality between natural numbers, and the upper bound.
- `N / 6` is the division of natural numbers, which is ⌊N/6⌋.
- `Fr r N` is F_r(N) (Section 4).
- In the upper bound the constant `C` is quantified after `r` and `ε` and before `N`: it depends on r and ε only.
- `hBK` and `hHB` are the two cited theorems, as hypotheses (Section 5). The paper states the theorem without hypotheses and cites the two theorems in the proof.

### Corollary 1.2

**Paper.**

> Let r ≥ 2 be an integer and ε > 0. Then, for N ≥ 1,
>
> (i) J\_r(N) ≪\_{r,ε} N^(r−1+ε);
>
> (ii) ⌊N/2⌋·(⌊N/2⌋ − 1) ≤ J\_3(N) ≪\_ε N^(2+ε), so that J\_3(N) = N^(2+o(1));
>
> (iii) I\_r(N) = r!·N^r + O\_{r,ε}(N^(r−1+ε)).

**Lean.** [`assembly_cor_equation`][assembly_cor_equation] (`Assembly.lean`, line 97)

```lean
theorem assembly_cor_equation (hBK : BKHypothesis) (hHB : HBHypothesis) :
    ∀ r : ℕ, 2 ≤ r → ∀ ε : ℝ, 0 < ε →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
        (Jr r N : ℝ) ≤ C * (N : ℝ) ^ ((r : ℝ) - 1 + ε)) ∧
      ((∀ N : ℕ, (N / 2) * ((N / 2) - 1) ≤ Jr 3 N) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
          (Jr 3 N : ℝ) ≤ C * (N : ℝ) ^ (2 + ε)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
        |(Ir r N : ℝ) - (r.factorial : ℝ) * (N : ℝ) ^ r| ≤
          C * (N : ℝ) ^ ((r : ℝ) - 1 + ε))
```

**Reading notes.**

- Three clauses joined by `∧`, (i), (ii), (iii); the clause (ii) has two parts, the lower and the upper bound.
- In (ii) the lower bound is an inequality between natural numbers, for every N. `N / 2` is ⌊N/2⌋. The subtraction of natural numbers stops at 0, and this changes nothing: for N ≤ 1 the factor `N / 2` is 0, as ⌊N/2⌋ is.
- The upper bound of (ii) is stated for the `ε` of the corollary; r does not occur in it.
- The consequence "so that J_3(N) = N^(2+o(1))" of (ii) is not a separate declaration.
- In (iii) the O-term is a bound for the absolute value of the difference.
- Each constant `C` depends on r and ε only.

### Theorem 1.3

**Paper.**

> Let k ≥ 6 be even, let nᵢ ≥ 1 and Qᵢ ≥ 1 be real numbers, 1 ≤ i ≤ k, and put
>
> &nbsp;&nbsp;&nbsp;&nbsp;ρ\* = max(1, maxᵢ Qᵢ/nᵢ), &nbsp; Y\* = max(2, Q₁, …, Q\_k, n₁, …, n\_k).
>
> For every ε > 0 the number of non-degenerate solutions (a, q) ∈ ℤ^k × ℕ^k of
>
> &nbsp;&nbsp;&nbsp;&nbsp;Σᵢ aᵢ/qᵢ = 0, &nbsp; qᵢ ≤ Qᵢ, &nbsp; (aᵢ, qᵢ) = 1, &nbsp; 0 < |aᵢ| ≤ nᵢ,
>
> is ≪\_{k,ε} (Y\*)^ε·(ρ\*)^(k/2−1)·∏ᵢ nᵢ. In particular, for nᵢ = n and Qᵢ = Q with 1 ≤ n ≤ Q, it is ≪\_{k,ε} n^(k/2+1)·Q^(k/2−1+ε).

**Lean.** [`thm_fractions`][thm_fractions] (`Assembly.lean`, line 123)

```lean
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
          (max 1 (⨆ i, Q i / n i)) ^ ((k : ℝ) / 2 - 1) * ∏ i, n i
```

**Reading notes.**

- The statement uses no definition of the project: the count, ρ* and Y* are written out.
- `p` is the pair (a, q): `p.1 i` is aᵢ, an integer, and `p.2 i` is qᵢ, a natural number with `1 ≤ p.2 i` (ℕ in the paper is the set of positive integers).
- The three conditions in the first pair of parentheses are: qᵢ ≥ 1; (aᵢ, qᵢ) = 1, written with the absolute value of aᵢ; Σᵢ aᵢ/qᵢ = 0, the fractions being added in ℚ.
- The next condition is non-degeneracy (Section 1.2 of the paper): the sum over `I` is not 0 for every non-empty `I` other than the whole of the index set.
- `⨆ i, Q i` is the maximum of the Qᵢ: the supremum of finitely many real numbers, of which there is at least one since k ≥ 6. So `max 2 (max (⨆ i, Q i) (⨆ i, n i))` is Y* and `max 1 (⨆ i, Q i / n i)` is ρ*.
- The number of solutions is `Nat.card` of the type of the solutions, which is finite (Section 6).
- The constant `C` is quantified after `k` and `ε` and before `n` and `Q`.
- The paper proves the theorem in Section 4.6. The same statement with the count and the two maxima under their names (`fracCount`, `rhoStar`, `YStar`) is [`fractionsHypothesis_of_section3`][fractionsHypothesis_of_section3].

The second assertion ("In particular"): [`thm_fractions_equal`][thm_fractions_equal] (`Assembly.lean`, line 141)

```lean
theorem thm_fractions_equal {k : ℕ} (hk : Even k) (hk6 : 6 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ n Q : ℝ, 1 ≤ n → n ≤ Q →
        (Nat.card {p : (Fin k → ℤ) × (Fin k → ℕ) //
          ((∀ i, 1 ≤ p.2 i) ∧ (∀ i, Nat.Coprime (p.1 i).natAbs (p.2 i)) ∧
            ∑ i, (p.1 i : ℚ) / (p.2 i : ℚ) = 0) ∧
          (∀ I : Finset (Fin k), I.Nonempty → I ≠ Finset.univ →
            ∑ i ∈ I, (p.1 i : ℚ) / (p.2 i : ℚ) ≠ 0) ∧
          ∀ i, 0 < |p.1 i| ∧ |(p.1 i : ℝ)| ≤ n ∧ (p.2 i : ℝ) ≤ Q} : ℝ) ≤
        C * n ^ ((k : ℝ) / 2 + 1) * Q ^ ((k : ℝ) / 2 - 1 + ε)
```

The count is the one above with `n i` and `Q i` replaced by `n` and `Q`.

## 4. The definitions used by the main statements

These are the 11 definitions of the project that occur in the statements of Section 3, directly or through one another. Theorem 1.3 uses none. For each: the paper's definition, the Lean text, and a note where the Lean text is not a word-for-word transcription.

### The equation with reciprocals (Section 1.1)

**(1.1): 1/x₁ + … + 1/x\_r = 1/y₁ + … + 1/y\_r with 1 ≤ xᵢ, yᵢ ≤ N, in integers xᵢ, yᵢ.** — [`Defs.lean:309`][EqSolution]

```lean
def EqSolution (r N : ℕ) (x y : Fin r → ℕ) : Prop :=
  (∀ i, 1 ≤ x i ∧ x i ≤ N) ∧ (∀ i, 1 ≤ y i ∧ y i ≤ N) ∧
    (∑ i, (1 : ℚ) / (x i : ℚ)) = ∑ i, (1 : ℚ) / (y i : ℚ)
```

*Note.* The two sums are equal as rational numbers.

**A solution (x, y) is trivial if (y₁, …, y\_r) is a permutation of (x₁, …, x\_r).** — [`Defs.lean:315`][Trivial]

```lean
def Trivial {r : ℕ} (x y : Fin r → ℕ) : Prop :=
  ∃ σ : Equiv.Perm (Fin r), ∀ i, y i = x (σ i)
```

**A solution is irreducible if no xᵢ is equal to a yⱼ.** — [`Defs.lean:319`][Irreducible]

```lean
def Irreducible {r : ℕ} (x y : Fin r → ℕ) : Prop :=
  ∀ i j, x i ≠ y j
```

**I\_r(N), the number of all solutions.** — [`Defs.lean:323`][Ir]

```lean
def Ir (r N : ℕ) : ℕ :=
  Nat.card {p : (Fin r → ℕ) × (Fin r → ℕ) // EqSolution r N p.1 p.2}
```

*Note.* `p` is the pair (x, y). The type counted is finite: [`Ir_finite`][Ir_finite].

**F\_r(N), the number of the non-trivial solutions.** — [`Defs.lean:327`][Fr]

```lean
def Fr (r N : ℕ) : ℕ :=
  Nat.card {p : (Fin r → ℕ) × (Fin r → ℕ) //
    EqSolution r N p.1 p.2 ∧ ¬Trivial p.1 p.2}
```

*Note.* The type counted is finite: [`Fr_finite`][Fr_finite].

**J\_r(N), the number of the irreducible solutions.** — [`Defs.lean:332`][Jr]

```lean
def Jr (r N : ℕ) : ℕ :=
  Nat.card {p : (Fin r → ℕ) × (Fin r → ℕ) //
    EqSolution r N p.1 p.2 ∧ Irreducible p.1 p.2}
```

*Note.* The type counted is finite: [`Jr_finite`][Jr_finite].

### The two hypotheses (Section 5 of this document)

**The subsum Σ\_{i ∈ I} aᵢ/qᵢ.** — [`Defs.lean:57`][fracSum]

```lean
def fracSum (a : Fin k → ℤ) (q : Fin k → ℕ) (I : Finset (Fin k)) : ℚ :=
  ∑ i ∈ I, (a i : ℚ) / (q i : ℚ)
```

**The number of solutions of Σᵢ aᵢ/qᵢ ∈ ℤ with (aᵢ, qᵢ) = 1, |aᵢ| ≤ n and qᵢ ≤ Q.** — [`Defs.lean:370`][bkCount]

```lean
def bkCount (j : ℕ) (n Q : ℝ) : ℕ :=
  Nat.card {p : (Fin j → ℤ) × (Fin j → ℕ) //
    (∀ i, 1 ≤ p.2 i) ∧ (∀ i, Nat.Coprime (p.1 i).natAbs (p.2 i)) ∧
    (∀ i, |(p.1 i : ℝ)| ≤ n) ∧ (∀ i, (p.2 i : ℝ) ≤ Q) ∧
    ∃ m : ℤ, fracSum p.1 p.2 Finset.univ = (m : ℚ)}
```

*Note.* The index set has j elements; "∈ ℤ" is written "equal to an integer m".

**[BK, Theorem 3]: for odd k ≥ 3 this number is ≪\_k (log Q)^(O\_k(1))·n^((k+1)/2)·Q^((k−1)/2).** — [`Defs.lean:385`][BKHypothesis]

```lean
def BKHypothesis : Prop :=
  ∀ j : ℕ, Odd j → 3 ≤ j →
    ∃ C : ℝ, ∃ A : ℕ, 0 ≤ C ∧
      ∀ n Q : ℝ, 1 ≤ n → n ≤ Q → 2 ≤ Q →
        (bkCount j n Q : ℝ) ≤
          C * (Real.log Q) ^ A * n ^ ((j + 1) / 2) * Q ^ ((j - 1) / 2)
```

*Note.* `j` is the k of the paper. `(j + 1) / 2` and `(j - 1) / 2` are divisions of natural numbers, exact because j is odd.

**The number of integer points with coprime coordinates and maxᵢ |ξᵢ| ≤ B on Cayley's cubic surface Σᵢ ∏\_{i′≠i} Xᵢ′ = 0 that lie on none of its nine lines Xᵢ = Xᵢ′ = 0 and Xᵢ₁ + Xᵢ₂ = Xᵢ₃ + Xᵢ₄ = 0.** — [`Defs.lean:399`][hbCount]

```lean
def hbCount (B : ℕ) : ℕ :=
  Nat.card {ξ : Fin 4 → ℤ //
    (∀ i, 0 < |ξ i| ∧ |ξ i| ≤ (B : ℤ)) ∧
    (∑ i, ∏ i' ∈ Finset.univ \ {i}, ξ i') = 0 ∧
    (∀ d : ℕ, (∀ i, (d : ℤ) ∣ ξ i) → d = 1) ∧
    ¬(ξ 0 + ξ 1 = 0 ∧ ξ 2 + ξ 3 = 0) ∧
    ¬(ξ 0 + ξ 2 = 0 ∧ ξ 1 + ξ 3 = 0) ∧
    ¬(ξ 0 + ξ 3 = 0 ∧ ξ 1 + ξ 2 = 0)}
```

*Note.* The indices 0, 1, 2, 3 stand for 1, 2, 3, 4. The six lines Xᵢ = Xᵢ′ = 0 are excluded by the condition 0 < |ξᵢ| for all i: on the surface, a point with one coordinate 0 has a second coordinate 0. The other three lines are the three conditions written last.

**This number is ≪ B(log 2B)⁶ for all B ≥ 1 (proof of Lemma 5.2).** — [`Defs.lean:414`][HBHypothesis]

```lean
def HBHypothesis : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ B : ℕ, 1 ≤ B →
      (hbCount B : ℝ) ≤ C * (B : ℝ) * (Real.log (2 * B)) ^ 6
```

## 5. The two cited theorems

Each cited theorem appears in two forms: the form in which its source states it, and the form in which the proof of Lemma 5.2 uses it. The second is derived from the first in Lean, and Theorem 1.1 and Corollary 1.2 are also stated with the first.

### 5.1 Bloom and Kuperberg: sums of an odd number of fractions

**Published statement.** T. F. Bloom and V. Kuperberg, *Odd moments and adding fractions*, arXiv:2312.09021, Theorem 3:

> Let Q ≥ 2 and 1 ≤ n ≤ Q be integers, and let k ≥ 3 be an odd integer. The number of solutions to a₁/q₁ + ⋯ + a\_k/q\_k ∈ ℤ where gcd(aᵢ, qᵢ) = 1 for 1 ≤ i ≤ k, with |aᵢ| ≤ n and qᵢ ≤ Q for 1 ≤ i ≤ k, is ≪ (log Q)^(O(1))·n^((k+1)/2)·Q^((k−1)/2).

**In the paper.** Section 1.2 quotes the bound, for the number of all solutions with (aᵢ, qᵢ) = 1, |aᵢ| ≤ n ≤ Q and qᵢ ≤ Q. The proof of Lemma 5.2 uses it for odd j with n = 1 and Q = N ≥ 2.

**In Lean.**

| Declaration | Location | Content |
|---|---|---|
| `bkCount` | [`Defs.lean:370`][bkCount] | the number of solutions, for real n and Q |
| `BKHypothesisCited` | [`Assembly.lean:201`][BKHypothesisCited] | the published statement: integers n and Q with 1 ≤ n ≤ Q and Q ≥ 2 |
| `BKHypothesis` | [`Defs.lean:385`][BKHypothesis] | the same bound for real n and Q with 1 ≤ n ≤ Q and Q ≥ 2; the form used |
| `bkCount_floor` | [`Assembly.lean:210`][bkCount_floor] | for real n, Q ≥ 0 the number of solutions is the number for ⌊n⌋ and ⌊Q⌋, proved |
| `bkHypothesis_of_cited` | [`Assembly.lean:227`][bkHypothesis_of_cited] | `BKHypothesisCited` implies `BKHypothesis`, proved |

```lean
def BKHypothesisCited : Prop :=
  ∀ j : ℕ, Odd j → 3 ≤ j →
    ∃ C : ℝ, ∃ A : ℕ, 0 ≤ C ∧
      ∀ n Q : ℕ, 1 ≤ n → n ≤ Q → 2 ≤ Q →
        (bkCount j (n : ℝ) (Q : ℝ) : ℝ) ≤
          C * (Real.log Q) ^ A * (n : ℝ) ^ ((j + 1) / 2) * (Q : ℝ) ^ ((j - 1) / 2)
```

**Left to the reader.** That `BKHypothesisCited` is the published statement. The implied constants of the published statement depend on k; in Lean, `C` and the exponent `A` of the logarithm are chosen after `j`. A solution with some aᵢ = 0 has qᵢ = 1 and is counted, in the published statement and in `bkCount`.

### 5.2 Heath-Brown: rational points on Cayley's cubic surface

**Published statement.** D. R. Heath-Brown, *The density of rational points on Cayley's cubic surface*, Proceedings of the Session in Analytic Number Theory and Diophantine Equations, Bonner Math. Schriften 360, Univ. Bonn, 2003; quoted here from arXiv:math/0210333, Introduction. With U the complement of the nine lines in the surface,

> N(B) = #{x ∈ ℤ⁴ : x ∈ U, max |xᵢ| ≤ B, x primitive},
>
> where x is primitive if h.c.f.(x₁, x₂, x₃, x₄) = 1; and
>
> **Theorem.** B(log B)⁶ ≪ N(B) ≪ B(log B)⁶.

**In the paper (proof of Lemma 5.2).** "Heath-Brown proved that the number of such points with coprime coordinates and maxᵢ |ξᵢ| ≤ B is ≪ B(log B)⁶; as this number is bounded for bounded B, it is ≪ B(log 2B)⁶ for all B ≥ 1."

**In Lean.**

| Declaration | Location | Content |
|---|---|---|
| `hbCount` | [`Defs.lean:399`][hbCount] | N(B), for a natural number B (Section 4) |
| `HBHypothesisCited` | [`Assembly.lean:262`][HBHypothesisCited] | the upper bound N(B) ≤ C·B·(log B)⁶ for B ≥ 2 |
| `HBHypothesis` | [`Defs.lean:414`][HBHypothesis] | N(B) ≤ C·B·(log 2B)⁶ for B ≥ 1; the form used |
| `hbHypothesis_of_cited` | [`Assembly.lean:271`][hbHypothesis_of_cited] | `HBHypothesisCited` implies `HBHypothesis`, proved |

```lean
def HBHypothesisCited : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ B : ℕ, 2 ≤ B →
      (hbCount B : ℝ) ≤ C * (B : ℝ) * (Real.log B) ^ 6
```

**Left to the reader.** That `HBHypothesisCited` is the published upper bound. The published bound is a statement for large B; `HBHypothesisCited` is stated for every integer B ≥ 2. On a bounded range of B the count is bounded and B(log B)⁶ ≥ 2(log 2)⁶ > 0, so the two differ only in the constant. That `hbCount B` counts the points of U is the note to `hbCount` in Section 4.

### 5.3 The main results with the cited forms

| Declaration | Location | Content |
|---|---|---|
| `assembly_thm_equation_cited` | [`Assembly.lean:302`][assembly_thm_equation_cited] | Theorem 1.1 under `BKHypothesisCited` and `HBHypothesisCited` |
| `assembly_cor_equation_cited` | [`Assembly.lean:311`][assembly_cor_equation_cited] | Corollary 1.2 under `BKHypothesisCited` and `HBHypothesisCited` |

Each has, word for word, the statement of the theorem of Section 3 after the two hypotheses; the generator of this document checks it.

## 6. Lean conventions that could hide a difference

In Lean every expression has a value, including some that are undefined on paper. The cases that occur in Sections 3 and 4:

| Convention | Where it occurs | Why it changes nothing here |
|---|---|---|
| `Nat.card` of an infinite type is 0 | the counts of Theorem 1.3, [`Ir`][Ir], [`Fr`][Fr], [`Jr`][Jr] | The types counted are finite: theorems [`thm_fractions_finite`][thm_fractions_finite], [`Ir_finite`][Ir_finite], [`Fr_finite`][Fr_finite], [`Jr_finite`][Jr_finite]. An upper bound for a count that is 0 by this convention would say nothing. (In the hypotheses the convention could only make a hypothesis easier to satisfy.) |
| `x / 0 = 0` | the fractions aᵢ/qᵢ, 1/xᵢ, 1/yᵢ and Qᵢ/nᵢ | No denominator is 0: `1 ≤ p.2 i` is among the conditions of each count, `1 ≤ x i` and `1 ≤ y i` are in `EqSolution`, and nᵢ ≥ 1. |
| division of natural numbers is rounded down | `N / 6`, `N / 2`; `(j + 1) / 2`, `(j - 1) / 2` | The first two are the integer parts of the paper. The last two are exact, j being odd. |
| subtraction of natural numbers stops at 0 | `r - 2`, `(N / 2) - 1` | r ≥ 2; for N ≤ 1 the product ⌊N/2⌋(⌊N/2⌋ − 1) is 0 with either reading. |
| `⨆` of a family of real numbers that is empty or unbounded is 0 | `⨆ i, Q i`, `⨆ i, n i`, `⨆ i, Q i / n i` | The index set `Fin k` is finite and, as k ≥ 6, not empty; the supremum is the maximum. |
| `Real.log x` is defined for x ≤ 0, and `x ^ y` for real y and x ≤ 0 | `Real.log Q`, `Real.log (2 * B)`, `Real.log B`; the powers of N, of n, Q, and of the two maxima | Q ≥ 2 and B ≥ 1 (B ≥ 2 for `Real.log B`); N ≥ 1, n ≥ 1, Q ≥ 1, and the maxima are at least 2 and at least 1. |

The finiteness theorems named in the table are stated as follows. In each, the type is, word for word, the type counted in the statement or definition concerned; the generator of this document checks it.

[`thm_fractions_finite`][thm_fractions_finite] (`Assembly.lean`, line 330)

```lean
theorem thm_fractions_finite {k : ℕ} (n Q : Fin k → ℝ) :
    Finite {p : (Fin k → ℤ) × (Fin k → ℕ) //
      ((∀ i, 1 ≤ p.2 i) ∧ (∀ i, Nat.Coprime (p.1 i).natAbs (p.2 i)) ∧
          ∑ i, (p.1 i : ℚ) / (p.2 i : ℚ) = 0) ∧
        (∀ I : Finset (Fin k), I.Nonempty → I ≠ Finset.univ →
          ∑ i ∈ I, (p.1 i : ℚ) / (p.2 i : ℚ) ≠ 0) ∧
        ∀ i, 0 < |p.1 i| ∧ |(p.1 i : ℝ)| ≤ n i ∧ (p.2 i : ℝ) ≤ Q i}
```

[`Ir_finite`][Ir_finite] (`Assembly.lean`, line 365)

```lean
theorem Ir_finite (r N : ℕ) :
    Finite {p : (Fin r → ℕ) × (Fin r → ℕ) // EqSolution r N p.1 p.2}
```

[`Fr_finite`][Fr_finite] (`Assembly.lean`, line 370)

```lean
theorem Fr_finite (r N : ℕ) :
    Finite {p : (Fin r → ℕ) × (Fin r → ℕ) // EqSolution r N p.1 p.2 ∧ ¬Trivial p.1 p.2}
```

[`Jr_finite`][Jr_finite] (`Assembly.lean`, line 375)

```lean
theorem Jr_finite (r N : ℕ) :
    Finite {p : (Fin r → ℕ) × (Fin r → ℕ) // EqSolution r N p.1 p.2 ∧ Irreducible p.1 p.2}
```

In the intermediate statements of Section 7 the counts are cardinalities of finite sets (`Finset`), or `Nat.card` of types that are finite: the type counted by `nu` ([`nu_finite`][nu_finite]), and the type counted by `boxCount`, which is in bijection with the finite set `boxSolutions` ([`boxCount_eq_card_boxSolutions`][boxCount_eq_card_boxSolutions]).

## 7. Intermediate results and the other definitions

| Paper | Lean declaration | Location | Note |
|---|---|---|---|
| Lemma 2.1 | `lem_factors_i`, `lem_factors_ii_chain`, `lem_factors_ii_coprime`, `lem_factors_iii` | [`Section2.lean:260`][lem_factors_i], [`Section2.lean:331`][lem_factors_ii_chain], [`Section2.lean:348`][lem_factors_ii_coprime], [`Section2.lean:415`][lem_factors_iii] | Four declarations: (i); the two assertions of (ii); (iii). |
| Lemma 2.2 | `lem_crossden` | [`Section2.lean:510`][lem_crossden] |  |
| Lemma 2.3 | `lem_lattice` | [`Section2.lean:1035`][lem_lattice] | The points counted are the finite set `latticePoints H U V` (`mem_latticePoints`). The proof is not the paper's (Section 8). |
| Lemma 3.1 | `lem_sideA` | [`Section3.lean:4138`][lem_sideA] | The families counted are the finite set `sideAFamilies` (`mem_sideAFamilies`, `SideACond`). |
| Lemma 3.2 | `lem_sideB` | [`Section3.lean:6233`][lem_sideB] | The families counted are the finite set `sideBFamilies` (`mem_sideBFamilies`, `SideBCond`). |
| Proposition 3.3 | `prop_block` | [`Section3.lean:6862`][prop_block] | Ξ is written out, term for term as in the definition `Xi`. |
| Lemma 3.4 | `lem_terms` | [`Section3.lean:7062`][lem_terms] | With the exponents `eL`, the formula of the paper's proof. |
| Proposition 4.1 | `prop_choice` | [`Section4.lean:1465`][prop_choice] | The conclusion is `sec4_ChoiceConclusion`. |
| Lemma 4.2 | `lem_exchange` | [`Section4.lean:195`][lem_exchange] |  |
| Lemma 4.3 | `lem_one` | [`Section4.lean:249`][lem_one] |  |
| Lemma 4.4 | `lem_reduction` | [`Section4.lean:340`][lem_reduction] | The statement (C_r) is `CrStatement r`. |
| Proposition 4.5 | `prop_Cr` | [`Section4.lean:1445`][prop_Cr] |  |
| Proposition 4.7 | `prop_blockh_unconditional` | [`Assembly.lean:65`][prop_blockh_unconditional] |  |
| Lemma 5.1 | `lem_blocks`, `lem_blocks_J` | [`Section5.lean:764`][lem_blocks], [`Section5.lean:796`][lem_blocks_J] | Two declarations, for F_r and for J_r. The partitions are `blockPartitions r` and `blockPartitions3 r`. |
| Lemma 5.2 | `assembly_lem_counts` | [`Assembly.lean:189`][assembly_lem_counts] | Hypotheses `BKHypothesis` and `HBHypothesis`. |

**How the files depend on one another.** `Section4.lean` does not import `Section3.lean`, and `Section5.lean` imports neither. A result of these files that needs a result of an earlier section takes it as a hypothesis: [`BlockHypothesis`][BlockHypothesis] and [`TermsHypothesis`][TermsHypothesis] stand for Proposition 3.3 and Lemma 3.4, and [`FractionsHypothesis`][FractionsHypothesis] for the first assertion of Theorem 1.3. `Assembly.lean` proves these three hypotheses ([`blockHypothesis_of_section3`][blockHypothesis_of_section3], [`termsHypothesis_of_section3`][termsHypothesis_of_section3], [`fractionsHypothesis_of_section3`][fractionsHypothesis_of_section3]) and states the results without them. The proof of Theorem 1.3 from Proposition 4.7 (Section 4.6 of the paper) is `AssemblyFractions.lean`.

| Declaration with the intermediate hypotheses | Result | Hypotheses | Without them |
|---|---|---|---|
| [`prop_blockh`][prop_blockh] | Proposition 4.7 | `BlockHypothesis r`, `TermsHypothesis r` | [`prop_blockh_unconditional`][prop_blockh_unconditional] |
| [`fractionsHypothesis_of_block_terms`][fractionsHypothesis_of_block_terms] | Theorem 1.3, first assertion | `BlockHypothesis r`, `TermsHypothesis r` for every r | [`fractionsHypothesis_of_section3`][fractionsHypothesis_of_section3] |
| [`lem_counts`][lem_counts] | Lemma 5.2 | `FractionsHypothesis`, and the two cited theorems | [`assembly_lem_counts`][assembly_lem_counts] |
| [`thm_equation`][thm_equation] | Theorem 1.1 | `FractionsHypothesis`, and the two cited theorems | [`assembly_thm_equation`][assembly_thm_equation] |
| [`cor_equation`][cor_equation] | Corollary 1.2 | `FractionsHypothesis`, and the two cited theorems | [`assembly_cor_equation`][assembly_cor_equation] |

The definitions of `Defs.lean` not shown in Section 4:

| Paper | Lean definition |
|---|---|
| 𝒮\_k; non-degenerate; rational solution (Sections 1.2, 1.4, 2.1) | [`Sk`][Sk], [`NonDegenerate`][NonDegenerate], [`RationalSolution`][RationalSolution] |
| I\_ℓ(p), e\_p(S), g\_S (Section 2.1) | [`levelSet`][levelSet], [`eCount`][eCount], [`gFactor`][gFactor] |
| the chain 𝒞\_p and A\_p(J), (2.1); not used by the other files | [`chainOf`][chainOf], [`Ap`][Ap] |
| a box 𝔅 = ((G\_S), (n\_i)); Γ\_i, ϱ\_i, Y, N(𝔅) (Section 3.1) | [`Box`][Box], [`Gamma`][Gamma], [`varrho`][varrho], [`Ybox`][Ybox], [`boxCount`][boxCount] |
| cross sets; D\_X (Sections 3.1, 3.2) | [`Cross`][Cross], [`DX`][DX] |
| a peeling of X; 𝒫\_m, 𝒯\_m, Π\_m, C\_m (Section 3.2) | [`Peeling`][Peeling], [`Pm`][Pm], [`Tm`][Tm], [`PiM`][PiM], [`CM`][CM] |
| an order of Z; Z\_s, 𝒯′\_s, K\_s, C′\_s (Section 3.3) | [`OrderOf`][OrderOf], [`Ztail`][Ztail], [`Tprime`][Tprime], [`Ks`][Ks], [`Cs`][Cs] |
| ω\_T(S), Θ\_L, Ξ (Section 3.4) | [`omega`][omega], [`Theta`][Theta], [`Xi`][Xi] |
| κ\_b, the hypotheses (4.1), Δ\_T, ℓ(A, a), peelable sets (Section 4.1) | [`kappa`][kappa], [`ChoiceHyp`][ChoiceHyp], [`Delta`][Delta], [`ell`][ell], [`Peelable`][Peelable] |
| cores and the statement (C\_r) (Section 4.3) | [`Core`][Core], [`CrStatement`][CrStatement] |
| ρ\*, Y\* (Theorem 1.3) | [`rhoStar`][rhoStar], [`YStar`][YStar] |
| ν\_j(N), θ\_j (Section 5) | [`nu`][nu], [`theta`][theta-2] |

Some of these are defined on more than the paper uses: `Peeling` and `OrderOf` contain functions on all natural numbers, of which only the values at the paper's indices are constrained, and `gFactor` and `eCount` have values for the empty set and for denominators equal to 0. The comments at the definitions say which part is the paper's.

## 8. What is not formalized, and where the formal proof departs from the paper

Not formalized:

- Remark 4.6 (why the method does not work for k = 4) and Remark 5.3 (on the order of J_r(N)).
- The discussion of the introduction, and the statements made there in passing: J_r(N) ≤ F_r(N), F₂(N) = J₂(N), and the sharper bound F₂(N) ≪ N(log 2N)⁷ for r = 2.
- The consequence J₃(N) = N^(2+o(1)) of Corollary 1.2 (ii), as a separate statement.
- The equality ν₂(N) = 2N in the proof of Lemma 5.2: the formal proof uses the inequality ≤ only.

Where the formal proof departs from the paper:

- Lemma 2.3 is proved in the paper with Pick's theorem. The formal proof orders the primitive points by slope and uses disjoint triangles of area at least d/2. The statement and the constant are the paper's.
- Corollary 1.2 (i) is proved from the second assertion of Lemma 5.1 and Lemma 5.2, not through J_r(N) ≤ F_r(N).
- The exponents e_L(S) of Lemma 3.4, which the lemma says exist, are given by a formula ([`eL`][eL]), the one of the paper's proof.

In the source: the definitions [`chainOf`][chainOf] and [`Ap`][Ap] record notation of the paper and are not used by the other files.

## 9. Checking again

- **Build.** `lake exe cache get && lake build` in a checkout of the commit above. The repository's GitHub Actions workflow runs the build on every push; its runs are public on the Actions page of the repository.
- **No `sorry`.** A proof left open with `sorry` gives a warning, not a build failure. The text search `grep -rnE '\b(sorry|admit|native_decide)\b|^(private |protected )?(axiom|unsafe|opaque) ' NondegenerateSums NondegenerateSums.lean` returns no line.
- **Axioms.** The workflow also runs `lake env lean AxiomCheck.lean`. That file fails unless each of the 41 theorems listed in it depends on no axiom other than `propext`, `Classical.choice` and `Quot.sound`, and it prints the axioms of each in the log of the build.
- **The kernel, a second time.** The workflow runs `lake env leanchecker NondegenerateSums`, which reads the compiled files of the project and checks every declaration again with the kernel of Lean, independently of the elaborator that produced them.
- **This document.** It is produced by `tools/build_map.py` from the Lean source: every statement, line number and link is read from the source by the name of the declaration. `build_map.py REPO --check FILE` fails if the document and the source differ; the workflow runs it.

[assembly_thm_equation]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Assembly.lean#L84
[assembly_cor_equation]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Assembly.lean#L97
[thm_fractions]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Assembly.lean#L123
[fractionsHypothesis_of_section3]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Assembly.lean#L75
[thm_fractions_equal]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Assembly.lean#L141
[EqSolution]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L309
[Trivial]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L315
[Irreducible]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L319
[Ir]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L323
[Ir_finite]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Assembly.lean#L365
[Fr]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L327
[Fr_finite]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Assembly.lean#L370
[Jr]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L332
[Jr_finite]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Assembly.lean#L375
[fracSum]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L57
[bkCount]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L370
[BKHypothesis]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L385
[hbCount]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L399
[HBHypothesis]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L414
[BKHypothesisCited]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Assembly.lean#L201
[bkCount_floor]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Assembly.lean#L210
[bkHypothesis_of_cited]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Assembly.lean#L227
[HBHypothesisCited]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Assembly.lean#L262
[hbHypothesis_of_cited]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Assembly.lean#L271
[assembly_thm_equation_cited]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Assembly.lean#L302
[assembly_cor_equation_cited]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Assembly.lean#L311
[thm_fractions_finite]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Assembly.lean#L330
[nu_finite]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Assembly.lean#L380
[boxCount_eq_card_boxSolutions]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Section3.lean#L6533
[lem_factors_i]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Section2.lean#L260
[lem_factors_ii_chain]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Section2.lean#L331
[lem_factors_ii_coprime]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Section2.lean#L348
[lem_factors_iii]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Section2.lean#L415
[lem_crossden]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Section2.lean#L510
[lem_lattice]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Section2.lean#L1035
[lem_sideA]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Section3.lean#L4138
[lem_sideB]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Section3.lean#L6233
[prop_block]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Section3.lean#L6862
[lem_terms]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Section3.lean#L7062
[prop_choice]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Section4.lean#L1465
[lem_exchange]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Section4.lean#L195
[lem_one]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Section4.lean#L249
[lem_reduction]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Section4.lean#L340
[prop_Cr]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Section4.lean#L1445
[prop_blockh_unconditional]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Assembly.lean#L65
[lem_blocks]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Section5.lean#L764
[lem_blocks_J]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Section5.lean#L796
[assembly_lem_counts]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Assembly.lean#L189
[BlockHypothesis]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Section4.lean#L93
[TermsHypothesis]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Section4.lean#L108
[FractionsHypothesis]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Section5.lean#L842
[blockHypothesis_of_section3]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Assembly.lean#L46
[termsHypothesis_of_section3]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Assembly.lean#L57
[prop_blockh]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Section4.lean#L1718
[fractionsHypothesis_of_block_terms]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/AssemblyFractions.lean#L203
[lem_counts]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Section5.lean#L1673
[thm_equation]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Section5.lean#L2637
[cor_equation]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Section5.lean#L2654
[Sk]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L53
[NonDegenerate]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L63
[RationalSolution]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L69
[levelSet]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L76
[eCount]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L80
[gFactor]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L87
[chainOf]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L93
[Ap]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L98
[Box]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L105
[Gamma]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L113
[varrho]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L117
[Ybox]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L121
[boxCount]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L127
[Cross]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L135
[DX]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L139
[Peeling]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L151
[Pm]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L160
[Tm]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L166
[PiM]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L171
[CM]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L176
[OrderOf]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L185
[Ztail]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L192
[Tprime]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L197
[Ks]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L202
[Cs]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L207
[omega]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L215
[Theta]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L221
[Xi]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L228
[kappa]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L239
[ChoiceHyp]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L244
[Delta]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L250
[ell]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L257
[Peelable]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L264
[Core]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L272
[CrStatement]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L282
[rhoStar]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L297
[YStar]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L302
[nu]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L341
[theta-2]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Defs.lean#L348
[eL]: https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/blob/8230272c72c5613d4e8fd12d51316178af6d63ee/NondegenerateSums/Section3.lean#L1175
