module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section

/-!
# Non-degenerate sums of fractions and a symmetric equation with reciprocals
## Core definitions (Defs.lean)

Faithful Lean 4 definitions for Nour Eddine Nouar's paper
*Non-degenerate sums of fractions and a symmetric equation with reciprocals*
(Zenodo record 25550487, v1, 23 December 2026).

Honesty rules (PLAN_AR.md): statements, hypotheses and conditionality match
the paper literally; the external inputs Bloom–Kuperberg [BK, Theorem 3] and
Heath-Brown [HB] are explicit hypothesis *propositions* (`BKHypothesis`,
`HBHypothesis`), to be taken as hypotheses `hBK` / `hHB` by the results that
use them — never axioms. This file contains no placeholders and no
`axiom`.

Conventions and literalness notes:
* The paper's `[k] = {1, …, k}` is `Fin k`; subsets are `Finset (Fin k)`.
* The paper's `ℕ = {1, 2, …}` (Notation, §1.4); Lean's `ℕ` contains `0`, so
  positivity `1 ≤ q i` is stated explicitly wherever the paper has `q ∈ ℕ^k`.
* `(a, b)` for the gcd (Notation, §1.4) is `Nat.Coprime a.natAbs b` for the
  condition `(a_i, q_i) = 1`.
* Counts (`I_r, F_r, J_r, ν_j, N(𝔅)`) are `Nat.card` of the literal subtype.
* `≪_{k,ε}` bounds are *not* defined here; they belong to the statements in
  the section files, as `∃ C, … ≤ C * …` with `C` depending only on the
  subscript parameters.
-/

noncomputable section

namespace SumsFractions

variable {k : ℕ}

/-! ## §1.2 Sums of fractions: non-degeneracy -/

/-- `𝒮_k`, the family of subsets of `[k]` with at least two elements
(Notation, §1.4). -/
def Sk (k : ℕ) : Finset (Finset (Fin k)) :=
  Finset.univ.powerset.filter (fun S => 2 ≤ S.card)

/-- The subsum `∑_{i ∈ I} a_i / q_i`, as a rational number. -/
def fracSum (a : Fin k → ℤ) (q : Fin k → ℕ) (I : Finset (Fin k)) : ℚ :=
  ∑ i ∈ I, (a i : ℚ) / (q i : ℚ)

/-- A solution of `∑_{i=1}^k a_i/q_i = 0` is *non-degenerate* if
`∑_{i ∈ I} a_i/q_i ≠ 0` for every non-empty proper subset `I` of `[k]`
(§1.2, as in [BK, Section 4.1]). -/
def NonDegenerate (a : Fin k → ℤ) (q : Fin k → ℕ) : Prop :=
  ∀ I : Finset (Fin k), I.Nonempty → I ≠ Finset.univ → fracSum a q I ≠ 0

/-- A *rational solution* is a pair `(a, q) ∈ ℤ^k × ℕ^k` with
`(a_i, q_i) = 1` for all `i` and `∑_{i=1}^k a_i/q_i = 0` (§2.1).
The paper's `ℕ = {1, 2, …}` is the explicit `1 ≤ q i`. -/
def RationalSolution (a : Fin k → ℤ) (q : Fin k → ℕ) : Prop :=
  (∀ i, 1 ≤ q i) ∧ (∀ i, Nat.Coprime (a i).natAbs (q i)) ∧
    fracSum a q Finset.univ = 0

/-! ## §2.1 Level factors -/

/-- `I_ℓ(p) = {i ∈ [k] : p^ℓ ∣ q_i}` (§2.1). -/
def levelSet (q : Fin k → ℕ) (p ℓ : ℕ) : Finset (Fin k) :=
  Finset.univ.filter (fun i => p ^ ℓ ∣ q i)

/-- `e_p(S) = #{ℓ ≥ 1 : I_ℓ(p) = S}` (§2.1), for non-empty `S`. -/
def eCount (q : Fin k → ℕ) (p : ℕ) (S : Finset (Fin k)) : ℕ :=
  {ℓ : ℕ | 1 ≤ ℓ ∧ levelSet q p ℓ = S}.ncard

/-- `g_S = g_S(q) = ∏_p p^{e_p(S)}` (§2.1), for non-empty `S`.
The product is taken over the primes dividing some `q_i`; for every other
prime `e_p(S) = 0` when `S` is non-empty, so this is the paper's product. -/
def gFactor (q : Fin k → ℕ) (S : Finset (Fin k)) : ℕ :=
  ∏ p ∈ (∏ i, q i).primeFactors, p ^ eCount q p S

/-- `𝒞_p`, the chain of the sets `S` with `p ∣ g_S` (§2.1, after
Lemma `lem:factors`), for a family `g` of integers indexed by subsets.
In §3 the same notation is used for families indexed by a subfamily of
`𝒮_k` that are coprime whenever their index sets are not nested. -/
def chainOf (g : Finset (Fin k) → ℕ) (p : ℕ) : Finset (Finset (Fin k)) :=
  Finset.univ.powerset.filter (fun S => S.Nonempty ∧ p ∣ g S)

/-- `A_p(J) = ∑_{S ∈ 𝒞_p, S ⊋ J} e_p(S)` (equation (2.1)), where
`e_p(S) = v_p(g_S)`. -/
def Ap (g : Finset (Fin k) → ℕ) (p : ℕ) (J : Finset (Fin k)) : ℕ :=
  ∑ S ∈ (chainOf g p).filter (fun S => J ⊂ S), padicValNat p (g S)

/-! ## §3.1 Boxes -/

/-- A *box* `𝔅` is given by powers of two `G_S ≥ 1`, `S ∈ 𝒮_k`, and real
numbers `n_i ≥ 1`, `i ∈ [k]` (§3.1). -/
structure Box (k : ℕ) where
  G : Finset (Fin k) → ℕ
  hG : ∀ S ∈ Sk k, (∃ t : ℕ, G S = 2 ^ t) ∧ 1 ≤ G S
  n : Fin k → ℝ
  hn : ∀ i, 1 ≤ n i

/-- `Γ_i = ∏_{S ∋ i} G_S`, the product over the `S ∈ 𝒮_k` containing `i`
(§3.1). -/
def Gamma (B : Box k) (i : Fin k) : ℝ :=
  ∏ S ∈ (Sk k).filter (fun S => i ∈ S), (B.G S : ℝ)

/-- `ϱ_i = Γ_i / n_i` (§3.1). -/
def varrho (B : Box k) (i : Fin k) : ℝ :=
  Gamma B i / B.n i

/-- `Y = max(2, Γ_1, …, Γ_k, n_1, …, n_k)` (§3.1). -/
def Ybox (B : Box k) : ℝ :=
  max 2 (max (⨆ i, Gamma B i) (⨆ i, B.n i))

/-- `N(𝔅)`, the number of non-degenerate rational solutions `(a, q)` with
`G_S ≤ g_S(q) < 2G_S` for all `S ∈ 𝒮_k` and `|a_i| ≤ n_i` for all `i`
(§3.1). -/
def boxCount (B : Box k) : ℕ :=
  Nat.card {p : (Fin k → ℤ) × (Fin k → ℕ) //
    RationalSolution p.1 p.2 ∧ NonDegenerate p.1 p.2 ∧
    (∀ S ∈ Sk k, B.G S ≤ gFactor p.2 S ∧ gFactor p.2 S < 2 * B.G S) ∧
    ∀ i, |(p.1 i : ℝ)| ≤ B.n i}

/-- `S` is *cross* (for a partition `[k] = X ⊔ Z`) if it meets `X` and `Z`
(§3.1). -/
abbrev Cross (X Z S : Finset (Fin k)) : Prop :=
  S ∩ X ≠ ∅ ∧ S ∩ Z ≠ ∅

/-- `D_X = ∏_{S cross} G_S` (§3.1). -/
def DX (B : Box k) (X Z : Finset (Fin k)) : ℝ :=
  ∏ S ∈ (Sk k).filter (fun S => Cross X Z S), (B.G S : ℝ)

/-! ## §3.2 Peelings of `X` -/

/-- A *peeling* of `X` is a sequence `(i_r, i_{r-1}, …, i_3)` of distinct
elements of `X`, with `X_r = X` and `X_{m-1} = X_m ∖ {i_m}` for
`3 ≤ m ≤ r`, so that `|X_m| = m` for `2 ≤ m ≤ r` (§3.2).
Here `stage m = X_m` and `peel m = i_m`. -/
structure Peeling (k r : ℕ) (X : Finset (Fin k)) where
  stage : ℕ → Finset (Fin k)
  peel : ℕ → Fin k
  stage_r : stage r = X
  card_stage : ∀ m, 2 ≤ m → m ≤ r → (stage m).card = m
  step : ∀ m, 3 ≤ m → m ≤ r →
    peel m ∈ stage m ∧ stage (m - 1) = stage m \ {peel m}

/-- `𝒫_m = {J : i_m ∈ J ⊊ X_m, |J| ≥ 2}` (§3.2). -/
def Pm {r : ℕ} {X : Finset (Fin k)} (P : Peeling k r X) (m : ℕ) :
    Finset (Finset (Fin k)) :=
  Finset.univ.powerset.filter
    (fun J => P.peel m ∈ J ∧ J ⊂ P.stage m ∧ 2 ≤ J.card)

/-- `𝒯_m = {T ∈ 𝒮_k : T ∩ X_m = {i_m}}` (§3.2). -/
def Tm {r : ℕ} {X : Finset (Fin k)} (P : Peeling k r X) (m : ℕ) :
    Finset (Finset (Fin k)) :=
  (Sk k).filter (fun T => T ∩ P.stage m = {P.peel m})

/-- `Π_m = ∏_{J ∈ 𝒫_m} G_J` (§3.2). -/
def PiM (B : Box k) {r : ℕ} {X : Finset (Fin k)} (P : Peeling k r X)
    (m : ℕ) : ℝ :=
  ∏ J ∈ Pm P m, (B.G J : ℝ)

/-- `C_m = ∏_{T ∈ 𝒯_m} G_T` (§3.2). -/
def CM (B : Box k) {r : ℕ} {X : Finset (Fin k)} (P : Peeling k r X)
    (m : ℕ) : ℝ :=
  ∏ T ∈ Tm P m, (B.G T : ℝ)

/-! ## §3.3 Orders of `Z` -/

/-- An order `j_1, …, j_r` of `Z` (§3.3): `j s` is the `s`-th element,
for `1 ≤ s ≤ r`. -/
structure OrderOf (k r : ℕ) (Z : Finset (Fin k)) where
  j : ℕ → Fin k
  mem : ∀ s, 1 ≤ s → s ≤ r → j s ∈ Z
  inj : Set.InjOn j (Set.Icc 1 r)
  surj : ∀ b ∈ Z, ∃ s, 1 ≤ s ∧ s ≤ r ∧ j s = b

/-- `Z_s = {j_s, …, j_r}` (§3.3), for `1 ≤ s ≤ r`. -/
def Ztail {r : ℕ} {Z : Finset (Fin k)} (O : OrderOf k r Z) (s : ℕ) :
    Finset (Fin k) :=
  (Finset.Icc s r).image O.j

/-- `𝒯'_s = {T ∈ 𝒮_k : T ∩ Z_s = {j_s}}` (§3.3). -/
def Tprime {r : ℕ} {Z : Finset (Fin k)} (O : OrderOf k r Z) (s : ℕ) :
    Finset (Finset (Fin k)) :=
  (Sk k).filter (fun T => T ∩ Ztail O s = {O.j s})

/-- `K_s = ∏_{S ⊆ Z_s, j_s ∈ S, |S| ≥ 2} G_S` (§3.3). -/
def Ks (B : Box k) {r : ℕ} {Z : Finset (Fin k)} (O : OrderOf k r Z)
    (s : ℕ) : ℝ :=
  ∏ S ∈ (Sk k).filter (fun S => S ⊆ Ztail O s ∧ O.j s ∈ S), (B.G S : ℝ)

/-- `C'_s = ∏_{T ∈ 𝒯'_s} G_T` (§3.3). -/
def Cs (B : Box k) {r : ℕ} {Z : Finset (Fin k)} (O : OrderOf k r Z)
    (s : ℕ) : ℝ :=
  ∏ T ∈ Tprime O s, (B.G T : ℝ)

/-! ## §3.4 The quantities `Ξ` and `Θ_L`; `ω_T(S)` -/

/-- For `S ∈ 𝒮_k` and an `r`-set `T`, `ω_T(S) = |S ∩ T| - 1 + [S ⊆ T]`
if `S ∩ T ≠ ∅`, and `ω_T(S) = 0` otherwise (§3.4). -/
def omega (T S : Finset (Fin k)) : ℤ :=
  if S ∩ T = ∅ then 0
  else ((S ∩ T).card : ℤ) - 1 + (if S ⊆ T then 1 else 0)

/-- `Θ_L = (D_X / ∏_{b ∈ Z} n_b) · ∏_{s ∈ L} (n_{j_s} K_s / C'_s)`
for `L ⊆ [r-1]` (§3.4). -/
def Theta (B : Box k) (X Z : Finset (Fin k)) {r : ℕ}
    (O : OrderOf k r Z) (L : Finset ℕ) : ℝ :=
  DX B X Z / (∏ b ∈ Z, B.n b) *
    ∏ s ∈ L, (B.n (O.j s) * Ks B O s / Cs B O s)

/-- `Ξ = ∏_{m=3}^r max(1, Π_m/C_m) · (D_X / ∏_{b ∈ Z} n_b) ·
∏_{s=1}^{r-1} (1 + n_{j_s} K_s / C'_s)` (Proposition `prop:block`, §3.4). -/
def Xi (B : Box k) (X Z : Finset (Fin k)) {r : ℕ}
    (P : Peeling k r X) (O : OrderOf k r Z) : ℝ :=
  (∏ m ∈ Finset.Icc 3 r, max 1 (PiM B P m / CM B P m)) *
    (DX B X Z / ∏ b ∈ Z, B.n b) *
    ∏ s ∈ Finset.Icc 1 (r - 1), (1 + B.n (O.j s) * Ks B O s / Cs B O s)

/-! ## §4.1 The choice of the halves: `γ, β, Λ, κ_b, Δ_T, ℓ(A, a)`,
peelable sets, cores, and the statement `(C_r)` -/

/-- `κ_b = ∑_{S ∋ b} γ_S` (equation (4.1), §4.1), the sum over
`S ∈ 𝒮_k` containing `b`. -/
def kappa (γ : Finset (Fin k) → ℝ) (b : Fin k) : ℝ :=
  ∑ S ∈ (Sk k).filter (fun S => b ∈ S), γ S

/-- The hypotheses of §4.1: `γ_S ≥ 0` (`S ∈ 𝒮_k`), `Λ ≥ 0`, and
`β_b ≤ Λ` and `β_b ≤ κ_b` for all `b ∈ [k]` (equation (4.1)). -/
def ChoiceHyp (γ : Finset (Fin k) → ℝ) (Λ : ℝ) (β : Fin k → ℝ) : Prop :=
  (∀ S ∈ Sk k, 0 ≤ γ S) ∧ 0 ≤ Λ ∧
    ∀ b, β b ≤ Λ ∧ β b ≤ kappa γ b

/-- `Δ_T = ∑_{b ∈ T} β_b - ∑_{S ∈ 𝒮_k} ω_T(S) γ_S` for an `r`-set `T`
(§4.1). -/
def Delta (β : Fin k → ℝ) (γ : Finset (Fin k) → ℝ)
    (T : Finset (Fin k)) : ℝ :=
  (∑ b ∈ T, β b) - ∑ S ∈ Sk k, (omega T S : ℝ) * γ S

/-- For `A ⊆ [k]` with `|A| ≥ 2` and `a ∈ A`,
`ℓ(A, a) = ∑_{J ⊊ A, a ∈ J, |J| ≥ 2} γ_J - ∑_{S ∈ 𝒮_k, S ∩ A = {a}} γ_S`
(§4.1). -/
def ell (γ : Finset (Fin k) → ℝ) (A : Finset (Fin k)) (a : Fin k) : ℝ :=
  (∑ J ∈ Finset.univ.powerset.filter
      (fun J => J ⊂ A ∧ a ∈ J ∧ 2 ≤ J.card), γ J) -
    ∑ S ∈ (Sk k).filter (fun S => S ∩ A = {a}), γ S

/-- A set `A` is *peelable* if `|A| = 2`, or if `|A| ≥ 3` and some
`a ∈ A` has `ℓ(A, a) ≤ 0` and `A ∖ {a}` is peelable (§4.1). -/
inductive Peelable (γ : Finset (Fin k) → ℝ) : Finset (Fin k) → Prop where
  | two {A : Finset (Fin k)} : A.card = 2 → Peelable γ A
  | step {A : Finset (Fin k)} {a : Fin k} :
      3 ≤ A.card → a ∈ A → ell γ A a ≤ 0 → Peelable γ (A \ {a}) →
      Peelable γ A

/-- A *core* is a set `W ⊆ [k]` with `3 ≤ |W| ≤ r` and `ℓ(W, b) > 0`
for every `b ∈ W` (§4.3). -/
def Core (γ : Finset (Fin k) → ℝ) (r : ℕ) (W : Finset (Fin k)) : Prop :=
  3 ≤ W.card ∧ W.card ≤ r ∧ ∀ b ∈ W, 0 < ell γ W b

/-- The statement `(C_r)` (Lemma `lem:reduction`, §4.3): let `k = 2r`,
and let `𝒦` be a family of subsets of `[2r]` with sizes between `3` and
`r`, no two of which meet in exactly one point, such that an `r`-set
contains a member of `𝒦` if and only if its complement does. Let `ℒ` be
the family of the `r`-sets that contain no member of `𝒦`. Then
`ℒ ≠ ∅`, and `Ω(S) := ∑_{T ∈ ℒ} ω_T(S) ≥ |S| |ℒ| / (2r)` for every
`S ∈ 𝒮_{2r}`. -/
def CrStatement (r : ℕ) : Prop :=
  ∀ K : Finset (Finset (Fin (2 * r))),
    (∀ W ∈ K, 3 ≤ W.card ∧ W.card ≤ r) →
    (∀ W ∈ K, ∀ W' ∈ K, (W ∩ W').card ≠ 1) →
    (∀ T : Finset (Fin (2 * r)), T.card = r →
      ((∃ W ∈ K, W ⊆ T) ↔ ∃ W ∈ K, W ⊆ Tᶜ)) →
    let L := Finset.univ.powerset.filter
      (fun T => T.card = r ∧ ∀ W ∈ K, ¬W ⊆ T)
    L.Nonempty ∧
      ∀ S ∈ Sk (2 * r),
        (S.card : ℝ) * L.card / (2 * r) ≤ ∑ T ∈ L, (omega T S : ℝ)

/-! ## §1.2 Theorem `thm:fractions`: `ρ*` and `Y*` -/

/-- `ρ* = max(1, max_i Q_i/n_i)` (Theorem `thm:fractions`, §1.2). -/
def rhoStar (n Q : Fin k → ℝ) : ℝ :=
  max 1 (⨆ i, Q i / n i)

/-- `Y* = max(2, Q_1, …, Q_k, n_1, …, n_k)`
(Theorem `thm:fractions`, §1.2). -/
def YStar (n Q : Fin k → ℝ) : ℝ :=
  max 2 (max (⨆ i, Q i) (⨆ i, n i))

/-! ## §1.1 The equation with reciprocals: `I_r, F_r, J_r` -/

/-- A solution of `1/x_1 + … + 1/x_r = 1/y_1 + … + 1/y_r` with
`1 ≤ x_i, y_i ≤ N` (equation (1.1), §1.1). -/
def EqSolution (r N : ℕ) (x y : Fin r → ℕ) : Prop :=
  (∀ i, 1 ≤ x i ∧ x i ≤ N) ∧ (∀ i, 1 ≤ y i ∧ y i ≤ N) ∧
    (∑ i, (1 : ℚ) / (x i : ℚ)) = ∑ i, (1 : ℚ) / (y i : ℚ)

/-- A solution `(x, y)` is *trivial* if `(y_1, …, y_r)` is a permutation
of `(x_1, …, x_r)` (§1.1). -/
def Trivial {r : ℕ} (x y : Fin r → ℕ) : Prop :=
  ∃ σ : Equiv.Perm (Fin r), ∀ i, y i = x (σ i)

/-- A solution is *irreducible* if no `x_i` is equal to a `y_j` (§1.1). -/
def Irreducible {r : ℕ} (x y : Fin r → ℕ) : Prop :=
  ∀ i j, x i ≠ y j

/-- `I_r(N)`, the number of all solutions (§1.1). -/
def Ir (r N : ℕ) : ℕ :=
  Nat.card {p : (Fin r → ℕ) × (Fin r → ℕ) // EqSolution r N p.1 p.2}

/-- `F_r(N)`, the number of non-trivial solutions (§1.1). -/
def Fr (r N : ℕ) : ℕ :=
  Nat.card {p : (Fin r → ℕ) × (Fin r → ℕ) //
    EqSolution r N p.1 p.2 ∧ ¬Trivial p.1 p.2}

/-- `J_r(N)`, the number of irreducible solutions (§1.1). -/
def Jr (r N : ℕ) : ℕ :=
  Nat.card {p : (Fin r → ℕ) × (Fin r → ℕ) //
    EqSolution r N p.1 p.2 ∧ Irreducible p.1 p.2}

/-! ## §5 The counts `ν_j(N)` and the exponents `θ_j` -/

/-- For integers `j ≥ 2` and `N ≥ 1`, `ν_j(N)` is the number of pairs
`(η, q) ∈ {-1, 1}^j × ℕ^j` with `q_i ≤ N` for all `i` that are
non-degenerate solutions of `∑_{i ≤ j} η_i/q_i = 0` (§5). -/
def nu (j N : ℕ) : ℕ :=
  Nat.card {p : (Fin j → ℤ) × (Fin j → ℕ) //
    (∀ i, p.1 i = 1 ∨ p.1 i = -1) ∧ (∀ i, 1 ≤ p.2 i ∧ p.2 i ≤ N) ∧
    NonDegenerate p.1 p.2 ∧ fracSum p.1 p.2 Finset.univ = 0}

/-- `θ_2 = 1`, `θ_j = (j-1)/2` for odd `j ≥ 3` and `θ_j = j/2 - 1` for
even `j ≥ 4` (Lemma `lem:counts`, §5). -/
def theta (j : ℕ) : ℝ :=
  if j = 2 then 1
  else if Odd j then ((j : ℝ) - 1) / 2
  else (j : ℝ) / 2 - 1

/-! ## External inputs as explicit hypotheses (never axioms)

The two cited results the paper uses are stated below as *propositions*.
Results depending on them take them as explicit hypotheses `hBK` / `hHB`,
exactly as the paper's conditionality requires. -/

/-- The number of solutions of `∑_i a_i/q_i ∈ ℤ` with `(a_i, q_i) = 1`,
`|a_i| ≤ n` and `q_i ≤ Q`, counted in [BK, Theorem 3] as quoted in §1.2
and used in Lemma `lem:counts` (odd `j`, with `n = 1`, `Q = N ≥ 2`). -/
def bkCount (j : ℕ) (n Q : ℝ) : ℕ :=
  Nat.card {p : (Fin j → ℤ) × (Fin j → ℕ) //
    (∀ i, 1 ≤ p.2 i) ∧ (∀ i, Nat.Coprime (p.1 i).natAbs (p.2 i)) ∧
    (∀ i, |(p.1 i : ℝ)| ≤ n) ∧ (∀ i, (p.2 i : ℝ) ≤ Q) ∧
    ∃ m : ℤ, fracSum p.1 p.2 Finset.univ = (m : ℚ)}

/-- **Hypothesis `hBK`** — Bloom–Kuperberg [BK, Theorem 3], in the form
quoted in §1.2: for odd `k ≥ 3`, the number of all solutions of
`∑_i a_i/q_i ∈ ℤ` with `(a_i, q_i) = 1`, `|a_i| ≤ n ≤ Q` and `q_i ≤ Q`
is `≪_k (log Q)^{O_k(1)} n^{(k+1)/2} Q^{(k-1)/2}`.
The implied constant and the exponent of `log Q` depend only on `k`;
the range is restricted to `Q ≥ 2`, the range in which the paper uses it
(Lemma `lem:counts`: "this is the range in which [BK, Theorem 3] is
stated", with `n = 1` and `Q = N`). -/
def BKHypothesis : Prop :=
  ∀ j : ℕ, Odd j → 3 ≤ j →
    ∃ C : ℝ, ∃ A : ℕ, 0 ≤ C ∧
      ∀ n Q : ℝ, 1 ≤ n → n ≤ Q → 2 ≤ Q →
        (bkCount j n Q : ℝ) ≤
          C * (Real.log Q) ^ A * n ^ ((j + 1) / 2) * Q ^ ((j - 1) / 2)

/-- The integer points counted by Heath-Brown [HB] as used in Lemma
`lem:counts` (§5): `ξ ∈ ℤ^4` with `0 < |ξ_i| ≤ B`, on Cayley's cubic
surface `∑_i ∏_{i' ≠ i} X_{i'} = 0`, with coprime coordinates, lying on
none of its nine lines `X_i = X_{i'} = 0` and
`X_{i_1} + X_{i_2} = X_{i_3} + X_{i_4} = 0`.
The six lines `X_i = X_{i'} = 0` are excluded by `0 < |ξ_i|` for all `i`
(on the surface, one vanishing coordinate forces a second one); the three
remaining lines are the three displayed pair conditions. -/
def hbCount (B : ℕ) : ℕ :=
  Nat.card {ξ : Fin 4 → ℤ //
    (∀ i, 0 < |ξ i| ∧ |ξ i| ≤ (B : ℤ)) ∧
    (∑ i, ∏ i' ∈ Finset.univ \ {i}, ξ i') = 0 ∧
    (∀ d : ℕ, (∀ i, (d : ℤ) ∣ ξ i) → d = 1) ∧
    ¬(ξ 0 + ξ 1 = 0 ∧ ξ 2 + ξ 3 = 0) ∧
    ¬(ξ 0 + ξ 2 = 0 ∧ ξ 1 + ξ 3 = 0) ∧
    ¬(ξ 0 + ξ 3 = 0 ∧ ξ 1 + ξ 2 = 0)}

/-- **Hypothesis `hHB`** — Heath-Brown [HB] on Cayley's cubic surface, in
the form used in Lemma `lem:counts` (§5): the number of points counted by
`hbCount B` is `≪ B (log B)^6`, hence `≪ B (log 2B)^6` for all `B ≥ 1`
(the paper's own derivation: "as this number is bounded for bounded `B`,
it is `≪ B (log 2B)^6` for all `B ≥ 1`"). The hypothesis is stated in
this final form, for `B ≥ 1`. -/
def HBHypothesis : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ B : ℕ, 1 ≤ B →
      (hbCount B : ℝ) ≤ C * (B : ℝ) * (Real.log (2 * B)) ^ 6

end SumsFractions

end
