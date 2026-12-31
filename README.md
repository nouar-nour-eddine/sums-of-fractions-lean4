# Non-degenerate sums of fractions and a symmetric equation with reciprocals

Lean 4 / Mathlib formalization of Nour Eddine Nouar's paper
*Non-degenerate sums of fractions and a symmetric equation with
reciprocals* (Zenodo, https://doi.org/10.5281/zenodo.25550487; Hexagon: [hexagon:2612.12721v1](https://hexagonmath.org/2612.12721v1)),
packaged in Palomar form: a trusted statement surface in
`Challenge.lean`, the proof development in `NondegenerateSums/`, and
`Solution.lean` proving exactly the Challenge statements.

## Headline results

For the equation `1/x_1 + … + 1/x_r = 1/y_1 + … + 1/y_r` with
`1 ≤ x_i, y_i ≤ N`, let `I_r(N)`, `F_r(N)` and `J_r(N)` count all,
non-trivial and irreducible solutions.

- **Theorem 1.1** (`thm_equation`): for `r ≥ 2` and `ε > 0`,
  `⌊N/6⌋ N^{r-2} ≤ F_r(N) ≪_{r,ε} N^{r-1+ε}` for `N ≥ 1`. This is the
  bound conjectured by Konyagin and Korolev, with optimal exponent
  `r - 1`.
- **Corollary 1.2** (`cor_equation`): for `r ≥ 2`, `ε > 0`, `N ≥ 1`,
  `J_r(N) ≪_{r,ε} N^{r-1+ε}`;
  `⌊N/2⌋(⌊N/2⌋-1) ≤ J_3(N) ≪_ε N^{2+ε}`, so `J_3(N) = N^{2+o(1)}`
  (encoded by these two bounds, not as a separate asymptotic
  statement);
  and `I_r(N) = r! N^r + O_{r,ε}(N^{r-1+ε})`.
- **Theorem 1.3** (`thm_fractions`): for even `k ≥ 6`, `ε > 0`,
  and real thresholds `n_i, Q_i : ℝ` with `n_i ≥ 1`, `Q_i ≥ 1`, the number of
  non-degenerate solutions of `∑_i a_i/q_i = 0` with `1 ≤ q_i ≤ Q_i`,
  `(a_i, q_i) = 1`, `0 < |a_i| ≤ n_i` is
  `≪_{k,ε} (Y*)^ε (ρ*)^{k/2-1} ∏_i n_i`.
- **Proposition `prop:blockh`** (`prop_blockh`, §4): for `k = 2r`,
  `r ≥ 3`, `ε > 0`, there is a constant `C > 0` (depending only on
  `r`, `ε`) such that for `R ≥ 1` and every box `𝔅` — `G_S` a
  power of two with `G_S ≥ 1` for `S ∈ 𝒮_k`, real `n_i ≥ 1` — with
  `ϱ_b ≤ R` for all `b`, the box bound
  `N(𝔅) ≤ C · Y^ε R^{k/2-1} ∏_b n_b` holds. Here `N(𝔅)`
  (`boxCount`) counts the non-degenerate rational solutions
  `(a, q)` with `G_S ≤ g_S(q) < 2G_S` for all `S ∈ 𝒮_k` and
  `|a_i| ≤ n_i` for all `i`, `Γ_i = ∏_{S∋i} G_S`,
  `ϱ_i = Γ_i/n_i`, and `Y = max(2, max_i Γ_i, max_i n_i)`
  (`Ybox`).

## Conditionality, stated exactly

Theorem 1.1 and Corollary 1.2 are conditional only on the two cited
external inputs, taken as explicit hypotheses of the statements,
never as axioms:

- `hBK : BKHypothesis` — Bloom–Kuperberg, Theorem 3 of [BK], quoted
  in §1.2 of the paper: for odd `j ≥ 3` there are `C : ℝ` and an
  integer log-exponent `A : ℕ` with `0 ≤ C` (encoded
  `∃ C A, 0 ≤ C ∧ …`) such that for real thresholds `n, Q : ℝ` in
  the range in which the paper uses it, `1 ≤ n ≤ Q`, `Q ≥ 2`
  (weaker than the unrestricted §1.2 quotation), the number of
  solutions of `∑_i a_i/q_i ∈ ℤ` with `1 ≤ q_i`, `(a_i, q_i) = 1`,
  `|a_i| ≤ n` and `q_i ≤ Q` is at most
  `C (log Q)^A n^{(j+1)/2} Q^{(j-1)/2}`, where `C` and `A`
  depend only on `j` and the exponents `(j ± 1)/2` are natural
  division, exact at odd `j`, giving monoid powers. The real
  thresholds are
  equivalent to the integer form: `bkCount j n Q` depends only on
  `⌊n⌋` and `⌊Q⌋` (the counted `a_i, q_i` are integers), and the
  right-hand side is monotone in `n, Q` for `Q ≥ 2`.
- `hHB : HBHypothesis` — Heath-Brown's bound for Cayley's cubic
  surface [HB], in the form used in Lemma `lem:counts` (§5): there
  is `C : ℝ` with `0 ≤ C` (encoded `∃ C, 0 ≤ C ∧ …`) such that
  for integer `B ≥ 1`, with `B : ℕ`, the number of points
  `ξ ∈ ℤ^4` with `0 < |ξ_i| ≤ B` and coprime coordinates,
  encoded `∀ d : ℕ, (∀ i, (d:ℤ) ∣ ξ i) → d = 1` (that is,
  `gcd = 1`; the `d = 0` premise is false since every
  `ξ_i ≠ 0`), on Cayley's
  cubic surface `∑_i ∏_{i'≠i} ξ_{i'} = 0` and on none of its nine
  lines is at most `C · B (log 2B)^6`, the derived bound
  `≪ B (log 2B)^6` (the integer restriction is weaker than a
  real-`B` form, the safe direction). Of the nine lines, the six
  coordinate lines are excluded by `0 < |ξ_i|` for all `i`; the
  three pair lines are the explicit conjunctions in `hbCount`:
  `¬(ξ_0 + ξ_1 = 0 ∧ ξ_2 + ξ_3 = 0)`,
  `¬(ξ_0 + ξ_2 = 0 ∧ ξ_1 + ξ_3 = 0)` and
  `¬(ξ_0 + ξ_3 = 0 ∧ ξ_1 + ξ_2 = 0)`.

One bundling qualification: in the paper the lower bounds
`⌊N/6⌋ N^{r-2} ≤ F_r(N)` (Theorem 1.1) and
`⌊N/2⌋(⌊N/2⌋-1) ≤ J_3(N)` (Corollary 1.2(ii)) are unconditional
constructions, but as formalized they are delivered only given
`hBK` and `hHB`, because each headline statement bundles its lower
and upper bounds under the same hypotheses. The hypotheses are
cited theorems, so the mathematical content is recoverable, but
the formal implication as stated is conditional.

Theorem 1.3 and Proposition `prop:blockh` are unconditional.

Not formalized, declared plainly: Remark 4.6 (`rem:k4`) and
Remark 5.3 (`rem:Jr`), the introductory discussion statements, and
the "in particular" special case of Theorem 1.3 as a separate
statement. See `formalization.yaml` for the statement-by-statement
alignment and fidelity notes.

## Layout

- `Challenge.lean` — self-contained statement surface (Mathlib imports
  only; the 25 needed definition bodies inlined verbatim from
  `NondegenerateSums/Defs.lean` and `NondegenerateSums/Section5.lean`
  (`fracCount`), docstrings verbatim except `fracCount`'s, which is
  newly written), headline theorems with `sorry`.
- `Solution.lean` — the same declarations, proved from the library.
- `NondegenerateSums.lean`, `NondegenerateSums/` — the proof
  development: `Defs` (core definitions and the two external-input
  hypothesis propositions), `Section2` (level factors), `Section3`
  (the two halves), `Section4` (the choice of the halves),
  `Section5` (the equation with reciprocals), `AssemblyFractions`
  and `Assembly` (discharge of the internal assembly hypotheses,
  leaving only `hBK`/`hHB` explicit).
- `comparator.json` — Palomar Comparator configuration.
- `formalization.yaml` — formalization metadata (v0.4).
- `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` — Lake
  package definition, Lean toolchain pin, and pinned dependency
  manifest.
- `.github/workflows/lean.yml`, `.gitignore` — CI build workflow
  and ignore rules.
- `CITATION.cff` — citation metadata.
- `SHA256SUMS.txt` — SHA-256 checksums of the repository files.
- `README.md` — this file.
- `LICENSE` — Apache-2.0 licence text.

The author, Nour Eddine Nouar, read `Challenge.lean` on
2026-12-29 and confirmed its statements match the paper; this
author attestation is recorded in `formalization.yaml`
(`author-verified`). It is not independent human peer review.
Comparator acceptance was verified on Kaggle CPU on 2026-12-29
("Your solution is okay!", both the Lean and nanoda kernels;
that run used Comparator's `--inadvisably-no-sandbox` flag
because bubblewrap is blocked in Kaggle containers; Palomar
runs Comparator sandboxed in its own environment). This
package has not been submitted to Palomar.

## Building

Toolchain `leanprover/lean4:v4.37.0-rc1`, Mathlib `v4.37.0-rc1`.

```
lake exe cache get
lake build
lake build Challenge Solution
```

`lake exe cache get` fetches the Mathlib cache first, so `lake build`
does not attempt a from-scratch Mathlib build.

`lake build` builds the library (the default target);
`lake build Challenge Solution` additionally builds `Challenge`
(with exactly four `sorry` warnings, by design) and `Solution`
(clean). The headline theorems depend only on the standard
axioms `propext`, `Classical.choice`, `Quot.sound`.

## References

- [BK] T. F. Bloom, V. Kuperberg, *Odd moments and adding fractions*,
  Proc. London Math. Soc. (3) 131 (2025), no. 1, e70068;
  arXiv:2312.09021.
- [HB] D. R. Heath-Brown, *The density of rational points on Cayley's
  cubic surface*, Proceedings in Analytic Number Theory and
  Diophantine Equations, Bonner Math. Schriften 360, Univ. Bonn, 2003;
  arXiv:math/0210333.

## Submission

Palomar submission form: https://submit.palomar-registry.org/

## License

Apache-2.0. Author and maintainer: Nour Eddine Nouar.
