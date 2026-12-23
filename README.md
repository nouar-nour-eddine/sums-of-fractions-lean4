[![Lean build](https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/actions/workflows/lean.yml/badge.svg)](https://github.com/nouar-nour-eddine/sums-of-fractions-lean4/actions/workflows/lean.yml)

# Lean 4 formalization of "Non-degenerate sums of fractions and a symmetric equation with reciprocals"

Author: Nour Eddine Nouar

- Paper: https://doi.org/10.5281/zenodo.25550487 (version 1)
- This formalization, version 0.1.0: https://doi.org/10.5281/zenodo.25564677

This is version 0.1.0. The numbers of sections, results and equations below are those of the
paper.

## What is formalized

Every numbered result of the paper has a statement in Lean 4 with Mathlib and a complete
proof, except Remarks 4.6 and 5.3. The proofs are checked by Lean when the project is built.
All declarations are in the namespace `SumsFractions`.

### Main results

| Paper | Lean | File | Hypotheses |
|---|---|---|---|
| Theorem 1.1 | `assembly_thm_equation` | `Assembly.lean` | `BKHypothesis`, `HBHypothesis` |
| Corollary 1.2 | `assembly_cor_equation` | `Assembly.lean` | `BKHypothesis`, `HBHypothesis` |
| Theorem 1.3, first assertion | `thm_fractions` | `Assembly.lean` | none |
| Theorem 1.3, second assertion ("In particular") | `thm_fractions_equal` | `Assembly.lean` | none |

The statement of `thm_fractions` uses no definition of the project: the count and the two
maxima ρ* and Y* are written out in it.

### Intermediate results

| Section | File | Results |
|---|---|---|
| 2 | `Section2.lean` | Lemma 2.1 `lem_factors_i`, `lem_factors_ii_chain`, `lem_factors_ii_coprime`, `lem_factors_iii`; Lemma 2.2 `lem_crossden`; Lemma 2.3 `lem_lattice` |
| 3 | `Section3.lean` | Lemma 3.1 `lem_sideA`, Lemma 3.2 `lem_sideB`, Proposition 3.3 `prop_block`, Lemma 3.4 `lem_terms` |
| 4 | `Section4.lean` | Proposition 4.1 `prop_choice`, Lemma 4.2 `lem_exchange`, Lemma 4.3 `lem_one`, Lemma 4.4 `lem_reduction`, Proposition 4.5 `prop_Cr` |
| 4 | `Assembly.lean` | Proposition 4.7 `prop_blockh_unconditional` |
| 5 | `Section5.lean` | Lemma 5.1 `lem_blocks`, `lem_blocks_J` |
| 5 | `Assembly.lean` | Lemma 5.2 `assembly_lem_counts`, under `BKHypothesis` and `HBHypothesis` |

The definitions are in `Defs.lean`.

### How the files depend on one another

`Section4.lean` does not import `Section3.lean`, and `Section5.lean` imports neither. A result
of these files that needs a result of an earlier section takes it as a hypothesis:

| Declaration | Result | Hypotheses that stand for earlier results |
|---|---|---|
| `prop_blockh` (`Section4.lean`) | Proposition 4.7 | `BlockHypothesis` (Proposition 3.3), `TermsHypothesis` (Lemma 3.4) |
| `fractionsHypothesis_of_block_terms` (`AssemblyFractions.lean`) | Theorem 1.3, first assertion; the proof of Section 4.6 | the same two |
| `lem_counts`, `thm_equation`, `cor_equation` (`Section5.lean`) | Lemma 5.2, Theorem 1.1, Corollary 1.2 | `FractionsHypothesis` (Theorem 1.3, first assertion) |

`Assembly.lean` proves the three hypotheses from the sections that contain the results
(`blockHypothesis_of_section3`, `termsHypothesis_of_section3`,
`fractionsHypothesis_of_section3`) and states the results without them. The declarations of
the first two tables are the ones to read.

### Not formalized

- Remark 4.6 (why the method does not work for k = 4) and Remark 5.3 (on the order of J_r(N)).
- The discussion of the introduction and the statements made there in passing: J_r(N) ≤ F_r(N),
  F₂(N) = J₂(N), and the sharper bound F₂(N) ≪ N (log 2N)⁷ for r = 2.
- The consequence J₃(N) = N^(2+o(1)) of Corollary 1.2 (ii), as a separate statement.

Lemma 2.3 is proved in the paper with Pick's theorem; the formal proof is a different one, for
the same statement with the same constant.

## The two hypotheses

Two theorems of other authors are used, in the proof of Lemma 5.2. Each is a hypothesis
written in the statement of the theorems that use it. Neither is an axiom. The paper states
Theorem 1.1, Corollary 1.2 and Lemma 5.2 without hypotheses and cites the two theorems in the
proof; in Lean these three results are implications. Theorem 1.3 and Sections 2 to 4 do not
use the two theorems.

- `BKHypothesis` is Theorem 3 of T. F. Bloom and V. Kuperberg, *Odd moments and adding
  fractions* (arXiv:2312.09021): for odd k ≥ 3 the number of solutions of a₁/q₁ + ⋯ + a_k/q_k ∈ ℤ
  with (aᵢ, qᵢ) = 1, |aᵢ| ≤ n and qᵢ ≤ Q is ≪ (log Q)^O(1) n^((k+1)/2) Q^((k−1)/2), for
  1 ≤ n ≤ Q and Q ≥ 2. The source states it for integers n and Q; this is `BKHypothesisCited`.
  `BKHypothesis` is the same bound for real n and Q, and `bkHypothesis_of_cited` derives it.
- `HBHypothesis` is the upper bound of D. R. Heath-Brown, *The density of rational points on
  Cayley's cubic surface* (arXiv:math/0210333), in the form used in the paper: the number of
  integer points with coprime coordinates and height at most B on the surface, outside its
  nine lines, is ≪ B (log 2B)⁶ for B ≥ 1. The form cited, ≪ B (log B)⁶, is
  `HBHypothesisCited`, for B ≥ 2, and `hbHypothesis_of_cited` derives `HBHypothesis` from it,
  as the paper does.

Theorem 1.1 and Corollary 1.2 are also stated with the two cited forms as hypotheses:
`assembly_thm_equation_cited` and `assembly_cor_equation_cited`.

## A convention of Lean

In Lean every expression has a value, including some that are undefined on paper. The number
of elements of an infinite type, `Nat.card`, is 0, so an upper bound for a count would say
nothing if the type counted were infinite. The types counted in the main results are finite:

| Count | Theorem | File |
|---|---|---|
| the count of Theorem 1.3 | `thm_fractions_finite` | `Assembly.lean` |
| I_r(N), F_r(N), J_r(N) | `Ir_finite`, `Fr_finite`, `Jr_finite` | `Assembly.lean` |
| ν_j(N) | `nu_finite` | `Assembly.lean` |

The other conventions that occur in the main statements (division by zero, division and
subtraction of natural numbers, suprema, logarithms and real powers) are listed in Section 6
of `CORRESPONDENCE_MAP.md`, each with the reason why it changes nothing there.

## Building

    lake exe cache get
    lake build

The toolchain is `leanprover/lean4:v4.37.0-rc1` (file `lean-toolchain`), with Mathlib at the
tag `v4.37.0-rc1` (file `lakefile.toml`). With the prebuilt Mathlib files that the first
command downloads, the build takes under one minute on four cores.

## Axioms

There is no `sorry`, no `admit` and no declared axiom in the project. Every theorem named in
this file depends only on the three standard axioms of Lean with Mathlib, `propext`,
`Classical.choice` and `Quot.sound`. This is checked by the file `AxiomCheck.lean`:

    lake env lean AxiomCheck.lean

The command fails if one of the 41 theorems listed in that file depends on any other axiom.
The workflow of this repository runs it after the build, on every push and pull request.

The workflow also runs

    lake env leanchecker NondegenerateSums

which reads the compiled files of the project and checks every declaration again with the
kernel of Lean, independently of the elaborator that produced them.

## Correspondence with the paper

`CORRESPONDENCE_MAP.md` puts the statements of the paper and their Lean statements side by
side, with the definitions they depend on, the two hypotheses in their cited and used forms,
and what is not formalized. It is generated from the Lean source by `tools/build_map.py`, and
the workflow checks that it agrees with the source:

    python3 -I -B tools/build_map.py . --check CORRESPONDENCE_MAP.md

What the formalization does not establish: that the Lean statements say what the paper says,
which is a matter of reading, and which the correspondence map is meant to make short; the two
cited theorems; and anything about the novelty of the results.

## Files

| File | Contents |
|---|---|
| `NondegenerateSums.lean` | imports the seven modules of the folder `NondegenerateSums` |
| `NondegenerateSums/Defs.lean` | the definitions of the paper and the two hypotheses |
| `NondegenerateSums/Section2.lean` to `Section5.lean` | Sections 2 to 5 of the paper |
| `NondegenerateSums/AssemblyFractions.lean` | Theorem 1.3 from Proposition 4.7 (Section 4.6) |
| `NondegenerateSums/Assembly.lean` | the results without the intermediate hypotheses; the cited forms; finiteness |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | configuration of the build |
| `AxiomCheck.lean` | the axiom check |
| `CORRESPONDENCE_MAP.md`, `tools/build_map.py` | the correspondence map and its generator |
| `SHA256SUMS.txt` | SHA-256 of every other file of the repository; `sha256sum -c SHA256SUMS.txt` checks them |
| `CITATION.cff`, `LICENSE` | how to cite; Apache License 2.0 |
| `.gitignore` | keeps the build folder `.lake` out of the repository |
