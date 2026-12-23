"""Build the correspondence map between the paper on sums of fractions and its Lean formalization.

    python3 -I -B build_map.py REPO COMMIT > CORRESPONDENCE_MAP.md
    python3 -I -B build_map.py REPO HEAD --out CORRESPONDENCE_MAP.md
    python3 -I -B build_map.py REPO HEAD --doi DOI --out CORRESPONDENCE_MAP.md
    python3 -I -B build_map.py REPO COMMIT --aux paper.aux > CORRESPONDENCE_MAP.md
    python3 -I -B build_map.py REPO --check CORRESPONDENCE_MAP.md

REPO is a checkout of the formalization, COMMIT the full hash of the commit whose Lean files are
in REPO (used in the links). The word HEAD in its place stands for the commit that is checked out
in REPO; its hash is read from the files of `.git`. `--doi` gives the DOI under which that version
is archived. `--out FILE` writes the map to FILE in UTF-8 instead of the standard output; use it
where the shell would change the encoding of redirected output. With `--check` the hash and the
DOI are read from the map itself. The address of the repository is read from `CITATION.cff`
(`repository-code`). The Lean files are read as text; nothing is built or executed.

Every Lean statement, line number and link in the output is taken from the source by declaration
name, so the map cannot drift from the source without `--check` failing. The text on the paper's
side and the reading notes are written by hand, below. With `--aux`, the numbers of the paper's
results and equations used below are compared with the paper's .aux file.
"""
import glob
import os
import re
import sys

LIB = 'NondegenerateSums'
PAPER_DOI = '10.5281/zenodo.25550487'

# ---------------------------------------------------------------------------------------------
# Reading the Lean source
# ---------------------------------------------------------------------------------------------

DECL = re.compile(r"^(?:private\s+)?(?:noncomputable\s+)?(theorem|lemma|def|abbrev|structure|inductive)"
                  r"\s+([A-Za-z0-9_']+)")


class Source:
    def __init__(self, repo):
        self.files = {}
        self.where = {}
        flow = os.path.join(repo, '.github', 'workflows', 'lean.yml')
        self.workflow = open(flow, encoding='utf-8').read() if os.path.exists(flow) else ''
        self.axiom_names = []
        check = os.path.join(repo, 'AxiomCheck.lean')
        if os.path.exists(check):
            self.axiom_names = re.findall(r'^\s+SumsFractions\.([A-Za-z0-9_\']+)\s*$',
                                          open(check, encoding='utf-8').read(), re.M)
        lakefile = open(os.path.join(repo, 'lakefile.toml'), encoding='utf-8').read()
        self.version = re.search(r'^version\s*=\s*"([^"]+)"', lakefile, re.M).group(1)
        self.mathlib = re.search(r'^rev\s*=\s*"([^"]+)"', lakefile, re.M).group(1)
        self.toolchain = open(os.path.join(repo, 'lean-toolchain'), encoding='utf-8').read().strip()
        cff = open(os.path.join(repo, 'CITATION.cff'), encoding='utf-8').read()
        self.github = re.search(r'^repository-code:\s*"([^"]+)"', cff, re.M).group(1).rstrip('/')
        for path in sorted(glob.glob(os.path.join(repo, LIB, '*.lean'))):
            rel = LIB + '/' + os.path.basename(path)
            lines = open(path, encoding='utf-8').read().split('\n')
            self.files[rel] = lines
            for i, line in enumerate(lines):
                m = DECL.match(line)
                if m:
                    self.where.setdefault(m.group(2), []).append((rel, i + 1, m.group(1)))

    def loc(self, name):
        hits = self.where.get(name, [])
        if len(hits) != 1:
            raise SystemExit('declaration %r: %d matches in the source' % (name, len(hits)))
        return hits[0]

    def text(self, name):
        """Statement of a theorem (up to ':='), or the whole of a definition."""
        rel, ln, kind = self.loc(name)
        lines = self.files[rel]
        out = []
        k = ln - 1
        if kind not in ('theorem', 'lemma'):
            while k < len(lines) and lines[k].strip() != '':
                out.append(lines[k])
                k += 1
            return '\n'.join(out)
        while k < len(lines):
            line = lines[k]
            m = re.search(r'\s*:=(\s*by)?\s*$', line)
            if m:
                out.append(line[:m.start()])
                break
            out.append(line)
            k += 1
            if k - ln > 80:
                raise SystemExit('statement of %r does not end within 80 lines' % name)
        return '\n'.join(out).rstrip()


def after_hypotheses(src, name, head):
    """The words of the statement of `name` after its hypotheses, which must match `head`."""
    m = re.match(r'theorem\s+%s\s+%s\s*:(.*)\Z' % (re.escape(name), head), src.text(name), re.S)
    if not m:
        raise SystemExit('head of %r not as expected' % name)
    return m.group(1).split()


def counted(src, name):
    """The words of the first `{p : ... // ...}` in the text of `name`."""
    text = src.text(name)
    start = text.index('{p : ')
    depth, i = 0, start
    while True:
        depth += {'{': 1, '}': -1}.get(text[i], 0)
        i += 1
        if depth == 0:
            return text[start:i].split()


def esc(text):
    """Escape the two characters that Markdown reads as emphasis, in hand-written formulas."""
    return text.replace('_', '\\_').replace('*', '\\*')


def depends_on(src, names):
    """Project definitions (public `def`s) on which the statements `names` depend, transitively."""
    defs = {n for n, hits in src.where.items() for rel, ln, kind in hits
            if kind in ('def', 'abbrev', 'structure', 'inductive') and len(hits) == 1
            and not src.files[rel][ln - 1].startswith('private')}

    def refs(text, skip=None):
        toks = set(re.findall(r"(?<![.A-Za-z0-9_])[A-Za-z_][A-Za-z0-9_']*", text))
        return {t for t in toks if t in defs and t != skip}
    seen, todo = set(), [t for n in names for t in refs(src.text(n))]
    while todo:
        t = todo.pop()
        if t not in seen:
            seen.add(t)
            todo += list(refs(src.text(t), skip=t))
    return seen


class Doc:
    """Collects the paragraphs. Links are reference-style, so that the text stays readable as text."""

    def __init__(self, src, commit):
        self.src, self.commit, self.out, self.refs = src, commit, [], []

    def url(self, name):
        rel, ln, _ = self.src.loc(name)
        return '%s/blob/%s/%s#L%d' % (self.src.github, self.commit, rel, ln)

    def ref(self, name):
        """The link label of a declaration. Labels are compared without regard to case in Markdown,
        so a name that differs from an earlier one only in case (`theta`, `Theta`) gets a suffix."""
        if name not in self.refs:
            self.refs.append(name)
        earlier = [n for n in self.refs[:self.refs.index(name)] if n.lower() == name.lower()]
        return name if not earlier else '%s-%d' % (name, len(earlier) + 1)

    def link(self, name):
        return '[`%s`][%s]' % (name, self.ref(name))

    def where(self, name):
        rel, ln, _ = self.src.loc(name)
        return '[`%s:%d`][%s]' % (rel.split('/')[1], ln, self.ref(name))

    def place(self, name):
        rel, ln, _ = self.src.loc(name)
        return '`%s`, line %d' % (rel.split('/')[1], ln)

    def p(self, *chunks):
        self.out.append('\n'.join(chunks))

    def lean(self, name):
        self.out.append('```lean\n%s\n```' % self.src.text(name))

    def render(self):
        labels = [self.ref(n).lower() for n in self.refs]
        if len(set(labels)) != len(labels):
            raise SystemExit('two link labels differ only in case')
        links = '\n'.join('[%s]: %s' % (self.ref(n), self.url(n)) for n in self.refs)
        return '\n\n'.join(self.out + [links]) + '\n'


# ---------------------------------------------------------------------------------------------
# The paper's side (written by hand)
# ---------------------------------------------------------------------------------------------

# label -> number, as printed in the paper; compared with the .aux file under --aux
NUMBERS = {
    'thm:equation': '1.1', 'cor:equation': '1.2', 'thm:fractions': '1.3',
    'lem:factors': '2.1', 'lem:crossden': '2.2', 'lem:lattice': '2.3',
    'lem:sideA': '3.1', 'lem:sideB': '3.2', 'prop:block': '3.3', 'lem:terms': '3.4',
    'prop:choice': '4.1', 'lem:exchange': '4.2', 'lem:one': '4.3', 'lem:reduction': '4.4',
    'prop:Cr': '4.5', 'rem:k4': '4.6', 'prop:blockh': '4.7',
    'lem:blocks': '5.1', 'lem:counts': '5.2', 'rem:Jr': '5.3',
    'eq:main': '1.1', 'eq:divisor': '1.2', 'eq:Ap': '2.1', 'eq:basic': '3.1', 'eq:MJ': '3.2',
    'eq:div': '3.3', 'eq:hyp': '4.1',
}

MAIN = [
    dict(kind='Theorem', label='thm:equation', lean='assembly_thm_equation', paper="""\
> For every integer r ≥ 2 and every ε > 0,
>
> &nbsp;&nbsp;&nbsp;&nbsp;⌊N/6⌋·N^(r−2) ≤ F_r(N) ≪_{r,ε} N^(r−1+ε) &nbsp; (N ≥ 1).""", notes=[
        'Two clauses joined by `∧`: the lower bound, an inequality between natural numbers, and the upper bound.',
        '`N / 6` is the division of natural numbers, which is ⌊N/6⌋.',
        '`Fr r N` is F_r(N) (Section 4).',
        'In the upper bound the constant `C` is quantified after `r` and `ε` and before `N`: it depends on r and ε only.',
        '`hBK` and `hHB` are the two cited theorems, as hypotheses (Section 5). The paper states the theorem without hypotheses and cites the two theorems in the proof.',
    ]),
    dict(kind='Corollary', label='cor:equation', lean='assembly_cor_equation', paper="""\
> Let r ≥ 2 be an integer and ε > 0. Then, for N ≥ 1,
>
> (i) J_r(N) ≪_{r,ε} N^(r−1+ε);
>
> (ii) ⌊N/2⌋·(⌊N/2⌋ − 1) ≤ J_3(N) ≪_ε N^(2+ε), so that J_3(N) = N^(2+o(1));
>
> (iii) I_r(N) = r!·N^r + O_{r,ε}(N^(r−1+ε)).""", notes=[
        'Three clauses joined by `∧`, (i), (ii), (iii); the clause (ii) has two parts, the lower and the upper bound.',
        'In (ii) the lower bound is an inequality between natural numbers, for every N. `N / 2` is ⌊N/2⌋. The subtraction of natural numbers stops at 0, and this changes nothing: for N ≤ 1 the factor `N / 2` is 0, as ⌊N/2⌋ is.',
        'The upper bound of (ii) is stated for the `ε` of the corollary; r does not occur in it.',
        'The consequence "so that J_3(N) = N^(2+o(1))" of (ii) is not a separate declaration.',
        'In (iii) the O-term is a bound for the absolute value of the difference.',
        'Each constant `C` depends on r and ε only.',
    ]),
    dict(kind='Theorem', label='thm:fractions', lean='thm_fractions', paper="""\
> Let k ≥ 6 be even, let nᵢ ≥ 1 and Qᵢ ≥ 1 be real numbers, 1 ≤ i ≤ k, and put
>
> &nbsp;&nbsp;&nbsp;&nbsp;ρ* = max(1, maxᵢ Qᵢ/nᵢ), &nbsp; Y* = max(2, Q₁, …, Q_k, n₁, …, n_k).
>
> For every ε > 0 the number of non-degenerate solutions (a, q) ∈ ℤ^k × ℕ^k of
>
> &nbsp;&nbsp;&nbsp;&nbsp;Σᵢ aᵢ/qᵢ = 0, &nbsp; qᵢ ≤ Qᵢ, &nbsp; (aᵢ, qᵢ) = 1, &nbsp; 0 < |aᵢ| ≤ nᵢ,
>
> is ≪_{k,ε} (Y*)^ε·(ρ*)^(k/2−1)·∏ᵢ nᵢ. In particular, for nᵢ = n and Qᵢ = Q with 1 ≤ n ≤ Q, it is ≪_{k,ε} n^(k/2+1)·Q^(k/2−1+ε).""", notes=[
        'The statement uses no definition of the project: the count, ρ* and Y* are written out.',
        '`p` is the pair (a, q): `p.1 i` is aᵢ, an integer, and `p.2 i` is qᵢ, a natural number with `1 ≤ p.2 i` (ℕ in the paper is the set of positive integers).',
        'The three conditions in the first pair of parentheses are: qᵢ ≥ 1; (aᵢ, qᵢ) = 1, written with the absolute value of aᵢ; Σᵢ aᵢ/qᵢ = 0, the fractions being added in ℚ.',
        'The next condition is non-degeneracy (Section 1.2 of the paper): the sum over `I` is not 0 for every non-empty `I` other than the whole of the index set.',
        '`⨆ i, Q i` is the maximum of the Qᵢ: the supremum of finitely many real numbers, of which there is at least one since k ≥ 6. So `max 2 (max (⨆ i, Q i) (⨆ i, n i))` is Y* and `max 1 (⨆ i, Q i / n i)` is ρ*.',
        'The number of solutions is `Nat.card` of the type of the solutions, which is finite (Section 6).',
        'The constant `C` is quantified after `k` and `ε` and before `n` and `Q`.',
        'The paper proves the theorem in Section 4.6. The same statement with the count and the two maxima under their names (`fracCount`, `rhoStar`, `YStar`) is {fractionsHypothesis_of_section3}.',
    ], extra=[('The second assertion ("In particular")', 'thm_fractions_equal',
               'The count is the one above with `n i` and `Q i` replaced by `n` and `Q`.')]),
]

DEFS = [
    ('The equation with reciprocals (Section 1.1)', [
        ('EqSolution', '(1.1): 1/x₁ + … + 1/x_r = 1/y₁ + … + 1/y_r with 1 ≤ xᵢ, yᵢ ≤ N, in integers xᵢ, yᵢ.',
         'The two sums are equal as rational numbers.'),
        ('Trivial', 'A solution (x, y) is trivial if (y₁, …, y_r) is a permutation of (x₁, …, x_r).', None),
        ('Irreducible', 'A solution is irreducible if no xᵢ is equal to a yⱼ.', None),
        ('Ir', 'I_r(N), the number of all solutions.', '`p` is the pair (x, y). The type counted is finite: {Ir_finite}.'),
        ('Fr', 'F_r(N), the number of the non-trivial solutions.', 'The type counted is finite: {Fr_finite}.'),
        ('Jr', 'J_r(N), the number of the irreducible solutions.', 'The type counted is finite: {Jr_finite}.'),
    ]),
    ('The two hypotheses (Section 5 of this document)', [
        ('fracSum', 'The subsum Σ_{i ∈ I} aᵢ/qᵢ.', None),
        ('bkCount', 'The number of solutions of Σᵢ aᵢ/qᵢ ∈ ℤ with (aᵢ, qᵢ) = 1, |aᵢ| ≤ n and qᵢ ≤ Q.',
         'The index set has j elements; "∈ ℤ" is written "equal to an integer m".'),
        ('BKHypothesis', '[BK, Theorem 3]: for odd k ≥ 3 this number is ≪_k (log Q)^(O_k(1))·n^((k+1)/2)·Q^((k−1)/2).',
         '`j` is the k of the paper. `(j + 1) / 2` and `(j - 1) / 2` are divisions of natural numbers, exact because j is odd.'),
        ('hbCount', 'The number of integer points with coprime coordinates and maxᵢ |ξᵢ| ≤ B on Cayley\'s cubic surface Σᵢ ∏_{i′≠i} Xᵢ′ = 0 that lie on none of its nine lines Xᵢ = Xᵢ′ = 0 and Xᵢ₁ + Xᵢ₂ = Xᵢ₃ + Xᵢ₄ = 0.',
         'The indices 0, 1, 2, 3 stand for 1, 2, 3, 4. The six lines Xᵢ = Xᵢ′ = 0 are excluded by the condition 0 < |ξᵢ| for all i: on the surface, a point with one coordinate 0 has a second coordinate 0. The other three lines are the three conditions written last.'),
        ('HBHypothesis', 'This number is ≪ B(log 2B)⁶ for all B ≥ 1 (proof of Lemma 5.2).', None),
    ]),
]

INTERMEDIATE = [
    ('Lemma', 'lem:factors', 'lem_factors_i lem_factors_ii_chain lem_factors_ii_coprime lem_factors_iii',
     'Four declarations: (i); the two assertions of (ii); (iii).'),
    ('Lemma', 'lem:crossden', 'lem_crossden', ''),
    ('Lemma', 'lem:lattice', 'lem_lattice', 'The points counted are the finite set `latticePoints H U V` (`mem_latticePoints`). The proof is not the paper\'s (Section 8).'),
    ('Lemma', 'lem:sideA', 'lem_sideA', 'The families counted are the finite set `sideAFamilies` (`mem_sideAFamilies`, `SideACond`).'),
    ('Lemma', 'lem:sideB', 'lem_sideB', 'The families counted are the finite set `sideBFamilies` (`mem_sideBFamilies`, `SideBCond`).'),
    ('Proposition', 'prop:block', 'prop_block', 'Ξ is written out, term for term as in the definition `Xi`.'),
    ('Lemma', 'lem:terms', 'lem_terms', 'With the exponents `eL`, the formula of the paper\'s proof.'),
    ('Proposition', 'prop:choice', 'prop_choice', 'The conclusion is `sec4_ChoiceConclusion`.'),
    ('Lemma', 'lem:exchange', 'lem_exchange', ''),
    ('Lemma', 'lem:one', 'lem_one', ''),
    ('Lemma', 'lem:reduction', 'lem_reduction', 'The statement (C_r) is `CrStatement r`.'),
    ('Proposition', 'prop:Cr', 'prop_Cr', ''),
    ('Proposition', 'prop:blockh', 'prop_blockh_unconditional', ''),
    ('Lemma', 'lem:blocks', 'lem_blocks lem_blocks_J', 'Two declarations, for F_r and for J_r. The partitions are `blockPartitions r` and `blockPartitions3 r`.'),
    ('Lemma', 'lem:counts', 'assembly_lem_counts', 'Hypotheses `BKHypothesis` and `HBHypothesis`.'),
]

# results proved with a hypothesis that stands for a result of another file (Section 7)
STAGED = [
    ('prop_blockh', 'Proposition 4.7', '`BlockHypothesis r`, `TermsHypothesis r`', 'prop_blockh_unconditional'),
    ('fractionsHypothesis_of_block_terms', 'Theorem 1.3, first assertion',
     '`BlockHypothesis r`, `TermsHypothesis r` for every r', 'fractionsHypothesis_of_section3'),
    ('lem_counts', 'Lemma 5.2', '`FractionsHypothesis`, and the two cited theorems', 'assembly_lem_counts'),
    ('thm_equation', 'Theorem 1.1', '`FractionsHypothesis`, and the two cited theorems', 'assembly_thm_equation'),
    ('cor_equation', 'Corollary 1.2', '`FractionsHypothesis`, and the two cited theorems', 'assembly_cor_equation'),
]

OTHER_DEFS = [
    ('𝒮_k; non-degenerate; rational solution (Sections 1.2, 1.4, 2.1)', 'Sk NonDegenerate RationalSolution'),
    ('I_ℓ(p), e_p(S), g_S (Section 2.1)', 'levelSet eCount gFactor'),
    ('the chain 𝒞_p and A_p(J), (2.1); not used by the other files', 'chainOf Ap'),
    ('a box 𝔅 = ((G_S), (n_i)); Γ_i, ϱ_i, Y, N(𝔅) (Section 3.1)', 'Box Gamma varrho Ybox boxCount'),
    ('cross sets; D_X (Sections 3.1, 3.2)', 'Cross DX'),
    ('a peeling of X; 𝒫_m, 𝒯_m, Π_m, C_m (Section 3.2)', 'Peeling Pm Tm PiM CM'),
    ('an order of Z; Z_s, 𝒯′_s, K_s, C′_s (Section 3.3)', 'OrderOf Ztail Tprime Ks Cs'),
    ('ω_T(S), Θ_L, Ξ (Section 3.4)', 'omega Theta Xi'),
    ('κ_b, the hypotheses (4.1), Δ_T, ℓ(A, a), peelable sets (Section 4.1)', 'kappa ChoiceHyp Delta ell Peelable'),
    ('cores and the statement (C_r) (Section 4.3)', 'Core CrStatement'),
    ('ρ*, Y* (Theorem 1.3)', 'rhoStar YStar'),
    ('ν_j(N), θ_j (Section 5)', 'nu theta'),
]


# ---------------------------------------------------------------------------------------------
# The document
# ---------------------------------------------------------------------------------------------

def build(src, commit, doi=None):
    d = Doc(src, commit)
    num = NUMBERS
    head_used = r'\(hBK : BKHypothesis\) \(hHB : HBHypothesis\)'
    head_cited = r'\(hBK : BKHypothesisCited\) \(hHB : HBHypothesisCited\)'
    for name in ('assembly_thm_equation', 'assembly_cor_equation'):
        if after_hypotheses(src, name, head_used) != after_hypotheses(src, name + '_cited', head_cited):
            raise SystemExit('%s_cited does not have the statement of %s' % (name, name))
    for stmt, definition in (('thm_fractions_finite', 'thm_fractions'), ('Ir_finite', 'Ir'),
                             ('Fr_finite', 'Fr'), ('Jr_finite', 'Jr'), ('nu_finite', 'nu')):
        if counted(src, stmt) != counted(src, definition):
            raise SystemExit('%s is not about the type counted in %s' % (stmt, definition))

    def fill(text):
        return re.sub(r'\{([A-Za-z0-9_]+)\}', lambda m: d.link(m.group(1)), text)

    main_names = [m['lean'] for m in MAIN] + [e for m in MAIN for _, e, _ in m.get('extra', [])]
    main_lines = sum(src.text(n).count('\n') + 1 for n in main_names)
    def_names = [n for _, items in DEFS for n, _, _ in items]
    def_lines = sum(src.text(n).count('\n') + 1 for n in def_names)
    in_defs = [n for n, hits in src.where.items() for rel, ln, kind in hits if rel.endswith('/Defs.lean')]
    other_names = [n for _, names in OTHER_DEFS for n in names.split()]
    missing = sorted(set(in_defs) - set(def_names) - set(other_names))
    if missing or set(other_names) - set(in_defs):
        raise SystemExit('definitions of Defs.lean and the lists of the map differ: %s %s'
                         % (missing, sorted(set(other_names) - set(in_defs))))
    need = depends_on(src, main_names)
    if need != set(def_names):
        raise SystemExit('Section 4 does not list exactly the definitions used by Section 3: %s'
                         % sorted(need ^ set(def_names)))
    inter_names = [n for _, _, names, _ in INTERMEDIATE for n in names.split()]

    if doi is None:
        archive = 'This is version %s of the formalization.' % src.version
    else:
        archive = ('This is version %s of the formalization. This version is archived at '
                   '[doi:%s](https://doi.org/%s).' % (src.version, doi, doi))

    d.p('# Correspondence between the paper and its Lean formalization')
    d.p('**Paper.** Nour Eddine Nouar, *Non-degenerate sums of fractions and a symmetric equation with '
        'reciprocals*, [doi:%s](https://doi.org/%s), version 1. The numbers of sections, results and '
        'equations below are those of this version.' % (PAPER_DOI, PAPER_DOI))
    d.p('**Formalization.** %s at commit `%s`. %s Lean toolchain `%s`, Mathlib at the tag `%s`. All '
        'declarations are in the namespace `SumsFractions`. Every link below points to a line of this commit.'
        % (src.github, commit, archive, src.toolchain, src.mathlib))

    # ---- 1
    d.p('## 1. What the formalization establishes, and what it does not')
    d.p('Each theorem listed in this document is proved in Lean 4 with Mathlib from the hypotheses '
        'written in its statement. The proofs are checked by Lean when the project is built.')
    d.p('Theorem 1.3 and all the results of Sections 2 to 4 of the paper are proved without hypotheses. '
        'Theorem 1.1, Corollary 1.2 and Lemma 5.2 are proved under two hypotheses, `BKHypothesis` and '
        '`HBHypothesis`. These are the two theorems of other authors that the paper cites in the proof of '
        'Lemma 5.2: [BK, Theorem 3] of Bloom and Kuperberg, and the theorem of Heath-Brown on Cayley\'s '
        'cubic surface. They are hypotheses written in the statements, not axioms (Section 5). The paper '
        'states the three results without hypotheses; in Lean they are implications.')
    d.p('The formalization does not establish:',
        '',
        '- that the Lean statements say what the paper says. This is a matter of reading; Sections 3 to 5 '
        'put the two texts side by side to make that reading short;',
        '- the two cited theorems;',
        '- the proofs as they are written in the paper. The formal proof follows the same route '
        '(Section 7 lists the intermediate statements; Section 8 says where it departs from it), but what '
        'Lean checks is the formal proof;',
        '- the parts of the paper listed in Section 8;',
        '- anything about the novelty of the results.')

    # ---- 2
    d.p('## 2. How to read this document')
    d.p('To be convinced that the main results hold as they are stated in the paper, it suffices to compare:',
        '',
        '- the %d statements of Section 3 (%d lines of Lean);' % (len(main_names), main_lines),
        '- the %d definitions of Section 4 (%d lines of Lean), which are all the definitions of the '
        'project on which those statements depend;' % (len(def_names), def_lines),
        '- the two hypotheses of Section 5.')
    d.p('The other %d numbered results, in %d declarations, and the other %d definitions of `Defs.lean` '
        '(Section 7) are intermediate. Their agreement with the paper is not needed for the correctness of '
        'the main results, because the proofs are checked by Lean; they are listed to show that the '
        'formalization follows the paper.'
        % (len(INTERMEDIATE), len(inter_names), len(other_names)))
    d.p('Reading the Lean text:',
        '',
        '- "X ≪\\_{r,ε} Y" is written `∀ r, … → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ N, … → X ≤ C * Y`: the '
        'constant `C` comes after the parameters on which it may depend and before all the other variables.',
        '- `(N : ℝ)` is the natural number `N` regarded as a real number; `(p.1 i : ℚ)` is the integer '
        '`p.1 i` regarded as a rational number.',
        '- `Fin k` is the set {0, …, k − 1}, which stands for the paper\'s [k] = {1, …, k}; a k-tuple is a '
        'function on `Fin k`, and `∑ i, f i` and `∏ i, f i` are the sum and the product over all i.',
        '- `Finset (Fin k)` is the type of the subsets of [k].',
        '- `Nat.card {p : T // P p}` is the number of the `p` of type `T` with the property `P p`.',
        '- `x ^ y` with a real exponent is the real power; `Real.log` is the natural logarithm; '
        '`r.factorial` is r!.')

    # ---- 3
    d.p('## 3. The main statements')
    for m in MAIN:
        d.p('### %s %s' % (m['kind'], num[m['label']]))
        d.p('**Paper.**', '', esc(m['paper']))
        d.p('**Lean.** %s (%s)' % (d.link(m['lean']), d.place(m['lean'])))
        d.lean(m['lean'])
        d.p('**Reading notes.**', '', *['- ' + fill(n) for n in m['notes']])
        for what, e, note in m.get('extra', []):
            d.p('%s: %s (%s)' % (what, d.link(e), d.place(e)))
            d.lean(e)
            d.p(note)

    # ---- 4
    d.p('## 4. The definitions used by the main statements')
    d.p('These are the %d definitions of the project that occur in the statements of Section 3, directly or '
        'through one another. Theorem 1.3 uses none. For each: the paper\'s definition, the Lean text, and '
        'a note where the Lean text is not a word-for-word transcription.' % len(def_names))
    for title, items in DEFS:
        d.p('### %s' % title)
        for name, paper, note in items:
            d.p('**%s** — %s' % (esc(paper), d.where(name)))
            d.lean(name)
            if note:
                d.p('*Note.* ' + fill(note))

    # ---- 5
    d.p('## 5. The two cited theorems')
    d.p('Each cited theorem appears in two forms: the form in which its source states it, and the form in '
        'which the proof of Lemma 5.2 uses it. The second is derived from the first in Lean, and Theorem 1.1 '
        'and Corollary 1.2 are also stated with the first.')
    d.p('### 5.1 Bloom and Kuperberg: sums of an odd number of fractions')
    d.p('**Published statement.** T. F. Bloom and V. Kuperberg, *Odd moments and adding fractions*, '
        'arXiv:2312.09021, Theorem 3:')
    d.p(esc('> Let Q ≥ 2 and 1 ≤ n ≤ Q be integers, and let k ≥ 3 be an odd integer. The number of solutions to '
            'a₁/q₁ + ⋯ + a_k/q_k ∈ ℤ where gcd(aᵢ, qᵢ) = 1 for 1 ≤ i ≤ k, with |aᵢ| ≤ n and qᵢ ≤ Q for 1 ≤ i ≤ k, '
            'is ≪ (log Q)^(O(1))·n^((k+1)/2)·Q^((k−1)/2).'))
    d.p('**In the paper.** Section 1.2 quotes the bound, for the number of all solutions with '
        '(aᵢ, qᵢ) = 1, |aᵢ| ≤ n ≤ Q and qᵢ ≤ Q. The proof of Lemma 5.2 uses it for odd j with n = 1 and Q = N ≥ 2.')
    d.p('**In Lean.**')
    rows = [
        ('bkCount', 'the number of solutions, for real n and Q'),
        ('BKHypothesisCited', 'the published statement: integers n and Q with 1 ≤ n ≤ Q and Q ≥ 2'),
        ('BKHypothesis', 'the same bound for real n and Q with 1 ≤ n ≤ Q and Q ≥ 2; the form used'),
        ('bkCount_floor', 'for real n, Q ≥ 0 the number of solutions is the number for ⌊n⌋ and ⌊Q⌋, proved'),
        ('bkHypothesis_of_cited', '`BKHypothesisCited` implies `BKHypothesis`, proved'),
    ]
    d.p('| Declaration | Location | Content |', '|---|---|---|',
        *['| `%s` | %s | %s |' % (n, d.where(n), c) for n, c in rows])
    d.lean('BKHypothesisCited')
    d.p('**Left to the reader.** That `BKHypothesisCited` is the published statement. The implied '
        'constants of the published statement depend on k; in Lean, `C` and the exponent `A` of the '
        'logarithm are chosen after `j`. A solution with some aᵢ = 0 has qᵢ = 1 and is counted, in the '
        'published statement and in `bkCount`.')

    d.p('### 5.2 Heath-Brown: rational points on Cayley\'s cubic surface')
    d.p('**Published statement.** D. R. Heath-Brown, *The density of rational points on Cayley\'s cubic '
        'surface*, Proceedings of the Session in Analytic Number Theory and Diophantine Equations, Bonner '
        'Math. Schriften 360, Univ. Bonn, 2003; quoted here from arXiv:math/0210333, Introduction. '
        'With U the complement of the nine lines in the surface,')
    d.p('> N(B) = #{x ∈ ℤ⁴ : x ∈ U, max |xᵢ| ≤ B, x primitive},',
        '>',
        '> where x is primitive if h.c.f.(x₁, x₂, x₃, x₄) = 1; and',
        '>',
        '> **Theorem.** B(log B)⁶ ≪ N(B) ≪ B(log B)⁶.')
    d.p('**In the paper (proof of Lemma 5.2).** "Heath-Brown proved that the number of such points with '
        'coprime coordinates and maxᵢ |ξᵢ| ≤ B is ≪ B(log B)⁶; as this number is bounded for bounded B, it '
        'is ≪ B(log 2B)⁶ for all B ≥ 1."')
    d.p('**In Lean.**')
    rows = [
        ('hbCount', 'N(B), for a natural number B (Section 4)'),
        ('HBHypothesisCited', 'the upper bound N(B) ≤ C·B·(log B)⁶ for B ≥ 2'),
        ('HBHypothesis', 'N(B) ≤ C·B·(log 2B)⁶ for B ≥ 1; the form used'),
        ('hbHypothesis_of_cited', '`HBHypothesisCited` implies `HBHypothesis`, proved'),
    ]
    d.p('| Declaration | Location | Content |', '|---|---|---|',
        *['| `%s` | %s | %s |' % (n, d.where(n), c) for n, c in rows])
    d.lean('HBHypothesisCited')
    d.p('**Left to the reader.** That `HBHypothesisCited` is the published upper bound. The published '
        'bound is a statement for large B; `HBHypothesisCited` is stated for every integer B ≥ 2. On a '
        'bounded range of B the count is bounded and B(log B)⁶ ≥ 2(log 2)⁶ > 0, so the two differ only in '
        'the constant. That `hbCount B` counts the points of U is the note to `hbCount` in Section 4.')
    d.p('### 5.3 The main results with the cited forms')
    d.p('| Declaration | Location | Content |', '|---|---|---|',
        '| `assembly_thm_equation_cited` | %s | Theorem 1.1 under `BKHypothesisCited` and `HBHypothesisCited` |'
        % d.where('assembly_thm_equation_cited'),
        '| `assembly_cor_equation_cited` | %s | Corollary 1.2 under `BKHypothesisCited` and `HBHypothesisCited` |'
        % d.where('assembly_cor_equation_cited'))
    d.p('Each has, word for word, the statement of the theorem of Section 3 after the two hypotheses; '
        'the generator of this document checks it.')

    # ---- 6
    d.p('## 6. Lean conventions that could hide a difference')
    d.p('In Lean every expression has a value, including some that are undefined on paper. The cases that '
        'occur in Sections 3 and 4:')
    d.p('| Convention | Where it occurs | Why it changes nothing here |', '|---|---|---|',
        '| `Nat.card` of an infinite type is 0 | the counts of Theorem 1.3, %s, %s, %s | The types counted '
        'are finite: theorems %s, %s, %s, %s. An upper bound for a count that is 0 by this convention would '
        'say nothing. (In the hypotheses the convention could only make a hypothesis easier to satisfy.) |'
        % (d.link('Ir'), d.link('Fr'), d.link('Jr'), d.link('thm_fractions_finite'), d.link('Ir_finite'),
           d.link('Fr_finite'), d.link('Jr_finite')),
        '| `x / 0 = 0` | the fractions aᵢ/qᵢ, 1/xᵢ, 1/yᵢ and Qᵢ/nᵢ | No denominator is 0: `1 ≤ p.2 i` is '
        'among the conditions of each count, `1 ≤ x i` and `1 ≤ y i` are in `EqSolution`, and nᵢ ≥ 1. |',
        '| division of natural numbers is rounded down | `N / 6`, `N / 2`; `(j + 1) / 2`, `(j - 1) / 2` | '
        'The first two are the integer parts of the paper. The last two are exact, j being odd. |',
        '| subtraction of natural numbers stops at 0 | `r - 2`, `(N / 2) - 1` | r ≥ 2; for N ≤ 1 the '
        'product ⌊N/2⌋(⌊N/2⌋ − 1) is 0 with either reading. |',
        '| `⨆` of a family of real numbers that is empty or unbounded is 0 | `⨆ i, Q i`, `⨆ i, n i`, '
        '`⨆ i, Q i / n i` | The index set `Fin k` is finite and, as k ≥ 6, not empty; the supremum is the maximum. |',
        '| `Real.log x` is defined for x ≤ 0, and `x ^ y` for real y and x ≤ 0 | `Real.log Q`, '
        '`Real.log (2 * B)`, `Real.log B`; the powers of N, of n, Q, and of the two maxima | Q ≥ 2 and B ≥ 1 '
        '(B ≥ 2 for `Real.log B`); N ≥ 1, n ≥ 1, Q ≥ 1, and the maxima are at least 2 and at least 1. |')
    d.p('The finiteness theorems named in the table are stated as follows. In each, the type is, word for '
        'word, the type counted in the statement or definition concerned; the generator of this document '
        'checks it.')
    for n in ('thm_fractions_finite', 'Ir_finite', 'Fr_finite', 'Jr_finite'):
        d.p('%s (%s)' % (d.link(n), d.place(n)))
        d.lean(n)
    d.p('In the intermediate statements of Section 7 the counts are cardinalities of finite sets '
        '(`Finset`), or `Nat.card` of types that are finite: the type counted by `nu` (%s), and the type '
        'counted by `boxCount`, which is in bijection with the finite set `boxSolutions` (%s).'
        % (d.link('nu_finite'), d.link('boxCount_eq_card_boxSolutions')))

    # ---- 7
    d.p('## 7. Intermediate results and the other definitions')
    d.p('| Paper | Lean declaration | Location | Note |', '|---|---|---|---|',
        *['| %s %s | %s | %s | %s |' % (k, num[lab], ', '.join('`%s`' % n for n in names.split()),
                                        ', '.join(d.where(n) for n in names.split()), note)
          for k, lab, names, note in INTERMEDIATE])
    d.p('**How the files depend on one another.** `Section4.lean` does not import `Section3.lean`, and '
        '`Section5.lean` imports neither. A result of these files that needs a result of an earlier section '
        'takes it as a hypothesis: %s and %s stand for Proposition 3.3 and Lemma 3.4, and %s for the first '
        'assertion of Theorem 1.3. `Assembly.lean` proves these three hypotheses (%s, %s, %s) and states the '
        'results without them. The proof of Theorem 1.3 from Proposition 4.7 (Section 4.6 of the paper) is '
        '`AssemblyFractions.lean`.'
        % (d.link('BlockHypothesis'), d.link('TermsHypothesis'), d.link('FractionsHypothesis'),
           d.link('blockHypothesis_of_section3'), d.link('termsHypothesis_of_section3'),
           d.link('fractionsHypothesis_of_section3')))
    d.p('| Declaration with the intermediate hypotheses | Result | Hypotheses | Without them |', '|---|---|---|---|',
        *['| %s | %s | %s | %s |' % (d.link(a), res, hyp, d.link(b)) for a, res, hyp, b in STAGED])
    d.p('The definitions of `Defs.lean` not shown in Section 4:')
    d.p('| Paper | Lean definition |', '|---|---|',
        *['| %s | %s |' % (esc(paper), ', '.join(d.link(n) for n in names.split()))
          for paper, names in OTHER_DEFS])
    d.p('Some of these are defined on more than the paper uses: `Peeling` and `OrderOf` contain functions '
        'on all natural numbers, of which only the values at the paper\'s indices are constrained, and '
        '`gFactor` and `eCount` have values for the empty set and for denominators equal to 0. The comments '
        'at the definitions say which part is the paper\'s.')

    # ---- 8
    d.p('## 8. What is not formalized, and where the formal proof departs from the paper')
    d.p('Not formalized:',
        '',
        '- Remark 4.6 (why the method does not work for k = 4) and Remark 5.3 (on the order of J_r(N)).',
        '- The discussion of the introduction, and the statements made there in passing: J_r(N) ≤ F_r(N), '
        'F₂(N) = J₂(N), and the sharper bound F₂(N) ≪ N(log 2N)⁷ for r = 2.',
        '- The consequence J₃(N) = N^(2+o(1)) of Corollary 1.2 (ii), as a separate statement.',
        '- The equality ν₂(N) = 2N in the proof of Lemma 5.2: the formal proof uses the inequality ≤ only.')
    d.p('Where the formal proof departs from the paper:',
        '',
        '- Lemma 2.3 is proved in the paper with Pick\'s theorem. The formal proof orders the primitive '
        'points by slope and uses disjoint triangles of area at least d/2. The statement and the constant '
        'are the paper\'s.',
        '- Corollary 1.2 (i) is proved from the second assertion of Lemma 5.1 and Lemma 5.2, not through '
        'J_r(N) ≤ F_r(N).',
        '- The exponents e_L(S) of Lemma 3.4, which the lemma says exist, are given by a formula (%s), the '
        'one of the paper\'s proof.' % d.link('eL'))
    d.p('In the source: the definitions %s and %s record notation of the paper and are not used by the '
        'other files.' % (d.link('chainOf'), d.link('Ap')))

    # ---- 9
    d.p('## 9. Checking again')
    names = src.axiom_names
    checker = 'leanchecker' in src.workflow
    d.p('- **Build.** `lake exe cache get && lake build` in a checkout of the commit above. The '
        'repository\'s GitHub Actions workflow runs the build on every push; its runs are public on the '
        'Actions page of the repository.',
        '- **No `sorry`.** A proof left open with `sorry` gives a warning, not a build failure. The text '
        'search `grep -rnE \'\\b(sorry|admit|native_decide)\\b|^(private |protected )?(axiom|unsafe|opaque) \' '
        '%s %s.lean` returns no line.' % (LIB, LIB),
        '- **Axioms.** The workflow also runs `lake env lean AxiomCheck.lean`. That file fails unless '
        'each of the %d theorems listed in it depends on no axiom other than `propext`, `Classical.choice` '
        'and `Quot.sound`, and it prints the axioms of each in the log of the build.' % len(names),
        *(['- **The kernel, a second time.** The workflow runs `lake env leanchecker %s`, which reads the '
           'compiled files of the project and checks every declaration again with the kernel of Lean, '
           'independently of the elaborator that produced them.' % LIB] if checker else []),
        '- **This document.** It is produced by `tools/build_map.py` from the Lean source: every statement, '
        'line number and link is read from the source by the name of the declaration. '
        '`build_map.py REPO --check FILE` fails if the document and the source differ; the workflow runs it.')
    for n in main_names + inter_names + ['thm_fractions_finite', 'Ir_finite', 'Fr_finite', 'Jr_finite',
                                         'bkHypothesis_of_cited', 'hbHypothesis_of_cited',
                                         'assembly_thm_equation_cited', 'assembly_cor_equation_cited']:
        if names and n not in names:
            raise SystemExit('%s is not in AxiomCheck.lean' % n)
    return d.render()


def check_aux(path):
    aux = {}
    for line in open(path, encoding='utf-8', errors='replace'):
        m = re.match(r'\\newlabel\{([^}@]*)\}\{\{([^}]*)\}', line)
        if m:
            aux[m.group(1)] = m.group(2)
    bad = [(k, v, aux.get(k)) for k, v in NUMBERS.items() if aux.get(k) != v]
    if bad:
        raise SystemExit('numbers differ from the .aux file: %s' % bad)


def head_commit(repo):
    """The hash of the commit checked out in REPO, read as text from the files of `.git`."""
    git = os.path.join(repo, '.git')
    try:
        head = open(os.path.join(git, 'HEAD'), encoding='utf-8').read().strip()
        if head.startswith('ref: '):
            ref = head[5:]
            path = os.path.join(git, *ref.split('/'))
            if os.path.exists(path):
                head = open(path, encoding='utf-8').read().strip()
            else:
                packed = open(os.path.join(git, 'packed-refs'), encoding='utf-8').read()
                head = re.search(r'^([0-9a-f]{40}) %s$' % re.escape(ref), packed, re.M).group(1)
    except (OSError, AttributeError):
        raise SystemExit('HEAD: the checked-out commit cannot be read from .git; give its full hash')
    return head


def main(argv):
    if len(argv) < 3:
        raise SystemExit(__doc__)
    repo = argv[1]
    doi = None
    if argv[2] == '--check':
        opts = argv[2:]
        if len(argv) < 4 or not os.path.exists(argv[3]):
            raise SystemExit('--check: no map file to check; generate it first with\n'
                             '    python3 -I -B %s REPO HEAD --out CORRESPONDENCE_MAP.md' % argv[0])
        have = open(argv[3], encoding='utf-8').read()
        found = re.search(r'at commit `([0-9a-f]{40})`', have)
        if not found:
            raise SystemExit('no commit hash in the map')
        commit = found.group(1)
        found = re.search(r'This version is archived at \[doi:([^\]]+)\]', have)
        if found:
            doi = found.group(1)
    else:
        commit, opts = argv[2], argv[3:]
        if commit == 'HEAD':
            commit = head_commit(repo)
        if '--doi' in opts:
            doi = opts[opts.index('--doi') + 1]
            if not re.fullmatch(r'10\.[0-9]+/[A-Za-z0-9._-]+', doi):
                raise SystemExit('DOI not of the form 10.NNNN/suffix')
    if not re.fullmatch(r'[0-9a-f]{40}', commit):
        raise SystemExit('COMMIT must be a full 40-character hash')
    if '--aux' in opts:
        check_aux(opts[opts.index('--aux') + 1])
    text = build(Source(repo), commit, doi)
    if '--check' in opts:
        have = open(opts[opts.index('--check') + 1], encoding='utf-8').read()
        if have != text:
            raise SystemExit('the map differs from what the source gives')
        print('the map agrees with the source')
    elif '--out' in opts:
        target = opts[opts.index('--out') + 1]
        with open(target, 'w', encoding='utf-8', newline='\n') as fh:
            fh.write(text)
        print('%s written for commit %s' % (target, commit))
    else:
        sys.stdout.write(text)


if __name__ == '__main__':
    main(sys.argv)
