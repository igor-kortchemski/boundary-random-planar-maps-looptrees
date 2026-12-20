# Formalization report

Lean 4 formalization of *The boundary of random planar maps via looptrees* by Igor Kortchemski and Loïc
Richier. Names are in the namespace `PlanarMapBoundaryLooptrees`. Notation is that of the paper.

## Scope and versions

- **Paper formalized:** arXiv:1802.00647v2, whose PDF has SHA-256
  `168928db5f9ab1720eb6a8fd9647fad792ff32ccfed5e802c2ca073158850b74`. The published version, Ann. Fac.
  Sci. Toulouse Math. (6) 29 (2020), no. 2, 391–430, prints no DOI and numbers the statements by section
  instead of with one counter. The numbers below are those of arXiv v2: Theorems 1, 2, 3 and Corollaries 4, 5
  are Theorems 1.1, 1.2, 1.3 and Corollaries 1.4, 1.5; Theorem 7, Lemma 8 and Proposition 9 are Theorem 3.1,
  Lemma 3.2 and Proposition 3.3; Proposition 10 and Lemma 11 are Proposition 4.1 and Lemma 4.2; Propositions 13,
  14 and Lemmas 15, 16, 17 are Propositions 5.1, 5.2 and Lemmas 5.3, 5.4, 5.5; Theorem 18 and Lemma 19 are
  Theorem 6.1 and Lemma 6.2.
- **In scope:** the 17 numbered results other than the remarks, as 20 statements: Theorems 1, 2, 3(i), 3(ii),
  7 and 18; Corollaries 4 and 5; Propositions 9, 10, 13 and 14; Lemmas 8, 11(i), 11(ii), 15(i), 15(ii), 16, 17
  and 19. They are proved without assuming any result of the paper or of the works it cites: what the paper
  takes from Richier's article on the boundary of random planar maps (the description of the free-perimeter
  Boltzmann law, the law of the scooped-out boundary) is proved in the dependency, or here.
- **Added statement:** one companion, `exactPerimeterLaw_eq_cond`, which identifies the exact-perimeter law with the
  conditioned Boltzmann law of Section 5.2.2 when $q_k>0$.
- **Not formalized:** Remarks 6, 12 and 20.

## Result correspondence

The statements are in `PlanarMapBoundaryLooptrees/Statements/`, each file named after the paper's result. Each is a
theorem `name`, whose proof is `name_proof` in `PlanarMapBoundaryLooptrees/Proofs/`. All 21 are proved. "Compared"
marks the five main results that [BoundaryLooptreesChallenge.lean](BoundaryLooptreesChallenge.lean) restates with
Mathlib alone, six declarations in all (Theorem 3 has two parts).

| Paper | Lean | File | Compared | Notes |
| --- | --- | --- | --- | --- |
| Theorem 1 | `theorem1` | `Theorem1` | yes | no aperiodicity assumed; looptree on the vertices of the tree (R3) |
| Theorem 2 | `theorem2` | `Theorem2` | yes | corrected constant (C1); looptree on the vertices (R3); $B$ any Gaussian norming (R4) |
| Theorem 3(i) | `theorem3_i` | `Theorem3` | yes | vertex conditioned on its height (R1); total variation distance halved |
| Theorem 3(ii) | `theorem3_ii` | `Theorem3` | yes | the density of $\mathcal R$ is $2xe^{-x^2}$ |
| Corollary 4 | `corollary4` | `Corollary4` | yes | free-perimeter law (C2, R5); $\exists J$ non-degenerate and positive, not pinned to a Pareto law |
| Corollary 5 | `corollary5` | `Corollary5` | yes | exact-perimeter law (R2); $\exists K>0$, whose value is not part of the statement |
| Theorem 7 | `theorem7` | `Theorem7` | no | total variation between the walk conditioned on $\zeta\ge n$ and the one-big-jump walk |
| Lemma 8 | `lemma8` | `Lemma8` | no | the one-big-jump walk lies in $G_n$ with probability tending to 1 |
| Proposition 9 | `proposition9` | `Proposition9` | no | scaling limit in $\mathbb D([-1,\infty))$, jointly with the passage time |
| Proposition 10 | `proposition10` | `Proposition10` | no | corrected sign (C3) |
| Lemma 11(i) | `lemma11_i` | `Lemma11` | no | drift $2(1+\sigma_\mu^{-2})t$ of the size-biased spine |
| Lemma 11(ii) | `lemma11_ii` | `Lemma11` | no | leaves of the trunk, $2t$ |
| Proposition 13 | `proposition13` | `Proposition13` | no | corrected constant (C1) |
| Proposition 14 | `proposition14` | `Proposition14` | no | joint convergence of walk, height and contour |
| Lemma 15(i) | `lemma15_i` | `Lemma15` | no | tightness of the looptree height path |
| Lemma 15(ii) | `lemma15_ii` | `Lemma15` | no | corrected constant (C1) |
| Lemma 16 | `lemma16` | `Lemma16` | no | looptree heights along an ancestral line |
| Lemma 17 | `lemma17` | `Lemma17` | no | corrected constant (C1); right siblings counted along the spine |
| Theorem 18 | `theorem18` | `Theorem18` | no | along admissible sizes, without aperiodicity (R3) |
| Lemma 19 | `lemma19` | `Lemma19` | no | free-perimeter law for "at least" (C2); identities on the scoop's plane tree and on its metric class |
| Companion | `exactPerimeterLaw_eq_cond` | `Lemma19` | no | the exact-perimeter law is $\mathbb P_{\mathsf q}(\cdot\mid\#\partial\mathsf m=2k)$ when $k=0$ or $q_k>0$ |

The other statements are proved with the same hypotheses as printed, except where the notes say otherwise.

## Corrections to the paper

Where a printed statement, a formula or a step it relies on is wrong, the Lean statements use the corrected form.
Items 1 to 3 and 6 are checked by the Lean proofs; items 4 and 5 concern formulas that no Lean statement encodes and
are suspected errors, not confirmed against Richier's article.

1. **(C1) Constant of Theorem 2 (error).** When $\sigma_\mu^2<\infty$, the limit of $\mathsf{Loop}(\mathcal T_n)/B_n$ is
   $\kappa_\mu\sqrt2\,\mathcal T_{\mathbf e}$ with $\kappa_\mu=2c_\mu/\sigma_\mu^2=(\sigma_\mu^2+4-\mu(2\mathbb Z_+))/(2\sigma_\mu^2)$, not
   $c_\mu\sqrt2\,\mathcal T_{\mathbf e}$; for $\sigma_\mu^2=\infty$ the printed $\frac12$ is right. The two agree only for $\sigma_\mu^2=2$. The
   step that fails is in the proof of Lemma 17, finite variance: the numbers of right siblings met along the spine are
   not distributed as $\mu$, but have the tail $\mu([k+1,\infty))$, so that their mean is $\sigma_\mu^2/2$ and
   their sum over $n$ steps is of order $n\sigma_\mu^2/2$, not $n$. This gives $2c_\mu/\sigma_\mu^2$ in Lemma 17, hence in
   Lemma 15(ii), Proposition 13 and Theorem 2. As a check, $B_n=\sigma_\mu\sqrt{n/2}$, the height of $\mathcal T_n$ is of order
   $n/B_n$, and $n/B_n^2=2/\sigma_\mu^2$. Lean: `kappa`, used in `theorem2`, `proposition13`, `lemma15_ii` and `lemma17`.
2. **(C2) Lemma 19 for perimeter at least $2k$ (error).** The identity $\mathsf{Scoop}(\mathcal M_{\ge k})=\overline{\mathsf{Loop}}(\mathcal T_{\ge2k+1})$
   holds when $\mathcal M_{\ge k}$ has Richier's free-perimeter law $\mathbb P_{\mathsf q,r_{\mathsf q}}$ conditioned on perimeter at
   least $2k$, where the root face is unweighted and a map of perimeter $2j$ gets the weight $r_{\mathsf q}^{\,j}$. Under
   $\mathbb P_{\mathsf q}$, as printed, a map of perimeter $2j$ carries the root-face factor $q_j$ and no factor $r_{\mathsf q}^{\,j}$,
   so conditioning on a perimeter at least $2k$ does not match conditioning the tree on at least $2k+1$ vertices. The exact-perimeter
   identity is not affected, since the extra weights are constant on its event. Corollary 4 is read under the same law. Lean:
   `atLeastPerimeterLaw`, used in `lemma19` and `corollary4`.
3. **(C3) Sign in Proposition 10 (misprint).** With $\phi_n(j)=\mathbb P(W_n=-j)$, the factor is
   $\phi_{n-h}(\Lambda)/((n-h)\phi_n(1))$, not $\phi_{n-h}(-\Lambda)/((n-h)\phi_n(-1))$. The proof's own inputs,
   $\mathbb P(|\mathcal T|=n)=\frac1n\mathbb P(W_n=-1)$ and $\mathbb P(\text{$k$ trees have total size $n$})=\frac kn\mathbb P(W_n=-k)$, give the former;
   the same replacement is needed in the first display of the proof of Theorem 3. Lean: `proposition10`.
4. **(C4) Variance of $\nu$ in the subcritical case (suspected error, not formalized).** After Lemma 19, the printed
   $\sigma_\nu^2=(F(r_{\mathsf q})/(1-Z_{\mathsf q}^2f_{\mathsf q}'(Z_{\mathsf q})))^2$ seems to lack a factor 2 in the denominator, being then too large by
   the factor 4. For $\mathsf q\equiv0$, $\nu=\frac12(\delta_0+\delta_2)$ has variance 1, where the printed formula gives 4, if
   $F(r_{\mathsf q})=2$ there, which is to be checked against Richier's normalization. Lean records only $0<\sigma_\nu^2<\infty$
   (`lemma19`) and the existence of $K_{\mathsf q}$ (`corollary5`), which this does not affect.
5. **(C5) Range of the dilute case (suspected misprint, not formalized).** After Lemma 19, "dilute (case $a\in(3/2,2)$ in
   [Ric17])" should read $a\in(2,5/2)$: the parameter $a$ of that article and the parameter $\alpha$ of this paper are related by
   $a=\alpha+\frac12$, since $\nu$ is in the domain of attraction of a stable law of index $\alpha-\frac12$ in the same bullet. Lean
   states the dilute case through $\alpha\in(3/2,2)$.
6. **(C6) Exponent in the proof of Theorem 3 (misprint).** The local estimate for the height of a uniform vertex reads
   $\frac{B_n}{n}\,2te^{-t^2/2}$ in the proof, but it follows from the preceding display with $F\equiv1$, which has $2te^{-t^2}$,
   the Rayleigh density of Theorem 3(ii). Lean: `rayleighDensity`, in the proof of `theorem3_ii`.

## Reading choices

These are choices of reading of the paper, not corrections. Igor Kortchemski approved them on 20 December 2026, after the proofs,
on the advice of an independent model review of each choice.

- **(R1) Theorem 3(i).** The vertex $\mathcal V_n^t$ is a uniform vertex of $\mathcal T_n$ conditioned on its height being $\lfloor tn/B_n\rfloor$,
  the law that the paper's proof uses. Sampling the tree first and then a uniform vertex of that level is undefined when the level is empty
  (for $n=3$ and a level 2, say), and gives a different law even when the level is not empty: for
  $\mu=(\frac14,\frac12,\frac14)$, $n=3$ and level 1, the tree whose root has two children has probability $\frac15$ under the first sampling
  and $\frac13$ under the second.
- **(R2) Exact perimeter law.** $\mathcal M_k$ has the law with the root face unweighted, proportional to the product of
  $q_{\deg(f)/2}$ over the other faces among the maps of perimeter $2k$: this is the paper's "the face on the right of the root edge
  receives no weight". It equals $\mathbb P_{\mathsf q}(\cdot\mid\#\partial\mathsf m=2k)$ when $q_k>0$ (companion
  `exactPerimeterLaw_eq_cond`), and is also defined when $q_k=0$, where that conditioning is undefined. The definition, the
  companion and the Challenge state this convention; the docstrings of the statements of Corollary 5 and Lemma 19 do not repeat it.
- **(R3) Looptree carrier.** Statements for $\mathsf{Loop}$ are given for $\mathsf{Loop}'(\tau)$, the looptree whose points are the
  vertices of $\tau$ (the edges of the tree planted by an extra edge below its root), as in Curien–Kortchemski. The paper's
  $\mathsf{Loop}(\tau)$ has the non-root vertices as points. After scaling distances by $c$, the two are at Gromov–Hausdorff distance at most $c$ (the dependency's
  `ghDist_loopPrime_loop_le`), which tends to 0 at the scales $1/B_n$ and $1/n$: the proof of Theorem 2 converts with this bound.
  The contracted looptree $\overline{\mathsf{Loop}}$ (`loopBarGH`) is built from $\mathsf{Loop}'$. Theorems 1 and 18
  do not assume aperiodicity (Section 2 of the paper does): Theorem 1 does not need it, and Theorem 18 is stated along sizes
  $m_k\to\infty$ at which the tree has $m_k$ vertices with positive probability, so that it applies to the even-supported
  law $\nu$ of Lemma 19.
- **(R4) Gaussian domain of attraction.** The hypothesis of Theorems 2, 3 and of Section 4 is the genuine attraction condition: a positive
  sequence $B$ such that the centered sums of i.i.d. copies of $\mu$, divided by $B_n$, converge to $\sqrt2$ times a standard
  Gaussian (`GaussianNorming`), and not the sufficient tail condition of the introduction, which it generalizes (the statement
  docstrings do not repeat this). Offspring laws are aperiodic with
  $\mu(0)>0$ and $\mu(0)+\mu(1)<1$ (`OffspringAssumptions`).
- **(R5) Weight sequences.** The classes of Section 5.2.2 are given in the analytic form of Marckert–Miermont: $\mathsf q$ is critical when
  $Z_{\mathsf q}^2f_{\mathsf q}'(Z_{\mathsf q})=1$, generic critical when the face-degree law $j\mapsto b_{j+1}Z_{\mathsf q}^j/f_{\mathsf q}(Z_{\mathsf q})$ has finite
  variance, and non-generic critical with parameter $\alpha\in(1,2)$ when that law is in the domain of attraction of the $\alpha$-stable law.
  The equivalence of these classes with the paper's definitions through the two-type tree of the Bouttier–Di Francesco–Guitter
  bijection is not proved in Lean (Richier's Lemma 2.1 gives it). Corollary 4 takes $\alpha\in(3/2,2)$.
  Lemma 19 is read under Richier's free-perimeter law (C2), and its last three clauses record the information on $\nu$ given after it.
- **Totalized conventions.** Gromov–Hausdorff classes carry their Borel $\sigma$-algebra. Scaling by a nonpositive number gives the
  one-point class, and $k=0$ gives the scale $0$; these values enter no limit.

## Dependencies

The library [random-trees-lean](https://github.com/igor-kortchemski/random-trees-lean) `v1.1.0` (Lake package `bgw`, commit
`099711584b85c3fbd80ed0601fe9f370fe074f5f`, by the same maintainer) is a dependency of the proofs, not of the statements. It
provides, among others, the Skorokhod space and weak convergence, the looptrees and their scaling limits, the spinal and Vervaat machinery,
the Boltzmann maps with a boundary and their scoop. The proof of Theorem 1 is the library's circle limit for conditioned
trees, with the Pareto limit and the hypotheses matched to the statement, so that the argument of the paper through Theorem 7 is not
followed for it. The proof of Theorem 2 is the library's Brownian limit for exact-size trees, with the constant $\kappa_\mu$ derived here
and the conversion from $\mathsf{Loop}$ to $\mathsf{Loop}'$ of (R3). Theorems 7 and 18, Propositions 9, 10, 13, 14, Lemmas 8, 11, 15, 16, 17 and 19 and
Corollaries 4 and 5 have proofs in this repository, using the library for the objects they involve.

Some modules of `Proofs/Maps/` and `Proofs/Corollary4/ContractedCircle.lean` begin with `import all` of modules of the library
(for example `BGW.RandomMaps.ScoopLawAuxPartition` and `BGW.Looptrees.DominantCycle`), to use declarations that those modules keep
private. They are proof-side imports only: no statement file and no Challenge imports them. The pins of
[lake-manifest.json](lake-manifest.json) fix the library version they refer to.

The hypotheses of the main results can be satisfied, as the module
[Examples/Witnesses.lean](PlanarMapBoundaryLooptrees/Examples/Witnesses.lean) proves: the geometric law
$\mu(k)=2^{-(k+1)}$ with $B_n=\sqrt n$ satisfies those of Theorems 2 and 3 (`geometricHalf_witness`); $\mathsf q\equiv0$ is
subcritical (Corollary 5, `zeroWeight_subcritical`); quadrangulations, $q_2=1/12$, are generic critical (Corollary 4,
`quadrangulation_genericCritical`); and for every $\alpha\in(3/2,2)$ some weight sequence is non-generic critical with
parameter $\alpha$ (Corollary 4, `exists_nonGenericCritical`, through `exists_criticalWeight_of_criticalPMF`, which realizes any critical
offspring law as a face-degree law). Theorem 1's hypotheses hold, for instance, for $\mu(0)=0.9$ and $\mu([i,\infty))=0.1\,i^{-2}$,
with $\beta=2$; no Lean example is given for it.

## The Challenge

The Challenge states the five main results with the definitions they reach, with Mathlib imports only; its
`sorry`s are deliberate holes, of three kinds. The six statements are marked `-- statement`. The named auxiliary
facts that the definitions use, such as instance proofs, are construction holes, and the lemmas marked as constraints on the
definition holes are compared by type. Four definitions, `BGW.Spine.spineStepLaw`,
`BGW.RandomMaps.fillingWeight`, `BGW.RandomMaps.perimeterEvent` and `BGW.RandomMaps.atLeastPerimeterEvent`, are definition
holes whose values are pinned by these lemmas. The Challenge has 996 lines and 69,860 bytes, within the limits of the Palomar
registry (1,000 lines and 100 KiB). The 114 declarations of [comparator.json](comparator.json) each have a declaration line of their own in it.
Challenge and Solution are named `BoundaryLooptreesChallenge` and `BoundaryLooptreesSolution`, since dependencies define modules called
`Challenge` and `Solution`. The labels M4, Q4, R4g, B12 and the like in the comments of `Proofs/` number steps of the proofs.

## Verification

Checks of 20 December 2026 in the development repository, at commit `e74d545` of its history (the Lean sources of the
candidate are identical to those of that commit, up to the renaming of the Challenge and the Solution and three module docstrings):

- **Local Comparator** (`scripts/local_compare.py`): the declarations of [comparator.json](comparator.json) match the Solution, with
  every constant they reach, and use only the permitted axioms. The Solution replays in `leanchecker` and NanoDa.
- **Axioms:** the 21 statements depend only on `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` outside the Challenge.
- **Build:** the full build (4,865 jobs) has no warnings in the files of the project.

Checks of 20 December 2026 on a pre-release commit (`2b8d015`) whose files differ from this repository's first commit only in
README.md, FORMALIZATION_REPORT.md and formalization.yaml:

- **Fresh clone:** `lake build --wfail PlanarMapBoundaryLooptrees BoundaryLooptreesSolution`, `lake build BoundaryLooptreesChallenge` in a fresh clone with `lake exe cache get` and the public dependencies: passed (4,867 jobs, no warnings).
- **Local Comparator:** `python3 -I scripts/local_compare.py` on the candidate, with the renamed modules: passed (statements and reachable constants match, only permitted axioms, leanchecker and NanoDa pass).
- **Anchors:** every selected name has a declaration line of its own in the Challenge (114 of 114).
- **CI:** the [workflow](.github/workflows/lean_action_ci.yml): passed on commit `fa41fef` on 20 December 2026 ([run 50643528643](https://github.com/igor-kortchemski/boundary-random-planar-maps-looptrees/actions/runs/50643528643)): strict build, Challenge, axioms of the 21 theorems.
- **Palomar preflight:** the full mechanical preflight, run by the maintainer, passed on commit `fa41fef` on 20 December 2026
  ([run 50647078684](https://github.com/igor-kortchemski/boundary-random-planar-maps-looptrees/actions/runs/50647078684)): Comparator with the Lean kernel, con-ron and NanoDa accept the Solution; one warning, the
  Challenge is above the preferred 32 KiB / 300-line review size. Later commits change documentation only. This is the submitter's check,
  distinct from Palomar's own verification of a submitted commit.

Review history. The 21 statements were approved before the proofs by two independent model reviewers, reading each blind and
separately (Gemini and GPT models), and by the maintainer, Igor Kortchemski, a coauthor of the paper, who ratified these approvals on
20 December 2026. The statements are the ones frozen before the proofs. The proofs of Theorems 1, 2, 3 and
Corollaries 4 and 5 were re-audited by independent agents; the others were only checked by the kernel.
