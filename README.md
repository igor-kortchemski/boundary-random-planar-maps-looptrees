# The boundary of random planar maps via looptrees

[![CI](https://github.com/igor-kortchemski/boundary-random-planar-maps-looptrees/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/igor-kortchemski/boundary-random-planar-maps-looptrees/actions/workflows/lean_action_ci.yml?query=branch%3Amain)
[![Comparator](https://github.com/igor-kortchemski/boundary-random-planar-maps-looptrees/actions/workflows/palomar.yml/badge.svg?branch=main)](https://github.com/igor-kortchemski/boundary-random-planar-maps-looptrees/actions/workflows/palomar.yml?query=branch%3Amain)

The CI badge shows the build of the current `main`: a strict build, the Challenge, and the axioms of the
21 theorems. The Comparator badge shows the workflow that runs the full preflight of
[Palomar](https://github.com/PalomarRegistry), a registry of Lean formalizations, started by hand. On commit `fa41fef` (20 December 2026) the CI and the maintainer's full
mechanical Palomar preflight passed; later commits change documentation only. Each check, with the commit it covered,
is in the [report](FORMALIZATION_REPORT.md#verification).

This is a Lean 4 and Mathlib formalization of *The boundary of random planar maps via looptrees* by Igor
Kortchemski and Loïc Richier, *Ann. Fac. Sci. Toulouse Math.* (6) 29 (2020),
no. 2, 391–430 ([arXiv:1802.00647v2](https://arxiv.org/abs/1802.00647v2)). **All 17 numbered results of the
paper other than the three remarks are stated in Lean and proved, as 20 statements (Theorem 3 and Lemmas 11 and 15 have two parts), together with one companion statement. Four
printed statements or steps are corrected ([below](#main-results)). The proofs use only the axioms
`propext`, `Classical.choice` and `Quot.sound`, with no `sorry` outside the Challenge.**
Links: [statements](BoundaryLooptreesChallenge.lean) · [correspondence record](FORMALIZATION_REPORT.md) ·
[verification](#verify).

## Main results

Take a Bienaymé–Galton–Watson tree conditioned to be large and replace each vertex by a cycle whose length is
its degree: this is its looptree, a compact metric space. The paper finds its scaling limit, a circle when the
offspring law is subcritical and heavy-tailed, a Brownian continuum random tree $\mathcal T_{\mathbf e}$ when it is critical with
Gaussian domain of attraction. It applies this to the boundary of a large face of a Boltzmann planar map.
Numbers are those of arXiv v2. Names are in the namespace `PlanarMapBoundaryLooptrees`, and the statements are in
[Statements](PlanarMapBoundaryLooptrees/Statements).

| Paper | Lean | Statement |
| --- | --- | --- |
| Theorem 1 | [`theorem1`](PlanarMapBoundaryLooptrees/Statements/Theorem1.lean) | subcritical $\mu$ with $\mu([i,\infty))=L(i)i^{-\beta}$: $\mathsf{Loop}(\mathcal T_{\ge n})/n\to J\cdot\mathbb S_1$, with $\mathbb P(J\ge x)=((1-m_\mu)/x)^\beta$ |
| Theorem 2 | [`theorem2`](PlanarMapBoundaryLooptrees/Statements/Theorem2.lean) | critical $\mu$ in the Gaussian domain of attraction: $\mathsf{Loop}(\mathcal T_n)/B_n\to\kappa_\mu\sqrt2\,\mathcal T_{\mathbf e}$, with the constant $\kappa_\mu=2c_\mu/\sigma_\mu^2$ corrected |
| Theorem 3(i), (ii) | [`theorem3_i`](PlanarMapBoundaryLooptrees/Statements/Theorem3.lean), [`theorem3_ii`](PlanarMapBoundaryLooptrees/Statements/Theorem3.lean) | As the conditioned tree size $n$ tends to infinity, the total variation distance between the following unmarked trunk laws tends to zero. In (i), compare the trunk of a uniform vertex conditioned to have height $\lfloor tn/B_n\rfloor$ for fixed $t>0$ with the size-biased trunk at that height. In (ii), compare the trunk of a uniform vertex with the mixture of size-biased trunks at heights $\lfloor\mathcal R n/B_n\rfloor$, where $\mathcal R$ has density $2xe^{-x^2}$ on $x\ge0$. Both comparisons forget the terminal vertex mark. |
| Corollary 4 | [`corollary4`](PlanarMapBoundaryLooptrees/Statements/Corollary4.lean) | generic critical or dilute weights: $\partial\mathcal M_{\ge k}/(2k)\to J_{\mathsf q}\cdot\mathbb S_1$ for maps of perimeter at least $2k$ |
| Corollary 5 | [`corollary5`](PlanarMapBoundaryLooptrees/Statements/Corollary5.lean) | subcritical weights: $\partial\mathcal M_k/\sqrt{2k}\to K_{\mathsf q}\cdot\mathcal T_{\mathbf e}$ for maps of perimeter $2k$ |

The other numbered results are Theorem 7, Lemma 8 and Proposition 9 (random walks with negative drift), Proposition 10
and Lemma 11 (spinal decomposition), Propositions 13 and 14 and Lemmas 15 to 17 (the Brownian regime), Theorem 18
(the contracted looptree) and Lemma 19 (the scooped-out boundary of a Boltzmann map). Remarks 6, 12 and 20 are not
formalized. The [report](FORMALIZATION_REPORT.md#result-correspondence) lists all 21 statements.

**Corrections.** Four printed statements or steps are corrected: the constant of Theorem 2 and of the results that lead to it,
the law under which Lemma 19 holds for maps of perimeter at least $2k$ (and so Corollary 4), the sign in Proposition 10, and an
exponent in the proof of Theorem 3. Two formulas after Lemma 19 are suspected misprints that no statement encodes. Theorem 3(i)
and the exact-perimeter law are read as the report explains. See [Corrections to the
paper](FORMALIZATION_REPORT.md#corrections-to-the-paper) and [Reading choices](FORMALIZATION_REPORT.md#reading-choices).

**Dependencies.** The proofs build on the library
[random-trees-lean](https://github.com/igor-kortchemski/random-trees-lean) `v1.1.0`, as the
[report](FORMALIZATION_REPORT.md#dependencies) explains. Lean examples show that the hypotheses of the main results can be satisfied
([Examples/Witnesses.lean](PlanarMapBoundaryLooptrees/Examples/Witnesses.lean)).

## Where to start

- [BoundaryLooptreesChallenge.lean](BoundaryLooptreesChallenge.lean): the statements of the five main results
  (Theorems 1, 2, 3(i), 3(ii) and Corollaries 4, 5) with all their definitions, importing only Mathlib. Its `sorry`s
  are deliberate, since the file only states; [BoundaryLooptreesSolution.lean](BoundaryLooptreesSolution.lean) exports
  the proved declarations for the comparison. The other 15 statements are proved in the library and not compared.
- [Defs/](PlanarMapBoundaryLooptrees/Defs): offspring laws, looptrees and their Gromov–Hausdorff classes, trunks,
  walks with negative drift, weight sequences and the boundary laws of Boltzmann maps.
- [Statements/](PlanarMapBoundaryLooptrees/Statements): the 21 statements, one theorem each.
- [Proofs/](PlanarMapBoundaryLooptrees/Proofs): the proofs, in folders by topic.

## Verify

The project pins Lean `v4.35.0` and Mathlib `v4.35.0` (commit `56a005855ea17e0b0958f73ec801ae140b0a1679`), and the
public repository [random-trees-lean](https://github.com/igor-kortchemski/random-trees-lean) `v1.1.0`. All pins are
locked in [lake-manifest.json](lake-manifest.json). Install Lean with the
[official guide](https://leanprover-community.github.io/install/project.html), then run:

```bash
git clone https://github.com/igor-kortchemski/boundary-random-planar-maps-looptrees.git
cd boundary-random-planar-maps-looptrees
lake exe cache get
lake build --wfail PlanarMapBoundaryLooptrees BoundaryLooptreesSolution
lake build BoundaryLooptreesChallenge
```

Do not run `lake update`. In VS Code, open the cloned folder itself.

To compare the Challenge with its Solution, run `python3 -I scripts/local_compare.py ../compare-out` from the clone.
The output folder must lie outside the clone and be new or empty. The script checks three things:
- the declarations of [comparator.json](comparator.json) match, with every constant they reach;
- they use only the permitted axioms;
- the Solution replays in two kernel checkers shipped with Lean, `leanchecker` and NanoDa.

It runs without the sandbox of `lake comparator` and is not an official Palomar report. The
[CI workflow](.github/workflows/lean_action_ci.yml) runs the builds above and checks the axioms of the 21
theorems; it does not run the comparison. The checks completed, with the commit each covered, are in the
[report](FORMALIZATION_REPORT.md#verification).

## How it was made

The formalization was produced with AI coding agents under the direction of Igor Kortchemski, a coauthor of the
paper. They used Claude (Anthropic), GPT (OpenAI) and Kimi (Moonshot AI) models as coding agents, and Gemini
(Google) and GPT models for the reviews of the statements. The statements were drafted and audited against the paper by
independent agents, and read back by agents that had not seen the paper. Before the proofs, two independent model
reviewers approved them, each blind and separately; Igor Kortchemski ratified these approvals on 20 December 2026. The
statements have not changed since. The kernel checked every proof, and independent agents audited the proofs of the
main results. No human line-by-line review of the proofs is claimed.

## License and citation

The Lean code and documentation are licensed under [Apache-2.0](LICENSE). The license does not cover the paper,
which is not redistributed here. Author and maintainer of the formalization: Igor Kortchemski. To cite the
mathematics, cite the paper; to cite this formalization, see [CITATION.cff](CITATION.cff) and give the commit
used. Report problems or propose changes through the
[issue tracker](https://github.com/igor-kortchemski/boundary-random-planar-maps-looptrees/issues) or a pull
request, keeping the pinned versions and the statements unchanged.
