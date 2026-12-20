module

public import PlanarMapBoundaryLooptrees.Defs.Maps
public import PlanarMapBoundaryLooptrees.Defs.Offspring
import PlanarMapBoundaryLooptrees.Proofs.Lemma19
import PlanarMapBoundaryLooptrees.Proofs.ExactPerimeterLawEqCond

/-!
# Lemma 19

The boundary of a Boltzmann map is a contracted looptree.
-/

@[expose] public section

open BGW BGW.RandomMaps BGW.LocallyFinite BGW.Analysis.RegularVariation MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

attribute [local instance] _root_.planeTreeMeasurableSpace

namespace PlanarMapBoundaryLooptrees

/-- Lemma 19, corrected form. For an admissible weight sequence `q` there is an offspring
distribution `ν` such that, for every `k ≥ 0`, `Scoop(M_k)` has the law of `Loopbar(T_{2k+1})` and
`Scoop(M_{≥ k})` has the law of `Loopbar(T_{≥ 2k+1})`, where `M_k` is a Boltzmann map conditioned
to have perimeter `2k`, `M_{≥ k}` is a map of Richier's free-perimeter law `P_{q, r_q}` conditioned
to have perimeter at least `2k`, and `T_{2k+1}` (resp. `T_{≥ 2k+1}`) is a `BGW_ν` tree conditioned to
have `2k+1` (resp. at least `2k+1`) vertices. The first two clauses state these identities for
the rooted objects, on the plane tree encoding the scoop (`scoopPlaneTree`), whose contracted
looptree is the scoop; the next two state them for the unrooted metric spaces, as printed. The last three clauses record the information on
`ν` given after the lemma in the paper: `ν` charges only even integers; it is critical with finite
variance when `q` is subcritical; it is subcritical with a regularly varying tail of index `3/2`
(generic critical `q`) or `α - 1/2` (non-generic critical `q` with `α ∈ (3/2, 2)`) otherwise.
Correction: the printed paper takes `M_{≥ k}` under
the law `P_q`, for which the second identity fails. -/
theorem lemma19 (q : ℕ → ℝ≥0) (_hq : IsAdmissible q) :
    ∃ ν : PMF ℕ,
      (∀ k : ℕ, (exactPerimeterLaw q k).map scoopPlaneTree = treeExactLaw ν (2 * k + 1)) ∧
      (∀ k : ℕ, (atLeastPerimeterLaw q k).map scoopPlaneTree = treeAtLeastLaw ν (2 * k + 1)) ∧
      (∀ k : ℕ, (exactPerimeterLaw q k).map scoopGH = loopBarExactLaw ν (2 * k + 1)) ∧
      (∀ k : ℕ, (atLeastPerimeterLaw q k).map scoopGH = loopBarAtLeastLaw ν (2 * k + 1)) ∧
      (∀ j : ℕ, ν (2 * j + 1) = 0) ∧
      (IsSubcriticalWeight q → offspringMean ν.toMeasure = 1 ∧
        0 < offspringVariance ν ∧ offspringVariance ν < ⊤) ∧
      (∀ β : ℝ, (IsGenericCritical q ∧ β = 3 / 2) ∨
          (∃ α : ℝ, 3 / 2 < α ∧ α < 2 ∧ IsNonGenericCritical q α ∧ β = α - 1 / 2) →
        offspringMean ν.toMeasure < 1 ∧
          ∃ L : ℝ → ℝ, Measurable L ∧ (∀ x > 0, 0 < L x) ∧ SlowlyVarying L ∧
            ∀ i : ℕ, 1 ≤ i → ν.toMeasure.real (Set.Ici i) = L i / (i : ℝ) ^ β) := by
  exact lemma19_proof q _hq

/-- Companion of Lemma 19: when `q_k > 0` (or `k = 0`), `exactPerimeterLaw q k` is the
Boltzmann law `P_q` of Section 5.2.2, which weights every face including the root face,
conditioned to have perimeter `2k`. -/
theorem exactPerimeterLaw_eq_cond (q : ℕ → ℝ≥0) (_hq : IsAdmissible q) (k : ℕ)
    (_hk : k = 0 ∨ 0 < q k) :
    exactPerimeterLaw q k = (mapBoltzmannMeasure q)[|perimeterEvent k] := by
  exact exactPerimeterLaw_eq_cond_proof q _hq k _hk

end PlanarMapBoundaryLooptrees
