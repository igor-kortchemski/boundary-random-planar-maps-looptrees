module

public import PlanarMapBoundaryLooptrees.Defs.Maps
public import PlanarMapBoundaryLooptrees.Defs.Offspring
public import PlanarMapBoundaryLooptrees.Defs.Coding
public import PlanarMapBoundaryLooptrees.Defs.NegativeDrift
public import PlanarMapBoundaryLooptrees.Defs.Skorokhod
public import PlanarMapBoundaryLooptrees.Defs.Trunk
public import PlanarMapBoundaryLooptrees.Defs.Geometry

import PlanarMapBoundaryLooptrees.Proofs.Maps.Scoop.RootedLaws
import PlanarMapBoundaryLooptrees.Proofs.Maps.Scoop.Moments
import PlanarMapBoundaryLooptrees.Proofs.Maps.Scoop.CriticalLaws
import PlanarMapBoundaryLooptrees.Proofs.Maps.Scoop.DiluteCoefficients

/-!
# Proof of `lemma19`

The rooted and metric identities use the same normalized reduced offspring law.
-/


@[expose] public section

open BGW BGW.RandomMaps BGW.LocallyFinite BGW.Analysis.RegularVariation MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

attribute [local instance] _root_.planeTreeMeasurableSpace

namespace PlanarMapBoundaryLooptrees

open Maps.Scoop

/-- Lemma 19, `lem:law_scoop`, with the free-perimeter tail law. -/
theorem lemma19_proof (q : ℕ → ℝ≥0) (hq : IsAdmissible q) :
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
  refine ⟨reducedOffspring hq, exactPerimeterLaw_map_scoopPlaneTree hq,
    atLeastPerimeterLaw_map_scoopPlaneTree hq, exactPerimeterLaw_map_scoopGH hq,
    atLeastPerimeterLaw_map_scoopGH hq, reducedOffspring_odd hq, ?_, ?_⟩
  · intro hs
    exact ⟨reducedOffspring_mean_eq_one_of_subcritical hs, reducedOffspring_variance_of_subcritical hs⟩
  · intro β hβ
    rcases hβ with ⟨hg, rfl⟩ | ⟨α, ha, ha', hd, rfl⟩
    · exact reducedOffspring_tail_of_genericCritical hg
    · obtain ⟨hN, hT⟩ := dilute_progeny_tail hd ha
      exact reducedOffspring_tail_of_progeny_tail hq hN (by linarith) (by linarith) hT

end PlanarMapBoundaryLooptrees
