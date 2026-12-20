module

public import PlanarMapBoundaryLooptrees.Proofs.Maps.Scoop.Offspring
import PlanarMapBoundaryLooptrees.Proofs.Maps.Scoop.ContractedLaws
import PlanarMapBoundaryLooptrees.Proofs.Common.GHScaling

/-! The exact-perimeter boundary law as a scaled contracted looptree law. -/

@[expose] public section

open BGW BGW.RandomMaps BGW.Looptrees BGW.StableTrees BGW.StableTrees.DiscreteForest
open GromovHausdorff MeasureTheory Set
open BGW.Looptrees.BrownianLooptreeGluing
open scoped NNReal

namespace PlanarMapBoundaryLooptrees.Corollary5

open Maps.Scoop

attribute [local instance] _root_.planeTreeMeasurableSpace

/-- All odd total sizes are admissible for the reduced offspring law. -/
theorem reducedOffspring_admissible_odd {q : ℕ → ℝ≥0} (hq : IsAdmissible q) (k : ℕ) :
    Admissible (reducedOffspring hq) (2 * k + 1) :=
  (bienaymeLaw_reducedOffspring_sizeEvent_pos hq k).ne'

private theorem ghScale_pos {s : ℝ} (hs : 0 < s) :
    ghScale s = scaleGH (⟨s, hs⟩ : Ioi (0 : ℝ)) := by
  funext p
  unfold ghScale
  rw [dite_eq_left hs]
  exact (Common.scaleGH_rep _ _).symm

private theorem ghScale_nonpos {s : ℝ} (hs : ¬ 0 < s) :
    ghScale s = fun _ => toGHSpace PUnit.{1} := by
  funext p
  exact dite_eq_right hs

private theorem measurable_ghScale (s : ℝ) : Measurable (ghScale s) := by
  by_cases hs : 0 < s
  · rw [ghScale_pos hs]
    exact (continuous_scaleGH _).measurable
  · rw [ghScale_nonpos hs]
    exact measurable_const

private theorem ghScale_contractedGH (s : ℝ) (τ : PlaneTree) :
    ghScale s (contractedGH τ) = loopBarGH s τ := by
  by_cases hs : 0 < s
  · rw [ghScale_pos hs, contractedGH_eq_toGHSpace, scaleGH_toGHSpace, loopBarGH, dite_eq_left hs]
  · rw [ghScale_nonpos hs, loopBarGH, dite_eq_right hs]

/-- R5g. At every scale, the conditioned boundary law is the corresponding scaled contracted
looptree law at the odd size specified by Lemma 19. -/
theorem scaledBoundaryLaw_eq_contracted {q : ℕ → ℝ≥0} (hq : IsAdmissible q)
    (k : ℕ) (s : ℝ) :
    scaledBoundaryLaw (exactPerimeterLaw q k) s =
      ((exactPlaneTreeLaw (reducedOffspring hq) (2 * k + 1)).map (loopBarGH s) : Measure GHSpace) := by
  unfold scaledBoundaryLaw
  change (exactPerimeterLaw q k).map (ghScale s ∘ scoopGH) = _
  rw [← Measure.map_map (measurable_ghScale s) measurable_scoopGH,
    exactPerimeterLaw_map_scoopGH hq, loopBarExactLaw,
    Measure.map_map (measurable_ghScale s) measurable_contractedGH_finiteTreeOrLeaf]
  simp only [ProbabilityMeasure.toMeasure_map, exactPlaneTreeLaw,
    exactTreeLaw_toMeasure _ _ (reducedOffspring_admissible_odd hq k)]
  rw [Measure.map_map measurable_from_top measurable_finiteTreeOrLeaf]
  congr 1
  funext τ
  exact ghScale_contractedGH s (finiteTreeOrLeaf τ)

end PlanarMapBoundaryLooptrees.Corollary5
