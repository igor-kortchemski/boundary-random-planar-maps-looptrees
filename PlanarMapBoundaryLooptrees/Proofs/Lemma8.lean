module

public import PlanarMapBoundaryLooptrees.Defs.NegativeDrift
import PlanarMapBoundaryLooptrees.Proofs.RealWalk.GoodEvent

/-!
# Proof of Lemma 8 (`lem:PF`)
-/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace PlanarMapBoundaryLooptrees

/-- Lemma 8 (`lem:PF`) for real increments. -/
theorem lemma8_proof (ν : ProbabilityMeasure ℝ) {γ β : ℝ} (_hν : NegativeDriftTail ν γ β) :
    Tendsto (fun n => positionLaw (oneBigJumpIncrements ν γ n) (goodPathEvent γ n))
      atTop (𝓝 (1 : ℝ≥0∞)) := by
  apply (RealWalk.tendsto_goodIncrements_mass _hν).congr
  intro n
  exact (Measure.map_apply RealWalk.measurable_positions
    (RealWalk.measurableSet_goodPathEvent γ n)).symm

end PlanarMapBoundaryLooptrees
