module

public import PlanarMapBoundaryLooptrees.Defs.NegativeDrift
import PlanarMapBoundaryLooptrees.Proofs.Theorem7

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace PlanarMapBoundaryLooptrees

/-- Theorem 7 (`thm:dTV`). -/
theorem theorem7 (ν : ProbabilityMeasure ℝ) {γ β : ℝ} (_hν : NegativeDriftTail ν γ β) :
    Tendsto (fun n => tvDist (positionLaw (conditionedIncrements ν n))
      (positionLaw (oneBigJumpIncrements ν γ n)) / 2) atTop (𝓝 0) := by
  exact theorem7_proof ν _hν

end PlanarMapBoundaryLooptrees
