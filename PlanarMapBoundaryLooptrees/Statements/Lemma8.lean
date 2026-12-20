module

public import PlanarMapBoundaryLooptrees.Defs.NegativeDrift
import PlanarMapBoundaryLooptrees.Proofs.Lemma8

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace PlanarMapBoundaryLooptrees

/-- Lemma 8 (`lem:PF`). -/
theorem lemma8 (ν : ProbabilityMeasure ℝ) {γ β : ℝ} (_hν : NegativeDriftTail ν γ β) :
    Tendsto (fun n => positionLaw (oneBigJumpIncrements ν γ n) (goodPathEvent γ n))
      atTop (𝓝 (1 : ℝ≥0∞)) := by
  exact lemma8_proof ν _hν

end PlanarMapBoundaryLooptrees
