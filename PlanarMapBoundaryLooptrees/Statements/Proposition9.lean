module

public import PlanarMapBoundaryLooptrees.Defs.Skorokhod
import PlanarMapBoundaryLooptrees.Proofs.Proposition9

@[expose] public section

open MeasureTheory

namespace PlanarMapBoundaryLooptrees

/-- Proposition 9 (`thm:scalinglimit`). -/
theorem proposition9 (ν : ProbabilityMeasure ℝ) {γ β : ℝ} (hν : NegativeDriftTail ν γ β) :
    TendstoAtPositiveHorizons (scaledWalkAndPassageLaw ν)
      (paretoWalkAndPassageLaw (lt_trans zero_lt_one hν.beta_gt_one) hν.drift_pos) := by
  exact proposition9_proof ν hν

end PlanarMapBoundaryLooptrees
