module

public import PlanarMapBoundaryLooptrees.Defs.NegativeDrift
import PlanarMapBoundaryLooptrees.Proofs.RealWalk.TotalVariation
import BGW.Probability.TotalVariation.Discrete

/-!
# Proof of Theorem 7 (`thm:dTV`)
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace PlanarMapBoundaryLooptrees

/-- Theorem 7 (`thm:dTV`) for real increments. -/
theorem theorem7_proof (ν : ProbabilityMeasure ℝ) {γ β : ℝ} (_hν : NegativeDriftTail ν γ β) :
    Tendsto (fun n => tvDist (positionLaw (conditionedIncrements ν n))
      (positionLaw (oneBigJumpIncrements ν γ n)) / 2) atTop (𝓝 0) := by
  have h := (RealWalk.tendsto_tvDist_conditioned_oneBigJump _hν).div_const 2
  rw [zero_div] at h
  refine squeeze_zero (fun _ => div_nonneg tvDist_nonneg (by norm_num)) (fun n => ?_) h
  let := RealWalk.conditionedIncrements_isProbabilityMeasure _hν.right_tail n
  let := RealWalk.oneBigJumpIncrements_isProbabilityMeasure _hν n
  exact div_le_div_of_nonneg_right (BGW.Probability.TotalVariation.tvDist_map_le _ _ _
    RealWalk.measurable_positions) (by norm_num)

end PlanarMapBoundaryLooptrees
