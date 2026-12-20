module

public import PlanarMapBoundaryLooptrees.Defs.NegativeDrift
public import BGW.Skorokhod.DLoc
public import BGW.Skorokhod.ExitPartition

@[expose] public section

open BGW.Skorokhod BGW.Probability.RandomWalk
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PlanarMapBoundaryLooptrees

/-- Local càdlàg paths on the paper's interval, with library time equal to paper time plus one. -/
abbrev DMinusOne := DLoc

/-- The scaled floor-step path, zero at negative paper times. Padding the increments
with n zeros translates the normalized clock by one unit. -/
noncomputable def shiftedRealWalk (n : ℕ) (ω : ℕ → ℝ) : DMinusOne :=
  DLoc.glue ⟨fun k => realStepPath ((k : ℝ) + 1) n n
    (fun i => if i < n then 0 else ω (i - n)), by
      intro k
      apply BGW.Skorokhod.ext
      intro t
      rfl⟩

/-- The limiting path, zero before paper time zero and then linear with slope minus gamma. -/
noncomputable def shiftedParetoWalk (γ J : ℝ) : DMinusOne :=
  DLoc.glue ⟨fun k => shiftedParetoPath ((k : ℝ) + 1) γ J, by
    intro k
    apply BGW.Skorokhod.ext
    intro t
    simp [BGW.Skorokhod.restrict]⟩

/-- The conditioned scaled real walk and its first negative time divided by n.
The value at an infinite passage time is immaterial under the negative-drift hypothesis. -/
noncomputable def scaledWalkAndPassageLaw (ν : ProbabilityMeasure ℝ) (n : ℕ) :
    ProbabilityMeasure (DMinusOne × ℝ) := by
  classical
  let P := iidIncrements ν
  letI : IsProbabilityMeasure P := by dsimp [P, iidIncrements]; infer_instance
  let Q : ProbabilityMeasure (ℕ → ℝ) :=
    if h : P (survivesUntil n) ≠ 0 then ⟨P[| survivesUntil n], cond_isProbabilityMeasure h⟩
    else diracProba 0
  exact Q.map (fun ω =>
    (shiftedRealWalk n ω, (firstNegativeTime ω).toENNReal.toReal / n))

/-- The joint limit law uses the same Pareto variable for the jump and passage time. -/
noncomputable def paretoWalkAndPassageLaw {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    ProbabilityMeasure (DMinusOne × ℝ) :=
  (paretoJumpLaw hβ hγ).map (fun J => (shiftedParetoWalk γ J, J / γ))

/-- Joint local J₁ convergence to a path law continuous at every positive paper-time
horizon, expressed by the continuity-horizon criterion. The real coordinate is kept in
each restriction so that convergence remains joint. -/
def TendstoAtPositiveHorizons (P : ℕ → ProbabilityMeasure (DMinusOne × ℝ))
    (Q : ProbabilityMeasure (DMinusOne × ℝ)) : Prop :=
  ∀ T : ℝ≥0, 1 < T →
    Tendsto (fun n => (P n).map (fun q => (DLoc.restrict T q.1, q.2))) atTop
      (𝓝 (Q.map (fun q => (DLoc.restrict T q.1, q.2))))

end PlanarMapBoundaryLooptrees
