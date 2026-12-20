module

public import BGW.Looptrees.CircleLimit
public import BGW.Looptrees.Contracted
public import BGW.ContinuumTrees.VervaatBridge
public import BGW.ContinuumTrees.Coding
public import BGW.StableTrees.ExactPlaneTreeLaw

@[expose] public section
noncomputable section

open BGW BGW.Looptrees BGW.MetricMeasure BGW.ContinuumTrees
open GromovHausdorff MeasureTheory Set

namespace PlanarMapBoundaryLooptrees

/-- GH classes carry their metric Borel structure. -/
scoped instance : MeasurableSpace GHSpace := borel GHSpace
/-- The selected measurable structure is Borel. -/
scoped instance : BorelSpace GHSpace := ⟨rfl⟩

/-- The GH class of the paper's looptree with distances multiplied by the given scale. -/
noncomputable def loopGH (a : ℝ) (τ : PlaneTree) : GHSpace :=
  if ha : 0 < a then
    toGHSpace (ScaledMetric (⟨a, ha⟩ : Ioi (0 : ℝ)) (LoopPrimePoint τ))
  else toGHSpace PUnit.{1}

/-- The GH class of the last-child contraction with distances multiplied by the given scale. -/
noncomputable def loopBarGH (a : ℝ) (τ : PlaneTree) : GHSpace :=
  if ha : 0 < a then
    toGHSpace (ScaledMetric (⟨a, ha⟩ : Ioi (0 : ℝ)) (ContractedLoopPoint τ))
  else toGHSpace PUnit.{1}

/-- The law of the Brownian CRT with metric multiplied by the nonnegative scale. -/
noncomputable def scaledBrownianCRTLaw (a : ℝ) : ProbabilityMeasure GHSpace :=
  VervaatBridge.law.map (fun e => toGHSpace (Coding.Space (a • e)))

end PlanarMapBoundaryLooptrees
