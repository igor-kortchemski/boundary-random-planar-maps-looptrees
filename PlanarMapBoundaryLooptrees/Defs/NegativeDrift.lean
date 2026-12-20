module

public import BGW.Probability.RealWalk
public import BGW.Probability.RandomWalk.NegativeDriftPathLimit
public import Mathlib.Probability.ConditionalProbability

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open BGW.Probability.RealWalk
open BGW.Analysis.RegularVariation
open scoped ENNReal

namespace PlanarMapBoundaryLooptrees

/-- The nonnegative prefix before time n, i.e. the event that the first strict descent
below zero occurs at time n or later. -/
def survivesUntil (n : ℕ) : Set (ℕ → ℝ) :=
  {ω | ∀ k < n, 0 ≤ partialSum ω k}

/-- The first strictly negative time, with infinity on paths that never hit. -/
noncomputable def firstNegativeTime (ω : ℕ → ℝ) : ℕ∞ :=
  ⨅ k : ℕ, if 0 < k ∧ partialSum ω k < 0 then (k : ℕ∞) else ⊤

/-- The closed right tail of the step law. -/
noncomputable def stepRightTail (ν : ProbabilityMeasure ℝ) (x : ℝ) : ℝ :=
  (ν : Measure ℝ).real (Ici x)

/-- A real step law of mean minus gamma and a regularly varying right tail of index
minus beta. Integrability makes the mean an ordinary finite expectation. -/
structure NegativeDriftTail (ν : ProbabilityMeasure ℝ) (γ β : ℝ) : Prop where
  beta_gt_one : 1 < β
  drift_pos : 0 < γ
  integrable : Integrable (fun x : ℝ => x) (ν : Measure ℝ)
  mean : ∫ x, x ∂(ν : Measure ℝ) = -γ
  right_tail : IsRegVaryAtTop (stepRightTail ν) (-β)

/-- Independent increments of the real random walk. -/
noncomputable def iidIncrements (ν : ProbabilityMeasure ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => (ν : Measure ℝ))

/-- The law of the iid increments conditioned on survival up to time n. -/
noncomputable def conditionedIncrements (ν : ProbabilityMeasure ℝ) (n : ℕ) :
    Measure (ℕ → ℝ) :=
  (iidIncrements ν)[| survivesUntil n]

/-- Insert the large jump after k increments, then use an independent iid suffix. -/
def insertJump (k : ℕ) (a : ℕ → ℝ) (x : ℝ) (b : ℕ → ℝ) : ℕ → ℝ :=
  fun i => if i < k then a i else if i = k then x else b (i - k - 1)

/-- The paper's one-big-jump mixture on increments. Its component at physical jump time
k+1 has weight P(ζ ≥ k+1) / E[ζ], with E[ζ] expressed by the survival tail sum. -/
noncomputable def oneBigJumpIncrements (ν : ProbabilityMeasure ℝ) (γ : ℝ) (n : ℕ) :
    Measure (ℕ → ℝ) :=
  let P := iidIncrements ν
  let survival (k : ℕ) := P (survivesUntil (k + 1))
  let jump := (ν : Measure ℝ)[| Ici (γ * n)]
  Measure.sum (fun k : ℕ =>
    (survival k / ∑' j : ℕ, survival j) •
      (((conditionedIncrements ν (k + 1)).prod (jump.prod P)).map
        (fun q => insertJump k q.1 q.2.1 q.2.2)))

/-- The path of partial sums, including its initial zero, as a law on the product space. -/
noncomputable def positionLaw (P : Measure (ℕ → ℝ)) : Measure (ℕ → ℝ) :=
  P.map (fun ω k => partialSum ω k)

/-- The nonnegative prefix through time n with exactly one jump of size at least gamma n. -/
def goodPathEvent (γ : ℝ) (n : ℕ) : Set (ℕ → ℝ) :=
  {w | (∀ k ≤ n, 0 ≤ w k) ∧
    ∃! k : ℕ, k < n ∧ γ * n ≤ w (k + 1) - w k}

end PlanarMapBoundaryLooptrees
