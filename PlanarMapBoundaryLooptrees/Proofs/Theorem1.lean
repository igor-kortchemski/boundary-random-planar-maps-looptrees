module

public import PlanarMapBoundaryLooptrees.Defs.Maps
public import PlanarMapBoundaryLooptrees.Defs.Offspring
public import PlanarMapBoundaryLooptrees.Defs.Coding
public import PlanarMapBoundaryLooptrees.Defs.NegativeDrift
public import PlanarMapBoundaryLooptrees.Defs.Skorokhod
public import PlanarMapBoundaryLooptrees.Defs.Trunk
public import PlanarMapBoundaryLooptrees.Defs.Geometry

/-!
# Proof of `theorem1`

Helper lemmas for the proof of `theorem1`, whose statement is in
`PlanarMapBoundaryLooptrees/Statements/Theorem1.lean`.
-/

@[expose] public section

open BGW.Looptrees BGW.LocallyFinite BGW.Probability.RandomWalk
open BGW.Analysis.RegularVariation Filter MeasureTheory Set
open scoped ENNReal Topology

namespace PlanarMapBoundaryLooptrees

attribute [local instance] _root_.planeTreeMeasurableSpace

/-- Proof of Theorem 1 (`thm:circle`) using the library's offspring-to-step tail transfer. -/
theorem theorem1_proof (μ : PMF ℕ) (_hμ0 : 0 < μ 0) (_hμ01 : μ 0 + μ 1 < 1)
    (hm : offspringMean μ.toMeasure < 1) {β : ℝ} (hβ : 1 < β)
    (_htail : ∃ L : ℝ → ℝ, Measurable L ∧ (∀ x > 0, 0 < L x) ∧ SlowlyVarying L ∧
      ∀ i : ℕ, 1 ≤ i → μ.toMeasure.real (Ici i) = L i / (i : ℝ) ^ β) :
    Tendsto (fun n => (tailPlaneTreeLaw μ n).map (tailLoopPrimeGH n)) atTop
      (𝓝 ((paretoJumpLaw (lt_trans zero_lt_one hβ)
        (one_sub_toReal_offspringMean_pos hm)).map circleGH)) := by
  obtain ⟨L, hmeas, hpos, hslow, htail⟩ := _htail
  apply BGW.Looptrees.tendsto_tailPlaneTreeLaw_loop_gh μ hβ hm
  apply BGW.Looptrees.isRegVaryAtTop_rightTail_stepLaw hmeas
    (fun x hx => (hpos x hx).le) hslow
  intro j hj
  rw [show (μ.toMeasure (Ici j)).toReal = μ.toMeasure.real (Ici j) from rfl,
    htail j hj, Real.rpow_neg (Nat.cast_nonneg j), div_eq_inv_mul]

end PlanarMapBoundaryLooptrees
