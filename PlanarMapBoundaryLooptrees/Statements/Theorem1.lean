module

public import PlanarMapBoundaryLooptrees.Defs.Offspring
public import PlanarMapBoundaryLooptrees.Defs.Geometry
import PlanarMapBoundaryLooptrees.Proofs.Theorem1

@[expose] public section

open BGW.Looptrees BGW.LocallyFinite BGW.Probability.RandomWalk
open BGW.Analysis.RegularVariation Filter MeasureTheory Set
open scoped ENNReal Topology

namespace PlanarMapBoundaryLooptrees

attribute [local instance] _root_.planeTreeMeasurableSpace

/-- Theorem 1 (`thm:circle`). Aperiodicity (a standing convention of Section 2) is not assumed:
the conditioning on at least `n` vertices does not need it, and Corollary 4 applies the result to
an even-supported offspring law. -/
theorem theorem1 (μ : PMF ℕ) (_hμ0 : 0 < μ 0) (_hμ01 : μ 0 + μ 1 < 1)
    (hm : offspringMean μ.toMeasure < 1) {β : ℝ} (hβ : 1 < β)
    (_htail : ∃ L : ℝ → ℝ, Measurable L ∧ (∀ x > 0, 0 < L x) ∧ SlowlyVarying L ∧
      ∀ i : ℕ, 1 ≤ i → μ.toMeasure.real (Ici i) = L i / (i : ℝ) ^ β) :
    Tendsto (fun n => (tailPlaneTreeLaw μ n).map (tailLoopPrimeGH n)) atTop
      (𝓝 ((paretoJumpLaw (lt_trans zero_lt_one hβ)
        (one_sub_toReal_offspringMean_pos hm)).map circleGH)) := by
  exact theorem1_proof μ _hμ0 _hμ01 hm hβ _htail

end PlanarMapBoundaryLooptrees
