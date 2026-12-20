module

public import PlanarMapBoundaryLooptrees.Proofs.Contracted.Limit

@[expose] public section

open BGW BGW.StableTrees BGW.Looptrees Filter MeasureTheory
open scoped ENNReal Topology

namespace PlanarMapBoundaryLooptrees

attribute [local instance] _root_.planeTreeMeasurableSpace

/-- Proof of Theorem 18 (thm:CRT2). -/
theorem theorem18_proof (μ : PMF ℕ) (_hμ0 : 0 < μ 0) (_hμ01 : μ 0 + μ 1 < 1) (_hc : IsCritical μ)
    (_hσ : 0 < offspringVariance μ ∧ offspringVariance μ < ⊤)
    (m : ℕ → ℕ) (_hm : Tendsto m atTop atTop) (_hadm : ∀ k, Admissible μ (m k)) :
    Tendsto (fun k : ℕ => (exactPlaneTreeLaw μ (m k)).map
      (loopBarGH (1 / Real.sqrt (m k)))) atTop
      (𝓝 (scaledBrownianCRTLaw (2 / Real.sqrt (offspringVariance μ).toReal *
        (1 / 4 * ((offspringVariance μ).toReal + μ.toMeasure.real {k | Even k}))))) := by
  have hne : μ 1 ≠ 1 := by
    intro he
    exact (not_lt_of_ge (le_self_add : (1 : ℝ≥0∞) ≤ 1 + μ 0))
      (by simpa only [he, add_comm] using _hμ01)
  exact contracted_crt_subseq _hc hne _hσ _hm _hadm

end PlanarMapBoundaryLooptrees
