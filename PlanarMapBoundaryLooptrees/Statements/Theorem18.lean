module

public import PlanarMapBoundaryLooptrees.Defs.Offspring
public import PlanarMapBoundaryLooptrees.Defs.Geometry
import PlanarMapBoundaryLooptrees.Proofs.Theorem18

@[expose] public section

open BGW BGW.StableTrees BGW.Looptrees Filter MeasureTheory
open scoped ENNReal Topology

namespace PlanarMapBoundaryLooptrees

attribute [local instance] _root_.planeTreeMeasurableSpace

/-- Theorem 18 (`thm:CRT2`). Following the convention of Section 2, the limit is taken along
sizes `m k → ∞` at which a `BGW_μ` tree has `m k` vertices with positive probability;
aperiodicity is not assumed, so that the statement applies to the even-supported offspring law of
Lemma 19 (Corollary 5). -/
theorem theorem18 (μ : PMF ℕ) (_hμ0 : 0 < μ 0) (_hμ01 : μ 0 + μ 1 < 1) (_hc : IsCritical μ)
    (_hσ : 0 < offspringVariance μ ∧ offspringVariance μ < ⊤)
    (m : ℕ → ℕ) (_hm : Tendsto m atTop atTop) (_hadm : ∀ k, Admissible μ (m k)) :
    Tendsto (fun k : ℕ => (exactPlaneTreeLaw μ (m k)).map
      (loopBarGH (1 / Real.sqrt (m k)))) atTop
      (𝓝 (scaledBrownianCRTLaw (2 / Real.sqrt (offspringVariance μ).toReal *
        (1 / 4 * ((offspringVariance μ).toReal + μ.toMeasure.real {k | Even k}))))) := by
  exact theorem18_proof μ _hμ0 _hμ01 _hc _hσ m _hm _hadm

end PlanarMapBoundaryLooptrees
