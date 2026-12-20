module

public import PlanarMapBoundaryLooptrees.Defs.Offspring
public import PlanarMapBoundaryLooptrees.Defs.Geometry
import PlanarMapBoundaryLooptrees.Proofs.Theorem2

@[expose] public section

open BGW BGW.StableTrees BGW.Looptrees Filter
open scoped Topology

namespace PlanarMapBoundaryLooptrees

attribute [local instance] _root_.planeTreeMeasurableSpace

/-- Theorem 2 (`thm:CRT`), corrected form. -/
theorem theorem2 (μ : PMF ℕ) (_hμ : OffspringAssumptions μ) (_hc : IsCritical μ)
    (B : ℕ → ℝ) (_hB : GaussianNorming μ B) :
    Tendsto (fun n => (exactPlaneTreeLaw μ n).map (loopGH (1 / B n))) atTop
      (𝓝 (scaledBrownianCRTLaw (kappa μ * Real.sqrt 2))) := by
  exact theorem2_proof μ _hμ _hc B _hB

end PlanarMapBoundaryLooptrees
