module

public import PlanarMapBoundaryLooptrees.Defs.Offspring
public import PlanarMapBoundaryLooptrees.Defs.Coding
import PlanarMapBoundaryLooptrees.Proofs.Proposition13

@[expose] public section

open BGW BGW.StableTrees Filter
open scoped ENNReal Topology

namespace PlanarMapBoundaryLooptrees

/-- Proposition 13 (`prop:cvjointe`), corrected form. -/
theorem proposition13 (μ : PMF ℕ) (_hμ : OffspringAssumptions μ) (_hc : IsCritical μ)
    (B : ℕ → ℝ) (_hB : GaussianNorming μ B) :
    Tendsto (contourHeightLoopHeightLaw μ B) atTop
      (𝓝 (excursionTripleLaw (Real.sqrt 2) (Real.sqrt 2) (kappa μ * Real.sqrt 2))) := by
  exact proposition13_proof μ _hμ _hc B _hB

end PlanarMapBoundaryLooptrees
