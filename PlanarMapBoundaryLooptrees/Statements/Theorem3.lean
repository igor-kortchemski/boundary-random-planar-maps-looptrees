module

public import PlanarMapBoundaryLooptrees.Defs.Offspring
public import PlanarMapBoundaryLooptrees.Defs.Trunk
import PlanarMapBoundaryLooptrees.Proofs.Theorem3I
import PlanarMapBoundaryLooptrees.Proofs.Theorem3Ii

@[expose] public section

open BGW BGW.StableTrees Filter MeasureTheory
open scoped Topology

namespace PlanarMapBoundaryLooptrees

/-- Theorem 3(i) (`thm:trunk2`), corrected form. The marked tree is conditioned
on the height of its uniform vertex. -/
theorem theorem3_i (μ : PMF ℕ) (_hμ : OffspringAssumptions μ) (hc : IsCritical μ)
    (B : ℕ → ℝ) (_hB : GaussianNorming μ B) (t : ℝ) (_ht : 0 < t) :
    Tendsto (fun n =>
      tvDist (conditionalTrunkLaw μ n (spineHeight B n t))
        (sizeBiasedTrunkLaw μ hc (spineHeight B n t)) / 2) atTop (𝓝 0) := by
  exact theorem3_i_proof μ _hμ hc B _hB t _ht

/-- Theorem 3(ii) (`thm:trunk2`). -/
theorem theorem3_ii (μ : PMF ℕ) (_hμ : OffspringAssumptions μ) (hc : IsCritical μ)
    (B : ℕ → ℝ) (_hB : GaussianNorming μ B) :
    Tendsto (fun n => tvDist (uniformTrunkLaw μ n) (rayleighTrunkLaw μ hc B n) / 2) atTop (𝓝 0) := by
  exact theorem3_ii_proof μ _hμ hc B _hB

end PlanarMapBoundaryLooptrees
