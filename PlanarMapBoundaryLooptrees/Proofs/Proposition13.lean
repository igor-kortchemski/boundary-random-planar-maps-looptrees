module

public import PlanarMapBoundaryLooptrees.Proofs.Gaussian.ContourHeightLoopHeight

@[expose] public section

open BGW BGW.StableTrees Filter
open scoped ENNReal Topology

namespace PlanarMapBoundaryLooptrees

/-- Proof of Proposition 13 (prop:cvjointe). -/
theorem proposition13_proof (μ : PMF ℕ) (_hμ : OffspringAssumptions μ) (_hc : IsCritical μ)
    (B : ℕ → ℝ) (_hB : GaussianNorming μ B) :
    Tendsto (contourHeightLoopHeightLaw μ B) atTop
      (𝓝 (excursionTripleLaw (Real.sqrt 2) (Real.sqrt 2) (kappa μ * Real.sqrt 2))) := by
  have hne := Common.offspring_ne_one _hμ
  obtain ⟨a, ha, _⟩ := Common.exists_domain_ratio _hc hne _hB
  exact Common.tendsto_of_admissible_subseq (Common.eventually_admissible ha _hμ.aperiodic)
    (fun _ htop hq => Proposition13.contourHeightLoopHeight_subseq _hc hne _hB htop hq)

end PlanarMapBoundaryLooptrees
