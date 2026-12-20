module

public import PlanarMapBoundaryLooptrees.Proofs.Gaussian.ExactGH

@[expose] public section

open BGW BGW.StableTrees BGW.Looptrees Filter
open scoped Topology

namespace PlanarMapBoundaryLooptrees

attribute [local instance] _root_.planeTreeMeasurableSpace

/-- Proof of Theorem 2 (thm:CRT). -/
theorem theorem2_proof (μ : PMF ℕ) (_hμ : OffspringAssumptions μ) (_hc : IsCritical μ)
    (B : ℕ → ℝ) (_hB : GaussianNorming μ B) :
    Tendsto (fun n => (exactPlaneTreeLaw μ n).map (loopGH (1 / B n))) atTop
      (𝓝 (scaledBrownianCRTLaw (kappa μ * Real.sqrt 2))) := by
  have hne := Common.offspring_ne_one _hμ
  obtain ⟨a, ha, _⟩ := Common.exists_domain_ratio _hc hne _hB
  exact Common.tendsto_of_admissible_subseq (Common.eventually_admissible ha _hμ.aperiodic)
    (fun _ htop hq => Theorem2.tendsto_loopGH_subseq _hc hne _hB htop hq)

end PlanarMapBoundaryLooptrees
