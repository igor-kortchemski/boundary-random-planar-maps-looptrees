module

public import PlanarMapBoundaryLooptrees.Proofs.Gaussian.WalkHeightContour

@[expose] public section

open BGW BGW.StableTrees Filter
open scoped ENNReal Topology

namespace PlanarMapBoundaryLooptrees

/-- Proof of Proposition 14 (prop:cve). -/
theorem proposition14_proof (μ : PMF ℕ) (_hμ : OffspringAssumptions μ) (_hc : IsCritical μ)
    (B : ℕ → ℝ) (_hB : GaussianNorming μ B) :
    Tendsto (walkHeightContourLaw μ B) atTop
      (𝓝 (excursionTripleLaw (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2))) := by
  have hne := Common.offspring_ne_one _hμ
  obtain ⟨a, ha, _⟩ := Common.exists_domain_ratio _hc hne _hB
  exact Common.tendsto_of_admissible_subseq (Common.eventually_admissible ha _hμ.aperiodic)
    (fun _ htop hq => Proposition14.walkHeightContour_subseq _hc hne _hB htop hq)

end PlanarMapBoundaryLooptrees
