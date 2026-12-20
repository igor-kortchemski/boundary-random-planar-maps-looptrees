module

public import PlanarMapBoundaryLooptrees.Proofs.Gaussian.MarkedResidual
import PlanarMapBoundaryLooptrees.Proofs.Common.Norming

@[expose] public section

open BGW BGW.StableTrees BGW.Looptrees Filter MeasureTheory
open scoped ENNReal Topology

namespace PlanarMapBoundaryLooptrees

attribute [local instance] _root_.planeTreeMeasurableSpace

/-- Proof of Lemma 15(ii) (lem:tightfd). -/
theorem lemma15_ii_proof (μ : PMF ℕ) (_hμ : OffspringAssumptions μ) (_hc : IsCritical μ)
    (B : ℕ → ℝ) (_hB : GaussianNorming μ B) :
    ∀ ε > (0 : ℝ), Tendsto (fun n => (uniformMarkedTreeLaw μ n).real {q |
      ε < |(loopHeight q.1 q.2 : ℝ) - kappa μ * q.1.lukasiewicz q.2| / B n})
      atTop (𝓝 0) := by
  intro ε hε
  have hne := Common.offspring_ne_one _hμ
  obtain ⟨a, ha, _⟩ := Common.exists_domain_ratio _hc hne _hB
  exact Common.tendsto_of_admissible_subseq (Common.eventually_admissible ha _hμ.aperiodic)
    (fun _ htop hq => Lemma15.tendsto_marked_residual_subseq _hc hne _hB htop hq hε)

end PlanarMapBoundaryLooptrees
