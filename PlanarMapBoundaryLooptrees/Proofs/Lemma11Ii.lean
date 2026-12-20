module

public import PlanarMapBoundaryLooptrees.Defs.Offspring
public import PlanarMapBoundaryLooptrees.Defs.Trunk
import PlanarMapBoundaryLooptrees.Proofs.Spine.CompactLeafLimit

@[expose] public section

open BGW BGW.StableTrees BGW.Spine Filter MeasureTheory
open scoped ENNReal Topology

namespace PlanarMapBoundaryLooptrees

/-- Proof of Lemma 11(ii) (`lem:drift`). -/
theorem lemma11_ii_proof (μ : PMF ℕ) (hμ : OffspringAssumptions μ) (hc : IsCritical μ)
    (B : ℕ → ℝ) (hB : GaussianNorming μ B) :
    ∀ T ≥ (0 : ℝ), ∀ ε > (0 : ℝ),
      Tendsto (fun n => (infiniteSpineLaw μ hc).real {s |
        ∃ t ∈ Set.Icc (0 : ℝ) T,
          ε < |(trunkLeaves (spinePrefix s (spineHeight B n t)) : ℝ) / B n - 2 * t|})
        atTop (𝓝 0) := by
  intro T hT ε hε
  exact Spine.tendsto_measure_uniform_normalizedSpineLeaves hc hB (Common.offspring_ne_one hμ) hT hε

end PlanarMapBoundaryLooptrees
