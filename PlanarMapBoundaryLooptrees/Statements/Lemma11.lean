module

public import PlanarMapBoundaryLooptrees.Defs.Offspring
public import PlanarMapBoundaryLooptrees.Defs.Trunk
import PlanarMapBoundaryLooptrees.Proofs.Lemma11I
import PlanarMapBoundaryLooptrees.Proofs.Lemma11Ii

@[expose] public section

open BGW BGW.StableTrees BGW.Spine Filter MeasureTheory
open scoped ENNReal Topology

namespace PlanarMapBoundaryLooptrees

/-- Lemma 11(i) (`lem:drift`). -/
theorem lemma11_i (μ : PMF ℕ) (_hμ : OffspringAssumptions μ) (hc : IsCritical μ)
    (B : ℕ → ℝ) (_hB : GaussianNorming μ B) :
    ∀ T ≥ (0 : ℝ), ∀ ε > (0 : ℝ),
      Tendsto (fun n => (infiniteSpineLaw μ hc).real {s |
        ∃ t ∈ Set.Icc (0 : ℝ) T,
          ε < |(sizeBiasedDegreeSum s (spineHeight B n t) : ℝ) / B n -
            2 * (1 + ((offspringVariance μ)⁻¹).toReal) * t|})
        atTop (𝓝 0) := by
  exact lemma11_i_proof μ _hμ hc B _hB

/-- Lemma 11(ii) (`lem:drift`). -/
theorem lemma11_ii (μ : PMF ℕ) (_hμ : OffspringAssumptions μ) (hc : IsCritical μ)
    (B : ℕ → ℝ) (_hB : GaussianNorming μ B) :
    ∀ T ≥ (0 : ℝ), ∀ ε > (0 : ℝ),
      Tendsto (fun n => (infiniteSpineLaw μ hc).real {s |
        ∃ t ∈ Set.Icc (0 : ℝ) T,
          ε < |(trunkLeaves (spinePrefix s (spineHeight B n t)) : ℝ) / B n - 2 * t|})
        atTop (𝓝 0) := by
  exact lemma11_ii_proof μ _hμ hc B _hB

end PlanarMapBoundaryLooptrees
