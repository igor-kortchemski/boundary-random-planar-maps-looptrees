module

public import PlanarMapBoundaryLooptrees.Defs.Offspring
public import PlanarMapBoundaryLooptrees.Defs.Coding
public import PlanarMapBoundaryLooptrees.Defs.Trunk
import PlanarMapBoundaryLooptrees.Proofs.Lemma15I
import PlanarMapBoundaryLooptrees.Proofs.Lemma15Ii

@[expose] public section

open BGW BGW.StableTrees BGW.Looptrees Filter MeasureTheory
open scoped ENNReal Topology

namespace PlanarMapBoundaryLooptrees

attribute [local instance] _root_.planeTreeMeasurableSpace

/-- Lemma 15(i) (`lem:tightfd`). -/
theorem lemma15_i (μ : PMF ℕ) (_hμ : OffspringAssumptions μ) (_hc : IsCritical μ)
    (B : ℕ → ℝ) (_hB : GaussianNorming μ B) :
    IsTightMeasureSet (Set.range fun n =>
      ((exactPlaneTreeLaw μ n).map (loopHeightPath B n) : Measure C(unitInterval, ℝ))) := by
  exact lemma15_i_proof μ _hμ _hc B _hB

/-- Lemma 15(ii) (`lem:tightfd`), corrected form. -/
theorem lemma15_ii (μ : PMF ℕ) (_hμ : OffspringAssumptions μ) (_hc : IsCritical μ)
    (B : ℕ → ℝ) (_hB : GaussianNorming μ B) :
    ∀ ε > (0 : ℝ), Tendsto (fun n => (uniformMarkedTreeLaw μ n).real {q |
      ε < |(loopHeight q.1 q.2 : ℝ) - kappa μ * q.1.lukasiewicz q.2| / B n})
      atTop (𝓝 0) := by
  exact lemma15_ii_proof μ _hμ _hc B _hB

end PlanarMapBoundaryLooptrees
