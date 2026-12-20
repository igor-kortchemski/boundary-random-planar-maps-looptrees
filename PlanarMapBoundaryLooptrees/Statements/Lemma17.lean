module

public import PlanarMapBoundaryLooptrees.Defs.Offspring
public import PlanarMapBoundaryLooptrees.Defs.Trunk
public import BGW.Looptrees.GaussianIdentification
import PlanarMapBoundaryLooptrees.Proofs.Lemma17

@[expose] public section

open BGW BGW.StableTrees BGW.Looptrees Filter MeasureTheory
open scoped Topology

namespace PlanarMapBoundaryLooptrees

/-- Lemma 17 (`lem:SpinalDecomposition`), corrected form. Right siblings are
counted at the successive steps to the uniform mark. -/
theorem lemma17 (μ : PMF ℕ) (_hμ : OffspringAssumptions μ) (_hc : IsCritical μ)
    (B : ℕ → ℝ) (_hB : GaussianNorming μ B) :
    ∀ ε > (0 : ℝ), Tendsto (fun n => (uniformMarkedTreeLaw μ n).real {q |
      ε < |(loopHeight q.1 q.2 : ℝ) /
        (((markedTrunkSteps q).map spineRight).sum : ℝ) - kappa μ|})
      atTop (𝓝 0) := by
  exact lemma17_proof μ _hμ _hc B _hB

end PlanarMapBoundaryLooptrees
