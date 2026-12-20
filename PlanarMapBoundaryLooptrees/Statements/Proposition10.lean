module

public import PlanarMapBoundaryLooptrees.Defs.Offspring
public import PlanarMapBoundaryLooptrees.Defs.Trunk
import PlanarMapBoundaryLooptrees.Proofs.Proposition10

@[expose] public section

open BGW BGW.Spine BGW.StableTrees BGW.StableTrees.DiscreteForest MeasureTheory Set
open scoped ENNReal

namespace PlanarMapBoundaryLooptrees

attribute [local instance] _root_.planeTreeMeasurableSpace

/-- Proposition 10 (`prop:bias`), corrected form. The walk endpoints are minus
the detached forest's leaf count and minus one, respectively. -/
theorem proposition10 (μ : PMF ℕ) (_hμ : OffspringAssumptions μ) (hc : IsCritical μ)
    (n : ℕ) (_hn : Admissible μ n) (h : ℕ) (F : PlaneTree → ℝ≥0∞) :
    ∫⁻ q, (markAtHeight h).indicator (fun q => F (trunkTree (markedTrunkSteps q))) q
        ∂uniformMarkedTreeLaw μ n =
      ∫⁻ s, (let Λ := trunkLeaves (List.ofFn s)
        F (trunkTree (List.ofFn s)) * (Λ : ℝ≥0∞) * walkLaw μ (n - h) {-(Λ : ℤ)} /
          (((n - h : ℕ) : ℝ≥0∞) * walkLaw μ n {(-1 : ℤ)})) ∂criticalTrunkStarLaw μ hc h := by
  exact proposition10_proof μ _hμ hc n _hn h F

end PlanarMapBoundaryLooptrees
