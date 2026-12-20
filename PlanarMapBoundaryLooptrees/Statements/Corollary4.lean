module

public import PlanarMapBoundaryLooptrees.Defs.Maps
public import BGW.Looptrees.CircleLimit
import PlanarMapBoundaryLooptrees.Proofs.Corollary4

/-!
# Corollary 4

The boundary of a critical Boltzmann map in the dilute or generic phase, conditioned to have a
large perimeter, is close to a circle.
-/

@[expose] public section

open BGW BGW.RandomMaps BGW.Looptrees MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PlanarMapBoundaryLooptrees

/-- Corollary 4 (`cor:ScalingDilute`), with `M_{≥ k}` read under Richier's free-perimeter law, as
in the corrected Lemma 19. Let `q` be a critical weight sequence which is either generic, or
non-generic with parameter `α ∈ (3/2, 2)`, and let `M_{≥ k}` be a map of law `P_{q, r_q}`
conditioned to have perimeter at least `2k`. Then there is a non-degenerate random variable `J_q`
`J_q > 0` such that `(2k)⁻¹ · ∂M_{≥ k}` converges in distribution to `J_q · 𝕊₁` for the Gromov–Hausdorff
topology, where `𝕊₁` is the circle of unit length. -/
theorem corollary4 (q : ℕ → ℝ≥0)
    (_hq : IsGenericCritical q ∨ ∃ α : ℝ, 3 / 2 < α ∧ α < 2 ∧ IsNonGenericCritical q α) :
    ∃ J : ProbabilityMeasure ℝ, (∀ c : ℝ, (J : Measure ℝ) ≠ Measure.dirac c) ∧
      (J : Measure ℝ) (Set.Iic 0) = 0 ∧
      ConvergesInDistribution
        (fun k => scaledBoundaryLaw (atLeastPerimeterLaw q k) (1 / (2 * k)))
        ((J : Measure ℝ).map circleGH) := by
  exact corollary4_proof q _hq

end PlanarMapBoundaryLooptrees
