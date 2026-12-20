module

public import PlanarMapBoundaryLooptrees.Defs.Maps
import PlanarMapBoundaryLooptrees.Proofs.Corollary5

/-!
# Corollary 5

The boundary of a subcritical Boltzmann map with a large perimeter is close to a Brownian CRT.
-/

@[expose] public section

open BGW BGW.RandomMaps MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PlanarMapBoundaryLooptrees

/-- Corollary 5 (`cor:ScalingSubcritical`). Let `q` be a subcritical weight sequence and let `M_k`
be a Boltzmann map with weight sequence `q` conditioned to have perimeter `2k`. There is a constant
`K_q > 0` such that `(2k)^{-1/2} · ∂M_k` converges in distribution to `K_q · 𝒯_𝕖` for the
Gromov–Hausdorff topology, where `𝒯_𝕖` is the Brownian CRT. -/
theorem corollary5 (q : ℕ → ℝ≥0) (_hq : IsSubcriticalWeight q) :
    ∃ K : ℝ, 0 < K ∧
      ConvergesInDistribution
        (fun k => scaledBoundaryLaw (exactPerimeterLaw q k) (1 / Real.sqrt (2 * k)))
        (scaledBrownianCRTLaw K : Measure GromovHausdorff.GHSpace) := by
  exact corollary5_proof q _hq

end PlanarMapBoundaryLooptrees
