module

public import PlanarMapBoundaryLooptrees.Proofs.Maps.Scoop.GeneratingFunctions

/-! The branching equation and the endpoint limit for the reduced progeny PGF. -/

@[expose] public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace PlanarMapBoundaryLooptrees.Corollary5

open Maps.Scoop

/-- R5b. The reduced total-progeny generating function satisfies the branching equation
on the unit interval. -/
theorem progenyGF_branching {q : ℕ → ℝ≥0} (hq : IsAdmissible q) {z : ℝ}
    (hz : z ∈ Icc 0 1) :
    progenyGF hq z = z * probabilityGF (reducedOffspring hq) (progenyGF hq z) :=
  progenyGF_eq hq hz

/-- R5b. The reduced total-progeny generating function increases on the unit interval. -/
theorem progenyGF_monotoneOn {q : ℕ → ℝ≥0} (hq : IsAdmissible q) :
    MonotoneOn (progenyGF hq) (Icc 0 1) := by
  intro x hx y hy hxy
  apply (summable_probabilityGF _ hx).tsum_le_tsum _ (summable_probabilityGF _ hy)
  intro j
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hxy j) ENNReal.toReal_nonneg

/-- R5b. The reduced total-progeny generating function tends to one from below. -/
theorem progenyGF_tendsto_one {q : ℕ → ℝ≥0} (hq : IsAdmissible q) :
    Tendsto (progenyGF hq) (𝓝[<] 1) (𝓝 1) :=
  tendsto_probabilityGF_one _

end PlanarMapBoundaryLooptrees.Corollary5
