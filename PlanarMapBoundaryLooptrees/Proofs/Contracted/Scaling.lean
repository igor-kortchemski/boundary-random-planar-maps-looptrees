module

public import PlanarMapBoundaryLooptrees.Proofs.Common.Norming

/-! # Finite-variance scaling for contracted looptrees -/

@[expose] public section

open BGW.StableTrees MeasureTheory
open scoped ENNReal

namespace PlanarMapBoundaryLooptrees.Contracted

/-- The factor multiplying the square root of the size in Gaussian norming. -/
noncomputable def normingFactor (μ : PMF ℕ) : ℝ :=
  Real.sqrt (offspringVariance μ).toReal / Real.sqrt 2

/-- The canonical Gaussian norming in the finite-variance regime. -/
noncomputable def finiteNorming (μ : PMF ℕ) (n : ℕ) : ℝ :=
  normingFactor μ * Real.sqrt n

/-- Finite nonzero variance gives a positive norming factor. -/
theorem normingFactor_pos {μ : PMF ℕ}
    (hv : 0 < offspringVariance μ ∧ offspringVariance μ < ⊤) :
    0 < normingFactor μ :=
  div_pos (Real.sqrt_pos.mpr (ENNReal.toReal_pos hv.1.ne' hv.2.ne)) (by positivity)

/-- The canonical norming belongs to the Gaussian stable domain. -/
theorem stableDomain_finiteNorming {μ : PMF ℕ} (hc : IsCritical μ)
    (hne : μ 1 ≠ 1) (hv : offspringVariance μ < ⊤) :
    StableDomain μ 2 (finiteNorming μ) := by
  change StableDomain μ 2 (fun n : ℕ => Real.sqrt (offspringVariance μ).toReal / Real.sqrt 2 * Real.sqrt n)
  rw [Common.variance_step_integral]
  exact Scalar.stableDomain_of_finiteVariance hc hne (Common.variance_finite_iff.mp hv)

/-- The square of the norming factor is half the offspring variance. -/
theorem normingFactor_sq (μ : PMF ℕ) :
    normingFactor μ ^ 2 = (offspringVariance μ).toReal / 2 := by
  rw [normingFactor, div_pow, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt (by norm_num)]

end PlanarMapBoundaryLooptrees.Contracted
