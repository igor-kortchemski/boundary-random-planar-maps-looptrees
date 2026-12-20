module

public import BGW.StableTrees.RealAttractionInteger

@[expose] public section

open MeasureTheory
open BGW.StableTrees
open scoped ENNReal

namespace PlanarMapBoundaryLooptrees

/-- The nontriviality and aperiodicity conventions for offspring laws in the paper. -/
structure OffspringAssumptions (μ : PMF ℕ) : Prop where
  mass_zero : 0 < μ 0
  mass_zero_add_one : μ 0 + μ 1 < 1
  aperiodic : Attraction.Aperiodic μ

/-- The normalizer of the centered offspring sums, with Gaussian limit of variance two. -/
abbrev GaussianNorming (μ : PMF ℕ) (B : ℕ → ℝ) : Prop :=
  IsRealStableAttracted (realOffspringStepLaw μ) 2 B

/-- The variance of a critical offspring law, with infinite variance represented by infinity. -/
noncomputable def offspringVariance (μ : PMF ℕ) : ℝ≥0∞ :=
  ∫⁻ k, ENNReal.ofReal (((k : ℝ) - 1) ^ 2) ∂μ.toMeasure

/-- The corrected coefficient of the Brownian excursion in the looptree-height limit. -/
noncomputable def kappa (μ : PMF ℕ) : ℝ :=
  if offspringVariance μ = ⊤ then 1 / 2 else
    ((offspringVariance μ).toReal + 4 - μ.toMeasure.real {k | Even k}) /
      (2 * (offspringVariance μ).toReal)

end PlanarMapBoundaryLooptrees
