module

public import PlanarMapBoundaryLooptrees.Defs.Offspring
public import BGW.StableTrees.LeafConditioning.Coding.Norming
public import BGW.StableTrees.SurvivalScale

@[expose] public section

open MeasureTheory Filter BGW.StableTrees
open scoped ENNReal Topology

namespace PlanarMapBoundaryLooptrees.Common

variable {μ : PMF ℕ} {a B : ℕ → ℝ}

/-- The paper's mass assumptions exclude the deterministic one-child law. -/
theorem offspring_ne_one (h : OffspringAssumptions μ) : μ 1 ≠ 1 := by
  intro he
  exact (not_lt_of_ge (le_self_add : (1 : ℝ≥0∞) ≤ 1 + μ 0))
    (by simpa only [he, add_comm] using h.mass_zero_add_one)

/-- The given Gaussian norming is equivalent to a norming satisfying the library domain. -/
theorem exists_domain_ratio (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : GaussianNorming μ B) :
    ∃ a : ℕ → ℝ, StableDomain μ 2 a ∧ Tendsto (fun n => B n / a n) atTop (𝓝 1) := by
  obtain ⟨a, ha⟩ :=
    (LeafConditioning.Coding.Norming.stableDomain_of_isRealStableAttracted hc hne hB).1
  exact ⟨a, ha, Attraction.TransformConvergence.norming_ratio_tendsto_one (stepLaw μ)
    (LeafConditioning.Coding.Norming.isStableAttracted_of_isRealStableAttracted hB)
    (Attraction.stableDomain_isStableAttracted ha)⟩

/-- Finite variance is equivalent to integrability of the squared integer step. -/
theorem variance_finite_iff_integrable_step_sq :
    offspringVariance μ < ⊤ ↔ Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw μ) := by
  rw [stepLaw, integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aemeasurable, Integrable]
  have heq : ((fun z : ℤ => (z : ℝ) ^ 2) ∘ fun k : ℕ => (k : ℤ) - 1) =
      fun k : ℕ => ((k : ℝ) - 1) ^ 2 := by
    funext k
    simp
  rw [heq, hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)]
  exact ⟨fun h => ⟨(measurable_of_countable _).aestronglyMeasurable, h⟩, And.right⟩

/-- Finite offspring variance is equivalent to square integrability of the offspring number. -/
theorem variance_finite_iff :
    offspringVariance μ < ⊤ ↔ MemLp (fun k : ℕ => (k : ℝ)) 2 μ.toMeasure := by
  rw [variance_finite_iff_integrable_step_sq,
    ← memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable]
  refine ⟨fun h => ?_, Scalar.memLp_step_of_memLp_offspring⟩
  rw [stepLaw, memLp_map_measure_iff (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aemeasurable] at h
  convert h.add (memLp_const (1 : ℝ)) using 1
  funext k
  simp

/-- The variance is the second moment of the centered step law. -/
theorem variance_step_integral :
    (offspringVariance μ).toReal = ∫ z : ℤ, (z : ℝ)^2 ∂stepLaw μ := by
  rw [stepLaw, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
    (measurable_of_countable _).aestronglyMeasurable]
  rfl

/-- Nondegenerate critical offspring laws have strictly positive variance when finite. -/
theorem variance_toReal_pos (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hv : offspringVariance μ < ⊤) : 0 < (offspringVariance μ).toReal := by
  rw [variance_step_integral]
  exact Scalar.step_secondMoment_pos hc hne (variance_finite_iff.mp hv)

/-- Gaussian domain normings have inverse squared growth determined by the variance. -/
theorem tendsto_div_domain_sq (ha : StableDomain μ 2 a) :
    Tendsto (fun n : ℕ => (n : ℝ) / (a n)^2) atTop
      (𝓝 (2 * ((offspringVariance μ)⁻¹).toReal)) := by
  by_cases hv : offspringVariance μ = ⊤
  · simpa [hv] using Survival.tendsto_natCast_div_norming_sq_infiniteVariance ha
      (fun h => hv.not_lt (variance_finite_iff_integrable_step_sq.mpr h))
  have hf := variance_finite_iff.mp (lt_top_iff_ne_top.mpr hv)
  let v := (offspringVariance μ).toReal
  let b : ℕ → ℝ := fun n => Real.sqrt v / Real.sqrt 2 * Real.sqrt n
  have hb : StableDomain μ 2 b := by
    simpa only [b, v, variance_step_integral] using
      Scalar.stableDomain_of_finiteVariance ha.critical ha.nondegenerate hf
  have hratio := Attraction.TransformConvergence.norming_ratio_tendsto_one (stepLaw μ)
    (Attraction.stableDomain_isStableAttracted hb) (Attraction.stableDomain_isStableAttracted ha)
  have ht := (hratio.pow 2).const_mul (2 / v)
  rw [one_pow, mul_one] at ht
  simp only [ENNReal.toReal_inv, ← div_eq_mul_inv]
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hvp : 0 < v := variance_toReal_pos ha.critical ha.nondegenerate (lt_top_iff_ne_top.mpr hv)
  have hs : Real.sqrt (2 : ℝ) ≠ 0 := by positivity
  have ha0 := (ha.pos n hn).ne'
  simp only [b, mul_pow, div_pow, Real.sq_sqrt hvp.le,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (Nat.cast_nonneg n)]
  field_simp [hvp.ne', ha0]

/-- At Gaussian index, the corrected looptree coefficient is the library's scale constant. -/
theorem kappa_eq_scale (hc : IsCritical μ) (hne : μ 1 ≠ 1) :
    kappa μ = 1 / 2 + (1 - μ.toMeasure.real {k | Even k} / 4) *
      (2 * ((offspringVariance μ)⁻¹).toReal) := by
  by_cases hv : offspringVariance μ = ⊤
  · simp [kappa, hv]
  · have hpos := variance_toReal_pos hc hne (lt_top_iff_ne_top.mpr hv)
    rw [kappa, ite_eq_right hv, ENNReal.toReal_inv]
    field_simp [hpos.ne']
    ring

/-- For an aperiodic offspring law in a stable domain, all large sizes are admissible. -/
theorem eventually_admissible (ha : StableDomain μ 2 a) (hap : Attraction.Aperiodic μ) :
    ∀ᶠ n in atTop, Admissible μ n :=
  eventually_atTop.mpr (Attraction.sizeProb_ne_zero_eventually ha hap)

/-- Convergence along every admissible subsequence gives convergence on the full eventual tail. -/
theorem tendsto_of_admissible_subseq {X : Type*} {f : ℕ → X} {l : Filter X}
    (h : ∀ᶠ n in atTop, Admissible μ n)
    (hs : ∀ q : ℕ → ℕ, Tendsto q atTop atTop → (∀ k, Admissible μ (q k)) →
      Tendsto (f ∘ q) atTop l) : Tendsto f atTop l := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  apply (tendsto_add_atTop_iff_nat N).mp
  exact hs (fun k => k + N) (tendsto_add_atTop_nat N) (fun k => hN _ (by omega))

end PlanarMapBoundaryLooptrees.Common
