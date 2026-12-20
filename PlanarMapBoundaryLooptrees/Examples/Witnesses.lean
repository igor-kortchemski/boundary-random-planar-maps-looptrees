module

public import PlanarMapBoundaryLooptrees.Defs.Offspring
public import PlanarMapBoundaryLooptrees.Defs.Maps
import BGW.StableTrees.StableLawAttraction
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Analysis.SpecificLimits.Normed

public section

open MeasureTheory ProbabilityTheory BGW.StableTrees
open scoped ENNReal NNReal

namespace PlanarMapBoundaryLooptrees

/-- The zero weight sequence satisfies the subcriticality hypothesis of Corollary 5. -/
theorem zeroWeight_subcritical : IsSubcriticalWeight (fun _ => 0) := by
  constructor
  · refine ⟨1, le_rfl, ?_⟩
    simp [fq, bCoeff]
  · simp [meanProduct, bCoeff]

private noncomputable def weightsOfPMF (μ : PMF ℕ) : ℕ → ℝ≥0
  | 0 => 0
  | j + 1 => (μ j).toNNReal / ((2 : ℝ≥0) ^ (j + 1) * (Nat.choose (2 * j + 1) j : ℝ≥0))

private theorem bCoeff_weightsOfPMF (μ : PMF ℕ) (j : ℕ) :
    bCoeff (weightsOfPMF μ) (j + 1) = (μ j).toNNReal / 2 ^ (j + 1) := by
  have hidx : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
  have hc : (Nat.choose (2 * j + 1) j : ℝ≥0) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : j ≤ 2 * j + 1)).ne'
  simp only [bCoeff, weightsOfPMF, hidx, Nat.add_sub_cancel]
  field_simp

private theorem fq_weightsOfPMF (μ : PMF ℕ) (x : ℝ≥0) :
    fq (weightsOfPMF μ) x =
      (∑' j : ℕ, μ j * (((x / 2 : ℝ≥0) : ℝ≥0∞) ^ j)) * (1 / 2) := by
  rw [fq, ← ENNReal.tsum_mul_right]
  congr 1
  funext j
  rw [bCoeff_weightsOfPMF]
  have h : (μ j).toNNReal / 2 ^ (j + 1) * x ^ j =
      (μ j).toNNReal * (x / 2) ^ j * (1 / 2) := by
    rw [div_pow, pow_succ]
    ring
  rw [h]
  simp [PMF.apply_ne_top]

private theorem fq_weightsOfPMF_two (μ : PMF ℕ) : fq (weightsOfPMF μ) 2 = 1 / 2 := by
  simp [fq_weightsOfPMF, PMF.tsum_coe]

private theorem zq_weightsOfPMF (μ : PMF ℕ) (hc : IsCritical μ) :
    zq (weightsOfPMF μ) = 2 := by
  have htwo : 2 ∈ fqSolutions (weightsOfPMF μ) := by
    refine ⟨by norm_num, ?_⟩
    rw [fq_weightsOfPMF_two]
    norm_num
  apply le_antisymm (csInf_le ⟨1, fun _ hx => hx.1⟩ htwo)
  apply le_csInf ⟨2, htwo⟩
  intro x hx
  by_contra! hlt
  have hxone : (1 : ℝ≥0) ≤ x := hx.1
  let t : ℝ≥0 := x / 2
  have ht : t ≤ 1 := by
    dsimp [t]
    exact (div_le_iff₀ (by norm_num)).2 (by simpa using hlt.le)
  -- Bernoulli’s inequality bounds the generating function from below at its mean.
  have hbern (j : ℕ) : (1 : ℝ≥0) ≤ t ^ j + j * (1 - t) := by
    have h := one_add_mul_sub_le_pow (a := (t : ℝ)) (by linarith [t.coe_nonneg] : (-1 : ℝ) ≤ t) j
    rw [← NNReal.coe_le_coe]
    push_cast [NNReal.coe_sub ht]
    linarith
  have hsum : (1 : ℝ≥0∞) ≤
      (∑' j : ℕ, μ j * (t : ℝ≥0∞) ^ j) + ((1 - t : ℝ≥0) : ℝ≥0∞) := by
    calc
      1 = ∑' j : ℕ, μ j := μ.tsum_coe.symm
      _ ≤ ∑' j : ℕ, μ j * ((t : ℝ≥0∞) ^ j + j * ((1 - t : ℝ≥0) : ℝ≥0∞)) := by
        apply ENNReal.tsum_le_tsum
        intro j
        have hcast : (1 : ℝ≥0∞) ≤ (t : ℝ≥0∞) ^ j + j * ((1 - t : ℝ≥0) : ℝ≥0∞) := by
          exact_mod_cast hbern j
        simpa only [mul_one] using mul_le_mul_right hcast (μ j)
      _ = _ := by
        simp_rw [mul_add, ENNReal.tsum_add, ← mul_assoc, ENNReal.tsum_mul_right,
          mul_comm (μ _) (_ : ℝ≥0∞)]
        rw [show (∑' j : ℕ, (j : ℝ≥0∞) * μ j) = 1 from hc, one_mul]
  have hsol := hx.2
  rw [fq_weightsOfPMF] at hsol
  change (∑' j : ℕ, μ j * (t : ℝ≥0∞) ^ j) * (1 / 2) =
    ((1 - x⁻¹ : ℝ≥0) : ℝ≥0∞) at hsol
  have hgen : (∑' j : ℕ, μ j * (t : ℝ≥0∞) ^ j) =
      ((2 * (1 - x⁻¹) : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_mul, ENNReal.coe_ofNat, mul_comm, ← hsol, mul_assoc]
    have hcancel : (1 / 2 : ℝ≥0∞) * 2 = 1 := by
      simpa only [one_div] using
        (ENNReal.inv_mul_cancel (a := 2) (by norm_num) (by simp))
    rw [hcancel, mul_one]
  rw [hgen, ← ENNReal.coe_add] at hsum
  have hnn : (1 : ℝ≥0) ≤ 2 * (1 - x⁻¹) + (1 - t) := by exact_mod_cast hsum
  have hinv : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hxone
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (zero_lt_one.trans_le hxone)
  have hreal := NNReal.coe_le_coe.mpr hnn
  push_cast [NNReal.coe_sub hinv, NNReal.coe_sub ht] at hreal
  dsimp [t] at hreal
  have hineq : ((x : ℝ) - 2) ^ 2 ≤ 0 := by
    have hmul := mul_le_mul_of_nonneg_right hreal hxpos.le
    field_simp at hmul
    nlinarith
  have hxlt : (x : ℝ) < 2 := by exact_mod_cast hlt
  nlinarith

private theorem weightsOfPMF_spec (μ : PMF ℕ) (hc : IsCritical μ) :
    IsCriticalWeight (weightsOfPMF μ) ∧ zq (weightsOfPMF μ) = 2 ∧
      faceDegreeLaw (weightsOfPMF μ) = μ.toMeasure := by
  have hz := zq_weightsOfPMF μ hc
  have hcoeff (j : ℕ) :
      bCoeff (weightsOfPMF μ) (j + 1) * (2 : ℝ≥0) ^ (j + 1) = (μ j).toNNReal := by
    rw [bCoeff_weightsOfPMF, div_mul_cancel₀ _ (by positivity)]
  refine ⟨⟨⟨2, by norm_num, ?_⟩, ?_⟩, hz, ?_⟩
  · rw [fq_weightsOfPMF_two]
    norm_num
  · rw [meanProduct, hz]
    simpa only [mul_assoc, hcoeff, ENNReal.coe_mul, ENNReal.coe_natCast,
      ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] using (show (∑' j : ℕ, (j : ℝ≥0∞) * μ j) = 1 from hc)
  · apply Measure.ext_of_singleton
    intro j
    rw [faceDegreeLaw, Measure.sum_smul_dirac_singleton, hz, fq_weightsOfPMF_two,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    have hhalf : bCoeff (weightsOfPMF μ) (j + 1) * (2 : ℝ≥0) ^ j =
        (μ j).toNNReal * (1 / 2) := by
      have hh := hcoeff j
      rw [pow_succ, ← mul_assoc] at hh
      calc
        _ = (bCoeff (weightsOfPMF μ) (j + 1) * 2 ^ j * 2) * (1 / 2) := by ring
        _ = _ := by rw [hh]
    rw [hhalf, ENNReal.coe_mul, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
    norm_num [ENNReal.mul_div_cancel_right]

/-- Every critical offspring law is realized as the face-degree law of critical weights.
This construction supplies the critical weights used in the witnesses for Corollary 4. -/
theorem exists_criticalWeight_of_criticalPMF (μ : PMF ℕ) (hc : IsCritical μ) :
    ∃ q : ℕ → ℝ≥0, IsCriticalWeight q ∧ zq q = 2 ∧ faceDegreeLaw q = μ.toMeasure :=
  ⟨weightsOfPMF μ, weightsOfPMF_spec μ hc⟩

/-- Quadrangulation weights satisfy the generic criticality hypothesis of Corollary 4. -/
theorem quadrangulation_genericCritical :
    IsGenericCritical (fun k : ℕ => if k = 2 then 1 / 12 else 0) := by
  let μ : PMF ℕ := PMF.pure 1
  have hc : IsCritical μ := by
    simp [IsCritical, μ, PMF.pure_apply, mul_ite]
  have hq : weightsOfPMF μ = (fun k : ℕ => if k = 2 then 1 / 12 else 0) := by
    funext k
    cases k with
    | zero => norm_num [weightsOfPMF]
    | succ j =>
      by_cases hj : j = 1
      · subst j
        norm_num [weightsOfPMF, μ, PMF.pure_apply, Nat.choose]
      · have hk : j + 1 ≠ 2 := by omega
        simp [weightsOfPMF, μ, PMF.pure_apply, hj, hk]
  obtain ⟨hcrit, _, hface⟩ := weightsOfPMF_spec μ hc
  rw [← hq]
  refine ⟨hcrit, ?_⟩
  rw [hface, show μ.toMeasure = Measure.dirac 1 from PMF.toMeasure_pure 1,
    lintegral_dirac 1 (fun j : ℕ => (j : ℝ≥0∞) ^ 2)]
  norm_num

/-- For every dilute index, some weights satisfy the non-generic criticality hypothesis
of Corollary 4. -/
theorem exists_nonGenericCritical (α : ℝ) (hα : 3 / 2 < α) (hα' : α < 2) :
    ∃ q : ℕ → ℝ≥0, IsNonGenericCritical q α := by
  have ha : 1 < α := by linarith
  obtain ⟨μ, B, hB⟩ := exists_stableDomain ⟨ha, hα'.le⟩
  obtain ⟨q, hq, _, hface⟩ := exists_criticalWeight_of_criticalPMF μ hB.critical
  refine ⟨q, hq, ha, hα', ?_⟩
  have hmap : (faceDegreeLaw q).map (fun j : ℕ => (j : ℝ) -
        ∫ i, (i : ℝ) ∂(faceDegreeLaw q)) = (realOffspringStepLaw μ : Measure ℝ) := by
    rw [hface, Scalar.offspring_integral_eq_one hB.critical]
    change _ = (stepLaw μ).map (fun z : ℤ => (z : ℝ))
    rw [stepLaw, Measure.map_map (by fun_prop) (measurable_of_countable _)]
    simp [Function.comp_def]
  have hp : IsProbabilityMeasure ((faceDegreeLaw q).map (fun j : ℕ => (j : ℝ) -
      ∫ i, (i : ℝ) ∂(faceDegreeLaw q))) := by
    rw [hmap]
    infer_instance
  refine ⟨hp, B, ?_⟩
  have hlaw : (⟨_, hp⟩ : ProbabilityMeasure ℝ) = realOffspringStepLaw μ :=
    Subtype.ext hmap
  rw [hlaw]
  exact hB.isRealStableAttracted

private noncomputable def halfParameter : Set.Icc (0 : ℝ) 1 :=
  ⟨1 / 2, by constructor <;> norm_num⟩

private theorem halfParameter_ne_zero : halfParameter ≠ 0 := by
  intro h
  have hh := congrArg Subtype.val h
  norm_num [halfParameter] at hh

private noncomputable def geometricHalf : PMF ℕ := (geometricMeasure halfParameter).toPMF

private theorem geometricHalf_apply (j : ℕ) :
    geometricHalf j = (1 / 2 : ℝ≥0∞) ^ (j + 1) := by
  rw [geometricHalf, Measure.toPMF_apply, geometricMeasure_singleton halfParameter_ne_zero]
  change ENNReal.ofReal ((1 - (1 / 2 : ℝ)) ^ j * (1 / 2)) = _
  rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_pow (by norm_num), pow_succ, ENNReal.ofReal_div_of_pos (by norm_num),
    ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

private theorem geometricHalf_moments :
    HasSum (fun j : ℕ => j * (1 / 2 : ℝ) ^ j * (1 / 2)) 1 ∧
    HasSum (fun j : ℕ => (j : ℝ) ^ 2 * (1 / 2 : ℝ) ^ j * (1 / 2)) 3 := by
  have hnorm : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  constructor
  · convert (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_right (1 / 2 : ℝ) using 1
    norm_num
  · convert (hasSum_sq_mul_geometric_of_norm_lt_one hnorm).mul_right (1 / 2 : ℝ) using 1
    norm_num

private theorem coe_nnreal_half : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 1 / 2 := by
  rw [ENNReal.coe_div (by norm_num), ENNReal.coe_one, ENNReal.coe_ofNat]

/-- The geometric offspring law of parameter one half has variance two and satisfies the
offspring and Gaussian norming hypotheses of Theorems 2 and 3. -/
theorem geometricHalf_witness :
    ∃ μ : PMF ℕ, (∀ j : ℕ, μ j = (1 / 2 : ℝ≥0∞) ^ (j + 1)) ∧
      OffspringAssumptions μ ∧ IsCritical μ ∧ GaussianNorming μ (fun n => Real.sqrt n) := by
  have hnorm : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hne : geometricHalf 1 ≠ 1 := by
    rw [geometricHalf_apply, ← coe_nnreal_half, ← ENNReal.coe_pow, ← ENNReal.coe_one,
      ENNReal.coe_ne_coe]
    norm_num
  have hcrit : IsCritical geometricHalf := by
    have h := geometricHalf_moments.1
    have hh := ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) h.summable
    rw [h.tsum_eq, ENNReal.ofReal_one] at hh
    rw [IsCritical, hh]
    congr 1
    funext j
    rw [geometricHalf, Measure.toPMF_apply, geometricMeasure_singleton halfParameter_ne_zero]
    change (j : ℝ≥0∞) * ENNReal.ofReal ((1 - (1 / 2 : ℝ)) ^ j * (1 / 2)) = _
    rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, mul_assoc,
      ENNReal.ofReal_mul (Nat.cast_nonneg j), ENNReal.ofReal_natCast]
  have hmeasure : geometricHalf.toMeasure = geometricMeasure halfParameter :=
    Measure.toPMF_toMeasure (geometricMeasure halfParameter)
  have hfinite : MemLp (fun j : ℕ => (j : ℝ)) 2 geometricHalf.toMeasure := by
    rw [hmeasure, memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable,
      integrable_geometricMeasure_iff halfParameter_ne_zero]
    convert geometricHalf_moments.2.summable using 1
    funext j
    change (1 - (1 / 2 : ℝ)) ^ j * (1 / 2) * ‖(j : ℝ) ^ 2‖ = _
    rw [Real.norm_of_nonneg (sq_nonneg _), show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num]
    ring
  have hvariance : ∫ z : ℤ, (z : ℝ) ^ 2 ∂stepLaw geometricHalf = 2 := by
    rw [stepLaw, integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable, hmeasure,
      integral_geometricMeasure halfParameter_ne_zero]
    have hzero : HasSum (fun j : ℕ => (1 / 2 : ℝ) ^ j * (1 / 2)) 1 := by
      convert (hasSum_geometric_of_norm_lt_one hnorm).mul_right (1 / 2 : ℝ) using 1
      norm_num
    have hcenter := (geometricHalf_moments.2.sub
      (geometricHalf_moments.1.mul_left (2 : ℝ))).add hzero
    convert hcenter.tsum_eq using 1
    · congr 1
      funext j
      simp only [smul_eq_mul, Int.cast_sub, Int.cast_natCast, Int.cast_one]
      change (1 - (1 / 2 : ℝ)) ^ j * (1 / 2) * ((j : ℝ) - 1) ^ 2 = _
      rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num]
      ring
    · norm_num
  refine ⟨geometricHalf, geometricHalf_apply, ⟨?_, ?_, ?_⟩, hcrit, ?_⟩
  · norm_num [geometricHalf_apply]
  · rw [geometricHalf_apply, geometricHalf_apply, ← coe_nnreal_half,
      ← ENNReal.coe_pow, ← ENNReal.coe_pow, ← ENNReal.coe_add, ← ENNReal.coe_one,
      ENNReal.coe_lt_coe]
    norm_num
  · rw [Attraction.Aperiodic, ← Int.zmultiples_one, AddSubgroup.zmultiples_eq_closure]
    apply le_antisymm (by simp) (AddSubgroup.closure_mono _)
    intro z hz
    have hz' : z = 1 := Set.mem_singleton_iff.mp hz
    subst z
    exact ⟨1, by norm_num [geometricHalf_apply], by norm_num⟩
  · simpa [hvariance, Real.sqrt_ne_zero'.2 (by norm_num : (0 : ℝ) < 2)] using
      (Scalar.stableDomain_of_finiteVariance hcrit hne hfinite).isRealStableAttracted

end PlanarMapBoundaryLooptrees
