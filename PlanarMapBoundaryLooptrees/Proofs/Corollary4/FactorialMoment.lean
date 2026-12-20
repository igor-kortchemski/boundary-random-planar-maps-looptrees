module

public import PlanarMapBoundaryLooptrees.Proofs.Corollary4.OffspringTail
public import BGW.StableTrees.Attraction.MonotoneDensity
import BGW.Analysis.RegularVariation.KaramataTransforms
import BGW.Analysis.RegularVariation.SlowVariation
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Regular variation of the truncated factorial second moment in Corollary 4. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set BGW.Analysis.RegularVariation
open BGW.StableTrees.Attraction
open scoped ENNReal NNReal Topology

namespace PlanarMapBoundaryLooptrees.Corollary4.R4e

open Maps.Analytic R4d

variable {q : ℕ → ℝ≥0}

/-- The auxiliary mass at degree `j`, weighted by its second factorial power. -/
def factorialMass (hq : IsAdmissible q) (j : ℕ) : ℝ :=
  (j : ℝ) * ((j : ℝ) - 1) * (auxiliaryOffspring hq j).toReal

/-- The factorial masses are nonnegative. -/
theorem factorialMass_nonneg (hq : IsAdmissible q) (j : ℕ) : 0 ≤ factorialMass hq j := by
  cases j with
  | zero => simp [factorialMass]
  | succ j =>
    unfold factorialMass
    simp only [Nat.cast_succ, add_sub_cancel_right]
    positivity

/-- The truncated factorial second moment `V(x)` used in Corollary 4. -/
def truncatedFactorialMoment (hq : IsAdmissible q) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (⌊x⌋₊ + 1), factorialMass hq j

/-- The truncated factorial second moment is nonnegative. -/
theorem truncatedFactorialMoment_nonneg (hq : IsAdmissible q) (x : ℝ) :
    0 ≤ truncatedFactorialMoment hq x :=
  Finset.sum_nonneg fun j _ => factorialMass_nonneg hq j

/-- The truncated factorial second moment is nondecreasing. -/
theorem truncatedFactorialMoment_monotone (hq : IsAdmissible q) :
    Monotone (truncatedFactorialMoment hq) := by
  intro x y hxy
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.range_subset_range.mpr (Nat.succ_le_succ (Nat.floor_mono hxy))
  · exact fun _ _ _ => factorialMass_nonneg hq _

/-- The auxiliary first-moment series is summable. -/
theorem summable_auxiliaryFirstMoment (hq : IsAdmissible q) :
    Summable (fun j : ℕ => (j : ℝ) * (auxiliaryOffspring hq j).toReal) := by
  have ht : auxiliaryMean hq ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (auxiliaryMean_le_one hq)
  simpa only [auxiliaryMean, ENNReal.toReal_mul, ENNReal.toReal_natCast] using
    (ENNReal.summable_toReal ht)

private def truncatedFirstMoment (hq : IsAdmissible q) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (⌊x⌋₊ + 1), (j : ℝ) * (auxiliaryOffspring hq j).toReal

private theorem truncatedFirstMoment_le (hq : IsAdmissible q) (x : ℝ) :
    truncatedFirstMoment hq x ≤ ∑' j : ℕ, (j : ℝ) * (auxiliaryOffspring hq j).toReal :=
  (summable_auxiliaryFirstMoment hq).sum_le_tsum _ (fun j _ => by positivity)

private theorem truncSecondMoment_eq (hq : IsAdmissible q) {x : ℝ} (hx : 0 ≤ x) :
    truncSecondMoment (auxiliaryIntegerLaw hq) x =
      truncatedFactorialMoment hq x + truncatedFirstMoment hq x := by
  let s : Finset ℕ := Finset.range (⌊x⌋₊ + 1)
  have hpre : (fun j : ℕ => (j : ℤ)) ⁻¹' {z : ℤ | |(z : ℝ)| ≤ x} = (s : Set ℕ) := by
    ext j
    simp only [s, mem_preimage, mem_ofPred_eq, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j),
      Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
    exact (Nat.le_floor_iff hx).symm
  rw [truncSecondMoment, ← integral_indicator (MeasurableSet.of_discrete),
    auxiliaryIntegerLaw, integral_map (by fun_prop) (by fun_prop)]
  simp only [← indicator_comp_right, Function.comp_def, Int.cast_natCast]
  rw [hpre, integral_indicator (MeasurableSet.of_discrete),
    setIntegral_finset s IntegrableOn.finset]
  rw [truncatedFactorialMoment, truncatedFirstMoment, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    smul_eq_mul, factorialMass]
  ring

/-- Multiplication by a real power adds its exponent to the index of regular variation. -/
theorem isRegVaryAtTop_rpow_mul {U : ℝ → ℝ} {ρ b : ℝ} (hU : IsRegVaryAtTop U ρ) :
    IsRegVaryAtTop (fun x => x ^ b * U x) (b + ρ) := by
  intro c hc
  have ht := (hU c hc).const_mul (c ^ b)
  rw [← Real.rpow_add hc] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.mul_rpow hc.le hx.le]
  field_simp [Real.rpow_ne_zero _ hx.ne']

/-- R4e. The truncated factorial second moment divided by the squared threshold times the
strict offspring tail tends to `α / (2 - α)`. -/
theorem truncatedFactorialMoment_div_tendsto {α : ℝ} (hq : IsNonGenericCritical q α) :
    Tendsto (fun x => truncatedFactorialMoment hq.1.1 x /
      (x ^ 2 * strictTail (auxiliaryIntegerLaw hq.1.1) x)) atTop (𝓝 (α / (2 - α))) := by
  let ν := auxiliaryIntegerLaw hq.1.1
  let := auxiliaryIntegerLaw_isProbability hq.1.1
  have htail : IsRegVaryAtTop (strictTail ν) (-α) := auxiliaryTail_isRegVaryAtTop hq
  have hs := MonotoneDensity.truncSecondMoment_div_tendsto ν (natCast_measure_lt_neg_one _)
    hq.2.1 hq.2.2.1 htail
  let L : ℝ → ℝ := fun x => x ^ α * strictTail ν x
  have hL : SlowlyVarying L := by
    have h := isRegVaryAtTop_rpow_mul (b := α) htail
    rw [add_neg_cancel] at h
    intro c hc
    simpa only [L, Real.rpow_zero] using h c hc
  have hLt := SlowVariation.slow_rpow_mul_tendsto_atTop
    (show Measurable L from (by fun_prop : Measurable fun x : ℝ => x ^ α).mul
      (strictTail_antitone ν).measurable)
    (fun x hx => mul_nonneg (Real.rpow_nonneg hx.le _) measureReal_nonneg)
    hL (sub_pos.mpr hq.2.2.1)
  have hden : Tendsto (fun x => x ^ 2 * strictTail ν x) atTop atTop := by
    refine hLt.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp [L]
    rw [← mul_assoc, ← Real.rpow_add hx, sub_add_cancel, Real.rpow_two]
  have hfirst : Tendsto (fun x => truncatedFirstMoment hq.1.1 x /
      (x ^ 2 * strictTail ν x)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop hden)
    · exact Eventually.of_forall fun x => div_nonneg
        (Finset.sum_nonneg fun j _ => by positivity) (mul_nonneg (sq_nonneg _) measureReal_nonneg)
    · exact Eventually.of_forall fun x => div_le_div_of_nonneg_right
        (truncatedFirstMoment_le hq.1.1 x) (mul_nonneg (sq_nonneg _) measureReal_nonneg)
  have ht := hs.sub hfirst
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [truncSecondMoment_eq _ hx]
  simp only [strictTail, ν, add_div, add_sub_cancel_right]

/-- R4e. The truncated factorial second moment has index `2 - α`. -/
theorem truncatedFactorialMoment_isRegVaryAtTop {α : ℝ} (hq : IsNonGenericCritical q α) :
    IsRegVaryAtTop (truncatedFactorialMoment hq.1.1) (2 - α) := by
  have htail := auxiliaryTail_isRegVaryAtTop hq
  have hbase : KaramataTransforms.RegularlyVarying
      (fun x => x ^ 2 * strictTail (auxiliaryIntegerLaw hq.1.1) x) (2 - α) := by
    refine ⟨?_, ?_⟩
    · filter_upwards [eventually_gt_atTop (0 : ℝ),
        eventually_pos_of_regVary htail (fun _ => measureReal_nonneg)] with x hx ht
      positivity
    · have h := isRegVaryAtTop_rpow_mul (b := 2) htail
      rw [← sub_eq_add_neg] at h
      intro c hc
      simpa only [Real.rpow_two] using h c hc
  exact (hbase.of_ratio (div_pos (by linarith [hq.2.1]) (sub_pos.mpr hq.2.2.1))
    (truncatedFactorialMoment_div_tendsto hq)).2

end PlanarMapBoundaryLooptrees.Corollary4.R4e
