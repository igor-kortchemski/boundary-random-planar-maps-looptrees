module

public import PlanarMapBoundaryLooptrees.Proofs.Corollary4.MomentTransform
import BGW.Analysis.RegularVariation.Bridges
import BGW.Analysis.RegularVariation.KaramataTransforms
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The dilute asymptotic for the auxiliary offspring moment transform in Corollary 4. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set BGW.Analysis.RegularVariation
open scoped NNReal Topology

namespace PlanarMapBoundaryLooptrees.Corollary4.R4g

open R4d R4e R4f

/-- R4g. A monotone regularly varying function admits a dyadic upper bound at factors
at least one, for any strictly larger positive exponent. -/
theorem dyadic_ratio_bound {V : ℝ → ℝ} {δ s : ℝ} (hV : IsRegVaryAtTop V δ)
    (hmono : Monotone V) (hpos : ∀ᶠ x in atTop, 0 < V x) (hδs : δ < s) (hs : 0 < s) :
    ∀ᶠ x in atTop, ∀ y : ℝ, 1 ≤ y → V (x * y) / V x ≤ (2 : ℝ) ^ s * y ^ s := by
  have hpow : (2 : ℝ) ^ δ < (2 : ℝ) ^ s :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hδs
  have hd : ∀ᶠ x in atTop, V (2 * x) ≤ (2 : ℝ) ^ s * V x := by
    filter_upwards [hpos, (hV 2 (by norm_num)).eventually (gt_mem_nhds hpow)] with x hx hd
    exact (div_lt_iff₀ hx).mp hd |>.le
  obtain ⟨X, hX⟩ := eventually_atTop.mp hd
  filter_upwards [eventually_ge_atTop X, eventually_gt_atTop (0 : ℝ), hpos]
    with x hxX hx hxV y hy
  have hiter : ∀ n : ℕ, V ((2 : ℝ) ^ n * x) ≤ ((2 : ℝ) ^ n) ^ s * V x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have hbase : X ≤ (2 : ℝ) ^ n * x := by
        exact hxX.trans (le_mul_of_one_le_left hx.le hn)
      simp only [pow_succ', mul_assoc]
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      rw [mul_assoc ((2 : ℝ) ^ s)]
      exact (hX _ hbase).trans (mul_le_mul_of_nonneg_left ih
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) s))
  have hex : ∃ n : ℕ, y < (2 : ℝ) ^ n :=
    ((tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℝ)) (by norm_num)).eventually_gt_atTop y).exists
  have hm : Nat.find hex ≠ 0 := by
    intro hzero
    have hh := Nat.find_spec hex
    rw [hzero, pow_zero] at hh
    exact hh.not_ge hy
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm
  have hlo : (2 : ℝ) ^ n ≤ y :=
    le_of_not_gt (Nat.find_min hex (by omega : n < Nat.find hex))
  have hhi : y ≤ (2 : ℝ) ^ (n + 1) := by
    have hh := Nat.find_spec hex
    rw [hn] at hh
    exact hh.le
  apply (div_le_iff₀ hxV).mpr
  calc
    V (x * y) ≤ V ((2 : ℝ) ^ (n + 1) * x) := hmono (by
      rw [mul_comm x]
      exact mul_le_mul_of_nonneg_right hhi hx.le)
    _ ≤ ((2 : ℝ) ^ (n + 1)) ^ s * V x := hiter _
    _ = (2 : ℝ) ^ s * (((2 : ℝ) ^ n) ^ s * V x) := by
      rw [pow_succ', Real.mul_rpow (by norm_num) (by positivity), mul_assoc]
    _ ≤ (2 : ℝ) ^ s * (y ^ s * V x) := by
      gcongr
    _ = (2 : ℝ) ^ s * y ^ s * V x := by rw [mul_assoc]

private theorem ratio_bound_all {V : ℝ → ℝ} {δ s : ℝ} (hV : IsRegVaryAtTop V δ)
    (hmono : Monotone V) (hpos : ∀ᶠ x in atTop, 0 < V x) (hδs : δ < s) (hs : 0 < s) :
    ∀ᶠ x in atTop, ∀ y : ℝ, 0 < y → V (x * y) / V x ≤ (2 : ℝ) ^ s * (1 + y) ^ s := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), hpos, dyadic_ratio_bound hV hmono hpos hδs hs]
    with x hx hxV hbound y hy
  by_cases hy1 : 1 ≤ y
  · exact (hbound y hy1).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hy.le (by linarith) hs.le) (by positivity))
  · calc
      _ ≤ 1 := by
        rw [div_le_one hxV]
        exact hmono (mul_le_of_le_one_right hx.le (le_of_not_ge hy1))
      _ ≤ _ := one_le_mul_of_one_le_of_one_le
        (Real.one_le_rpow (by norm_num) hs.le) (Real.one_le_rpow (by linarith) hs.le)

/-- The positive finite integral in the dilute asymptotic. -/
def kernelConstant (δ : ℝ) : ℝ := ∫ y in Ioi (0 : ℝ), y ^ δ / (1 + y) ^ 2

/-- R4g. The limiting power kernel is integrable on the positive half line. -/
theorem integrable_kernelConstant {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    IntegrableOn (fun y : ℝ => y ^ δ / (1 + y) ^ 2) (Ioi 0) := by
  have hi : IntegrableOn (fun y : ℝ => (1 + y) ^ (δ - 2)) (Ioi 0) := by
    apply (integrableOn_congr_fun (fun y _ => ?_) measurableSet_Ioi).mp
      (integrableOn_add_rpow_Ioi_of_lt (a := δ - 2) (m := 1) (c := 0) (by linarith) (by norm_num))
    rw [add_comm y 1]
  have hm : Measurable (fun y : ℝ => y ^ δ / (1 + y) ^ 2) := by
    fun_prop
  apply Integrable.mono' hi hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
  have hy1 : 0 < 1 + y := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_sub hy1, Real.rpow_two]
  exact div_le_div_of_nonneg_right (Real.rpow_le_rpow hy.le (by linarith) hδ.le) (sq_nonneg _)

/-- R4g. The integral of the limiting normalized kernel is strictly positive. -/
theorem kernelConstant_pos {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) : 0 < kernelConstant δ := by
  have hp (y : ℝ) (hy : 0 < y) : 0 < y ^ δ / (1 + y) ^ 2 := by positivity
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun y hy => (hp y hy).le)
    (integrable_kernelConstant hδ hδ1)).mpr
  have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun y : ℝ => y ^ δ / (1 + y) ^ 2) :=
    fun y hy => (hp y hy).ne'
  rw [inter_eq_right.mpr hsub, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-- R4g. The rescaled integrals converge to the integral of the limit power kernel. -/
theorem normalized_integral_tendsto {V : ℝ → ℝ} {δ : ℝ} (hV : IsRegVaryAtTop V δ)
    (hmono : Monotone V) (hnn : ∀ x, 0 ≤ V x) (hδ : 0 < δ) (hδ1 : δ < 1) :
    Tendsto (fun x => ∫ y in Ioi (0 : ℝ), (V (x * y) / V x) / (1 + y) ^ 2)
      atTop (𝓝 (kernelConstant δ)) := by
  let s : ℝ := (δ + 1) / 2
  have hδs : δ < s := by dsimp [s]; linarith
  have hs : 0 < s := hδ.trans hδs
  have hs1 : s < 1 := by dsimp [s]; linarith
  have hpos := eventually_pos_of_regVary hV hnn
  apply tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
    (fun y => (2 : ℝ) ^ s * (1 + y) ^ (s - 2))
  · exact Eventually.of_forall fun x =>
      (((hmono.measurable.comp (measurable_const.mul measurable_id)).div_const (V x)).div
        (by fun_prop)).aestronglyMeasurable
  · filter_upwards [ratio_bound_all hV hmono hpos hδs hs, hpos] with x hx hxV
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    have hy1 : 0 < 1 + y := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (div_nonneg (hnn _) hxV.le) (sq_nonneg _)),
      Real.rpow_sub hy1, Real.rpow_two, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hx y hy) (sq_nonneg _)
  · have hi := integrableOn_add_rpow_Ioi_of_lt (a := s - 2) (m := 1) (c := 0)
      (by linarith) (by norm_num)
    exact (integrableOn_congr_fun (fun y _ => by rw [add_comm y 1]) measurableSet_Ioi).mp
      (hi.const_mul ((2 : ℝ) ^ s))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    simpa only [mul_comm y] using (hV y hy).div_const ((1 + y) ^ 2)

variable {q : ℕ → ℝ≥0}

/-- R4g. The ratio of `M_k` to `V(k)/k` converges to the positive kernel integral. -/
theorem momentTransform_div_tendsto {α : ℝ} (hq : IsNonGenericCritical q α) :
    Tendsto (fun k => momentTransform hq.1.1 k / (truncatedFactorialMoment hq.1.1 k / k))
      atTop (𝓝 (kernelConstant (2 - α))) := by
  have hV := truncatedFactorialMoment_isRegVaryAtTop hq
  have hnn := truncatedFactorialMoment_nonneg hq.1.1
  apply (normalized_integral_tendsto hV (truncatedFactorialMoment_monotone _) hnn
    (by linarith [hq.2.2.1]) (by linarith [hq.2.1])).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_pos_of_regVary hV hnn] with k hk hpos
  rw [momentTransform_eq_rescaled_integral _ hk hpos, mul_comm, mul_div_cancel_right₀ _
    (div_ne_zero hpos.ne' hk.ne')]

/-- R4g. The auxiliary offspring moment transform has real regular variation of index
`1 - α`. -/
theorem momentTransform_isRegVaryAtTop {α : ℝ} (hq : IsNonGenericCritical q α) :
    IsRegVaryAtTop (momentTransform hq.1.1) (1 - α) := by
  have hV := truncatedFactorialMoment_isRegVaryAtTop hq
  have hb : KaramataTransforms.RegularlyVarying
      (fun x => truncatedFactorialMoment hq.1.1 x / x) (1 - α) := by
    refine ⟨?_, ?_⟩
    · filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_pos_of_regVary hV
        (truncatedFactorialMoment_nonneg _)] with x hx hVx
      exact div_pos hVx hx
    · have h := isRegVaryAtTop_rpow_mul (b := -1) hV
      rw [show -1 + (2 - α) = 1 - α by ring] at h
      intro c hc
      simpa only [Real.rpow_neg_one, div_eq_mul_inv, mul_comm] using h c hc
  exact (hb.of_ratio (kernelConstant_pos (by linarith [hq.2.2.1]) (by linarith [hq.2.1]))
    (momentTransform_div_tendsto hq)).2

/-- R4g. The auxiliary offspring moment transform sampled at integer indices is regularly
varying with index `1 - α`. -/
theorem momentTransform_regularlyVaryingSeq {α : ℝ} (hq : IsNonGenericCritical q α) :
    RegularlyVaryingSeq (1 - α) (fun k : ℕ => momentTransform hq.1.1 k) := by
  have hV := truncatedFactorialMoment_isRegVaryAtTop hq
  obtain ⟨x, hx⟩ := (eventually_pos_of_regVary hV (truncatedFactorialMoment_nonneg _)).exists
  obtain ⟨j, -, hj⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun j _ => factorialMass_nonneg hq.1.1 j)).mp hx
  refine (momentTransform_isRegVaryAtTop hq).regularlyVaryingSeq ?_
    (Or.inr (momentTransform_antitoneOn _))
  intro k hk
  exact (summable_momentTransform hq.1.1 hk).tsum_pos
    (fun j => div_nonneg (factorialMass_nonneg _ j) (by positivity)) j (div_pos hj (by positivity))

end PlanarMapBoundaryLooptrees.Corollary4.R4g
