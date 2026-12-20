module

public import PlanarMapBoundaryLooptrees.Defs.NegativeDrift
import BGW.Probability.RandomWalk.NegativeDriftPathAux

/-!
# Regularly varying tails of real increments
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open BGW.Analysis.RegularVariation
open scoped ENNReal Topology

namespace PlanarMapBoundaryLooptrees.RealWalk

/-- A closed right tail is decreasing in its threshold. -/
theorem antitone_stepRightTail (ν : ProbabilityMeasure ℝ) : Antitone (stepRightTail ν) :=
  fun _ _ h => measureReal_mono (Ici_subset_Ici.mpr h)

/-- The closed right tail of the step law is measurable. -/
theorem measurable_stepRightTail (ν : ProbabilityMeasure ℝ) :
    Measurable (stepRightTail ν) := (antitone_stepRightTail ν).measurable

/-- A regularly varying probability tail has positive mass at every finite threshold. -/
theorem stepRightTail_pos {ν : ProbabilityMeasure ℝ} {β : ℝ}
    (hreg : IsRegVaryAtTop (stepRightTail ν) (-β)) (x : ℝ) : 0 < stepRightTail ν x := by
  have ht : Tendsto (fun y : ℝ => stepRightTail ν (1 * y) / stepRightTail ν y)
      atTop (𝓝 1) := by simpa using hreg 1 one_pos
  obtain ⟨y, hy, hne⟩ :=
    ((eventually_ge_atTop x).and (ht.eventually_ne one_ne_zero)).exists
  exact (ENNReal.toReal_nonneg.lt_of_ne' fun hz => hne (by change stepRightTail ν y = 0 at hz; simp only [one_mul, hz, zero_div])).trans_le
    (antitone_stepRightTail ν hy)

/-- Non-null right-tail conditioning at any real threshold. -/
theorem measure_Ici_ne_zero {ν : ProbabilityMeasure ℝ} {β : ℝ}
    (hreg : IsRegVaryAtTop (stepRightTail ν) (-β)) (x : ℝ) :
    (ν : Measure ℝ) (Ici x) ≠ 0 :=
  (ENNReal.toReal_ne_zero.mp (stepRightTail_pos hreg x).ne').1

/-- The factor left by removing the power from the right tail is slowly varying. -/
theorem slowlyVarying_stepRightTail {ν : ProbabilityMeasure ℝ} {β : ℝ}
    (hreg : IsRegVaryAtTop (stepRightTail ν) (-β)) :
    SlowlyVarying (fun x => x ^ β * stepRightTail ν x) := by
  intro c hc
  have h := (hreg c hc).const_mul (c ^ β)
  rw [← Real.rpow_add hc, add_neg_cancel, Real.rpow_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.mul_rpow hc.le hx.le]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hx β), (stepRightTail_pos hreg x).ne']

/-- A power strictly below the tail exponent times the tail tends to zero. -/
theorem tendsto_rpow_mul_stepRightTail_zero {ν : ProbabilityMeasure ℝ} {β q : ℝ}
    (hreg : IsRegVaryAtTop (stepRightTail ν) (-β)) (hq : q < β) :
    Tendsto (fun x => x ^ q * stepRightTail ν x) atTop (𝓝 0) := by
  have h := SlowVariation.slow_rpow_neg_mul_tendsto_zero
    ((measurable_id.pow_const β).mul (measurable_stepRightTail ν))
    (fun x hx => mul_nonneg (Real.rpow_nonneg hx.le β) ENNReal.toReal_nonneg)
    (slowlyVarying_stepRightTail hreg) (sub_pos.mpr hq)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  change x ^ (-(β - q)) * (x ^ β * stepRightTail ν x) = _
  rw [← mul_assoc, ← Real.rpow_add hx, neg_sub, sub_add_cancel]

/-- A power strictly above the tail exponent times the tail diverges. -/
theorem tendsto_rpow_mul_stepRightTail_atTop {ν : ProbabilityMeasure ℝ} {β q : ℝ}
    (hreg : IsRegVaryAtTop (stepRightTail ν) (-β)) (hq : β < q) :
    Tendsto (fun x => x ^ q * stepRightTail ν x) atTop atTop := by
  have h := SlowVariation.slow_rpow_mul_tendsto_atTop
    ((measurable_id.pow_const β).mul (measurable_stepRightTail ν))
    (fun x hx => mul_nonneg (Real.rpow_nonneg hx.le β) ENNReal.toReal_nonneg)
    (slowlyVarying_stepRightTail hreg) (sub_pos.mpr hq)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  change x ^ (q - β) * (x ^ β * stepRightTail ν x) = _
  rw [← mul_assoc, ← Real.rpow_add hx, sub_add_cancel]

/-- An integrable regularly varying tail with exponent above one is sublinear at scale n. -/
theorem tendsto_natCast_mul_stepRightTail {ν : ProbabilityMeasure ℝ} {β c : ℝ}
    (hreg : IsRegVaryAtTop (stepRightTail ν) (-β)) (hβ : 1 < β) (hc : 0 < c) :
    Tendsto (fun n : ℕ => (n : ℝ) * stepRightTail ν (c * n)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_stepRightTail_zero hreg hβ).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  simpa only [Function.comp_def, Real.rpow_one, zero_div, mul_assoc,
    mul_div_cancel_left₀ _ hc.ne'] using h.div_const c

/-- Under right-tail conditioning, a higher closed threshold has mass equal to the tail ratio. -/
theorem cond_Ici_real_Ici (ν : ProbabilityMeasure ℝ) {x y : ℝ} (hxy : x ≤ y) :
    ((ν : Measure ℝ)[| Ici x]).real (Ici y) = stepRightTail ν y / stepRightTail ν x := by
  rw [measureReal_def, cond_apply' measurableSet_Ici, inter_eq_right.mpr (Ici_subset_Ici.mpr hxy),
    ENNReal.toReal_mul, ENNReal.toReal_inv, stepRightTail, stepRightTail, measureReal_def,
    measureReal_def, div_eq_inv_mul]

end PlanarMapBoundaryLooptrees.RealWalk
