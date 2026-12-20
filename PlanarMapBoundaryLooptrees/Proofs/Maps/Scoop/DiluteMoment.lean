module

public import PlanarMapBoundaryLooptrees.Proofs.Maps.Scoop.DiluteFaceLaw
public import PlanarMapBoundaryLooptrees.Proofs.Maps.Scoop.GeneratingFunctionMoments
import BGW.StableTrees.Attraction.MonotoneDensity
import BGW.StableTrees.Attraction.QuantileInversion
import BGW.Analysis.RegularVariation.SlowVariation

/-! Regular variation of the truncated factorial second moment in the dilute regime. -/

@[expose] public section

noncomputable section

open BGW BGW.LocallyFinite BGW.StableTrees.Attraction BGW.Analysis.RegularVariation
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace PlanarMapBoundaryLooptrees.Maps.Scoop

open Analytic

variable {q : ℕ → ℝ≥0}

/-- The auxiliary factorial second-moment mass at a degree. -/
def auxiliaryFactorialAtom (hq : IsAdmissible q) (j : ℕ) : ℝ :=
  (j : ℝ) * ((j : ℝ) - 1) * (auxiliaryOffspring hq j).toReal

/-- The nonnegative factorial mass at each degree. -/
theorem auxiliaryFactorialAtom_nonneg (hq : IsAdmissible q) (j : ℕ) :
    0 ≤ auxiliaryFactorialAtom hq j := by
  cases j with
  | zero => simp [auxiliaryFactorialAtom]
  | succ j =>
    simp only [auxiliaryFactorialAtom, Nat.cast_succ, add_sub_cancel_right]
    positivity

/-- The truncated factorial second moment of the auxiliary offspring distribution. -/
def auxiliaryFactorialTruncation (hq : IsAdmissible q) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (⌊x⌋₊ + 1), auxiliaryFactorialAtom hq j

/-- The auxiliary factorial truncation is monotone. -/
theorem monotone_auxiliaryFactorialTruncation (hq : IsAdmissible q) :
    Monotone (auxiliaryFactorialTruncation hq) := fun _ _ hxy =>
  Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.mpr (Nat.add_le_add_right (Nat.floor_mono hxy) 1))
    (fun j _ _ => auxiliaryFactorialAtom_nonneg hq j)

private theorem auxiliary_truncSecondMoment_eq (hq : IsAdmissible q) {x : ℝ} (hx : 0 ≤ x) :
    truncSecondMoment (auxiliaryIntegerLaw hq) x =
      ∑ j ∈ Finset.range (⌊x⌋₊ + 1), (j : ℝ) ^ 2 * (auxiliaryOffspring hq j).toReal := by
  let f : ℕ → ℝ := fun j => if (j : ℝ) ≤ x then (j : ℝ) ^ 2 else 0
  have hb (j : ℕ) : ‖f j‖ ≤ x ^ 2 := by
    by_cases hj : (j : ℝ) ≤ x
    · simp [f, hj, sq_le_sq₀ (Nat.cast_nonneg _) hx]
    · simp [f, hj, sq_nonneg x]
  have hi : Integrable f (auxiliaryOffspring hq).toMeasure :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable _ (Eventually.of_forall hb)
  rw [truncSecondMoment, ← integral_indicator MeasurableSet.of_discrete, auxiliaryIntegerLaw,
    integral_map (measurable_of_countable _).aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  have he (j : ℕ) : ({z : ℤ | |(z : ℝ)| ≤ x}).indicator (fun z : ℤ => (z : ℝ) ^ 2) (j : ℤ) = f j := by
    simp [f, Set.indicator, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j)]
  simp_rw [he]
  rw [integral_countable hi, tsum_eq_sum (s := Finset.range (⌊x⌋₊ + 1))]
  · apply Finset.sum_congr rfl
    intro j hj
    have hj' : (j : ℝ) ≤ x := (Nat.le_floor_iff hx).mp (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    simp [f, hj', measureReal_def, PMF.toMeasure_apply_singleton, smul_eq_mul, mul_comm]
  · intro j hj
    have hn : ¬ (j : ℝ) ≤ x := fun h =>
      hj (Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_floor_iff hx).mpr h)))
    simp [f, hn]

private theorem truncSecondMoment_sub_factorialTruncation_bounds (hq : IsAdmissible q)
    {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ truncSecondMoment (auxiliaryIntegerLaw hq) x - auxiliaryFactorialTruncation hq x ∧
      truncSecondMoment (auxiliaryIntegerLaw hq) x - auxiliaryFactorialTruncation hq x ≤ 1 := by
  rw [auxiliary_truncSecondMoment_eq hq hx, auxiliaryFactorialTruncation, ← Finset.sum_sub_distrib]
  have he (j : ℕ) : (j : ℝ) ^ 2 * (auxiliaryOffspring hq j).toReal -
      auxiliaryFactorialAtom hq j = (auxiliaryOffspring hq j).toReal * j := by
    unfold auxiliaryFactorialAtom
    ring
  simp_rw [he]
  refine ⟨Finset.sum_nonneg (fun _ _ => by positivity), ?_⟩
  have hmean : offspringMean (auxiliaryOffspring hq).toMeasure = auxiliaryMean hq :=
    offspringMean_toMeasure _
  have hm := auxiliaryMean_le_one hq
  have hh := hasSum_real_offspringMean (auxiliaryOffspring hq)
    (ne_top_of_le_ne_top ENNReal.one_ne_top (hmean ▸ hm))
  exact (hh.summable.sum_le_tsum _ (fun _ _ => by positivity)).trans (by
    rw [hh.tsum_eq, hmean, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top hm)

private theorem sq_mul_auxiliary_tail_tendsto_atTop {α : ℝ} (hq : IsNonGenericCritical q α) :
    Tendsto (fun x : ℝ => x ^ 2 *
      (auxiliaryIntegerLaw hq.1.1).real {z : ℤ | x < (z : ℝ)}) atTop atTop := by
  let := auxiliaryIntegerLaw_probability hq.1.1
  let T (x : ℝ) := (auxiliaryIntegerLaw hq.1.1).real {z : ℤ | x < (z : ℝ)}
  have hrv := auxiliaryIntegerLaw_tail_regVary hq
  have hd := QuantileInversion.tailData_of_regVary _ (zero_lt_one.trans hq.2.1) hrv
  obtain ⟨L, hL, hLp, hslow, hfactor⟩ :=
    exists_slowlyVarying_factor hrv (fun x _ => hd.pos x) hd.anti.measurable
  have h := SlowVariation.slow_rpow_mul_tendsto_atTop hL
    (fun x hx => (hLp x hx).le) hslow (show 0 < 2 - α from sub_pos.mpr hq.2.2.1)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [hfactor x hx]
  have he : x ^ (2 - α) = x ^ (2 : ℝ) / x ^ α := Real.rpow_sub hx _ _
  rw [he, Real.rpow_two]
  ring

/-- R4e. The truncated factorial moment has a positive limit relative to the squared-tail
normalization. -/
theorem auxiliaryFactorialTruncation_ratio {α : ℝ} (hq : IsNonGenericCritical q α) :
    Tendsto (fun x : ℝ => auxiliaryFactorialTruncation hq.1.1 x /
      (x ^ 2 * (auxiliaryIntegerLaw hq.1.1).real {z : ℤ | x < (z : ℝ)}))
      atTop (𝓝 (α / (2 - α))) := by
  let := auxiliaryIntegerLaw_probability hq.1.1
  let ν := auxiliaryIntegerLaw hq.1.1
  let D (x : ℝ) := x ^ 2 * ν.real {z : ℤ | x < (z : ℝ)}
  have hD : Tendsto D atTop atTop := sq_mul_auxiliary_tail_tendsto_atTop hq
  have hm := MonotoneDensity.truncSecondMoment_div_tendsto ν (auxiliaryIntegerLaw_neg hq.1.1)
    hq.2.1 hq.2.2.1 (auxiliaryIntegerLaw_tail_regVary hq)
  have hzero : Tendsto (fun x : ℝ => (truncSecondMoment ν x - auxiliaryFactorialTruncation hq.1.1 x) / D x)
      atTop (𝓝 0) := by
    apply squeeze_zero'
    · filter_upwards [eventually_ge_atTop (0 : ℝ), hD.eventually (eventually_gt_atTop (0 : ℝ))] with x hx hDx
      exact div_nonneg (truncSecondMoment_sub_factorialTruncation_bounds hq.1.1 hx).1 hDx.le
    · filter_upwards [eventually_ge_atTop (0 : ℝ), hD.eventually (eventually_gt_atTop (0 : ℝ))] with x hx hDx
      exact div_le_div_of_nonneg_right (truncSecondMoment_sub_factorialTruncation_bounds hq.1.1 hx).2 hDx.le
    · simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hD
  have hh := hm.sub hzero
  rw [sub_zero] at hh
  exact hh.congr fun x => by
    dsimp only [D]
    ring

/-- R4e. The truncated auxiliary factorial second moment is regularly varying with
index two minus the stable index. -/
theorem auxiliaryFactorialTruncation_regVary {α : ℝ} (hq : IsNonGenericCritical q α) :
    IsRegVaryAtTop (auxiliaryFactorialTruncation hq.1.1) (2 - α) := by
  let T (x : ℝ) := (auxiliaryIntegerLaw hq.1.1).real {z : ℤ | x < (z : ℝ)}
  let V := auxiliaryFactorialTruncation hq.1.1
  let R (x : ℝ) := V x / (x ^ 2 * T x)
  have hR : Tendsto R atTop (𝓝 (α / (2 - α))) := auxiliaryFactorialTruncation_ratio hq
  have hC : 0 < α / (2 - α) := div_pos (zero_lt_one.trans hq.2.1) (sub_pos.mpr hq.2.2.1)
  have hD : Tendsto (fun x : ℝ => x ^ 2 * T x) atTop atTop :=
    sq_mul_auxiliary_tail_tendsto_atTop hq
  intro c hc
  have harg : Tendsto (fun x : ℝ => c * x) atTop atTop := tendsto_id.const_mul_atTop hc
  have hh := ((hR.comp harg).div hR hC.ne').mul
    (((auxiliaryIntegerLaw_tail_regVary hq) c hc).const_mul (c ^ 2))
  rw [div_self hC.ne', one_mul, ← Real.rpow_two c, ← Real.rpow_add hc] at hh
  refine hh.congr' ?_
  filter_upwards [hR.eventually (lt_mem_nhds hC), (hD.comp harg).eventually (eventually_gt_atTop (0 : ℝ)),
    eventually_gt_atTop (0 : ℝ)] with x hx hcx hx0
  simp only [Pi.div_apply, Function.comp_def, Real.rpow_two]
  change V (c * x) / ((c * x) ^ 2 * T (c * x)) / (V x / (x ^ 2 * T x)) *
    (c ^ 2 * (T (c * x) / T x)) = V (c * x) / V x
  have hv : V x ≠ 0 := by
    intro h
    change 0 < V x / (x ^ 2 * T x) at hx
    simp [h] at hx
  have ht : T (c * x) ≠ 0 := by
    intro h
    change 0 < (c * x) ^ 2 * T (c * x) at hcx
    simp [h] at hcx
  have htx : T x ≠ 0 := by
    intro h
    change 0 < V x / (x ^ 2 * T x) at hx
    simp [h] at hx
  field_simp [hv, ht, htx, hc.ne', hx0.ne']

end PlanarMapBoundaryLooptrees.Maps.Scoop
