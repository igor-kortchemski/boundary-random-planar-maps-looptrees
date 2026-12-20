module

public import PlanarMapBoundaryLooptrees.Proofs.Maps.Scoop.DiluteMoment
public import PlanarMapBoundaryLooptrees.Proofs.Maps.Scoop.StieltjesKernel
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The perimeter moment correction as a Stieltjes integral. -/

@[expose] public section

noncomputable section

open BGW BGW.LocallyFinite BGW.Analysis.RegularVariation MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace PlanarMapBoundaryLooptrees.Maps.Scoop

open Analytic Coefficients

variable {q : ℕ → ℝ≥0}

/-- The perimeter moment correction extended to positive real arguments. -/
def perimeterMomentReal (hq : IsAdmissible q) (x : ℝ) : ℝ :=
  ∑' j : ℕ, auxiliaryFactorialAtom hq (j + 1) / (x + ((j : ℝ) + 1))

/-- The extension agrees with the discrete correction at natural half-perimeters. -/
theorem perimeterMomentReal_natCast (hq : IsAdmissible q) (k : ℕ) :
    perimeterMomentReal hq k = perimeterMomentCorrection hq k := by
  apply tsum_congr
  intro j
  simp only [auxiliaryFactorialAtom, Nat.cast_succ, add_sub_cancel_right]
  ring

/-- The correction is nonnegative on the nonnegative axis. -/
theorem perimeterMomentReal_nonneg (hq : IsAdmissible q) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ perimeterMomentReal hq x :=
  tsum_nonneg fun j => div_nonneg (auxiliaryFactorialAtom_nonneg hq (j + 1)) (by positivity)

/-- The correction series is summable at each positive argument. -/
theorem summable_factorial_div (hq : IsAdmissible q) {x : ℝ} (hx : 0 < x) :
    Summable (fun j => auxiliaryFactorialAtom hq j / (x + (j : ℝ))) := by
  have hmean : offspringMean (auxiliaryOffspring hq).toMeasure = auxiliaryMean hq := offspringMean_toMeasure _
  have hs := (hasSum_real_offspringMean _ (hmean ▸ ne_top_of_le_ne_top ENNReal.one_ne_top
    (auxiliaryMean_le_one hq))).summable
  apply Summable.of_nonneg_of_le (fun j => div_nonneg (auxiliaryFactorialAtom_nonneg hq j) (by positivity)) _ hs
  intro j
  apply (div_le_iff₀ (by positivity)).mpr
  have h := mul_le_mul_of_nonneg_left (by linarith : (j : ℝ) - 1 ≤ x + j)
    (mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg j) :
      0 ≤ (auxiliaryOffspring hq j).toReal * (j : ℝ))
  simpa only [auxiliaryFactorialAtom, mul_comm, mul_left_comm, mul_assoc] using h

/-- The correction can also be summed over all degrees, since the zero-degree term vanishes. -/
theorem perimeterMomentReal_eq_tsum (hq : IsAdmissible q) {x : ℝ} (hx : 0 < x) :
    perimeterMomentReal hq x = ∑' j : ℕ, auxiliaryFactorialAtom hq j / (x + (j : ℝ)) := by
  let f (j : ℕ) := auxiliaryFactorialAtom hq j / (x + (j : ℝ))
  have h : (∑' j, f j) = f 0 + ∑' j, f (j + 1) :=
    tsum_eq_zero_add' ((summable_nat_add_iff 1).mpr (summable_factorial_div hq hx))
  have h0 : f 0 = 0 := by simp [f, auxiliaryFactorialAtom]
  rw [h0, zero_add] at h
  simpa only [f, perimeterMomentReal, Nat.cast_succ] using h.symm

/-- The moment correction decreases as the positive argument increases. -/
theorem antitoneOn_perimeterMomentReal (hq : IsAdmissible q) :
    AntitoneOn (perimeterMomentReal hq) (Ioi 0) := by
  intro x hx y hy hxy
  rw [perimeterMomentReal_eq_tsum hq hx, perimeterMomentReal_eq_tsum hq hy]
  exact Summable.tsum_le_tsum (fun j => div_le_div_of_nonneg_left (auxiliaryFactorialAtom_nonneg hq j)
    (by have := hx.out; positivity) (add_le_add_left hxy _))
    (summable_factorial_div hq hy) (summable_factorial_div hq hx)

private theorem kernel_integral {x a : ℝ} (hx : 0 < x) (ha : 0 ≤ a) :
    IntegrableOn (fun y : ℝ => ((x + y) ^ 2)⁻¹) (Ici a) ∧
      (∫ y in Ici a, ((x + y) ^ 2)⁻¹) = (x + a)⁻¹ := by
  let f (y : ℝ) := -(x + y)⁻¹
  have hd (y : ℝ) (hy : y ∈ Ici a) : HasDerivAt f (((x + y) ^ 2)⁻¹) y := by
    have h := (((hasDerivAt_id y).const_add x).inv
      (add_pos_of_pos_of_nonneg hx (ha.trans hy)).ne').neg
    change HasDerivAt f (-(-1 / (x + y) ^ 2)) y at h
    simpa only [neg_div, neg_neg, one_div] using h
  have ht : Tendsto f atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_left _ x tendsto_id)).neg
    simpa only [Function.comp_def, id_eq, neg_zero, f] using h
  have hi := integrableOn_Ioi_deriv_of_nonneg' hd (fun _ _ => inv_nonneg.mpr (sq_nonneg _)) ht
  have he := integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun _ _ => inv_nonneg.mpr (sq_nonneg _)) ht
  have hr : volume.restrict (Ioi a) = volume.restrict (Ici a) := Measure.restrict_congr_set Ioi_ae_eq_Ici
  rw [IntegrableOn, hr] at hi
  rw [hr] at he
  exact ⟨hi, by simpa [f] using he⟩

/-- R4f. The continuous correction is the Stieltjes integral of the factorial truncation. -/
theorem perimeterMomentReal_eq_integral (hq : IsAdmissible q) {x : ℝ} (hx : 0 < x) :
    perimeterMomentReal hq x =
      ∫ y in Ioi (0 : ℝ), auxiliaryFactorialTruncation hq y / (x + y) ^ 2 := by
  classical
  let F (j : ℕ) : ℝ → ℝ := (Ici (j : ℝ)).indicator
    (fun y => auxiliaryFactorialAtom hq j * ((x + y) ^ 2)⁻¹)
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hi (j : ℕ) : IntegrableOn (fun y : ℝ => auxiliaryFactorialAtom hq j * ((x + y) ^ 2)⁻¹)
      (Ici (j : ℝ)) := (kernel_integral hx (Nat.cast_nonneg j)).1.const_mul _
  have hF (j : ℕ) : Integrable (F j) volume :=
    (integrable_indicator_iff measurableSet_Ici).mpr (hi j)
  have he (j : ℕ) : (∫ y, F j y ∂μ) = auxiliaryFactorialAtom hq j / (x + j) := by
    have hset : Ici (j : ℝ) ∩ Ioi (0 : ℝ) =ᵐ[volume] Ici (j : ℝ) := by
      refine (Filter.EventuallyEqSet.inter Filter.EventuallyEq.rfl Ioi_ae_eq_Ici).trans ?_
      rw [inter_eq_left.mpr (Ici_subset_Ici.mpr (Nat.cast_nonneg _))]
    dsimp only [F, μ]
    rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      Measure.restrict_congr_set hset, integral_const_mul, (kernel_integral hx (Nat.cast_nonneg j)).2,
      div_eq_mul_inv]
  have hnorm (j : ℕ) : (∫ y, ‖F j y‖ ∂μ) = auxiliaryFactorialAtom hq j / (x + j) := by
    rw [← he j]
    apply integral_congr_ae
    refine Eventually.of_forall fun y => Real.norm_of_nonneg ?_
    exact Set.indicator_nonneg (fun _ _ =>
      mul_nonneg (auxiliaryFactorialAtom_nonneg hq j) (inv_nonneg.mpr (sq_nonneg _))) _
  have hg (y : ℝ) (hy : 0 < y) : (∑' j, F j y) = auxiliaryFactorialTruncation hq y / (x + y) ^ 2 := by
    rw [tsum_eq_sum (s := Finset.range (⌊y⌋₊ + 1))]
    · rw [auxiliaryFactorialTruncation, div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      exact Set.indicator_of_mem ((Nat.le_floor_iff hy.le).mp (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) _
    · intro j hj
      apply Set.indicator_of_notMem
      intro hm
      exact hj (Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_floor_iff hy.le).mpr hm)))
  have hcomm := integral_tsum_of_summable_integral_norm
    (μ := μ) (F := F) (fun j => (hF j).mono_measure Measure.restrict_le_self)
    (by simpa only [hnorm] using summable_factorial_div hq hx)
  change _ = ∫ y, _ ∂μ
  rw [← integral_congr_ae ((ae_restrict_iff' measurableSet_Ioi).mpr
    (Eventually.of_forall hg)), ← hcomm]
  rw [perimeterMomentReal_eq_tsum hq hx]
  simp only [he]

/-- R4f. Scaling the integration variable gives a fixed kernel on the positive half-line. -/
theorem scaled_perimeterMomentReal_eq (hq : IsAdmissible q) {x : ℝ} (hx : 0 < x) :
    x * perimeterMomentReal hq x / auxiliaryFactorialTruncation hq x =
      ∫ y in Ioi (0 : ℝ), (auxiliaryFactorialTruncation hq (x * y) /
        auxiliaryFactorialTruncation hq x) / (1 + y) ^ 2 := by
  let V := auxiliaryFactorialTruncation hq
  let g (y : ℝ) := V y / (x + y) ^ 2
  have he (y : ℝ) :
      (V (x * y) / V x) / (1 + y) ^ 2 = x ^ 2 / V x * g (x * y) := by
    dsimp only [g]
    rw [show x + x * y = x * (1 + y) by ring, mul_pow]
    field_simp
  have he' : (fun y : ℝ => (V (x * y) / V x) / (1 + y) ^ 2) =
      fun y => x ^ 2 / V x * g (x * y) := funext he
  change x * perimeterMomentReal hq x / V x = ∫ y in Ioi (0 : ℝ), (V (x * y) / V x) / (1 + y) ^ 2
  rw [he', integral_const_mul, integral_comp_mul_left_Ioi g 0 hx, mul_zero,
    smul_eq_mul, ← show perimeterMomentReal hq x = ∫ y in Ioi (0 : ℝ), g y from
      perimeterMomentReal_eq_integral hq hx]
  field_simp

/-- R4g. The moment correction times the half-perimeter, divided by the factorial
truncation, tends to a finite strictly positive constant. -/
theorem dilute_perimeterMomentReal_scaled {α : ℝ} (hq : IsNonGenericCritical q α) :
    ∃ C : ℝ, 0 < C ∧ Tendsto (fun x : ℝ => x * perimeterMomentReal hq.1.1 x /
      auxiliaryFactorialTruncation hq.1.1 x) atTop (𝓝 C) := by
  have hrv := auxiliaryFactorialTruncation_regVary hq
  have hmono := monotone_auxiliaryFactorialTruncation hq.1.1
  have hn (x : ℝ) : 0 ≤ auxiliaryFactorialTruncation hq.1.1 x :=
    Finset.sum_nonneg fun j _ => auxiliaryFactorialAtom_nonneg _ j
  obtain ⟨C, hC, h⟩ := tendsto_integral_stieltjesKernel hmono hn hrv
    (sub_nonneg.mpr hq.2.2.1.le) (by linarith only [hq.2.1])
  refine ⟨C, hC, h.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (scaled_perimeterMomentReal_eq hq.1.1 hx).symm

end PlanarMapBoundaryLooptrees.Maps.Scoop
