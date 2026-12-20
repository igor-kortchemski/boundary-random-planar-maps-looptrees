module

public import PlanarMapBoundaryLooptrees.Proofs.Maps.Coefficients.Formula
public import PlanarMapBoundaryLooptrees.Proofs.Maps.Analytic.OddPerimeter
import Mathlib.Analysis.PSeries

/-! Positivity and summability of the perimeter coefficients at the admissible tilt. -/

@[expose] public section

noncomputable section

open BGW.RandomMaps MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal PlanarMapBoundaryLooptrees

namespace PlanarMapBoundaryLooptrees.Maps.Coefficients

open Analytic

variable {q : ℕ → ℝ≥0}

/-- The admissible perimeter tilt is positive. -/
theorem rq_pos (hq : IsAdmissible q) : 0 < rq q := by
  have hz : 0 < zq q := zero_lt_one.trans_le (one_le_zq hq)
  unfold rq
  positivity

private theorem tiltedWeight_on_perimeter (q : ℕ → ℝ≥0) (r : ℝ≥0) {M : OptionalBoundaryMap}
    {k : ℕ} (h : M ∈ perimeterEvent k) :
    ric17FreePerimeterWeight q r M =
      (r : ℝ≥0∞) ^ k * ric17FreePerimeterWeight q 1 M := by
  cases M with
  | none => simp [ric17FreePerimeterWeight, (none_mem_perimeterEvent k).mp h]
  | some M =>
    have hp := (some_mem_perimeterEvent k M).mp h
    simp [ric17FreePerimeterWeight, hp]

/-- Q7. On an exact cell the perimeter tilt acts by a constant scalar. -/
theorem freePerimeterMeasure_restrict_perimeterEvent (q : ℕ → ℝ≥0) (r : ℝ≥0) (k : ℕ) :
    (ric17FreePerimeterMeasure q r).restrict (perimeterEvent k) =
      (r : ℝ≥0∞) ^ k • (ric17FreePerimeterMeasure q 1).restrict (perimeterEvent k) := by
  classical
  ext s hs
  rw [Measure.restrict_apply hs, Measure.smul_apply, Measure.restrict_apply hs, smul_eq_mul,
    ScoopLaw.ric17FreePerimeterMeasure_apply_tsum _ _ _ (by trivial),
    ScoopLaw.ric17FreePerimeterMeasure_apply_tsum _ _ _ (by trivial), ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro M
  by_cases h : M ∈ s ∩ perimeterEvent k
  · simp only [h, ite_true]
    exact tiltedWeight_on_perimeter q r h.2
  · simp [h]

/-- The mass of a tilted exact cell. -/
theorem freePerimeterMeasure_perimeterEvent (q : ℕ → ℝ≥0) (r : ℝ≥0) (k : ℕ) :
    ric17FreePerimeterMeasure q r (perimeterEvent k) = (r : ℝ≥0∞) ^ k * perimeterCoefficient q k := by
  have h := congrArg (fun μ : Measure OptionalBoundaryMap => μ univ)
    (freePerimeterMeasure_restrict_perimeterEvent q r k)
  simpa only [Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul, perimeterCoefficient] using h

/-- Summing exact cells recovers the free-perimeter partition. -/
theorem freePerimeterPartition_eq_tsum (q : ℕ → ℝ≥0) (r : ℝ≥0) :
    ric17FreePerimeterPartition q r = ∑' k, (r : ℝ≥0∞) ^ k * perimeterCoefficient q k := by
  classical
  let halfPerimeter : OptionalBoundaryMap → ℕ
    | none => 0
    | some M => M.2.perimeter / 2
  rw [ric17FreePerimeterPartition, ← ENNReal.tsum_fiberwise _ halfPerimeter]
  apply tsum_congr
  intro k
  rw [← freePerimeterMeasure_perimeterEvent,
    ScoopLaw.ric17FreePerimeterMeasure_apply_tsum _ _ _ (by trivial),
    tsum_subtype (halfPerimeter ⁻¹' {k})]
  apply tsum_congr
  intro M
  cases M with
  | none => simp [halfPerimeter, Set.indicator, ric17FreePerimeterWeight, eq_comm]
  | some M =>
    by_cases hp : Even M.2.perimeter
    · have he : halfPerimeter (some M) = k ↔ M.2.perimeter = 2 * k := by
        change M.2.perimeter / 2 = k ↔ _
        obtain ⟨j, hj⟩ := hp
        omega
      simp [Set.indicator, he]
    · simp [Set.indicator, ric17FreePerimeterWeight_eq_zero_of_odd q r M hp]

/-- M19. Every even perimeter has a strictly positive filling coefficient. -/
theorem perimeterCoefficient_pos (q : ℕ → ℝ≥0) (k : ℕ) : 0 < perimeterCoefficient q k := by
  rw [perimeterCoefficient_eq_lintegral]
  have hmono : (∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal u ^ k) ≤
      ∫⁻ u in Ioc (0 : ℝ) 1, leafMarkedPartition q (ENNReal.ofReal u) ^ k :=
    lintegral_mono fun u => pow_le_pow_left' (le_leafMarkedPartition q _) _
  have hp : 0 < (∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal u ^ k) := by
    rw [lintegral_marker_pow]
    exact ENNReal.inv_pos.mpr (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _, ENNReal.one_ne_top⟩)
  have hc : 0 < (Nat.choose (2 * k) k : ℝ≥0∞) := by
    exact_mod_cast (Nat.choose_pos (by omega : k ≤ 2 * k))
  exact ENNReal.mul_pos hc.ne' (hp.trans_le hmono).ne'

/-- M19. The tilted exact cell has positive mass for every half-perimeter. -/
theorem freePerimeterMeasure_perimeterEvent_pos (hq : IsAdmissible q) (k : ℕ) :
    0 < ric17FreePerimeterMeasure q (rq q) (perimeterEvent k) := by
  rw [freePerimeterMeasure_perimeterEvent]
  exact ENNReal.mul_pos (ENNReal.pow_pos (ENNReal.coe_pos.mpr (rq_pos hq)) _).ne'
    (perimeterCoefficient_pos q k).ne'

/-- M19. The free-perimeter tail has positive mass at every threshold. -/
theorem freePerimeterMeasure_atLeastPerimeterEvent_pos (hq : IsAdmissible q) (k : ℕ) :
    0 < ric17FreePerimeterMeasure q (rq q) (atLeastPerimeterEvent k) := by
  apply (freePerimeterMeasure_perimeterEvent_pos hq k).trans_le (measure_mono ?_)
  intro M hM
  cases M with
  | none => simp [(none_mem_perimeterEvent k).mp hM]
  | some M =>
    exact (some_mem_atLeastPerimeterEvent k M).mpr ((some_mem_perimeterEvent k M).mp hM).ge

/-- M19. The tilted coefficients have a summable global upper bound. -/
theorem tilted_perimeterCoefficient_le (hq : IsAdmissible q) (k : ℕ) :
    (perimeterCoefficient q k).toReal * (rq q : ℝ) ^ k ≤
      (zq q : ℝ) / ((k : ℝ) + 1) ^ (3 / 2 : ℝ) := by
  obtain rfl | hk := Nat.eq_zero_or_pos k
  · simpa [perimeterCoefficient_zero] using NNReal.coe_le_coe.mpr (one_le_zq hq)
  rw [tilted_perimeterCoefficient_eq hq hk]
  have hd := (centralBinomialRatio_bounds k).2
  have h : 1 - (auxiliaryMean hq).toReal + perimeterMomentCorrection hq k ≤ 1 := by
    linarith only [(perimeterMomentCorrection_bounds hq k).2]
  have hk1 : 0 < (k : ℝ) + 1 := by positivity
  calc
    _ ≤ centralBinomialRatio k * ((zq q : ℝ) / ((k : ℝ) + 1)) * 1 := by
      apply mul_le_mul_of_nonneg_left h
      exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity)) (by positivity)
    _ ≤ (1 / Real.sqrt ((k : ℝ) + 1)) * ((zq q : ℝ) / ((k : ℝ) + 1)) := by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_right hd (by positivity)
    _ = _ := by
      rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
        Real.rpow_add hk1, Real.rpow_one, div_mul_div_comm, one_mul]

/-- M19. The free-perimeter partition is strictly larger than its vertex-map term. -/
theorem one_lt_freePerimeterPartition (hq : IsAdmissible q) :
    1 < ric17FreePerimeterPartition q (rq q) := by
  rw [freePerimeterPartition_eq_tsum, tsum_eq_zero_add' ENNReal.summable,
    perimeterCoefficient_zero, pow_zero, one_mul]
  have hp : 0 < ∑' b : ℕ, (rq q : ℝ≥0∞) ^ (b + 1) * perimeterCoefficient q (b + 1) :=
    (ENNReal.mul_pos (ENNReal.pow_pos (ENNReal.coe_pos.mpr (rq_pos hq)) _).ne'
      (perimeterCoefficient_pos q (0 + 1)).ne').trans_le
      (ENNReal.le_tsum (f := fun b : ℕ => (rq q : ℝ≥0∞) ^ (b + 1) * perimeterCoefficient q (b + 1)) 0)
  simpa using ENNReal.add_lt_add_left ENNReal.one_ne_top hp

/-- M19. The admissible tilt gives a finite free-perimeter partition. -/
theorem freePerimeterPartition_ne_top (hq : IsAdmissible q) :
    ric17FreePerimeterPartition q (rq q) ≠ ∞ := by
  rw [freePerimeterPartition_eq_tsum]
  let f (k : ℕ) := (rq q : ℝ≥0∞) ^ k * perimeterCoefficient q k
  have hf (k : ℕ) : f k ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) (perimeterCoefficient_ne_top hq k)
  change (∑' k, f k) ≠ ∞
  rw [show (∑' k, f k) = ∑' k, ((f k).toNNReal : ℝ≥0∞) from
    tsum_congr (fun k => (ENNReal.coe_toNNReal (hf k)).symm)]
  apply ENNReal.tsum_coe_ne_top_iff_summable_coe.mpr
  simp only [ENNReal.coe_toNNReal_eq_toReal]
  have hs : Summable (fun k : ℕ => (zq q : ℝ) / ((k : ℝ) + 1) ^ (3 / 2 : ℝ)) := by
    have hs := (Real.summable_one_div_nat_add_rpow 1 (3 / 2)).mpr (by norm_num)
    simpa only [abs_of_nonneg (by positivity : 0 ≤ (_ : ℕ) + (1 : ℝ)), ← div_eq_mul_one_div]
      using hs.mul_left (zq q : ℝ)
  refine Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg) (fun k => ?_) hs
  simpa only [f, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal,
    mul_comm ((rq q : ℝ) ^ k)] using tilted_perimeterCoefficient_le hq k

/-- The raw free-perimeter measure is finite on every measurable cell at the admissible tilt. -/
theorem freePerimeterMeasure_ne_top (hq : IsAdmissible q) (s : Set OptionalBoundaryMap) :
    ric17FreePerimeterMeasure q (rq q) s ≠ ∞ := by
  apply ne_top_of_le_ne_top (freePerimeterPartition_ne_top hq)
  calc
    _ ≤ ric17FreePerimeterMeasure q (rq q) univ := measure_mono (subset_univ _)
    _ = _ := by simp [ric17FreePerimeterMeasure, ric17FreePerimeterPartition]

/-- Q7. Exact-perimeter conditioning defines a probability measure. -/
theorem exactPerimeterLaw_isProbabilityMeasure (hq : IsAdmissible q) (k : ℕ) :
    IsProbabilityMeasure (exactPerimeterLaw q k) :=
  cond_isProbabilityMeasure_of_finite (perimeterCoefficient_pos q k).ne' (perimeterCoefficient_ne_top hq k)

end PlanarMapBoundaryLooptrees.Maps.Coefficients
