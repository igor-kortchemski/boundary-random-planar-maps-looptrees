module

public import PlanarMapBoundaryLooptrees.Proofs.Maps.Coefficients.Integrated
public import PlanarMapBoundaryLooptrees.Proofs.Maps.Coefficients.LayerIntegral
public import PlanarMapBoundaryLooptrees.Proofs.Maps.Analytic.CentralBinomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The perimeter coefficient formula in terms of the auxiliary offspring law. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace PlanarMapBoundaryLooptrees.Maps.Coefficients

open Analytic

variable {q : ℕ → ℝ≥0}

/-- M15, Equation (14), with a finite real integral. -/
theorem perimeterCoefficient_eq_ofReal_integral (hq : IsAdmissible q) (k : ℕ) :
    perimeterCoefficient q k = ENNReal.ofReal
      ((Nat.choose (2 * k) k : ℝ) * (∫ u in (0 : ℝ)..1, leafMarkedPartitionReal q u ^ k)) := by
  rw [perimeterCoefficient_eq_lintegral, lintegral_leafMarkedPartition_pow_eq hq,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- Every untilted exact-perimeter cell has finite mass. -/
theorem perimeterCoefficient_ne_top (hq : IsAdmissible q) (k : ℕ) :
    perimeterCoefficient q k ≠ ∞ := by
  rw [perimeterCoefficient_eq_ofReal_integral hq]
  exact ENNReal.ofReal_ne_top

/-- The nonnegative correction in the perimeter coefficient formula, indexed by positive
auxiliary offspring degrees. -/
def perimeterMomentCorrection (hq : IsAdmissible q) (k : ℕ) : ℝ :=
  ∑' j : ℕ, ((j : ℝ) + 1) * (j : ℝ) / ((k : ℝ) + ((j : ℝ) + 1)) *
    (auxiliaryOffspring hq (j + 1)).toReal

private theorem shifted_auxiliaryMean_hasSum (hq : IsAdmissible q) :
    HasSum (fun j : ℕ => ((j : ℝ) + 1) * (auxiliaryOffspring hq (j + 1)).toReal)
      (auxiliaryMean hq).toReal := by
  let f (j : ℕ) := ((j + 1 : ℕ) : ℝ≥0∞) * auxiliaryOffspring hq (j + 1)
  have he : auxiliaryMean hq = ∑' j, f j := by
    rw [auxiliaryMean, tsum_eq_zero_add' ENNReal.summable, Nat.cast_zero, zero_mul, zero_add]
  have h := ENNReal.hasSum_toReal (f := f) (ne_top_of_le_ne_top ENNReal.one_ne_top
    (he ▸ auxiliaryMean_le_one hq : (∑' j, f j) ≤ 1))
  have hf (j : ℕ) : f j ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (PMF.apply_ne_top _ _)
  rw [← ENNReal.tsum_toReal_eq hf, ← he] at h
  convert h using 1
  ext j
  simp only [f, ENNReal.toReal_mul, Nat.cast_succ,
    ENNReal.toReal_add (ENNReal.natCast_ne_top _) ENNReal.one_ne_top,
    ENNReal.toReal_natCast, ENNReal.toReal_one]

private theorem shifted_auxiliaryOffspring_hasSum (hq : IsAdmissible q) :
    HasSum (fun j : ℕ => (auxiliaryOffspring hq (j + 1)).toReal) (1 - (zq q : ℝ)⁻¹) := by
  have he : (∑' j : ℕ, auxiliaryOffspring hq (j + 1)) = fq q (zq q) := by
    simp only [fq, auxiliaryOffspring_succ]
  have hn := (fq_zq_lt_top hq).ne
  have h := ENNReal.hasSum_toReal (he.symm ▸ hn)
  have hz : (zq q)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_zq hq)
  rw [← ENNReal.tsum_toReal_eq (fun j => (auxiliaryOffspring hq).apply_ne_top (j + 1)),
    he, (zq_mem hq).2, ENNReal.coe_toReal, NNReal.coe_sub hz, NNReal.coe_one, NNReal.coe_inv] at h
  exact h

private theorem correction_summable (hq : IsAdmissible q) (k : ℕ) :
    Summable (fun j : ℕ => ((j : ℝ) + 1) * (j : ℝ) / ((k : ℝ) + ((j : ℝ) + 1)) *
      (auxiliaryOffspring hq (j + 1)).toReal) := by
  apply Summable.of_nonneg_of_le (fun j => by positivity) _ (shifted_auxiliaryMean_hasSum hq).summable
  intro j
  apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
  exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) k])

/-- The correction term lies between zero and the auxiliary first moment. -/
theorem perimeterMomentCorrection_bounds (hq : IsAdmissible q) (k : ℕ) :
    0 ≤ perimeterMomentCorrection hq k ∧ perimeterMomentCorrection hq k ≤ (auxiliaryMean hq).toReal := by
  refine ⟨tsum_nonneg (fun _ => by positivity), ?_⟩
  rw [← (shifted_auxiliaryMean_hasSum hq).tsum_eq, perimeterMomentCorrection]
  apply Summable.tsum_le_tsum _ (correction_summable hq k) (shifted_auxiliaryMean_hasSum hq).summable
  intro j
  apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
  exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) k])

private theorem integral_inverse_series (hq : IsAdmissible q) (k : ℕ) :
    (∫ x in (0 : ℝ)..(zq q : ℝ),
      ((k : ℝ) + 1) * x ^ k * (1 - inverseLeafParameter q x)) =
      (zq q : ℝ) ^ (k + 2) *
        (1 / ((k : ℝ) + 2) - ∑' j : ℕ,
          ((j : ℝ) + 1) / (((k : ℝ) + 1) + ((j : ℝ) + 1)) * (auxiliaryOffspring hq (j + 1)).toReal) := by
  let Z := (zq q : ℝ)
  let c := (k : ℝ) + 1
  let p (j : ℕ) := (auxiliaryOffspring hq (j + 1)).toReal
  let b (j : ℕ) := (bCoeff q (j + 1) : ℝ)
  let F (j : ℕ) (x : ℝ) := c * b j * x ^ (k + j + 1)
  have hZ : 0 ≤ Z := NNReal.coe_nonneg _
  have hZpos : 0 < Z := NNReal.coe_pos.mpr (zero_lt_one.trans_le (one_le_zq hq))
  have hp (j : ℕ) : p j = b j * Z ^ j := by
    simp [p, b, Z, auxiliaryOffspring_succ]
  have hps := (shifted_auxiliaryOffspring_hasSum hq).summable
  change Summable p at hps
  have hbound : Summable (fun j => F j Z) := by
    convert hps.mul_left (c * Z ^ (k + 1)) using 1
    ext j
    dsimp only [F]
    rw [hp, show k + j + 1 = k + 1 + j by omega, pow_add]
    ring
  have hF (j : ℕ) : Continuous (F j) := continuous_const.mul (continuous_id.pow _)
  have hFle {x : ℝ} (hx : x ∈ Ioc 0 Z) (j : ℕ) : ‖F j x‖ ≤ F j Z := by
    have hn : 0 ≤ F j x :=
      mul_nonneg (by dsimp [c, b]; positivity) (pow_nonneg hx.1.le _)
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hx.2 _) (by dsimp [c, b]; positivity)
  have hcomm := intervalIntegral.hasSum_integral_of_dominated_convergence
    (a := 0) (b := Z) (μ := volume) (F := F)
    (fun j (_ : ℝ) => F j Z) (fun j => (hF j).aestronglyMeasurable)
    (fun j => Filter.Eventually.of_forall fun x hx => hFle (by simpa [uIoc_of_le hZ] using hx) j)
    (Filter.Eventually.of_forall fun _ _ => hbound) intervalIntegrable_const
    (f := fun x => ∑' j, F j x)
    (Filter.Eventually.of_forall fun x hx => (Summable.of_norm_bounded hbound
      (hFle (by simpa [uIoc_of_le hZ] using hx))).hasSum)
  have hrewrite (x : ℝ) : c * x ^ k * (1 - inverseLeafParameter q x) =
      (c * x ^ k - c * x ^ (k + 1)) + ∑' j, F j x := by
    have hterm (j : ℕ) : F j x = (c * x ^ k) * (b j * x ^ (j + 1)) := by
      dsimp only [F]
      rw [show k + j + 1 = k + (j + 1) by omega, pow_add]
      ring
    simp_rw [hterm]
    rw [tsum_mul_left, inverseLeafParameter, pow_succ x k]
    dsimp only [b]
    ring
  have hbase : IntervalIntegrable (fun x : ℝ => c * x ^ k - c * x ^ (k + 1)) volume 0 Z :=
    ((continuous_const.mul (continuous_id.pow k)).sub
      (continuous_const.mul (continuous_id.pow (k + 1)))).intervalIntegrable 0 Z
  have hsum_int : IntervalIntegrable (fun x => ∑' j, F j x) volume 0 Z := by
    have hseries : (fun x => ∑' j, F j x) =
        fun x => c * x ^ k * (1 - inverseLeafParameter q x) - (c * x ^ k - c * x ^ (k + 1)) := by
      funext x
      rw [hrewrite, add_sub_cancel_left]
    rw [hseries]
    have hmain : ContinuousOn (fun x : ℝ => c * x ^ k * (1 - inverseLeafParameter q x)) (Icc 0 Z) :=
      (continuous_const.mul (continuous_id.pow k)).continuousOn.mul
        (continuousOn_const.sub (continuousOn_inverseLeafParameter hq))
    exact (hmain.intervalIntegrable_of_Icc hZ).sub hbase
  have hi (j : ℕ) : (∫ x in (0 : ℝ)..Z, F j x) =
      Z ^ (k + 2) * (c / (c + ((j : ℝ) + 1)) * p j) := by
    rw [show (fun x => F j x) = fun x => (c * b j) * x ^ (k + j + 1) from rfl,
      intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero,
      hp, show k + j + 1 + 1 = (k + 2) + j by omega, pow_add]
    push_cast
    unfold c
    ring
  change (∫ x in (0 : ℝ)..Z, c * x ^ k * (1 - inverseLeafParameter q x)) = _
  simp_rw [hrewrite]
  rw [intervalIntegral.integral_add hbase hsum_int, ← hcomm.tsum_eq]
  simp_rw [hi]
  have hInt (n : ℕ) : IntervalIntegrable (fun x : ℝ => c * x ^ n) volume 0 Z :=
    (continuous_const.mul (continuous_id.pow n)).intervalIntegrable 0 Z
  rw [tsum_mul_left, intervalIntegral.integral_sub (hInt k) (hInt (k + 1))]
  simp only [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
  let a (j : ℕ) := (((j : ℝ) + 1) / (c + ((j : ℝ) + 1))) * p j
  let d (j : ℕ) := (c / (c + ((j : ℝ) + 1))) * p j
  have hc : 0 < c := by unfold c; positivity
  have hd : Summable d := by
    refine Summable.of_nonneg_of_le (fun j => by unfold d p; positivity) (fun j => ?_) hps
    exact mul_le_of_le_one_left ENNReal.toReal_nonneg
      ((div_le_one (by positivity : 0 < c + ((j : ℝ) + 1))).mpr (le_add_of_nonneg_right (by positivity)))
  have ha : Summable a := by
    refine Summable.of_nonneg_of_le (fun j => by unfold a p; positivity) (fun j => ?_) hps
    exact mul_le_of_le_one_left ENNReal.toReal_nonneg
      ((div_le_one (by positivity : 0 < c + ((j : ℝ) + 1))).mpr (le_add_of_nonneg_left hc.le))
  have hadd : (∑' j, d j) + (∑' j, a j) = 1 - Z⁻¹ := by
    rw [← hd.tsum_add ha, ← (shifted_auxiliaryOffspring_hasSum hq).tsum_eq]
    apply tsum_congr
    intro j
    dsimp [d, a]
    rw [← add_mul, ← add_div, div_self (by positivity), one_mul]
  simp only [Nat.cast_add, Nat.cast_one]
  change c * (Z ^ (k + 1) / c) - c * (Z ^ ((k + 1) + 1) / (((k : ℝ) + 1) + 1)) +
    Z ^ (k + 2) * (∑' j, d j) = Z ^ (k + 2) * (1 / ((k : ℝ) + 2) - ∑' j, a j)
  rw [mul_div_cancel₀ _ hc.ne', show (k + 1) + 1 = k + 2 by rfl]
  have hZpow : Z ^ (k + 1) = Z ^ (k + 2) * Z⁻¹ := by
    rw [show k + 2 = (k + 1) + 1 by rfl, pow_succ Z (k + 1), mul_assoc, mul_inv_cancel₀ hZpos.ne', mul_one]
  rw [hZpow, show (∑' j, d j) = 1 - Z⁻¹ - ∑' j, a j by linarith only [hadd]]
  unfold c
  field_simp
  ring

/-- The integral evaluation from M17 before collecting the finite first moment. -/
theorem integral_leafMarkedPartitionReal_pow_eq (hq : IsAdmissible q) (k : ℕ) :
    (∫ u in (0 : ℝ)..1, leafMarkedPartitionReal q u ^ (k + 1)) =
      (zq q : ℝ) ^ (k + 2) *
        (1 / ((k : ℝ) + 2) - ∑' j : ℕ,
          ((j : ℝ) + 1) / (((k : ℝ) + 1) + ((j : ℝ) + 1)) * (auxiliaryOffspring hq (j + 1)).toReal) :=
  (integral_leafMarkedPartitionReal_pow_succ hq k).trans (integral_inverse_series hq k)

private theorem integral_leafMarkedPartitionReal_pow_moment (hq : IsAdmissible q) (k : ℕ) :
    (∫ u in (0 : ℝ)..1, leafMarkedPartitionReal q u ^ (k + 1)) =
      (zq q : ℝ) ^ (k + 2) / ((k : ℝ) + 2) *
        (1 - (auxiliaryMean hq).toReal + perimeterMomentCorrection hq (k + 1)) := by
  let c := (k : ℝ) + 2
  let p (j : ℕ) := (auxiliaryOffspring hq (j + 1)).toReal
  let a (j : ℕ) := ((j : ℝ) + 1) / (((k : ℝ) + 1) + ((j : ℝ) + 1)) * p j
  let d (j : ℕ) := ((j : ℝ) + 1) * (j : ℝ) / (((k : ℝ) + 1) + ((j : ℝ) + 1)) * p j
  have hd := correction_summable hq (k + 1)
  simp only [Nat.cast_succ] at hd
  change Summable d at hd
  have ha : Summable a := by
    apply Summable.of_nonneg_of_le (fun j => by unfold a p; positivity) _ (shifted_auxiliaryOffspring_hasSum hq).summable
    intro j
    apply mul_le_of_le_one_left ENNReal.toReal_nonneg
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (by positivity))
  have he : c * (∑' j, a j) + (∑' j, d j) = (auxiliaryMean hq).toReal := by
    rw [← tsum_mul_left, ← (ha.mul_left c).tsum_add hd, ← (shifted_auxiliaryMean_hasSum hq).tsum_eq]
    apply tsum_congr
    intro j
    dsimp [a, d, c, p]
    field_simp
    ring
  rw [integral_leafMarkedPartitionReal_pow_eq hq k]
  have hd' : perimeterMomentCorrection hq (k + 1) = ∑' j, d j := by
    simp only [perimeterMomentCorrection, Nat.cast_succ, d, p]
  rw [hd', ← he]
  change (zq q : ℝ) ^ (k + 2) * (1 / c - ∑' j, a j) =
    (zq q : ℝ) ^ (k + 2) / c * (1 - (c * (∑' j, a j) + ∑' j, d j) + ∑' j, d j)
  field_simp [show c ≠ 0 by dsimp [c]; positivity]
  ring

/-- M17, the nonnegative expression for the tilted perimeter coefficients. -/
theorem tilted_perimeterCoefficient_eq (hq : IsAdmissible q) {k : ℕ} (hk : 0 < k) :
    (perimeterCoefficient q k).toReal * (rq q : ℝ) ^ k =
      centralBinomialRatio k * ((zq q : ℝ) / ((k : ℝ) + 1)) *
        (1 - (auxiliaryMean hq).toReal + perimeterMomentCorrection hq k) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hi : 0 ≤ ∫ u in (0 : ℝ)..1, leafMarkedPartitionReal q u ^ (k + 1) :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ => pow_nonneg ENNReal.toReal_nonneg _)
  rw [perimeterCoefficient_eq_ofReal_integral hq, ENNReal.toReal_ofReal
    (mul_nonneg (Nat.cast_nonneg _) hi), integral_leafMarkedPartitionReal_pow_moment hq]
  have hz : (0 : ℝ) < (zq q : ℝ) := NNReal.coe_pos.mpr (zero_lt_one.trans_le (one_le_zq hq))
  simp only [rq, NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_ofNat, centralBinomialRatio,
    Nat.centralBinom, Nat.cast_succ, mul_inv_rev, mul_pow, inv_pow]
  rw [show k + 2 = (k + 1) + 1 by rfl, pow_succ (zq q : ℝ) (k + 1)]
  field_simp
  ring

end PlanarMapBoundaryLooptrees.Maps.Coefficients
