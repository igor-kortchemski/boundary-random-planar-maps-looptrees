module

public import PlanarMapBoundaryLooptrees.Proofs.Maps.Scoop.GeneratingFunctions
import Mathlib.Analysis.Normed.Group.Tannery

/-! The auxiliary face law and generic critical perimeter coefficient asymptotics. -/

@[expose] public section

noncomputable section

open BGW MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace PlanarMapBoundaryLooptrees.Maps.Scoop

open Analytic Coefficients

variable {q : ℕ → ℝ≥0}

/-- Critical map weights give a positive face-law normalizer. -/
theorem fq_zq_pos_of_critical (hq : IsCriticalWeight q) : 0 < fq q (zq q) := by
  by_contra! h
  have he : fq q (zq q) = 0 := nonpos_iff_eq_zero.mp h
  have hz (j : ℕ) : bCoeff q (j + 1) * zq q ^ j = 0 := by
    have hh := ENNReal.tsum_eq_zero.mp he j
    exact ENNReal.coe_eq_zero.mp hh
  have hm : meanProduct q = 0 := by
    apply ENNReal.tsum_eq_zero.mpr
    intro j
    simp only [pow_succ, ← mul_assoc, mul_assoc (j : ℝ≥0), hz, mul_zero, zero_mul,
      ENNReal.coe_zero]
  exact one_ne_zero (hq.2.symm.trans hm)

/-- R4a. Face-degree atoms are the positive auxiliary offspring atoms shifted down by one
and normalized. -/
theorem faceDegreeLaw_singleton (hq : IsAdmissible q) (j : ℕ) :
    faceDegreeLaw q {j} = auxiliaryOffspring hq (j + 1) / fq q (zq q) := by
  rw [faceDegreeLaw, Measure.sum_smul_dirac_singleton, auxiliaryOffspring_succ]

/-- R4a. The face-degree law of a critical map is a probability measure. -/
theorem faceDegreeLaw_isProbabilityMeasure (hq : IsCriticalWeight q) :
    IsProbabilityMeasure (faceDegreeLaw q) := by
  constructor
  rw [faceDegreeLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
  simp_rw [div_eq_mul_inv, ENNReal.tsum_mul_right]
  change fq q (zq q) * (fq q (zq q))⁻¹ = 1
  exact ENNReal.mul_inv_cancel (fq_zq_pos_of_critical hq).ne' (fq_zq_lt_top hq.1).ne

private def factorialTerm {q : ℕ → ℝ≥0} (hq : IsAdmissible q) (j : ℕ) : ℝ :=
  ((j : ℝ) + 1) * (j : ℝ) * (auxiliaryOffspring hq (j + 1)).toReal

private theorem fq_zq_le_one (hq : IsAdmissible q) : fq q (zq q) ≤ 1 := by
  rw [(zq_mem hq).2, ← ENNReal.coe_one]
  exact ENNReal.coe_le_coe.mpr tsub_le_self

/-- The generic critical assumption gives a finite factorial second moment for the
auxiliary offspring law. -/
theorem summable_auxiliaryOffspring_factorial (hq : IsGenericCritical q) :
    Summable (fun j : ℕ => ((j : ℝ) + 1) * (j : ℝ) * (auxiliaryOffspring hq.1.1 (j + 1)).toReal) := by
  let p := auxiliaryOffspring hq.1.1
  have hface (j : ℕ) : p (j + 1) ≤ faceDegreeLaw q {j} := by
    rw [faceDegreeLaw_singleton hq.1.1, div_eq_mul_inv]
    have h := ENNReal.inv_le_inv.mpr (fq_zq_le_one hq.1.1)
    rw [inv_one] at h
    simpa only [mul_one] using mul_le_mul_right h (p (j + 1))
  have hs := hq.2
  rw [lintegral_countable'] at hs
  have hterm (j : ℕ) : (((j : ℕ) : ℝ≥0∞) + 1) * j * p (j + 1) ≤
      2 * ((j : ℝ≥0∞) ^ 2 * faceDegreeLaw q {j}) := by
    cases j with
    | zero => simp
    | succ j =>
      have h1 : (1 : ℝ≥0∞) ≤ (j + 1 : ℕ) := by exact_mod_cast Nat.succ_pos j
      calc
        _ ≤ ((j + 1 : ℕ) + ((j + 1 : ℕ) : ℝ≥0∞)) * (j + 1 : ℕ) * faceDegreeLaw q {j + 1} := by
          gcongr
          exact hface (j + 1)
        _ = _ := by ring
  have hfin : (∑' j : ℕ, (((j : ℕ) : ℝ≥0∞) + 1) * j * p (j + 1)) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hterm)
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (by norm_num) hs.ne
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.natCast_ne_top _) ENNReal.one_ne_top,
    ENNReal.toReal_natCast, ENNReal.toReal_one] using ENNReal.summable_toReal hfin

private theorem factorialTerm_tsum_pos (hq : IsGenericCritical q) :
    0 < ∑' j, factorialTerm hq.1.1 j := by
  by_contra! h
  have h0 (j : ℕ) : factorialTerm hq.1.1 j = 0 := by
    apply le_antisymm _ (by unfold factorialTerm; positivity)
    exact ((summable_auxiliaryOffspring_factorial hq).le_tsum j
      (fun i _ => by positivity)).trans h
  have hz (j : ℕ) : auxiliaryOffspring hq.1.1 (j + 2) = 0 := by
    have hm := h0 (j + 1)
    have hc : ((↑(j + 1) : ℝ) + 1) * ↑(j + 1) ≠ 0 := by positivity
    have hr := (mul_eq_zero.mp hm).resolve_left hc
    exact ((ENNReal.toReal_eq_zero_iff _).mp hr).resolve_right ((auxiliaryOffspring hq.1.1).apply_ne_top _)
  have he : auxiliaryMean hq.1.1 = auxiliaryOffspring hq.1.1 1 := by
    rw [auxiliaryMean, tsum_eq_zero_add' ENNReal.summable, tsum_eq_zero_add' ENNReal.summable]
    simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul, hz, mul_zero, tsum_zero, add_zero]
  have hm := auxiliaryOffspring_isCritical hq.1
  change auxiliaryMean hq.1.1 = 1 at hm
  exact auxiliaryOffspring_one_ne_one hq.1.1 (he.symm.trans hm)

/-- R4b. The generic critical moment correction multiplied by the half-perimeter converges
to the strictly positive factorial second moment. -/
theorem tendsto_mul_perimeterMomentCorrection (hq : IsGenericCritical q) :
    Tendsto (fun k : ℕ => (k : ℝ) * perimeterMomentCorrection hq.1.1 k) atTop
      (𝓝 (∑' j : ℕ, ((j : ℝ) + 1) * (j : ℝ) * (auxiliaryOffspring hq.1.1 (j + 1)).toReal)) := by
  let f := factorialTerm hq.1.1
  have he (k : ℕ) : (k : ℝ) * perimeterMomentCorrection hq.1.1 k =
      ∑' j, f j * ((k : ℝ) / ((k : ℝ) + ((j : ℝ) + 1))) := by
    rw [perimeterMomentCorrection, ← tsum_mul_left]
    apply tsum_congr fun j => ?_
    dsimp [f, factorialTerm]
    ring
  simp_rw [he]
  refine tendsto_tsum_of_dominated_convergence (bound := f)
    (summable_auxiliaryOffspring_factorial hq) (fun j => ?_) ?_
  · have hh : Tendsto (fun k : ℕ => (k : ℝ) / ((k : ℝ) + ((j : ℝ) + 1))) atTop (𝓝 1) := by
      have hinv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
      have ht := ((tendsto_const_nhds (x := (1 : ℝ))).add
        (hinv.const_mul ((j : ℝ) + 1))).inv₀ (by norm_num : (1 + ((j : ℝ) + 1) * 0) ≠ 0)
      have hh : Tendsto (fun k : ℕ => (k : ℝ) / ((k : ℝ) + ((j : ℝ) + 1))) atTop
          (𝓝 ((1 + ((j : ℝ) + 1) * 0)⁻¹)) := by
        refine ht.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
        have hK : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
        dsimp only [Function.comp_def]
        field_simp
      simpa only [mul_zero, add_zero, inv_one] using hh
    simpa only [mul_one, f, factorialTerm] using hh.const_mul (f j)
  · filter_upwards with k j
    have hval : 0 ≤ f j := by dsimp [f, factorialTerm]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hval (by positivity))]
    exact mul_le_of_le_one_right hval ((div_le_one (by positivity)).mpr
      (le_add_of_nonneg_right (by positivity)))

/-- R4b. In the generic critical case, odd progeny masses have exponent minus five halves. -/
theorem genericCritical_progenyCoefficients (hq : IsGenericCritical q) :
    ∃ C : ℝ, 0 < C ∧ Tendsto (fun k : ℕ =>
      (k : ℝ) ^ (5 / 2 : ℝ) * (reducedProgenyPMF hq.1.1 (2 * k + 1)).toReal)
      atTop (𝓝 C) := by
  obtain ⟨D, hD, hDlim, _⟩ := exists_tendsto_centralBinomialRatio
  let a := (freePartition q)⁻¹.toReal
  let Z := (zq q : ℝ)
  let H := ∑' j, factorialTerm hq.1.1 j
  have ha : 0 < a := ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr (freePerimeterPartition_ne_top hq.1.1))
    (ENNReal.inv_ne_top.mpr (freePerimeter_admissibility hq.1.1).partition_pos.ne')
  have hZ : 0 < Z := NNReal.coe_pos.mpr (zero_lt_one.trans_le (one_le_zq hq.1.1))
  have hH : 0 < H := factorialTerm_tsum_pos hq
  have hkdiv : Tendsto (fun k : ℕ => (k : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 1) := by
    have ht := (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop))
    have hh := (tendsto_const_nhds (x := (1 : ℝ))).sub ht
    simpa only [sub_zero] using hh.congr (fun k => by dsimp only [Function.comp_def]; field_simp; ring)
  refine ⟨a * Z * (D * 1 * H), by positivity, ?_⟩
  apply (((hDlim.mul hkdiv).mul (tendsto_mul_perimeterMomentCorrection hq)).const_mul (a * Z)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hm := auxiliaryOffspring_isCritical hq.1
  change auxiliaryMean hq.1.1 = 1 at hm
  rw [reducedProgenyPMF_apply, bienaymeLaw_reducedOffspring_sizeEvent, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, mul_comm ((rq q : ℝ) ^ k),
    tilted_perimeterCoefficient_eq hq.1.1 hk, hm, ENNReal.toReal_one, sub_self, zero_add]
  have hK : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [Real.sqrt_eq_rpow, show (5 / 2 : ℝ) = 1 / 2 + 2 by norm_num,
    Real.rpow_add hK, Real.rpow_two]
  dsimp only [a, Z]
  field_simp

end PlanarMapBoundaryLooptrees.Maps.Scoop
