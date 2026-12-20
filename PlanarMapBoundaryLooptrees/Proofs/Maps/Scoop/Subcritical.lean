module

public import PlanarMapBoundaryLooptrees.Proofs.Maps.Scoop.GeneratingFunctions
public import PlanarMapBoundaryLooptrees.Defs.Offspring
import Mathlib.Algebra.Order.Floor.Semifield

/-! The finite-variance critical offspring law in the subcritical map regime. -/

@[expose] public section

noncomputable section

open BGW BGW.LocallyFinite Filter Set MeasureTheory
open scoped ENNReal NNReal Topology

namespace PlanarMapBoundaryLooptrees.Maps.Scoop

open Analytic Coefficients

variable {q : ℕ → ℝ≥0}

/-- Subcritical map weights give a uniform lower bound on the odd progeny masses. -/
theorem reducedProgenyPMF_lower (hq : IsSubcriticalWeight q) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 0 < k →
      c / (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1)) ≤
        (reducedProgenyPMF hq.1 (2 * k + 1)).toReal := by
  let a := (freePartition q)⁻¹.toReal
  let d := 1 - (auxiliaryMean hq.1).toReal
  have ha : 0 < a := ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr (freePerimeterPartition_ne_top hq.1))
    (ENNReal.inv_ne_top.mpr (freePerimeter_admissibility hq.1).partition_pos.ne')
  have hd : 0 < d := sub_pos.mpr (by
    simpa only [ENNReal.toReal_one] using (ENNReal.toReal_lt_toReal
      ((auxiliaryMean_lt_one hq).trans ENNReal.one_lt_top).ne ENNReal.one_ne_top).mpr
      (auxiliaryMean_lt_one hq))
  have hZ : 0 < (zq q : ℝ) := NNReal.coe_pos.mpr (zero_lt_one.trans_le (one_le_zq hq.1))
  refine ⟨a * (zq q : ℝ) * d / 2, by positivity, ?_⟩
  intro k hk
  rw [reducedProgenyPMF_apply, bienaymeLaw_reducedOffspring_sizeEvent,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal,
    mul_comm ((rq q : ℝ) ^ k), tilted_perimeterCoefficient_eq hq.1 hk]
  have h₁ := (centralBinomialRatio_bounds k).1
  have h₂ : d ≤ d + perimeterMomentCorrection hq.1 k :=
    le_add_of_nonneg_right (perimeterMomentCorrection_bounds hq.1 k).1
  calc
    _ = a * (((1 / 2) / Real.sqrt ((k : ℝ) + 1)) * ((zq q : ℝ) / ((k : ℝ) + 1)) * d) := by
      rw [div_mul_div_comm]
      ring
    _ ≤ _ := by
      have hn : 0 ≤ centralBinomialRatio k := (by positivity : 0 ≤ (1 / 2) / Real.sqrt ((k : ℝ) + 1)).trans h₁
      gcongr

private theorem pow_le_half_of_inv_le_cast {z : ℝ} (hz : z ∈ Ico 0 1) {n : ℕ}
    (hn : (1 - z)⁻¹ ≤ (n : ℝ)) : z ^ n ≤ 1 / 2 := by
  let v := 1 - z
  have hv : 0 < v := sub_pos.mpr hz.2
  have h : 1 ≤ (n : ℝ) * v := by
    have := mul_le_mul_of_nonneg_right hn hv.le
    rwa [inv_mul_cancel₀ hv.ne'] at this
  have hb : (2 : ℝ) ≤ (1 + v) ^ n :=
    (by linarith only [h] : (2 : ℝ) ≤ 1 + (n : ℝ) * v).trans
      (one_add_mul_le_pow (by linarith only [hv]) n)
  have hz' : z ≤ (1 + v)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity)]
    dsimp [v]
    nlinarith
  calc
    z ^ n ≤ ((1 + v)⁻¹) ^ n := pow_le_pow_left₀ hz.1 hz' n
    _ = ((1 + v) ^ n)⁻¹ := inv_pow _ _
    _ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) hb

/-- Subcritical map weights give a square-root lower bound for the progeny PGF deficit. -/
theorem progenyGF_deficit_lower (hq : IsSubcriticalWeight q) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ Ico (0 : ℝ) 1, c * Real.sqrt (1 - z) ≤ 1 - progenyGF hq.1 z := by
  obtain ⟨c, hc, hbound⟩ := reducedProgenyPMF_lower hq
  refine ⟨c / 8, by positivity, fun z hz => ?_⟩
  let v := 1 - z
  let N := ⌈v⁻¹⌉₊
  let f (i : ℕ) := 2 * (N + i) + 1
  let p := reducedProgenyPMF hq.1
  let b (i : ℕ) := (p i).toReal * (1 - z ^ i)
  have h01 : z ∈ Icc 0 1 := ⟨hz.1, hz.2.le⟩
  have hv : 0 < v := sub_pos.mpr hz.2
  have hi : 1 ≤ v⁻¹ := one_le_inv₀ hv |>.mpr (by dsimp [v]; linarith only [hz.1])
  have hN : 0 < N := by
    have := (Nat.le_ceil (v⁻¹)).trans' hi
    exact_mod_cast zero_lt_one.trans_le this
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNbound : (N : ℝ) ≤ 2 * v⁻¹ := Nat.ceil_le_two_mul (by linarith only [hi])
  have hsum : Summable b := by
    simpa only [b, mul_sub, mul_one] using
      (ENNReal.summable_toReal (f := p) (p.tsum_coe ▸ ENNReal.one_ne_top)).sub
        (summable_probabilityGF p h01)
  have hb (i : ℕ) : 0 ≤ b i :=
    mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (pow_le_one₀ hz.1 hz.2.le))
  have hf : Function.Injective f := by
    intro i j h
    dsimp [f] at h
    omega
  have hterm (i : ℕ) (hi' : i ∈ Finset.range N) : c / (4 * (N : ℝ) * Real.sqrt (2 * N)) ≤ b (f i) := by
    have hik : i < N := Finset.mem_range.mp hi'
    have hni : (N : ℝ) ≤ f i := by exact_mod_cast (show N ≤ f i by dsimp [f]; omega)
    have hlarge := pow_le_half_of_inv_le_cast hz ((Nat.le_ceil (v⁻¹)).trans hni)
    have hni' : (N + i : ℕ) + 1 ≤ 2 * N := by omega
    have hreal : ((N + i : ℕ) : ℝ) + 1 ≤ 2 * (N : ℝ) := by exact_mod_cast hni'
    have hmass := hbound (N + i) (by omega)
    change c / ((((N + i : ℕ) : ℝ) + 1) * Real.sqrt (((N + i : ℕ) : ℝ) + 1)) ≤
      (p (f i)).toReal at hmass
    have hdenom : 0 < (((N + i : ℕ) : ℝ) + 1) * Real.sqrt (((N + i : ℕ) : ℝ) + 1) := by positivity
    calc
      _ = c / (2 * (N : ℝ) * Real.sqrt (2 * N)) * (1 / 2) := by ring
      _ ≤ (p (f i)).toReal * (1 / 2) := by
        apply mul_le_mul_of_nonneg_right _ (by norm_num)
        apply le_trans _ hmass
        exact div_le_div_of_nonneg_left hc.le hdenom (mul_le_mul hreal
          (Real.sqrt_le_sqrt hreal) (Real.sqrt_nonneg _) (by positivity))
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hlarge]) ENNReal.toReal_nonneg
  have hblock :
      c / (4 * Real.sqrt (2 * (N : ℝ))) ≤ 1 - progenyGF hq.1 z := by
    rw [progenyGF, one_sub_probabilityGF p h01]
    calc
      _ = ∑ i ∈ Finset.range N, c / (4 * (N : ℝ) * Real.sqrt (2 * N)) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
      _ ≤ ∑ i ∈ Finset.range N, b (f i) := Finset.sum_le_sum hterm
      _ ≤ ∑' i, b i := by
        rw [← Finset.sum_image (fun _ _ _ _ h => hf h)]
        exact hsum.sum_le_tsum _ (fun i _ => hb i)
  have hsqrt : Real.sqrt (2 * (N : ℝ)) * Real.sqrt v ≤ 2 := by
    rw [← sq_le_sq₀ (by positivity) (by norm_num : (0 : ℝ) ≤ 2), mul_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt hv.le]
    have h := mul_le_mul_of_nonneg_right hNbound hv.le
    rw [mul_assoc, inv_mul_cancel₀ hv.ne', mul_one] at h
    linarith only [h]
  apply le_trans _ hblock
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = c * (Real.sqrt (2 * (N : ℝ)) * Real.sqrt v) / 2 := by dsimp [v]; ring
    _ ≤ c := by linarith only [mul_le_mul_of_nonneg_left hsqrt hc.le]

end PlanarMapBoundaryLooptrees.Maps.Scoop
