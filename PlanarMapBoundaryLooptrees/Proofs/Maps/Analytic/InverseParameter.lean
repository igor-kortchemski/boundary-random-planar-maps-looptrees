module

public import PlanarMapBoundaryLooptrees.Proofs.Maps.Analytic.AuxiliaryOffspring
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! The inverse parameter for the leaf-marked tree partition in Equation (14). -/

@[expose] public section

noncomputable section

open Set
open scoped ENNReal NNReal

namespace PlanarMapBoundaryLooptrees.Maps.Analytic

variable {q : ℕ → ℝ≥0}

/-- The real leaf-marked partition used in the perimeter integral. -/
def leafMarkedPartitionReal (q : ℕ → ℝ≥0) (u : ℝ) : ℝ :=
  (leafMarkedPartition q (ENNReal.ofReal u)).toReal

/-- The inverse parameter `Y(x) = x - ∑_{j≥1} b_j x^j` on the admissible interval. -/
def inverseLeafParameter (q : ℕ → ℝ≥0) (x : ℝ) : ℝ :=
  x - ∑' j : ℕ, (bCoeff q (j + 1) : ℝ) * x ^ (j + 1)

private def powerTerm (q : ℕ → ℝ≥0) (x : ℝ) (j : ℕ) : ℝ :=
  (bCoeff q (j + 1) : ℝ) * x ^ (j + 1)

private def slopeTerm (q : ℕ → ℝ≥0) (j : ℕ) : ℝ :=
  ((j : ℝ) + 1) * ((bCoeff q (j + 1) : ℝ) * (zq q : ℝ) ^ j)

private theorem slope_hasSum (hq : IsAdmissible q) :
    HasSum (slopeTerm q) (auxiliaryMean hq).toReal := by
  let f (j : ℕ) := ((j + 1 : ℕ) : ℝ≥0∞) * auxiliaryOffspring hq (j + 1)
  have he : auxiliaryMean hq = ∑' j, f j := by
    rw [auxiliaryMean, tsum_eq_zero_add' ENNReal.summable, Nat.cast_zero, zero_mul, zero_add]
  have hfinite : (∑' j, f j) ≠ ∞ :=
    he ▸ ne_top_of_le_ne_top ENNReal.one_ne_top (auxiliaryMean_le_one hq)
  have hterm (j : ℕ) : f j ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top (j + 1)) ((auxiliaryOffspring hq).apply_ne_top _)
  have h := ENNReal.hasSum_toReal hfinite
  rw [← ENNReal.tsum_toReal_eq hterm, ← he] at h
  convert h using 1
  ext j
  simp only [f, slopeTerm, ENNReal.toReal_mul, ENNReal.toReal_natCast, auxiliaryOffspring_succ,
    ENNReal.coe_toReal, NNReal.coe_mul, NNReal.coe_pow]
  rw [Nat.cast_succ]

private theorem powerTerm_nonneg {x : ℝ} (hx : 0 ≤ x) (j : ℕ) : 0 ≤ powerTerm q x j := by
  unfold powerTerm
  positivity

private theorem powerTerm_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (j : ℕ) :
    powerTerm q x j ≤ powerTerm q y j :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy _) (NNReal.coe_nonneg _)

private theorem summable_powerTerm_endpoint (hq : IsAdmissible q) :
    Summable (powerTerm q (zq q)) := by
  refine Summable.of_nonneg_of_le (powerTerm_nonneg (NNReal.coe_nonneg _)) ?_
    ((slope_hasSum hq).summable.mul_left (zq q : ℝ))
  intro j
  have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg j)
  calc
    _ = (zq q : ℝ) * ((bCoeff q (j + 1) : ℝ) * (zq q : ℝ) ^ j) := by
      unfold powerTerm
      rw [pow_succ]
      ring
    _ ≤ _ := by
      unfold slopeTerm
      grw [← hj]
      simp

private theorem summable_powerTerm (hq : IsAdmissible q) {x : ℝ} (hx : x ∈ Icc 0 (zq q : ℝ)) :
    Summable (powerTerm q x) :=
  Summable.of_nonneg_of_le (powerTerm_nonneg hx.1) (powerTerm_le hx.1 hx.2)
    (summable_powerTerm_endpoint hq)

/-- M5. The inverse parameter is continuous on the entire admissible interval. -/
theorem continuousOn_inverseLeafParameter (hq : IsAdmissible q) :
    ContinuousOn (inverseLeafParameter q) (Icc 0 (zq q : ℝ)) := by
  apply continuousOn_id.sub
  refine continuousOn_tsum (fun j => ?_) (summable_powerTerm_endpoint hq) (fun j x hx => ?_)
  · exact (continuous_const.mul (continuous_id.pow (j + 1))).continuousOn
  · change ‖powerTerm q x j‖ ≤ powerTerm q (zq q) j
    rw [Real.norm_eq_abs, abs_of_nonneg (powerTerm_nonneg hx.1 j)]
    exact powerTerm_le hx.1 hx.2 j

private theorem pow_sub_pow_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (j : ℕ) :
    y ^ (j + 1) - x ^ (j + 1) ≤ (y - x) * ((j : ℝ) + 1) * y ^ j := by
  have hy : 0 ≤ y := hx.trans hxy
  induction j with
  | zero => simp
  | succ j ih =>
    have hb := mul_le_mul_of_nonneg_left ih hy
    have hc := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy (j + 1)) (sub_nonneg.mpr hxy)
    calc
      _ = y * (y ^ (j + 1) - x ^ (j + 1)) + (y - x) * x ^ (j + 1) := by
        rw [pow_succ y (j + 1), pow_succ x (j + 1)]
        ring
      _ ≤ y * ((y - x) * ((j : ℝ) + 1) * y ^ j) + (y - x) * y ^ (j + 1) :=
        add_le_add hb hc
      _ = _ := by rw [Nat.cast_succ, pow_succ y j]; ring

private theorem pow_sub_pow_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) {j : ℕ} (hj : j ≠ 0) :
    y ^ (j + 1) - x ^ (j + 1) < (y - x) * ((j : ℝ) + 1) * y ^ j := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  have hb := mul_le_mul_of_nonneg_left (pow_sub_pow_le hx hxy.le j) (hx.trans hxy.le)
  have hc := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx (Nat.succ_ne_zero j)) (sub_pos.mpr hxy)
  calc
    _ = y * (y ^ (j + 1) - x ^ (j + 1)) + (y - x) * x ^ (j + 1) := by
      rw [pow_succ y (j + 1), pow_succ x (j + 1)]
      ring
    _ < y * ((y - x) * ((j : ℝ) + 1) * y ^ j) + (y - x) * y ^ (j + 1) :=
      add_lt_add_of_le_of_lt hb hc
    _ = _ := by rw [Nat.cast_succ, pow_succ y j]; ring

private theorem secant_bound {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ (zq q : ℝ)) (j : ℕ) :
    powerTerm q y j - powerTerm q x j ≤ (y - x) * slopeTerm q j := by
  unfold powerTerm slopeTerm
  rw [← mul_sub]
  calc
    _ ≤ (bCoeff q (j + 1) : ℝ) * ((y - x) * ((j : ℝ) + 1) * y ^ j) :=
      mul_le_mul_of_nonneg_left (pow_sub_pow_le hx hxy j) (NNReal.coe_nonneg _)
    _ ≤ _ := by
      have hp := pow_le_pow_left₀ (hx.trans hxy) hy j
      grw [hp]
      ring_nf
      rfl

private theorem secant_strict {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ (zq q : ℝ))
    {j : ℕ} (hj : j ≠ 0) (hb : 0 < (bCoeff q (j + 1) : ℝ)) :
    powerTerm q y j - powerTerm q x j < (y - x) * slopeTerm q j := by
  unfold powerTerm slopeTerm
  rw [← mul_sub]
  calc
    _ < (bCoeff q (j + 1) : ℝ) * ((y - x) * ((j : ℝ) + 1) * y ^ j) :=
      mul_lt_mul_of_pos_left (pow_sub_pow_lt hx hxy hj) hb
    _ ≤ _ := by
      have hp := pow_le_pow_left₀ (hx.trans hxy.le) hy j
      grw [hp]
      ring_nf
      rfl

private theorem slope_tsum_lt_one_of_vanishing (hq : IsAdmissible q)
    (h : ∀ j : ℕ, ¬ 0 < (bCoeff q (j + 2) : ℝ)) : (∑' j, slopeTerm q j) < 1 := by
  have hz (j : ℕ) : slopeTerm q (j + 1) = 0 := by
    have hb : (bCoeff q (j + 2) : ℝ) = 0 := le_antisymm (le_of_not_gt (h j)) (NNReal.coe_nonneg _)
    unfold slopeTerm
    rw [show j + 1 + 1 = j + 2 by rfl, hb, zero_mul, mul_zero]
  have hsingle : (∑' j, slopeTerm q j) = slopeTerm q 0 := by
    refine tsum_eq_single 0 fun j hj => ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    exact hz j
  rw [hsingle]
  have hle : auxiliaryOffspring hq 1 ≤ 1 := PMF.coe_le_one _ _
  have hlt := lt_of_le_of_ne hle (auxiliaryOffspring_one_ne_one hq)
  have he := (ENNReal.toReal_lt_toReal (hle.trans_lt ENNReal.one_lt_top).ne
    ENNReal.one_ne_top).mpr hlt
  rw [auxiliaryOffspring_succ hq 0, pow_zero, mul_one, ENNReal.coe_toReal, ENNReal.toReal_one] at he
  simpa only [slopeTerm, Nat.cast_zero, zero_add, pow_zero, mul_one, one_mul] using he

/-- M5. The inverse parameter is strictly increasing, including at the critical endpoint. -/
theorem strictMonoOn_inverseLeafParameter (hq : IsAdmissible q) :
    StrictMonoOn (inverseLeafParameter q) (Icc 0 (zq q : ℝ)) := by
  intro x hx y hy hxy
  have hs := slope_hasSum hq
  have hsle : (∑' j, slopeTerm q j) ≤ 1 := by
    rw [hs.tsum_eq]
    simpa only [ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top (auxiliaryMean_le_one hq)
  have hsub := (summable_powerTerm hq hy).tsum_sub (summable_powerTerm hq hx)
  have hnonneg j : 0 ≤ powerTerm q y j - powerTerm q x j :=
    sub_nonneg.mpr (powerTerm_le hx.1 hxy.le j)
  have hb := secant_bound hx.1 hxy.le hy.2
  have hlt : (∑' j, (powerTerm q y j - powerTerm q x j)) < y - x := by
    by_cases h : ∃ j : ℕ, 0 < (bCoeff q (j + 2) : ℝ)
    · obtain ⟨j, hj⟩ := h
      have hterm := secant_strict hx.1 hxy hy.2 (Nat.succ_ne_zero j) hj
      have hsum := Summable.tsum_lt_tsum_of_nonneg hnonneg hb hterm
        (hs.summable.mul_left (y - x))
      rw [tsum_mul_left] at hsum
      exact hsum.trans_le (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hsle (sub_nonneg.mpr hxy.le))
    · have hsmall := slope_tsum_lt_one_of_vanishing hq (not_exists.mp h)
      have hle := Summable.tsum_le_tsum hb
        ((summable_powerTerm hq hy).sub (summable_powerTerm hq hx)) (hs.summable.mul_left (y - x))
      rw [tsum_mul_left] at hle
      exact hle.trans_lt (by simpa only [mul_one] using mul_lt_mul_of_pos_left hsmall (sub_pos.mpr hxy))
  rw [hsub] at hlt
  change x - (∑' j, powerTerm q x j) < y - (∑' j, powerTerm q y j)
  linarith only [hlt]

private theorem tsum_powerTerm_eq (q : ℕ → ℝ≥0) (x : ℝ≥0) :
    (∑' j, powerTerm q (x : ℝ) j) = ((x : ℝ≥0∞) * fq q x).toReal := by
  rw [fq, ← ENNReal.tsum_mul_left, ENNReal.tsum_toReal_eq
    (fun _ => ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)]
  refine tsum_congr fun j => ?_
  simp only [powerTerm, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_mul, NNReal.coe_pow,
    pow_succ']
  ac_rfl

/-- M5. The left endpoint of the inverse parameter is zero. -/
theorem inverseLeafParameter_zero (q : ℕ → ℝ≥0) : inverseLeafParameter q 0 = 0 := by
  simp [inverseLeafParameter, zero_pow (Nat.succ_ne_zero _)]

private theorem inverseLeafParameter_eq_of_partition {u : ℝ≥0∞} {x : ℝ≥0}
    (hu : u ≠ ∞) (hf : fq q x ≠ ∞) (hx : leafMarkedPartition q u = x) :
    inverseLeafParameter q (x : ℝ) = u.toReal := by
  have he := congrArg ENNReal.toReal (leafMarkedPartition_eq q hx)
  rw [ENNReal.coe_toReal, ENNReal.toReal_add hu (ENNReal.mul_ne_top ENNReal.coe_ne_top hf)] at he
  change (x : ℝ) - (∑' j, powerTerm q (x : ℝ) j) = u.toReal
  rw [tsum_powerTerm_eq, he, add_sub_cancel_right]

/-- M5. The right endpoint of the inverse parameter is one. -/
theorem inverseLeafParameter_zq (hq : IsAdmissible q) : inverseLeafParameter q (zq q) = 1 := by
  simpa only [ENNReal.toReal_one] using inverseLeafParameter_eq_of_partition
    ENNReal.one_ne_top (fq_zq_lt_top hq).ne (leafMarkedPartition_one hq)

/-- The real leaf-marked partition maps the unit interval into the admissible interval. -/
theorem mapsTo_leafMarkedPartitionReal (hq : IsAdmissible q) :
    MapsTo (leafMarkedPartitionReal q) (Icc 0 1) (Icc 0 (zq q : ℝ)) := by
  intro u hu
  have h := leafMarkedPartition_le_zq hq (ENNReal.ofReal_le_one.mpr hu.2)
  exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono ENNReal.coe_ne_top h⟩

/-- M5. On the unit interval, applying the inverse parameter to the partition recovers the marker. -/
theorem inverseLeafParameter_leafMarkedPartitionReal (hq : IsAdmissible q) {u : ℝ}
    (hu : u ∈ Icc 0 1) : inverseLeafParameter q (leafMarkedPartitionReal q u) = u := by
  let x := (leafMarkedPartition q (ENNReal.ofReal u)).toNNReal
  have hxz := leafMarkedPartition_le_zq hq (ENNReal.ofReal_le_one.mpr hu.2)
  have hx : leafMarkedPartition q (ENNReal.ofReal u) = x :=
    (ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top hxz)).symm
  have hf : fq q x ≠ ∞ := by
    refine ne_top_of_le_ne_top (fq_zq_lt_top hq).ne ?_
    have hle : x ≤ zq q := ENNReal.coe_le_coe.mp (hx ▸ hxz)
    exact ENNReal.tsum_le_tsum fun j => ENNReal.coe_le_coe.mpr
      (mul_le_mul_right (pow_le_pow_left' hle j) _)
  have he := inverseLeafParameter_eq_of_partition ENNReal.ofReal_ne_top hf hx
  simpa only [x, ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_ofReal hu.1,
    leafMarkedPartitionReal] using he

/-- The inverse parameter maps the admissible interval into the unit interval. -/
theorem mapsTo_inverseLeafParameter (hq : IsAdmissible q) :
    MapsTo (inverseLeafParameter q) (Icc 0 (zq q : ℝ)) (Icc 0 1) := by
  intro x hx
  have hm := (strictMonoOn_inverseLeafParameter hq).monotoneOn
  refine ⟨?_, ?_⟩
  · rw [← inverseLeafParameter_zero q]
    exact hm ⟨le_rfl, NNReal.coe_nonneg _⟩ hx hx.1
  · rw [← inverseLeafParameter_zq hq]
    exact hm hx ⟨NNReal.coe_nonneg _, le_rfl⟩ hx.2

/-- M5. On the admissible interval the partition applied to the inverse parameter recovers `x`. -/
theorem leafMarkedPartitionReal_inverseLeafParameter (hq : IsAdmissible q) {x : ℝ}
    (hx : x ∈ Icc 0 (zq q : ℝ)) :
    leafMarkedPartitionReal q (inverseLeafParameter q x) = x := by
  have hy := mapsTo_inverseLeafParameter hq hx
  exact (strictMonoOn_inverseLeafParameter hq).injOn (mapsTo_leafMarkedPartitionReal hq hy) hx
    (inverseLeafParameter_leafMarkedPartitionReal hq hy)

end PlanarMapBoundaryLooptrees.Maps.Analytic
