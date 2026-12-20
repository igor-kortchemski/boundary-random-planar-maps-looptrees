module

public import PlanarMapBoundaryLooptrees.Proofs.Maps.Analytic.AdmissibleWeights
public import BGW.OffspringCriticality
import BGW.LocallyFinite.Atoms
import BGW.LocallyFinite.Supercritical

/-! The auxiliary offspring law of Lemma 2.1 and its mean. -/

@[expose] public section

noncomputable section

open BGW MeasureTheory
open scoped ENNReal NNReal

namespace PlanarMapBoundaryLooptrees.Maps.Analytic

variable {q : ℕ → ℝ≥0}

private theorem zq_coe_ne_zero (hq : IsAdmissible q) : (zq q : ℝ≥0∞) ≠ 0 :=
  ENNReal.coe_ne_zero.mpr (zero_lt_one.trans_le (one_le_zq hq)).ne'

/-- M4. The auxiliary offspring law with mass at zero `1 / Z_q` and positive-degree
mass `b_j Z_q^(j-1)`. -/
def auxiliaryOffspring (hq : IsAdmissible q) : PMF ℕ :=
  ⟨(fun
      | 0 => (zq q : ℝ≥0∞)⁻¹
      | j + 1 => (bCoeff q (j + 1) * zq q ^ j : ℝ≥0)), by
    apply ENNReal.summable.hasSum_iff.mpr
    rw [tsum_eq_zero_add' ENNReal.summable]
    change (zq q : ℝ≥0∞)⁻¹ + fq q (zq q) = 1
    have hz : (zq q)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_zq hq)
    rw [(zq_mem hq).2, ← ENNReal.coe_inv (ENNReal.coe_ne_zero.mp (zq_coe_ne_zero hq)),
      ← ENNReal.coe_add, add_comm, tsub_add_cancel_of_le hz, ENNReal.coe_one]⟩

/-- M4. The mass at zero of the auxiliary offspring law. -/
theorem auxiliaryOffspring_zero (hq : IsAdmissible q) :
    auxiliaryOffspring hq 0 = (zq q : ℝ≥0∞)⁻¹ := rfl

/-- M4. The mass at a positive degree of the auxiliary offspring law. -/
theorem auxiliaryOffspring_succ (hq : IsAdmissible q) (j : ℕ) :
    auxiliaryOffspring hq (j + 1) = ((bCoeff q (j + 1) * zq q ^ j : ℝ≥0) : ℝ≥0∞) := rfl

private theorem auxiliaryOffspring_tilt (hq : IsAdmissible q) (j : ℕ) :
    auxiliaryOffspring hq j =
      leafMarkedWeight q 1 j * ((zq q : ℝ≥0∞)⁻¹ * (zq q : ℝ≥0∞) ^ j) := by
  cases j with
  | zero => simp [auxiliaryOffspring_zero, leafMarkedWeight]
  | succ j =>
    rw [auxiliaryOffspring_succ, ENNReal.coe_mul, ENNReal.coe_pow, leafMarkedWeight,
      pow_succ']
    rw [← mul_assoc ((zq q : ℝ≥0∞)⁻¹), ENNReal.inv_mul_cancel (zq_coe_ne_zero hq)
      ENNReal.coe_ne_top, one_mul]

private theorem prod_tilt (w : ℕ → ℝ≥0∞) (Z : ℝ≥0∞) (ds : List ℕ) :
    (ds.map fun j => w j * (Z⁻¹ * Z ^ j)).prod =
      (ds.map w).prod * (Z⁻¹ ^ ds.length * Z ^ ds.sum) := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, List.sum_cons, pow_succ,
      pow_add, ih]
    ac_rfl

/-- M4. Tilting the degree weights scales every finite tree by the same factor. -/
theorem weight_auxiliaryOffspring (hq : IsAdmissible q) (t : PlaneTree) :
    t.weight (auxiliaryOffspring hq) = (zq q : ℝ≥0∞)⁻¹ * t.weight (leafMarkedWeight q 1) := by
  unfold PlaneTree.weight
  rw [show t.degrees.map (auxiliaryOffspring hq) =
    t.degrees.map (fun j => leafMarkedWeight q 1 j *
      ((zq q : ℝ≥0∞)⁻¹ * (zq q : ℝ≥0∞) ^ j)) from
    List.map_congr_left fun j _ => auxiliaryOffspring_tilt hq j]
  rw [prod_tilt, PlaneTree.length_degrees, ← PlaneTree.sum_degrees_add_one, pow_succ',
    mul_assoc ((zq q : ℝ≥0∞)⁻¹), ← mul_pow,
    ENNReal.inv_mul_cancel (zq_coe_ne_zero hq) ENNReal.coe_ne_top, one_pow, mul_one, mul_comm]

/-- M4. The finite-tree mass of the auxiliary law is one. -/
theorem tsum_weight_auxiliaryOffspring (hq : IsAdmissible q) :
    (∑' t : PlaneTree, t.weight (auxiliaryOffspring hq)) = 1 := by
  simp_rw [weight_auxiliaryOffspring hq]
  rw [ENNReal.tsum_mul_left]
  change (zq q : ℝ≥0∞)⁻¹ * leafMarkedPartition q 1 = 1
  rw [leafMarkedPartition_one hq, ENNReal.inv_mul_cancel (zq_coe_ne_zero hq) ENNReal.coe_ne_top]

/-- The extended first moment of the auxiliary law. -/
def auxiliaryMean (hq : IsAdmissible q) : ℝ≥0∞ :=
  ∑' j : ℕ, (j : ℝ≥0∞) * auxiliaryOffspring hq j

private theorem auxiliaryMean_le_one_and_mass_one_ne_one (hq : IsAdmissible q) :
    auxiliaryMean hq ≤ 1 ∧ auxiliaryOffspring hq 1 ≠ 1 := by
  let p := auxiliaryOffspring hq
  have hf : LocallyFinite.bienaymeLaw p.toMeasure {t | LocallyFinite.FiniteVertices t} = 1 := by
    rw [LocallyFinite.bienaymeLaw_finiteVertices]
    simpa only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] using
      tsum_weight_auxiliaryOffspring hq
  have h := (LocallyFinite.bienaymeLaw_finiteVertices_eq_one_iff p.toMeasure).mp hf
  rw [lintegral_countable'] at h
  simpa only [auxiliaryMean, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] using h

/-- M4. The auxiliary first moment is at most one, in particular it is finite. -/
theorem auxiliaryMean_le_one (hq : IsAdmissible q) : auxiliaryMean hq ≤ 1 :=
  (auxiliaryMean_le_one_and_mass_one_ne_one hq).1

/-- M4. The auxiliary law is nondegenerate in the sense required for extinction. -/
theorem auxiliaryOffspring_one_ne_one (hq : IsAdmissible q) : auxiliaryOffspring hq 1 ≠ 1 :=
  (auxiliaryMean_le_one_and_mass_one_ne_one hq).2

private theorem zq_mul_auxiliaryMean (hq : IsAdmissible q) :
    (zq q : ℝ≥0∞) * auxiliaryMean hq =
      (zq q : ℝ≥0∞) * fq q (zq q) + meanProduct q := by
  rw [auxiliaryMean, tsum_eq_zero_add' ENNReal.summable]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  rw [← ENNReal.tsum_mul_left, fq, ← ENNReal.tsum_mul_left, meanProduct, ← ENNReal.tsum_add]
  refine tsum_congr fun j => ?_
  rw [auxiliaryOffspring_succ]
  push_cast
  ring

private theorem meanProduct_ne_top (hq : IsAdmissible q) : meanProduct q ≠ ∞ := by
  have hfin : (zq q : ℝ≥0∞) * auxiliaryMean hq ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top (auxiliaryMean_le_one hq))
  rw [zq_mul_auxiliaryMean hq] at hfin
  exact fun h => hfin (by rw [h, add_top])

/-- M4. The auxiliary mean is `1 + (meanProduct q - 1) / Z_q` in real arithmetic. -/
theorem auxiliaryMean_toReal (hq : IsAdmissible q) :
    (auxiliaryMean hq).toReal = 1 + ((meanProduct q).toReal - 1) / (zq q : ℝ) := by
  have hz : (0 : ℝ) < (zq q : ℝ) := NNReal.coe_pos.mpr (zero_lt_one.trans_le (one_le_zq hq))
  have h := congrArg ENNReal.toReal (zq_mul_auxiliaryMean hq)
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (fq_zq_lt_top hq).ne)
      (meanProduct_ne_top hq)] at h
  have he := congrArg ENNReal.toReal (leafMarkedPartition_eq q (leafMarkedPartition_one hq))
  rw [ENNReal.coe_toReal, ENNReal.toReal_add ENNReal.one_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (fq_zq_lt_top hq).ne), ENNReal.toReal_one] at he
  field_simp
  nlinarith only [h, he]

/-- M4. The product of the two-type offspring means is at most one. -/
theorem meanProduct_le_one (hq : IsAdmissible q) : meanProduct q ≤ 1 := by
  have hz : (0 : ℝ) < (zq q : ℝ) := NNReal.coe_pos.mpr (zero_lt_one.trans_le (one_le_zq hq))
  have hm := ENNReal.toReal_mono ENNReal.one_ne_top (auxiliaryMean_le_one hq)
  rw [auxiliaryMean_toReal hq, ENNReal.toReal_one] at hm
  have h : (meanProduct q).toReal ≤ 1 := by
    have hh : ((meanProduct q).toReal - 1) / ↑(zq q) ≤ 0 := by linarith
    have := (div_le_iff₀ hz).mp hh
    simpa only [zero_mul, sub_nonpos] using this
  exact (ENNReal.toReal_le_toReal (meanProduct_ne_top hq) ENNReal.one_ne_top).mp (by simpa using h)

/-- M4. Critical map weights give a critical auxiliary offspring law. -/
theorem auxiliaryOffspring_isCritical (hq : IsCriticalWeight q) :
    BGW.StableTrees.IsCritical (auxiliaryOffspring hq.1) := by
  change auxiliaryMean hq.1 = 1
  have he := auxiliaryMean_toReal hq.1
  have hprod : (meanProduct q).toReal = 1 := by rw [hq.2, ENNReal.toReal_one]
  rw [hprod, sub_self, zero_div, add_zero] at he
  exact (ENNReal.toReal_eq_toReal_iff'
    (ne_top_of_le_ne_top ENNReal.one_ne_top (auxiliaryMean_le_one hq.1)) ENNReal.one_ne_top).mp
    (by simpa using he)

/-- M4. Subcritical map weights give an auxiliary first moment strictly below one. -/
theorem auxiliaryMean_lt_one (hq : IsSubcriticalWeight q) : auxiliaryMean hq.1 < 1 := by
  have hz : (0 : ℝ) < (zq q : ℝ) := NNReal.coe_pos.mpr (zero_lt_one.trans_le (one_le_zq hq.1))
  have hm := (ENNReal.toReal_lt_toReal (meanProduct_ne_top hq.1) ENNReal.one_ne_top).mpr hq.2
  rw [ENNReal.toReal_one] at hm
  have he := div_neg_of_neg_of_pos (sub_neg.mpr hm) hz
  exact (ENNReal.toReal_lt_toReal
    (ne_top_of_le_ne_top ENNReal.one_ne_top (auxiliaryMean_le_one hq.1)) ENNReal.one_ne_top).mp (by
      rw [auxiliaryMean_toReal hq.1, ENNReal.toReal_one]
      linarith)

end PlanarMapBoundaryLooptrees.Maps.Analytic
