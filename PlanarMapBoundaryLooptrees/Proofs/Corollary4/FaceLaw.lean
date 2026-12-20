module

public import PlanarMapBoundaryLooptrees.Proofs.Maps.Analytic.AuxiliaryOffspring

/-! The face degree law and its relation to the auxiliary offspring law in Corollary 4. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace PlanarMapBoundaryLooptrees.Corollary4.R4a

open Maps.Analytic

variable {q : ℕ → ℝ≥0}

/-- R4a. Criticality makes the face law's normalizing constant positive. -/
theorem fq_zq_pos (hq : IsCriticalWeight q) : 0 < fq q (zq q) := by
  by_contra! h
  have hz : fq q (zq q) = 0 := le_antisymm h bot_le
  have hterm := ENNReal.tsum_eq_zero.mp hz
  have hm : meanProduct q = 0 := by
    apply ENNReal.tsum_eq_zero.mpr
    intro j
    have hj := hterm j
    push_cast at hj ⊢
    rw [pow_succ, ← mul_assoc, mul_assoc (j : ℝ≥0∞), hj, mul_zero, zero_mul]
  rw [hq.2] at hm
  exact one_ne_zero hm

/-- R4a. The normalizing constant is the auxiliary law's positive-degree mass. -/
theorem fq_zq_eq_one_sub (hq : IsAdmissible q) :
    fq q (zq q) = 1 - auxiliaryOffspring hq 0 := by
  rw [auxiliaryOffspring_zero, (zq_mem hq).2, ENNReal.coe_sub, ENNReal.coe_one,
    ENNReal.coe_inv]
  exact (ne_of_gt (zero_lt_one.trans_le (one_le_zq hq)))

/-- R4a. The measure on face degrees, counted in half-degrees minus one, is a probability. -/
theorem faceDegreeLaw_isProbability (hq : IsCriticalWeight q) :
    IsProbabilityMeasure (faceDegreeLaw q) := by
  constructor
  rw [faceDegreeLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, mul_one, div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right, ← fq, ENNReal.mul_inv_cancel (fq_zq_pos hq).ne'
    (fq_zq_lt_top hq.1).ne]

private theorem faceDegreeLaw_atom (j : ℕ) :
    faceDegreeLaw q {j} =
      ((bCoeff q (j + 1) * zq q ^ j : ℝ≥0) : ℝ≥0∞) / fq q (zq q) := by
  rw [faceDegreeLaw, Measure.sum_apply _ (measurableSet_singleton _),
    tsum_eq_single j]
  · simp
  · intro i hi
    simp [hi]

/-- R4a. The face law is the positive part of the auxiliary offspring law shifted down by one. -/
theorem faceDegreeLaw_singleton (hq : IsAdmissible q) (j : ℕ) :
    faceDegreeLaw q {j} = auxiliaryOffspring hq (j + 1) / (1 - auxiliaryOffspring hq 0) := by
  rw [faceDegreeLaw_atom, auxiliaryOffspring_succ, fq_zq_eq_one_sub hq]

/-- R4a. The face law has a finite first moment. -/
theorem integrable_faceDegreeLaw (hq : IsCriticalWeight q) :
    Integrable (fun j : ℕ => (j : ℝ)) (faceDegreeLaw q) := by
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun j => Nat.cast_nonneg j),
    lintegral_countable']
  simp only [ENNReal.ofReal_natCast, faceDegreeLaw_singleton hq.1, ← fq_zq_eq_one_sub hq.1,
    div_eq_mul_inv, ← mul_assoc]
  rw [ENNReal.tsum_mul_right]
  apply ENNReal.mul_lt_top _ (ENNReal.inv_lt_top.mpr (fq_zq_pos hq))
  calc
    _ ≤ ∑' j : ℕ, ((j + 1 : ℕ) : ℝ≥0∞) * auxiliaryOffspring hq.1 (j + 1) :=
      ENNReal.tsum_le_tsum fun j => by
        gcongr
        exact_mod_cast Nat.le_succ j
    _ = auxiliaryMean hq.1 := by
      conv_rhs => rw [auxiliaryMean, tsum_eq_zero_add' ENNReal.summable]
      simp
    _ ≤ 1 := auxiliaryMean_le_one hq.1
    _ < ∞ := ENNReal.one_lt_top

end PlanarMapBoundaryLooptrees.Corollary4.R4a
