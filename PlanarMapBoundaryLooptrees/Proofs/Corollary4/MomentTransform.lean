module

public import PlanarMapBoundaryLooptrees.Proofs.Corollary4.FactorialMoment
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Integral representations of the auxiliary offspring moment transform in Corollary 4. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace PlanarMapBoundaryLooptrees.Corollary4.R4f

open R4e

variable {q : ℕ → ℝ≥0}

/-- The auxiliary offspring sum `M_k` in the disk coefficient formula, extended to real
arguments so its regular variation can be stated on the positive half line. -/
def momentTransform (hq : IsAdmissible q) (k : ℝ) : ℝ :=
  ∑' j : ℕ, factorialMass hq j / (k + (j : ℝ))

/-- The series defining the auxiliary moment transform is summable at positive arguments. -/
theorem summable_momentTransform (hq : IsAdmissible q) {k : ℝ} (hk : 0 < k) :
    Summable fun j : ℕ => factorialMass hq j / (k + (j : ℝ)) := by
  apply Summable.of_nonneg_of_le (fun j => div_nonneg (factorialMass_nonneg hq j) (by positivity))
    _ (summable_auxiliaryFirstMoment hq)
  intro j
  have hj : 0 ≤ (j : ℝ) * (Maps.Analytic.auxiliaryOffspring hq j).toReal := by positivity
  rw [div_le_iff₀ (by positivity), factorialMass]
  calc
    _ = ((j : ℝ) * (Maps.Analytic.auxiliaryOffspring hq j).toReal) * ((j : ℝ) - 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hj

/-- The auxiliary moment transform is nonincreasing at positive arguments. -/
theorem momentTransform_antitoneOn (hq : IsAdmissible q) :
    AntitoneOn (momentTransform hq) (Ioi 0) := by
  intro k hk l hl hkl
  unfold momentTransform
  apply (summable_momentTransform hq hl).tsum_le_tsum _ (summable_momentTransform hq hk)
  intro j
  exact div_le_div_of_nonneg_left (factorialMass_nonneg hq j)
    (add_pos_of_pos_of_nonneg hk (Nat.cast_nonneg j)) (by gcongr)

private theorem integral_kernel {k a : ℝ} (hk : 0 < k + a) :
    (∫ x in Ici a, 1 / (k + x) ^ 2) = 1 / (k + a) := by
  have hem : MeasurableEmbedding fun x : ℝ => x + k :=
    (Homeomorph.addRight k).isClosedEmbedding.measurableEmbedding
  have h := hem.setIntegral_map (μ := volume) (fun x : ℝ => 1 / x ^ 2) (Ioi (a + k))
  have hpre : (fun x : ℝ => x + k) ⁻¹' Ioi (a + k) = Ioi a := by
    ext x
    simp
  rw [map_add_right_eq_self, hpre] at h
  rw [integral_Ici_eq_integral_Ioi]
  simp_rw [add_comm k]
  rw [← h]
  simpa only [Real.rpow_neg_ofNat, zpow_neg, zpow_ofNat, one_div, show (-2 : ℝ) + 1 = -1 by norm_num,
      Real.rpow_neg_one, div_neg, div_one, neg_neg] using
    (integral_Ioi_rpow_of_lt (a := -2) (by norm_num) (c := a + k) (by linarith))

private theorem integrableOn_kernel {k a : ℝ} (hk : 0 < k + a) :
    IntegrableOn (fun x : ℝ => 1 / (k + x) ^ 2) (Ici a) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  simpa only [Real.rpow_neg_ofNat, zpow_neg, zpow_ofNat, one_div, add_comm k] using
    (integrableOn_add_rpow_Ioi_of_lt (a := -2) (m := k) (c := a) (by norm_num) (by linarith))

private def term (hq : IsAdmissible q) (k : ℝ) (j : ℕ) : ℝ → ℝ :=
  (Ici (j : ℝ)).indicator (fun x => factorialMass hq j / (k + x) ^ 2)

private theorem term_integral (hq : IsAdmissible q) (k : ℝ) (hk : 0 < k) (j : ℕ) :
    (∫ x in Ioi (0 : ℝ), term hq k j x) = factorialMass hq j / (k + (j : ℝ)) := by
  rw [← integral_Ici_eq_integral_Ioi, term, integral_indicator measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici,
    inter_eq_left.mpr (Ici_subset_Ici.mpr (Nat.cast_nonneg j))]
  simp_rw [div_eq_mul_inv]
  rw [integral_const_mul]
  congr 1
  simpa only [one_div] using integral_kernel (k := k) (a := j) (by positivity)

private theorem term_integrable (hq : IsAdmissible q) (k : ℝ) (hk : 0 < k) (j : ℕ) :
    Integrable (term hq k j) (volume.restrict (Ioi (0 : ℝ))) := by
  have hi := (integrableOn_kernel (k := k) (a := j) (by positivity)).const_mul (factorialMass hq j)
  have he : (fun x : ℝ => factorialMass hq j * (1 / (k + x) ^ 2)) =
      (fun x : ℝ => factorialMass hq j / (k + x) ^ 2) := by
    funext x
    rw [mul_one_div]
  rw [he] at hi
  exact (IntegrableOn.integrable_indicator hi measurableSet_Ici).restrict

private theorem tsum_term (hq : IsAdmissible q) (k : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (∑' j : ℕ, term hq k j x) = truncatedFactorialMoment hq x / (k + x) ^ 2 := by
  have hm (j : ℕ) : j ∈ Finset.range (⌊x⌋₊ + 1) ↔ (j : ℝ) ≤ x := by
    rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_floor_iff hx]
  rw [tsum_eq_sum (s := Finset.range (⌊x⌋₊ + 1)), truncatedFactorialMoment, Finset.sum_div]
  · exact Finset.sum_congr rfl fun j hj => by
      exact indicator_of_mem ((hm j).mp hj) _
  · intro j hj
    exact indicator_of_notMem (fun hj' => hj ((hm j).mpr hj')) _

/-- R4f. Integrating the truncated factorial moment against `(k+x)⁻²` gives `M_k`. -/
theorem momentTransform_eq_integral (hq : IsAdmissible q) {k : ℝ} (hk : 0 < k) :
    momentTransform hq k = ∫ x in Ioi (0 : ℝ), truncatedFactorialMoment hq x / (k + x) ^ 2 := by
  have hnn : ∀ j x, 0 ≤ term hq k j x := fun j x =>
    indicator_nonneg (fun _ _ => div_nonneg (factorialMass_nonneg hq j) (sq_nonneg _)) x
  have hsum : Summable fun j => ∫ x in Ioi (0 : ℝ), ‖term hq k j x‖ := by
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (hnn _ _), term_integral hq k hk]
    exact summable_momentTransform hq hk
  unfold momentTransform
  simp_rw [← term_integral hq k hk]
  rw [integral_tsum_of_summable_integral_norm (term_integrable hq k hk) hsum]
  exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun _ hx =>
    tsum_term hq k hx.le)

/-- R4f. Rescaling the integral produces the normalized kernel for the dilute asymptotic. -/
theorem momentTransform_eq_rescaled_integral (hq : IsAdmissible q) {k : ℝ}
    (hk : 0 < k) (hV : 0 < truncatedFactorialMoment hq k) :
    momentTransform hq k = (truncatedFactorialMoment hq k / k) *
      ∫ y in Ioi (0 : ℝ), (truncatedFactorialMoment hq (k * y) /
        truncatedFactorialMoment hq k) / (1 + y) ^ 2 := by
  have hsub := integral_comp_mul_left_Ioi
    (fun x => truncatedFactorialMoment hq x / (k + x) ^ 2) 0 hk
  simp only [mul_zero, smul_eq_mul] at hsub
  rw [momentTransform_eq_integral hq hk, ← integral_const_mul, ← mul_left_cancel_iff_of_pos
    (inv_pos.mpr hk), ← hsub, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy0 : 0 < y := hy
  have hy' : 0 < 1 + y := by linarith
  field_simp [hk.ne', hV.ne', hy'.ne', show k + k * y ≠ 0 by positivity]

end PlanarMapBoundaryLooptrees.Corollary4.R4f
