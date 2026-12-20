module

public import PlanarMapBoundaryLooptrees.Proofs.Maps.Scoop.MomentTransform
public import PlanarMapBoundaryLooptrees.Proofs.Maps.Scoop.ProgenyTail

/-! Regular variation of the odd progeny masses and tails in the dilute regime. -/

@[expose] public section

noncomputable section

open BGW BGW.LocallyFinite BGW.Analysis.RegularVariation MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace PlanarMapBoundaryLooptrees.Maps.Scoop

open Analytic Coefficients

variable {q : ℕ → ℝ≥0}

/-- The correction is positive at all positive arguments in the dilute regime. -/
theorem dilute_perimeterMomentReal_pos {α : ℝ} (hq : IsNonGenericCritical q α) {x : ℝ} (hx : 0 < x) :
    0 < perimeterMomentReal hq.1.1 x := by
  obtain ⟨y, hy⟩ := (eventually_pos_of_regVary (auxiliaryFactorialTruncation_regVary hq)
    (fun _ => Finset.sum_nonneg fun j _ => auxiliaryFactorialAtom_nonneg _ j)).exists
  have he : ∃ j : ℕ, 0 < auxiliaryFactorialAtom hq.1.1 j := by
    by_contra! h
    have hz (j : ℕ) : auxiliaryFactorialAtom hq.1.1 j = 0 :=
      le_antisymm (h j) (auxiliaryFactorialAtom_nonneg _ j)
    simp [auxiliaryFactorialTruncation, hz] at hy
  obtain ⟨j, hj⟩ := he
  rw [perimeterMomentReal_eq_tsum hq.1.1 hx]
  exact (div_pos hj (by positivity)).trans_le ((summable_factorial_div hq.1.1 hx).le_tsum j
    (fun k _ => div_nonneg (auxiliaryFactorialAtom_nonneg _ _) (by positivity)))

/-- R4g. The moment correction is regularly varying with index one minus the face-law index. -/
theorem dilute_perimeterMomentReal_regVary {α : ℝ} (hq : IsNonGenericCritical q α) :
    IsRegVaryAtTop (perimeterMomentReal hq.1.1) (1 - α) := by
  let V := auxiliaryFactorialTruncation hq.1.1
  let M := perimeterMomentReal hq.1.1
  let F (x : ℝ) := x * M x / V x
  obtain ⟨C, hC, hlim⟩ := dilute_perimeterMomentReal_scaled hq
  change Tendsto F atTop (𝓝 C) at hlim
  have hV := auxiliaryFactorialTruncation_regVary hq
  have hp := eventually_pos_of_regVary hV
    (fun _ => Finset.sum_nonneg fun j _ => auxiliaryFactorialAtom_nonneg _ j)
  intro c hc
  have harg : Tendsto (fun x : ℝ => c * x) atTop atTop := tendsto_id.const_mul_atTop hc
  have h := (((hlim.comp harg).div hlim hC.ne').mul (hV c hc)).div_const c
  have he : c ^ (2 - α) / c = c ^ (1 - α) := by
    calc
      _ = c ^ (2 - α) / c ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub hc, show 2 - α - 1 = 1 - α by ring]
  rw [div_self hC.ne', one_mul, he] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hp, harg.eventually hp] with x hx hVx hVcx
  simp only [Pi.div_apply, Function.comp_def, F]
  have hMx := dilute_perimeterMomentReal_pos hq hx
  dsimp only [V, M]
  field_simp [hVx.ne', hVcx.ne', hMx.ne', hx.ne', hc.ne']

/-- The scale converting the dilute odd progeny masses into a regularly varying tail. -/
def diluteProgenyScale (hq : IsAdmissible q) (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else Real.sqrt x / perimeterMomentReal hq x

private theorem diluteProgenyScale_pos {α : ℝ} (hq : IsNonGenericCritical q α) {x : ℝ} (hx : 0 < x) :
    0 < diluteProgenyScale hq.1.1 x := by
  rw [diluteProgenyScale, ite_eq_right hx.not_ge]
  exact div_pos (Real.sqrt_pos.mpr hx) (dilute_perimeterMomentReal_pos hq hx)

private theorem diluteProgenyScale_nonneg {α : ℝ} (hq : IsNonGenericCritical q α) (x : ℝ) :
    0 ≤ diluteProgenyScale hq.1.1 x := by
  obtain h | h := le_or_gt x 0
  · simp [diluteProgenyScale, h]
  · exact (diluteProgenyScale_pos hq h).le

private theorem monotone_diluteProgenyScale {α : ℝ} (hq : IsNonGenericCritical q α) :
    Monotone (diluteProgenyScale hq.1.1) := by
  intro x y hxy
  obtain hx | hx := le_or_gt x 0
  · simpa only [diluteProgenyScale, ite_eq_left hx] using diluteProgenyScale_nonneg hq y
  · have hy := hx.trans_le hxy
    simp only [diluteProgenyScale, ite_eq_right hx.not_ge, ite_eq_right hy.not_ge]
    exact (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hxy) (dilute_perimeterMomentReal_pos hq hx).le).trans
      (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (dilute_perimeterMomentReal_pos hq hy)
        (antitoneOn_perimeterMomentReal hq.1.1 hx hy hxy))

private theorem diluteProgenyScale_regVary {α : ℝ} (hq : IsNonGenericCritical q α) :
    IsRegVaryAtTop (diluteProgenyScale hq.1.1) (α - 1 / 2) := by
  intro c hc
  have hM := dilute_perimeterMomentReal_regVary hq c hc
  have h := (tendsto_const_nhds (x := c ^ (1 / 2 : ℝ))).div hM (Real.rpow_pos_of_pos hc _).ne'
  rw [← Real.rpow_sub hc, show 1 / 2 - (1 - α) = α - 1 / 2 by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hcx := mul_pos hc hx
  simp only [diluteProgenyScale, ite_eq_right hx.not_ge, ite_eq_right hcx.not_ge, Real.sqrt_mul hc.le,
    Real.sqrt_eq_rpow, Pi.div_apply]
  field_simp [(dilute_perimeterMomentReal_pos hq hx).ne', (dilute_perimeterMomentReal_pos hq hcx).ne',
    (Real.rpow_pos_of_pos hx (1 / 2)).ne']

/-- R4h. Under dilute map weights the normalized odd progeny masses have a positive limit. -/
theorem dilute_progenyCoefficients {α : ℝ} (hq : IsNonGenericCritical q α) :
    ∃ C : ℝ, 0 < C ∧ Tendsto (fun k : ℕ => (k : ℝ) * diluteProgenyScale hq.1.1 k *
      (reducedProgenyPMF hq.1.1 (2 * k + 1)).toReal) atTop (𝓝 C) := by
  obtain ⟨D, hD, hDlim, _⟩ := exists_tendsto_centralBinomialRatio
  let a := (freePartition q)⁻¹.toReal
  let Z := (zq q : ℝ)
  have ha : 0 < a := ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr (freePerimeterPartition_ne_top hq.1.1))
    (ENNReal.inv_ne_top.mpr (freePerimeter_admissibility hq.1.1).partition_pos.ne')
  have hZ : 0 < Z := NNReal.coe_pos.mpr (zero_lt_one.trans_le (one_le_zq hq.1.1))
  refine ⟨a * Z * (D * 1), by positivity, ?_⟩
  apply ((hDlim.mul (tendsto_natCast_div_add_atTop (1 : ℝ))).const_mul (a * Z)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hm := auxiliaryOffspring_isCritical hq.1
  change auxiliaryMean hq.1.1 = 1 at hm
  have hk0 : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hM : 0 < perimeterMomentCorrection hq.1.1 k := by
    rw [← perimeterMomentReal_natCast]
    exact dilute_perimeterMomentReal_pos hq hk0
  rw [reducedProgenyPMF_apply, bienaymeLaw_reducedOffspring_sizeEvent, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, mul_comm ((rq q : ℝ) ^ k),
    tilted_perimeterCoefficient_eq hq.1.1 hk, hm, ENNReal.toReal_one, sub_self, zero_add,
    diluteProgenyScale, ite_eq_right hk0.not_ge, perimeterMomentReal_natCast]
  dsimp only [a, Z]
  field_simp

/-- R4i and R4j. In the dilute range the reduced progeny has finite mean and
a regularly varying tail of index one half minus the face-law index. -/
theorem dilute_progeny_tail {α : ℝ} (hq : IsNonGenericCritical q α) (hα : 3 / 2 < α) :
    offspringMean (reducedProgenyPMF hq.1.1).toMeasure ≠ ∞ ∧
      IsRegVaryAtTop (fun x : ℝ => (progenyIntegerLaw hq.1.1).real {n : ℤ | x < (n : ℝ)})
        (-(α - 1 / 2)) := by
  obtain ⟨C, hC, h⟩ := dilute_progenyCoefficients hq
  exact progeny_tail_of_coefficient_scale hq.1.1 (by linarith) hC (diluteProgenyScale_regVary hq)
    (monotone_diluteProgenyScale hq) (diluteProgenyScale_nonneg hq)
    (fun _ hx => diluteProgenyScale_pos hq hx) h

end PlanarMapBoundaryLooptrees.Maps.Scoop
