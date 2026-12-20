module

public import PlanarMapBoundaryLooptrees.Proofs.Maps.Scoop.CriticalCoefficients
public import PlanarMapBoundaryLooptrees.Proofs.Maps.Scoop.TailVariation
import BGW.StableTrees.RealAttractionInteger
import BGW.StableTrees.Attraction.DomainCriterion
import BGW.Probability.RealWalk

/-! Attraction and tail regular variation for the auxiliary face and offspring laws. -/

@[expose] public section

noncomputable section

open BGW BGW.LocallyFinite BGW.StableTrees BGW.StableTrees.Attraction
open BGW.Probability.RealWalk BGW.Probability.RandomWalk
open BGW.Analysis.RegularVariation MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace PlanarMapBoundaryLooptrees.Maps.Scoop

open Analytic

variable {q : ℕ → ℝ≥0}

private theorem integrable_faceDegreeLaw (hq : IsCriticalWeight q) :
    Integrable (fun j : ℕ => (j : ℝ)) (faceDegreeLaw q) := by
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun j => Nat.cast_nonneg j),
    lintegral_countable']
  simp_rw [ENNReal.ofReal_natCast, faceDegreeLaw_singleton hq.1, div_eq_mul_inv, ← mul_assoc,
    ENNReal.tsum_mul_right]
  apply ENNReal.mul_lt_top _ (ENNReal.inv_ne_top.mpr (fq_zq_pos_of_critical hq).ne').lt_top
  refine lt_of_le_of_lt (b := auxiliaryMean hq.1) ?_
    ((auxiliaryMean_le_one hq.1).trans_lt ENNReal.one_lt_top)
  rw [auxiliaryMean]
  conv_rhs => rw [tsum_eq_zero_add' ENNReal.summable, Nat.cast_zero, zero_mul, zero_add]
  exact ENNReal.tsum_le_tsum fun j => mul_le_mul_left (by exact_mod_cast Nat.le_succ j) _

/-- The face-degree law on integer steps. -/
def faceIntegerLaw (q : ℕ → ℝ≥0) : Measure ℤ :=
  (faceDegreeLaw q).map fun j : ℕ => (j : ℤ)

/-- Critical integer face degrees form a probability law. -/
theorem faceIntegerLaw_probability (hq : IsCriticalWeight q) :
    IsProbabilityMeasure (faceIntegerLaw q) := by
  have := faceDegreeLaw_isProbabilityMeasure hq
  rw [faceIntegerLaw, Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable]
  infer_instance

private theorem faceIntegerLaw_integrable (hq : IsCriticalWeight q) :
    Integrable (fun j : ℤ => (j : ℝ)) (faceIntegerLaw q) := by
  rw [faceIntegerLaw, integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aemeasurable]
  simpa only [Function.comp_def, Int.cast_natCast] using integrable_faceDegreeLaw hq

private theorem map_natCast_neg (μ : Measure ℕ) :
    (μ.map fun j : ℕ => (j : ℤ)) {z : ℤ | z < -1} = 0 := by
  rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  have h : (fun j : ℕ => (j : ℤ)) ⁻¹' {z : ℤ | z < -1} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro j hj
    change (j : ℤ) < -1 at hj
    omega
  rw [h, measure_empty]

private theorem mean_faceIntegerLaw (q : ℕ → ℝ≥0) :
    mean (faceIntegerLaw q) = ∫ j : ℕ, (j : ℝ) ∂faceDegreeLaw q := by
  rw [mean, faceIntegerLaw, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  simp only [Int.cast_natCast]

private theorem sumLaw_of_translate (P P₀ : ProbabilityMeasure ℝ) (m : ℝ)
    (hP : (P₀ : Measure ℝ) = (P : Measure ℝ).map (fun x : ℝ => x - m)) (n : ℕ) :
    (sumLaw P₀ n : Measure ℝ) = (sumLaw P n : Measure ℝ).map (fun x : ℝ => x - n * m) := by
  induction n with
  | zero => rw [sumLaw_zero, sumLaw_zero, Measure.map_dirac' (by fun_prop)]; simp
  | succ n ih =>
    rw [sumLaw_succ, ih, hP, sumLaw_succ]
    change (((sumLaw P n : Measure ℝ).map (fun x : ℝ => x - n * m)).prod
      ((P : Measure ℝ).map (fun x : ℝ => x - m))).map (fun p : ℝ × ℝ => p.1 + p.2) =
      (((sumLaw P n : Measure ℝ).prod (P : Measure ℝ)).map (fun p : ℝ × ℝ => p.1 + p.2)).map
        (fun x : ℝ => x - (n + 1 : ℕ) * m)
    rw [Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext p
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, Nat.cast_succ]
    ring

/-- R4c. The centered real attraction assumption on face degrees yields the corresponding
integer attraction witness with its actual centering. -/
theorem faceIntegerLaw_attracted {α : ℝ} (hq : IsNonGenericCritical q α) :
    ∃ B : ℕ → ℝ, IsStableAttracted (faceIntegerLaw q)
      α (mean (faceIntegerLaw q)) B := by
  let := faceIntegerLaw_probability hq.1
  let ξ := faceIntegerLaw q
  obtain ⟨hP₀, B, hB⟩ := hq.2.2.2
  let P₀ : ProbabilityMeasure ℝ := ⟨_, hP₀⟩
  change IsRealStableAttracted P₀ α B at hB
  have hP : (P₀ : Measure ℝ) = (castLaw ξ : Measure ℝ).map (fun x : ℝ => x - mean ξ) := by
    change _ = (ξ.map (fun j : ℤ => (j : ℝ))).map (fun x : ℝ => x - mean ξ)
    rw [show mean ξ = ∫ j : ℕ, (j : ℝ) ∂faceDegreeLaw q from mean_faceIntegerLaw q,
      show ξ = faceIntegerLaw q from rfl, faceIntegerLaw,
      Measure.map_map (by fun_prop) (measurable_of_countable _),
      Measure.map_map (by fun_prop) (measurable_of_countable _)]
    simp only [P₀, Function.comp_def, Int.cast_natCast]
    rfl
  refine ⟨B, hB.index_mem, eventually_atTop.mp hB.pos, (stableLaw α : Measure ℝ), inferInstance,
    fun l hl => integral_exp_neg_mul_stableLaw hB.index_mem hl.le, fun f => ?_⟩
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hB.converges) f
  refine h.congr fun n => ?_
  have he : (scaledSumLaw P₀ B n : Measure ℝ) =
      (intWalk ξ n).map (fun j : ℤ => ((j : ℝ) - n * mean ξ) / B n) := by
    change Measure.map (fun x : ℝ => x / B n) (sumLaw P₀ n : Measure ℝ) = _
    rw [sumLaw_of_translate _ _ _ hP, sumLaw_castLaw,
      Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [he]

/-- The strict real tail of the integer face-degree law is regularly varying. -/
theorem faceIntegerLaw_tail_regVary {α : ℝ} (hq : IsNonGenericCritical q α) :
    IsRegVaryAtTop (fun x : ℝ => (faceIntegerLaw q).real {z : ℤ | x < (z : ℝ)}) (-α) := by
  let := faceIntegerLaw_probability hq.1
  obtain ⟨B, hB⟩ := faceIntegerLaw_attracted hq
  have hint := faceIntegerLaw_integrable hq.1
  exact DomainCriterion.rightTail_regularlyVarying hB (map_natCast_neg _)
    hint (DomainCriterion.not_integrable_sq_of_index_lt_two hB hint hq.2.2.1) hq.2.2.1

/-- The auxiliary offspring law on the integers. -/
def auxiliaryIntegerLaw (hq : IsAdmissible q) : Measure ℤ :=
  (auxiliaryOffspring hq).toMeasure.map fun j : ℕ => (j : ℤ)

/-- The integer auxiliary offspring law is a probability measure. -/
theorem auxiliaryIntegerLaw_probability (hq : IsAdmissible q) :
    IsProbabilityMeasure (auxiliaryIntegerLaw hq) := by
  rw [auxiliaryIntegerLaw, Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable]
  infer_instance

/-- The integer auxiliary offspring law has no mass below minus one. -/
theorem auxiliaryIntegerLaw_neg (hq : IsAdmissible q) :
    auxiliaryIntegerLaw hq {z : ℤ | z < -1} = 0 := map_natCast_neg _

private theorem auxiliaryIntegerLaw_tail_eq (hq : IsCriticalWeight q) {x : ℝ} (hx : 0 ≤ x) :
    (auxiliaryIntegerLaw hq.1).real {z : ℤ | x < (z : ℝ)} =
      (fq q (zq q)).toReal * (faceIntegerLaw q).real {z : ℤ | x - 1 < (z : ℝ)} := by
  classical
  rw [measureReal_def, measureReal_def, auxiliaryIntegerLaw, faceIntegerLaw,
    Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete,
    Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete,
    ← ENNReal.toReal_mul, PMF.toMeasure_apply_eq_tsum,
    tsum_eq_zero_add' ENNReal.summable]
  have hz : (0 : ℕ) ∉ (fun j : ℕ => (j : ℤ)) ⁻¹' {z : ℤ | x < (z : ℝ)} := by
    simp [not_lt.mpr hx]
  rw [Set.indicator_of_notMem hz, zero_add]
  rw [faceDegreeLaw, Measure.sum_apply _ MeasurableSet.of_discrete, ← ENNReal.tsum_mul_left]
  congr 1
  apply tsum_congr fun j => ?_
  have htest : (j + 1 : ℕ) ∈ (fun k : ℕ => (k : ℤ)) ⁻¹' {z : ℤ | x < (z : ℝ)} ↔
      j ∈ (fun k : ℕ => (k : ℤ)) ⁻¹' {z : ℤ | x - 1 < (z : ℝ)} := by
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Int.cast_natCast, Int.cast_add, Int.cast_one, Nat.cast_add, Nat.cast_one]
    constructor <;> intro h <;> linarith
  by_cases hj : j ∈ (fun k : ℕ => (k : ℤ)) ⁻¹' {z : ℤ | x - 1 < (z : ℝ)}
  · rw [Set.indicator_of_mem (htest.mpr hj), Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem hj, mul_one, auxiliaryOffspring_succ, div_eq_mul_inv,
      mul_comm (fq q (zq q)), mul_assoc, ENNReal.inv_mul_cancel (fq_zq_pos_of_critical hq).ne'
        (fq_zq_lt_top hq.1).ne, mul_one]
  · rw [Set.indicator_of_notMem (htest.not.mpr hj), Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_notMem hj, mul_zero, mul_zero]

/-- R4d. The auxiliary offspring tail has the same index as the face-degree tail. -/
theorem auxiliaryIntegerLaw_tail_regVary {α : ℝ} (hq : IsNonGenericCritical q α) :
    IsRegVaryAtTop (fun x : ℝ => (auxiliaryIntegerLaw hq.1.1).real {z : ℤ | x < (z : ℝ)}) (-α) := by
  let := faceIntegerLaw_probability hq.1
  let T (x : ℝ) := (faceIntegerLaw q).real {z : ℤ | x < (z : ℝ)}
  have hm : Antitone T := fun _ _ hxy => measureReal_mono (fun _ hz => hxy.trans_lt hz)
  have he := isRegVaryAtTop_add_const (U := T) (faceIntegerLaw_tail_regVary hq)
    (fun _ => measureReal_nonneg) (Or.inr hm) (-1)
  intro c hc
  refine (he c hc).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [auxiliaryIntegerLaw_tail_eq hq.1 hx, auxiliaryIntegerLaw_tail_eq hq.1 (mul_nonneg hc.le hx),
    mul_div_mul_left _ _ (ENNReal.toReal_pos (fq_zq_pos_of_critical hq.1).ne' (fq_zq_lt_top hq.1.1).ne).ne']
  rfl

end PlanarMapBoundaryLooptrees.Maps.Scoop
