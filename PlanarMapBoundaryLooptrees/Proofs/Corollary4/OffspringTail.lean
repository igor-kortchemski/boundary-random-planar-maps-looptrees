module

public import PlanarMapBoundaryLooptrees.Proofs.Corollary4.FaceAttraction
public import BGW.StableTrees.Attraction.DomainCriterion
import BGW.Analysis.RegularVariation.KaramataTransforms

/-! Regular variation of the face and auxiliary offspring tails in Corollary 4. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set BGW.Analysis.RegularVariation
open BGW.StableTrees.Attraction.DomainCriterion
open scoped ENNReal NNReal Topology

namespace PlanarMapBoundaryLooptrees.Corollary4.R4d

open Maps.Analytic R4a R4c

variable {q : ℕ → ℝ≥0}

/-- The auxiliary offspring law regarded as a law on the integers. -/
def auxiliaryIntegerLaw (hq : IsAdmissible q) : Measure ℤ :=
  (auxiliaryOffspring hq).toMeasure.map fun j : ℕ => (j : ℤ)

/-- R4d. The auxiliary integer law is a probability. -/
theorem auxiliaryIntegerLaw_isProbability (hq : IsAdmissible q) :
    IsProbabilityMeasure (auxiliaryIntegerLaw hq) := by
  constructor
  rw [auxiliaryIntegerLaw, Measure.map_apply (by fun_prop) MeasurableSet.univ]
  simp

/-- Natural-valued laws cast to the integers have no mass below minus one. -/
theorem natCast_measure_lt_neg_one (μ : Measure ℕ) :
    (μ.map fun j : ℕ => (j : ℤ)) {z : ℤ | z < -1} = 0 := by
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.of_discrete)]
  have he : (fun j : ℕ => (j : ℤ)) ⁻¹' {z : ℤ | z < -1} = ∅ := by
    ext j
    simp
  rw [he, measure_empty]

/-- The strict real tail of a law on the integers. -/
def strictTail (ν : Measure ℤ) (x : ℝ) : ℝ := ν.real {z : ℤ | x < (z : ℝ)}

/-- A finite law's strict tail is nonincreasing. -/
theorem strictTail_antitone (ν : Measure ℤ) [IsFiniteMeasure ν] : Antitone (strictTail ν) :=
  fun _ _ hab => measureReal_mono fun _ hz => hab.trans_lt hz

/-- A nonnegative regularly varying function is eventually positive. -/
theorem eventually_pos_of_regVary {U : ℝ → ℝ} {ρ : ℝ} (hU : IsRegVaryAtTop U ρ)
    (hnn : ∀ x, 0 ≤ U x) : ∀ᶠ x in atTop, 0 < U x := by
  have ht := hU 1 one_pos
  simp only [one_mul, Real.one_rpow] at ht
  filter_upwards [ht.eventually (lt_mem_nhds zero_lt_one)] with x hx
  by_contra! h
  simp [le_antisymm h (hnn x)] at hx

/-- R4d. The strict face tail has index `-α`. -/
theorem faceTail_isRegVaryAtTop {α : ℝ} (hq : IsNonGenericCritical q α) :
    IsRegVaryAtTop (strictTail (faceIntegerLaw q)) (-α) := by
  let := faceIntegerLaw_isProbability hq.1
  obtain ⟨B, hB⟩ := faceIntegerLaw_isStableAttracted hq
  have hint := integrable_faceIntegerLaw hq.1
  exact rightTail_regularlyVarying hB (natCast_measure_lt_neg_one _) hint
    (not_integrable_sq_of_index_lt_two hB hint hq.2.2.1) hq.2.2.1

private theorem toReal_strictTail_natCast (μ : Measure ℕ) (x : ℝ) :
    strictTail (μ.map fun j : ℕ => (j : ℤ)) x = (μ {j : ℕ | x < (j : ℝ)}).toReal := by
  rw [strictTail, measureReal_def, Measure.map_apply (by fun_prop) (MeasurableSet.of_discrete)]
  rfl

/-- R4d. At nonnegative thresholds the auxiliary tail is the shifted face tail times
the auxiliary law's positive-degree mass. -/
theorem auxiliaryTail_eq (hq : IsCriticalWeight q) {x : ℝ} (hx : 0 ≤ x) :
    strictTail (auxiliaryIntegerLaw hq.1) x =
      (fq q (zq q)).toReal * strictTail (faceIntegerLaw q) (x - 1) := by
  rw [auxiliaryIntegerLaw, faceIntegerLaw, toReal_strictTail_natCast, toReal_strictTail_natCast,
    ← ENNReal.toReal_mul, PMF.toMeasure_apply_eq_tsum, tsum_eq_zero_add' ENNReal.summable,
    faceDegreeLaw, Measure.sum_apply _ (MeasurableSet.of_discrete), ← ENNReal.tsum_mul_left]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Nat.cast_zero, not_lt.mpr hx, ite_false,
    zero_add]
  congr 1
  apply tsum_congr
  intro j
  have he : (x < ((j + 1 : ℕ) : ℝ)) ↔ x - 1 < (j : ℝ) := by
    simp only [Nat.cast_add, Nat.cast_one]
    exact sub_lt_iff_lt_add.symm
  simp only [he]
  by_cases hj : x - 1 < (j : ℝ)
  · simp only [hj, ite_true, auxiliaryOffspring_succ, Measure.smul_apply, smul_eq_mul]
    rw [Measure.dirac_apply_of_mem (show j ∈ {i : ℕ | x - 1 < (i : ℝ)} from hj), mul_one, ENNReal.mul_div_cancel
      (fq_zq_pos hq).ne' (fq_zq_lt_top hq.1).ne]
  · simp [hj]

private theorem tendsto_shift_div {U : ℝ → ℝ} {ρ : ℝ} (hU : IsRegVaryAtTop U ρ)
    (hanti : Antitone U) (hpos : ∀ᶠ x in atTop, 0 < U x) :
    Tendsto (fun x => U (x - 1) / U x) atTop (𝓝 1) := by
  rw [tendsto_order]
  constructor
  · intro l hl
    filter_upwards [hpos] with x hx
    apply hl.trans_le
    rw [le_div_iff₀ hx, one_mul]
    exact hanti (by linarith)
  · intro u hu
    have hc : ContinuousAt (fun d : ℝ => d ^ ρ) 1 :=
      Real.continuousAt_rpow_const _ _ (Or.inl one_ne_zero)
    have hsmall : ∀ᶠ d : ℝ in 𝓝[<] (1 : ℝ), d ^ ρ < u :=
      nhdsWithin_le_nhds (hc.tendsto.eventually (gt_mem_nhds (by simpa using hu)))
    have hdpos : ∀ᶠ d : ℝ in 𝓝[<] (1 : ℝ), 0 < d :=
      nhdsWithin_le_nhds (lt_mem_nhds zero_lt_one)
    obtain ⟨d, hdu, hd0, hd1⟩ :=
      (hsmall.and (hdpos.and (self_mem_nhdsWithin : ∀ᶠ d : ℝ in 𝓝[<] (1 : ℝ), d < 1))).exists
    filter_upwards [hpos, (hU d hd0).eventually (gt_mem_nhds hdu),
      eventually_ge_atTop (1 / (1 - d))] with x hx hlim hxlarge
    have hdx : d * x ≤ x - 1 := by
      have := (div_le_iff₀ (sub_pos.mpr hd1)).mp hxlarge
      linarith
    exact (div_le_div_of_nonneg_right (hanti hdx) hx.le).trans_lt hlim

/-- R4d. The strict auxiliary offspring tail has index `-α`. -/
theorem auxiliaryTail_isRegVaryAtTop {α : ℝ} (hq : IsNonGenericCritical q α) :
    IsRegVaryAtTop (strictTail (auxiliaryIntegerLaw hq.1.1)) (-α) := by
  let := faceIntegerLaw_isProbability hq.1
  have hface := faceTail_isRegVaryAtTop hq
  have hpos := eventually_pos_of_regVary hface fun _ => measureReal_nonneg
  have hconst := ENNReal.toReal_pos (fq_zq_pos hq.1).ne' (fq_zq_lt_top hq.1.1).ne
  have hr := (tendsto_shift_div hface (strictTail_antitone _) hpos).const_mul
    (fq q (zq q)).toReal
  have hr' : Tendsto (fun x => strictTail (auxiliaryIntegerLaw hq.1.1) x /
      strictTail (faceIntegerLaw q) x) atTop (𝓝 (fq q (zq q)).toReal) := by
    rw [← mul_one (fq q (zq q)).toReal]
    refine hr.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [auxiliaryTail_eq hq.1 hx, mul_div_assoc]
  exact ((show KaramataTransforms.RegularlyVarying _ _ from ⟨hpos, hface⟩).of_ratio
    hconst hr').2

end PlanarMapBoundaryLooptrees.Corollary4.R4d
