module

public import PlanarMapBoundaryLooptrees.Defs.Skorokhod
import PlanarMapBoundaryLooptrees.Proofs.RealWalk.JointLimit
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic

/-!
# Proof of Proposition 9 (`thm:scalinglimit`)
-/

public section

open MeasureTheory

namespace PlanarMapBoundaryLooptrees

open Filter Set ProbabilityTheory BGW.Skorokhod BGW.Probability.RandomWalk
open scoped ENNReal NNReal Topology

private theorem levyProkhorovDist_map_le_tvDist
    {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : Ω → E} (hf : Measurable f) :
    levyProkhorovDist (P.map f) (Q.map f) ≤ tvDist P Q := by
  apply levyProkhorovDist_le_of_forall_le (P.map f) (Q.map f) tvDist_nonneg
  intro ε B hε hB
  let A := f ⁻¹' B
  have hA : MeasurableSet A := hf hB
  let V := P.toSignedMeasure - Q.toSignedMeasure
  have hv : ENNReal.ofReal |P.real A - Q.real A| ≤ etvDist P Q := by
    rw [etvDist_eq_etvDist_toSignedMeasure, VectorMeasure.etvDist]
    change _ ≤ V.variation univ
    rw [← Measure.toSignedMeasure_sub_apply hA, ← Real.enorm_eq_ofReal_abs]
    exact (V.enorm_measure_le_variation A).trans (measure_mono (subset_univ A))
  have hv' := ENNReal.toReal_mono (etvDist_ne_top P Q) hv
  rw [ENNReal.toReal_ofReal (abs_nonneg _), ← tvDist] at hv'
  have hr : P.real A ≤ Q.real A + ε := by
    linarith [(le_abs_self (P.real A - Q.real A)).trans hv']
  have hε' : 0 < ε := tvDist_nonneg.trans_lt hε
  have hmass := ENNReal.ofReal_le_ofReal hr
  rw [ENNReal.ofReal_add measureReal_nonneg hε'.le,
    measureReal_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P A),
    ENNReal.ofReal_toReal (measure_ne_top Q A)] at hmass
  have hmass' : (P.map f) B ≤ (Q.map f) B + ENNReal.ofReal ε := by
    simpa only [Measure.map_apply hf hB] using hmass
  exact hmass'.trans (add_le_add (measure_mono (Metric.self_subset_thickening hε' B)) le_rfl)

/-- Proposition 9 (`thm:scalinglimit`) for real increments. -/
theorem proposition9_proof (ν : ProbabilityMeasure ℝ) {γ β : ℝ} (hν : NegativeDriftTail ν γ β) :
    TendstoAtPositiveHorizons (scaledWalkAndPassageLaw ν)
      (paretoWalkAndPassageLaw (lt_trans zero_lt_one hν.beta_gt_one) hν.drift_pos) := by
  intro T hT
  let F (q : DMinusOne × ℝ) := (DLoc.restrict T q.1, q.2)
  let P (n : ℕ) := (scaledWalkAndPassageLaw ν n).map F
  let R := RealWalk.jointOneBigJumpLaw hν T
  let Q := jointShiftedParetoPathLaw T (zero_lt_one.trans hν.beta_gt_one) hν.drift_pos
  have hF : Measurable F := ((DLoc.measurable_restrict T).comp measurable_fst).prodMk measurable_snd
  have hP (n : ℕ) : (P n).toMeasure =
      (conditionedIncrements ν n).map (RealWalk.jointRealObservation T n) := by
    have hm : Measurable (fun ω => (shiftedRealWalk n ω, RealWalk.scaledFirstNegativeTime n ω)) :=
      (RealWalk.measurable_shiftedRealWalk n).prodMk (RealWalk.measurable_scaledFirstNegativeTime n)
    have hpos := RealWalk.measure_survivesUntil_ne_zero hν.right_tail n
    unfold P scaledWalkAndPassageLaw
    dsimp only
    erw [dite_eq_left hpos]
    change Measure.map F (Measure.map
      (fun ω => (shiftedRealWalk n ω, RealWalk.scaledFirstNegativeTime n ω))
      (conditionedIncrements ν n)) = _
    rw [Measure.map_map hF hm]
    rfl
  have hQ : Q = (paretoWalkAndPassageLaw (zero_lt_one.trans hν.beta_gt_one) hν.drift_pos).map F := by
    have hm : Measurable (fun J => (shiftedParetoWalk γ J, J / γ)) :=
      (RealWalk.measurable_shiftedParetoWalk γ).prodMk (by fun_prop)
    apply ProbabilityMeasure.toMeasure_injective
    rw [jointShiftedParetoPathLaw_toMeasure, paretoWalkAndPassageLaw, ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map, Measure.map_map hF hm]
    simp only [F, Function.comp_def, RealWalk.restrict_shiftedParetoWalk]
  have hR : Tendsto R atTop (𝓝 Q) :=
    RealWalk.tendsto_jointOneBigJumpLaw hν T (by exact_mod_cast hT)
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := D (T : ℝ) ℝ × ℝ)
  have hRe : Tendsto (fun n => e (R n)) atTop (𝓝 (e Q)) :=
    e.continuous.continuousAt.tendsto.comp hR
  have hd : Tendsto (fun n => dist (e (P n)) (e (R n))) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => dist_nonneg) _ (RealWalk.tendsto_tvDist_conditioned_oneBigJump hν)
    intro n
    let := RealWalk.conditionedIncrements_isProbabilityMeasure hν.right_tail n
    let := RealWalk.oneBigJumpIncrements_isProbabilityMeasure hν n
    change levyProkhorovDist (P n).toMeasure (R n).toMeasure ≤ _
    rw [hP]
    change levyProkhorovDist
      ((conditionedIncrements ν n).map (RealWalk.jointRealObservation T n))
      ((oneBigJumpIncrements ν γ n).map (RealWalk.jointRealObservation T n)) ≤ _
    exact levyProkhorovDist_map_le_tvDist _ _ (RealWalk.measurable_jointRealObservation T n)
  have he : Tendsto (fun n => e (P n)) atTop (𝓝 (e Q)) :=
    tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ => dist_nonneg)
      (fun n => dist_triangle (e (P n)) (e (R n)) (e Q))
      (by simpa only [add_zero] using hd.add (tendsto_iff_dist_tendsto_zero.mp hRe))
  rw [← hQ]
  simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using
    e.symm.continuous.continuousAt.tendsto.comp he

end PlanarMapBoundaryLooptrees
