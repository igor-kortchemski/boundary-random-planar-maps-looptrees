module

public import PlanarMapBoundaryLooptrees.Proofs.Maps.Scoop.ProgenyTail
public import BGW.StableTrees.Attraction.CanonicalAttraction
import BGW.StableTrees.Attraction.DomainCriterion
import BGW.Looptrees.TailTreeMaximum
import Mathlib.Analysis.Calculus.DSlope

/-! Transfer from the total-progeny tail to the reduced offspring tail. -/

@[expose] public section

noncomputable section

open BGW BGW.LocallyFinite BGW.StableTrees BGW.StableTrees.Attraction
open BGW.StableTrees.Attraction.LaplaceExpansion BGW.Analysis.RegularVariation
open BGW.Probability.RandomWalk MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace PlanarMapBoundaryLooptrees.Maps.Scoop

variable {q : ℕ → ℝ≥0}

private theorem integrable_natCast_toMeasure (p : PMF ℕ)
    (hp : offspringMean p.toMeasure ≠ ∞) : Integrable (fun n : ℕ => (n : ℝ)) p.toMeasure := by
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun j => Nat.cast_nonneg j)]
  simp only [ENNReal.ofReal_natCast]
  exact hp.lt_top

private theorem integral_natCast_toMeasure (p : PMF ℕ)
    (hp : offspringMean p.toMeasure ≠ ∞) :
    (∫ n : ℕ, (n : ℝ) ∂p.toMeasure) = (offspringMean p.toMeasure).toReal := by
  rw [integral_countable (integrable_natCast_toMeasure p hp)]
  simpa only [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    smul_eq_mul] using (hasSum_real_offspringMean p hp).tsum_eq

private theorem progenyIntegerLaw_neg (hq : IsAdmissible q) :
    progenyIntegerLaw hq {n : ℤ | n < -1} = 0 := by
  rw [progenyIntegerLaw, Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  have he : (fun n : ℕ => (n : ℤ)) ⁻¹' {n : ℤ | n < -1} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro n hn
    change (n : ℤ) < -1 at hn
    omega
  rw [he, measure_empty]

private theorem integrable_progenyIntegerLaw (hq : IsAdmissible q)
    (hN : offspringMean (reducedProgenyPMF hq).toMeasure ≠ ∞) :
    Integrable (fun n : ℤ => (n : ℝ)) (progenyIntegerLaw hq) := by
  rw [progenyIntegerLaw, integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aemeasurable]
  simpa only [Function.comp_def, Int.cast_natCast] using integrable_natCast_toMeasure (reducedProgenyPMF hq) hN

private theorem progenyIntegerLaw_mean (hq : IsAdmissible q)
    (hN : offspringMean (reducedProgenyPMF hq).toMeasure ≠ ∞) :
    mean (progenyIntegerLaw hq) = (offspringMean (reducedProgenyPMF hq).toMeasure).toReal := by
  rw [mean, progenyIntegerLaw, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  simpa only [Int.cast_natCast] using integral_natCast_toMeasure _ hN

private theorem integral_exp_neg_mul_nat (p : PMF ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∫ n : ℕ, Real.exp (-s * (n : ℝ)) ∂p.toMeasure = probabilityGF p (Real.exp (-s)) := by
  have hi : Integrable (fun n : ℕ => Real.exp (-s * (n : ℝ))) p.toMeasure := by
    refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1 ?_
    exact Filter.Eventually.of_forall fun n => by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (Nat.cast_nonneg _)
  rw [integral_countable hi, probabilityGF]
  apply tsum_congr fun n => ?_
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    smul_eq_mul, mul_comm (-s), Real.exp_nat_mul]

private theorem centeredLaplace_progeny (hq : IsAdmissible q) {s : ℝ} (hs : 0 ≤ s)
    (hN : offspringMean (reducedProgenyPMF hq).toMeasure ≠ ∞) :
    centeredLaplace (progenyIntegerLaw hq) s =
      Real.exp (s * (offspringMean (reducedProgenyPMF hq).toMeasure).toReal) *
        progenyGF hq (Real.exp (-s)) := by
  rw [centeredLaplace_eq, progenyIntegerLaw_mean hq hN, progenyIntegerLaw,
    integral_map (measurable_of_countable _).aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  simp only [Int.cast_natCast]
  rw [integral_exp_neg_mul_nat _ hs, progenyGF]

private theorem centeredLaplace_offspring_step (p : PMF ℕ) {s : ℝ} (hs : 0 ≤ s)
    (hp : offspringMean p.toMeasure ≠ ∞) :
    centeredLaplace (stepLaw p) s =
      Real.exp (s * (offspringMean p.toMeasure).toReal) * probabilityGF p (Real.exp (-s)) := by
  rw [centeredLaplace_eq, BGW.Looptrees.mean_stepLaw_of_offspringMean_ne_top hp, stepLaw,
    integral_map (measurable_of_countable _).aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
  simp_rw [show ∀ n : ℕ, -s * ((n : ℝ) - 1) = s + -s * n by intro; ring, Real.exp_add]
  rw [integral_const_mul, integral_exp_neg_mul_nat _ hs, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

private theorem progenyGF_pos (hq : IsAdmissible q) {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    0 < progenyGF hq z := by
  let p := reducedProgenyPMF hq
  have he : 0 < (p 1).toReal := by
    apply ENNReal.toReal_pos _ (p.apply_ne_top _)
    change reducedProgenyPMF hq 1 ≠ 0
    rw [← show 2 * 0 + 1 = 1 by rfl, reducedProgenyPMF_apply]
    exact (bienaymeLaw_reducedOffspring_sizeEvent_pos hq 0).ne'
  exact (mul_pos he (pow_pos hz 1)).trans_le
    ((summable_probabilityGF p ⟨hz.le, hz1⟩).le_tsum 1
      (fun j _ => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hz.le _)))

/-- The change of Laplace parameter induced by the progeny PGF. -/
def progenyLaplaceParameter (hq : IsAdmissible q) (s : ℝ) : ℝ :=
  -Real.log (progenyGF hq (Real.exp (-s)))

private theorem progenyLaplaceParameter_pos (hq : IsAdmissible q) {s : ℝ} (hs : 0 < s) :
    0 < progenyLaplaceParameter hq s := by
  let z := Real.exp (-s)
  have hz0 : 0 < z := Real.exp_pos _
  have hz1 : z < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
  exact neg_pos.mpr (Real.log_neg (progenyGF_pos hq hz0 hz1.le)
    ((progenyGF_le hq ⟨hz0.le, hz1.le⟩).2.trans_lt hz1))

/-- The centered Laplace transforms are related exactly by the PGF branching equation. -/
theorem centeredLaplace_offspring_of_progeny (hq : IsAdmissible q)
    (hN : offspringMean (reducedProgenyPMF hq).toMeasure ≠ ∞) {s : ℝ} (hs : 0 < s) :
    centeredLaplace (stepLaw (reducedOffspring hq)) (progenyLaplaceParameter hq s) =
      centeredLaplace (progenyIntegerLaw hq) s ^
        ((offspringMean (reducedProgenyPMF hq).toMeasure).toReal)⁻¹ := by
  let M := (offspringMean (reducedProgenyPMF hq).toMeasure).toReal
  let z := Real.exp (-s)
  let T := progenyGF hq z
  let u := progenyLaplaceParameter hq s
  have hz : 0 < z := Real.exp_pos _
  have hz1 : z ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.le)
  have hT : 0 < T := progenyGF_pos hq hz hz1
  have hu : 0 < u := progenyLaplaceParameter_pos hq hs
  have hν := ne_top_of_le_ne_top ENNReal.one_ne_top (reducedOffspring_mean_le_one hq)
  rw [centeredLaplace_offspring_step _ hu.le hν, centeredLaplace_progeny hq hs.le hN,
    reducedOffspring_mean_of_finite_progeny hq hN]
  have he : Real.exp (-u) = T := by
    change Real.exp (- -Real.log T) = T
    rw [neg_neg, Real.exp_log hT]
  have hG : probabilityGF (reducedOffspring hq) T = T / z := by
    apply (eq_div_iff hz.ne').mpr
    rw [mul_comm]
    exact (progenyGF_eq hq ⟨hz.le, hz1⟩).symm
  change Real.exp (u * (1 - M⁻¹)) * probabilityGF (reducedOffspring hq) (Real.exp (-u)) =
    (Real.exp (s * M) * T) ^ M⁻¹
  rw [he, hG, ← Real.exp_log hT, show z = Real.exp (-s) from rfl, ← Real.exp_sub,
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_mul]
  congr 1
  have hM : 0 < M := reducedProgenyMean_toReal_pos hq hN
  change -Real.log T * (1 - M⁻¹) + (Real.log T - -s) = (s * M + Real.log T) * M⁻¹
  field_simp
  ring

/-- At the origin, the change in Laplace parameter has derivative equal to the progeny mean. -/
theorem tendsto_progenyLaplaceParameter_div (hq : IsAdmissible q)
    (hN : offspringMean (reducedProgenyPMF hq).toMeasure ≠ ∞) :
    Tendsto (fun s : ℝ => progenyLaplaceParameter hq s / s) (𝓝[>] 0)
      (𝓝 (offspringMean (reducedProgenyPMF hq).toMeasure).toReal) := by
  let z (s : ℝ) := Real.exp (-s)
  have hz : Tendsto z (𝓝[>] 0) (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h : Continuous z := by dsimp [z]; fun_prop
      have hh : Tendsto z (𝓝[>] 0) (𝓝 (z 0)) := h.continuousAt.continuousWithinAt
      simpa [z] using hh
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
  have hT := (tendsto_progenyGF_nhdsLT_one hq).comp hz
  have hD := (tendsto_probabilityGF_secant (reducedProgenyPMF hq) hN).comp hz
  have hlog : Tendsto (fun y : ℝ => Real.log y / (y - 1)) (𝓝[<] 1) (𝓝 1) := by
    have h := (hasDerivAt_iff_tendsto_slope_left_right.mp (Real.hasDerivAt_log one_ne_zero)).1
    rw [inv_one] at h
    refine h.congr (fun y => ?_)
    rw [slope_def_field, Real.log_one, sub_zero]
  have hexp : Tendsto (fun s : ℝ => (1 - z s) / s) (𝓝[>] 0) (𝓝 1) := by
    have h₀ : HasDerivAt (fun s : ℝ => -s) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
    have h : HasDerivAt z (-1) 0 := by
      simpa [z, Function.comp_def] using (Real.hasDerivAt_exp (-(0 : ℝ))).comp 0 h₀
    have h' := (hasDerivAt_iff_tendsto_slope_left_right.mp h).2.neg
    simpa [slope, z, div_eq_mul_inv, mul_comm, ← mul_neg, neg_sub] using h'
  have h := (((hlog.comp hT).mul hD).mul hexp)
  simp only [one_mul, mul_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s := hs
  have hz0 : 0 < z s := Real.exp_pos _
  have hz1 : z s < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs')
  have ht := (progenyGF_le hq ⟨hz0.le, hz1.le⟩).2.trans_lt hz1
  dsimp only [Function.comp_def, progenyLaplaceParameter, progenyGF]
  change Real.log (progenyGF hq (z s)) / (progenyGF hq (z s) - 1) *
      ((1 - progenyGF hq (z s)) / (1 - z s)) * ((1 - z s) / s) =
    -Real.log (progenyGF hq (z s)) / s
  field_simp [hs'.ne', (sub_pos.mpr hz1).ne', (sub_pos.mpr ht).ne', (sub_ne_zero.mpr ht.ne)]
  ring

private theorem monotoneOn_centeredLaplace (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hstep : ν {z : ℤ | z < -1} = 0) (hint : Integrable (fun z : ℤ => (z : ℝ)) ν) :
    MonotoneOn (centeredLaplace ν) (Ici 0) := by
  intro s hs t ht hst
  rw [← sub_le_sub_iff_right (1 : ℝ), centeredLaplace_sub_one_eq_integral hstep hint hs,
    centeredLaplace_sub_one_eq_integral hstep hint ht]
  have hi {u : ℝ} (hu : 0 ≤ u) : Integrable
      (fun z : ℤ => Real.exp (-u * ((z : ℝ) - mean ν)) - 1 + u * ((z : ℝ) - mean ν)) ν :=
    ((centeredLaplace_integrable hstep hu).sub (integrable_const 1)).add
      ((hint.sub (integrable_const (mean ν))).const_mul u)
  apply integral_mono (hi hs) (hi ht)
  intro z
  let c := (z : ℝ) - mean ν
  let f (u : ℝ) := Real.exp (-u * c) - 1 + u * c
  have hd (u : ℝ) : HasDerivAt f (c * (1 - Real.exp (-u * c))) u := by
    have h₁ := (((hasDerivAt_id u).neg.mul_const c).exp.sub_const 1).add
      ((hasDerivAt_id u).mul_const c)
    convert h₁ using 1
    · rfl
    · change c * (1 - Real.exp (-u * c)) = Real.exp (-u * c) * (-1 * c) + 1 * c
      ring
  have hm : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) (fun u _ => (hd u).continuousAt.continuousWithinAt)
      (fun u _ => (hd u).differentiableAt.differentiableWithinAt) (fun u hu => ?_)
    rw [(hd u).deriv]
    have hu' : 0 ≤ u := interior_subset hu
    by_cases hc : 0 ≤ c
    · exact mul_nonneg hc (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))
    · exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hc)
        (sub_nonpos.mpr (Real.one_le_exp_iff.mpr (by nlinarith)))
  exact hm hs ht hst

private theorem tendsto_mul_rpow_sub_one {a : ℕ → ℝ} {d r : ℝ}
    (h : Tendsto (fun n : ℕ => (n : ℝ) * (a n - 1)) atTop (𝓝 d)) :
    Tendsto (fun n : ℕ => (n : ℝ) * (a n ^ r - 1)) atTop (𝓝 (d * r)) := by
  have ha : Tendsto a atTop (𝓝 1) := by
    have h' := (h.mul (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))).add_const 1
    simp only [mul_zero, zero_add] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    dsimp only [Function.comp_def]
    field_simp
    ring
  let g (x : ℝ) := x ^ r
  have hd : HasDerivAt g r 1 := by
    simpa [g] using (Real.hasDerivAt_rpow_const (x := 1) (p := r) (Or.inl one_ne_zero))
  have hs : Tendsto (dslope g 1) (𝓝 1) (𝓝 r) := by
    have hc := continuousAt_dslope_same.mpr hd.differentiableAt
    change Tendsto (dslope g 1) (𝓝 1) (𝓝 (dslope g 1 1)) at hc
    rwa [dslope_same, hd.deriv] at hc
  refine (h.mul (hs.comp ha)).congr (fun n => ?_)
  dsimp only [Function.comp_def]
  rw [mul_assoc, ← smul_eq_mul (a n - 1), sub_smul_dslope]
  simp [g]

private theorem tendsto_progeny_transfer_at_scaled_parameter (hq : IsAdmissible q)
    (hN : offspringMean (reducedProgenyPMF hq).toMeasure ≠ ∞)
    {β : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2)
    (hTail : IsRegVaryAtTop (fun x : ℝ => (progenyIntegerLaw hq).real {n : ℤ | x < (n : ℝ)}) (-β))
    {l : ℝ} (hl : 0 < l) :
    Tendsto (fun n : ℕ => (n : ℝ) * (centeredLaplace (stepLaw (reducedOffspring hq))
      (progenyLaplaceParameter hq (l / tailNorming (progenyIntegerLaw hq) β n)) - 1))
      atTop (𝓝 (l ^ β * ((offspringMean (reducedProgenyPMF hq).toMeasure).toReal)⁻¹)) := by
  let := progenyIntegerLaw_isProbabilityMeasure hq
  have hb := tailNorming_tendsto_atTop hβ1 hβ2 hTail
  have h := canonical_centeredLaplace_limit (progenyIntegerLaw_neg hq)
    (integrable_progenyIntegerLaw hq hN) hβ1 hβ2 hTail hl
  refine (tendsto_mul_rpow_sub_one (r := ((offspringMean (reducedProgenyPMF hq).toMeasure).toReal)⁻¹)
    h).congr' ?_
  filter_upwards [hb.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
  simp only [centeredLaplace_offspring_of_progeny hq hN (div_pos hl hn)]

private theorem tendsto_progenyLaplaceParameter_scaled (hq : IsAdmissible q)
    (hN : offspringMean (reducedProgenyPMF hq).toMeasure ≠ ∞)
    {b : ℕ → ℝ} (hb : Tendsto b atTop atTop) {l : ℝ} (hl : 0 < l) :
    Tendsto (fun n : ℕ => progenyLaplaceParameter hq (l / b n) * b n) atTop
      (𝓝 ((offspringMean (reducedProgenyPMF hq).toMeasure).toReal * l)) := by
  have harg : Tendsto (fun n : ℕ => l / b n) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using (tendsto_inv_atTop_zero.comp hb).const_mul l
    · filter_upwards [hb.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
      exact div_pos hl hn
  have h := ((tendsto_progenyLaplaceParameter_div hq hN).comp harg).mul_const l
  refine h.congr' ?_
  filter_upwards [hb.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
  dsimp only [Function.comp_def]
  field_simp

/-- A regularly varying total-progeny tail with exponent in minus two to minus one implies
stable attraction of the reduced offspring steps at the same index. -/
theorem reducedOffspring_attracted_of_progeny_tail (hq : IsAdmissible q)
    (hN : offspringMean (reducedProgenyPMF hq).toMeasure ≠ ∞)
    {β : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2)
    (hTail : IsRegVaryAtTop (fun x : ℝ => (progenyIntegerLaw hq).real {n : ℤ | x < (n : ℝ)}) (-β)) :
    ∃ B : ℕ → ℝ, IsStableAttracted (stepLaw (reducedOffspring hq)) β
      (mean (stepLaw (reducedOffspring hq))) B := by
  let := progenyIntegerLaw_isProbabilityMeasure hq
  let ξ := stepLaw (reducedOffspring hq)
  let M := (offspringMean (reducedProgenyPMF hq).toMeasure).toReal
  let b := tailNorming (progenyIntegerLaw hq) β
  let A := M ^ (1 / β)
  let B (n : ℕ) := b n / (M * A)
  have hM : 0 < M := reducedProgenyMean_toReal_pos hq hN
  have hA : 0 < A := Real.rpow_pos_of_pos hM _
  have hb : Tendsto b atTop atTop := tailNorming_tendsto_atTop hβ1 hβ2 hTail
  have hbpos := hb.eventually (eventually_gt_atTop (0 : ℝ))
  have hB : ∀ᶠ n in atTop, 0 < B n := hbpos.mono fun _ hn => div_pos hn (mul_pos hM hA)
  have hneg : ξ {z : ℤ | z < -1} = 0 := stepLaw_lt_neg_one _
  have hint : Integrable (fun z : ℤ => (z : ℝ)) ξ :=
    BGW.Looptrees.integrable_stepLaw_of_offspringMean_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (reducedOffspring_mean_le_one hq))
  refine ⟨B, CanonicalAttraction.isStableAttracted_of_centered_one_step_limit
    ⟨hβ1, hβ2.le⟩ hneg hint hB (fun l hl => ?_)⟩
  let P (n : ℕ) (s : ℝ) := (n : ℝ) * (centeredLaplace ξ s - 1)
  have hP (n : ℕ) : MonotoneOn (P n) (Ici 0) := by
    intro x hx y hy hxy
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right
      (monotoneOn_centeredLaplace ξ hneg hint hx hy hxy) 1) (Nat.cast_nonneg _)
  have hS (c : ℝ) (hc : 0 < c) : Tendsto (fun n : ℕ =>
      P n (progenyLaplaceParameter hq ((A * c) / b n))) atTop (𝓝 (c ^ β)) := by
    have hh := tendsto_progeny_transfer_at_scaled_parameter hq hN hβ1 hβ2 hTail (mul_pos hA hc)
    have hpow : A ^ β = M := by
      dsimp only [A]
      rw [← Real.rpow_mul hM.le, one_div, inv_mul_cancel₀ (by linarith : β ≠ 0), Real.rpow_one]
    rw [Real.mul_rpow hA.le hc.le, hpow, mul_comm M, mul_assoc, mul_inv_cancel₀ hM.ne', mul_one] at hh
    exact hh
  have hU (c : ℝ) (hc : 0 < c) : Tendsto (fun n : ℕ =>
      progenyLaplaceParameter hq ((A * c) / b n) * b n) atTop (𝓝 (M * (A * c))) :=
    tendsto_progenyLaplaceParameter_scaled hq hN hb (mul_pos hA hc)
  have hscale {n : ℕ} (hn : 0 < b n) : (l / B n) * b n = M * (A * l) := by
    dsimp only [B]
    field_simp
  change Tendsto (fun n : ℕ => P n (l / B n)) atTop (𝓝 (l ^ β))
  rw [tendsto_order]
  constructor
  · intro y hy
    have hc : ContinuousAt (fun c : ℝ => c ^ β) l :=
      Real.continuousAt_rpow_const l β (Or.inl hl.ne')
    have he : ∀ᶠ c in 𝓝[<] l, y < c ^ β := nhdsWithin_le_nhds (hc.tendsto.eventually (lt_mem_nhds hy))
    obtain ⟨c, hyc, hcpos, hcl⟩ := (he.and ((Ioo_mem_nhdsLT hl : Ioo 0 l ∈ 𝓝[<] l))).exists
    have hlc : M * (A * c) < M * (A * l) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hcl hA) hM
    filter_upwards [(hS c hcpos).eventually (lt_mem_nhds hyc),
      (hU c hcpos).eventually (gt_mem_nhds hlc), hbpos, hB] with n hn hnu hnb hnB
    have hus : progenyLaplaceParameter hq ((A * c) / b n) ≤ l / B n := by
      apply le_of_mul_le_mul_right _ hnb
      rw [hscale hnb]
      exact hnu.le
    exact hn.trans_le (hP n (progenyLaplaceParameter_pos hq (div_pos (mul_pos hA hcpos) hnb)).le
      (div_pos hl hnB).le hus)
  · intro y hy
    have hc : ContinuousAt (fun c : ℝ => c ^ β) l :=
      Real.continuousAt_rpow_const l β (Or.inl hl.ne')
    have he : ∀ᶠ c in 𝓝[>] l, c ^ β < y := nhdsWithin_le_nhds (hc.tendsto.eventually (gt_mem_nhds hy))
    obtain ⟨c, hcy, hlc⟩ := (he.and (self_mem_nhdsWithin : Ioi l ∈ 𝓝[>] l)).exists
    have hcpos : 0 < c := hl.trans hlc
    have hcl : M * (A * l) < M * (A * c) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hlc hA) hM
    filter_upwards [(hS c hcpos).eventually (gt_mem_nhds hcy),
      (hU c hcpos).eventually (lt_mem_nhds hcl), hbpos, hB] with n hn hnu hnb hnB
    have hus : l / B n ≤ progenyLaplaceParameter hq ((A * c) / b n) := by
      apply le_of_mul_le_mul_right _ hnb
      rw [hscale hnb]
      exact hnu.le
    exact (hP n (div_pos hl hnB).le
      (progenyLaplaceParameter_pos hq (div_pos (mul_pos hA hcpos) hnb)).le hus).trans_lt hn

/-- Regular variation of the total progeny tail transfers to the reduced offspring step tail. -/
theorem reducedOffspring_step_tail_of_progeny_tail (hq : IsAdmissible q)
    (hN : offspringMean (reducedProgenyPMF hq).toMeasure ≠ ∞)
    {β : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2)
    (hTail : IsRegVaryAtTop (fun x : ℝ => (progenyIntegerLaw hq).real {n : ℤ | x < (n : ℝ)}) (-β)) :
    IsRegVaryAtTop (fun x : ℝ => (stepLaw (reducedOffspring hq)).real {n : ℤ | x < (n : ℝ)}) (-β) := by
  obtain ⟨B, hB⟩ := reducedOffspring_attracted_of_progeny_tail hq hN hβ1 hβ2 hTail
  have hint := BGW.Looptrees.integrable_stepLaw_of_offspringMean_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top (reducedOffspring_mean_le_one hq))
  exact DomainCriterion.rightTail_regularlyVarying hB (stepLaw_lt_neg_one _) hint
    (DomainCriterion.not_integrable_sq_of_index_lt_two hB hint hβ2) hβ2

end PlanarMapBoundaryLooptrees.Maps.Scoop
