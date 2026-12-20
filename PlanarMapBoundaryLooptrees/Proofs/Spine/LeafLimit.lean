module

public import PlanarMapBoundaryLooptrees.Proofs.Spine.GeneratingFunction
import BGW.StableTrees.SurvivalConsequences
import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

open BGW BGW.Spine BGW.StableTrees Filter MeasureTheory Set
open scoped ENNReal Topology

namespace PlanarMapBoundaryLooptrees.Spine

/-- The number of detached components at a scaled height, divided by the offspring norming. -/
noncomputable def normalizedSpineLeaves (B : ℕ → ℝ) (n : ℕ) (t : ℝ)
    (s : ℕ → SpineStep) : ℝ :=
  (trunkLeaves (spinePrefix s (spineHeight B n t)) : ℝ) / B n

/-- The normalized leaf count is measurable because it is a function of finitely many steps. -/
theorem measurable_normalizedSpineLeaves (B : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    Measurable (normalizedSpineLeaves B n t) := by
  let h := spineHeight B n t
  exact (measurable_of_countable (fun s : Fin h → SpineStep =>
    (trunkLeaves (List.ofFn s) : ℝ) / B n)).comp (Measurable.of_eval fun i => measurable_pi_apply (i : ℕ))

private theorem integral_exp_trunkLeaves (μ : PMF ℕ) (hc : IsCritical μ)
    (h : ℕ) (v : ℝ) :
    ∫ s : ℕ → SpineStep, Real.exp (v * (trunkLeaves (spinePrefix s h) : ℝ))
        ∂infiniteSpineLaw μ hc =
      Real.exp v * spineExcessPGF μ hc (Real.exp v) ^ h := by
  let P := (criticalSpineStepLaw μ hc).toMeasure
  let f (z : SpineStep) := Real.exp v ^ (z.1.1 - 1)
  have he (s : Fin h → SpineStep) :
      Real.exp (v * (trunkLeaves (List.ofFn s) : ℝ)) = Real.exp v * ∏ i, f (s i) := by
    simp only [trunkLeaves, List.map_ofFn, List.sum_ofFn, Nat.cast_add, Nat.cast_one,
      Nat.cast_sum, mul_add, mul_one, Real.exp_add, Finset.mul_sum, Real.exp_sum,
      Function.comp_apply, f, ← Real.exp_nat_mul]
    simp only [mul_comm v]
  have hmap := integral_map (μ := infiniteSpineLaw μ hc)
    (f := fun s : Fin h → SpineStep => Real.exp (v * (trunkLeaves (List.ofFn s) : ℝ)))
    (Measurable.of_eval (f := fun (s : ℕ → SpineStep) (i : Fin h) => s i)
      fun i => measurable_pi_apply (i : ℕ)).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable
  change (∫ s : ℕ → SpineStep, Real.exp (v * (trunkLeaves (List.ofFn
    (fun i : Fin h => s i)) : ℝ)) ∂infiniteSpineLaw μ hc) = _
  rw [← hmap, infiniteSpineLaw_eq_infinitePi,
    Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]
  simp_rw [he]
  rw [integral_const_mul, integral_fintype_prod_eq_prod]
  have hstep : ∫ z, f z ∂P = spineExcessPGF μ hc (Real.exp v) := by
    unfold spineExcessPGF criticalSpineDegreeLaw
    rw [← PMF.toMeasure_map _ _ (measurable_of_countable _),
      integral_map (measurable_of_countable _).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable]
  change Real.exp v * (∏ _ : Fin h, ∫ z, f z ∂P) = _
  rw [hstep, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- At each fixed time the Laplace transforms of the normalized leaf count converge to
those of the deterministic leaf-count limit. -/
theorem tendsto_integral_exp_normalizedSpineLeaves {μ : PMF ℕ} (hc : IsCritical μ)
    {B : ℕ → ℝ} (hB : GaussianNorming μ B) (hne : μ 1 ≠ 1)
    {t lam : ℝ} (ht : 0 ≤ t) (hlam : 0 < lam) :
    Tendsto (fun n => ∫ s, Real.exp (-lam * normalizedSpineLeaves B n t s)
        ∂infiniteSpineLaw μ hc) atTop (𝓝 (Real.exp (-lam * (2 * t)))) := by
  obtain ⟨a, ha, hBa⟩ := Common.exists_domain_ratio hc hne hB
  have hd := tendsto_spineExcess_laplace_defect ha hB hBa hlam
  have hp := Survival.tendsto_extinction_pow_of_scaled (tendsto_heightScale ha hBa)
    hd (show 0 < 2 * lam by positivity) ht
  simp only [sub_sub_cancel] at hp
  have hv : Tendsto (fun n => -lam / B n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hB.tendsto_norming_atTop
  have h := hv.rexp.mul hp
  rw [Real.exp_zero, one_mul, show -(t * (2 * lam)) = -lam * (2 * t) by ring] at h
  refine h.congr (fun n => ?_)
  change Real.exp (-lam / B n) * spineExcessPGF μ hc (Real.exp (-lam / B n)) ^
    spineHeight B n t = _
  rw [← integral_exp_trunkLeaves μ hc]
  apply integral_congr_ae
  filter_upwards with s
  unfold normalizedSpineLeaves
  ring_nf

private theorem exp_separation {x c ε : ℝ} (h : ε < |x - c|) :
    min (Real.exp (-(c - ε)) - Real.exp (-c)) (Real.exp (-c) - Real.exp (-(c + ε))) ≤
      |Real.exp (-x) - Real.exp (-c)| := by
  rw [lt_abs] at h
  rcases h with h | h
  · have he := Real.exp_le_exp.mpr (show -x ≤ -(c + ε) by linarith)
    refine (min_le_right _ _).trans ((sub_le_sub_left he _).trans ?_)
    rw [← neg_sub]
    exact neg_le_abs _
  · have he := Real.exp_le_exp.mpr (show -(c - ε) ≤ -x by linarith)
    exact (min_le_left _ _).trans ((sub_le_sub_right he _).trans (le_abs_self _))

private theorem integrable_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Measurable f) {c : ℝ} (hb : ∀ s, |f s| ≤ c) :
    Integrable f P :=
  (integrable_const c).mono' hf.aestronglyMeasurable (ae_of_all _ fun s => by
    simpa only [Real.norm_eq_abs] using hb s)

/-- At each fixed time the normalized leaf count converges in probability to twice that time. -/
theorem tendsto_measure_normalizedSpineLeaves {μ : PMF ℕ} (hc : IsCritical μ)
    {B : ℕ → ℝ} (hB : GaussianNorming μ B) (hne : μ 1 ≠ 1)
    {t : ℝ} (ht : 0 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (infiniteSpineLaw μ hc).real
      {s | ε < |normalizedSpineLeaves B n t s - 2 * t|}) atTop (𝓝 0) := by
  let P := infiniteSpineLaw μ hc
  have : IsProbabilityMeasure P := by
    rw [show P = _ from infiniteSpineLaw_eq_infinitePi μ hc]
    infer_instance
  let X := fun n s => normalizedSpineLeaves B n t s
  let Y := fun n s => Real.exp (-X n s)
  let c := Real.exp (-(2 * t))
  let δ := min (Real.exp (-(2 * t - ε)) - c) (c - Real.exp (-(2 * t + ε)))
  have hδ : 0 < δ := lt_min (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
    (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
  have hc' : 0 < c := Real.exp_pos _
  have hBpos := hB.tendsto_norming_atTop.eventually_gt_atTop 0
  have hY (n : ℕ) : Measurable (Y n) :=
    (measurable_normalizedSpineLeaves B n t).neg.exp
  have hYle (n : ℕ) (hn : 0 < B n) (s : ℕ → SpineStep) : Y n s ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg _) hn.le))
  have hY0 (n : ℕ) (s : ℕ → SpineStep) : 0 ≤ Y n s := (Real.exp_pos _).le
  have hIntY : Tendsto (fun n => ∫ s, Y n s ∂P) atTop (𝓝 c) := by
    simpa only [Y, X, P, c, neg_one_mul] using
      tendsto_integral_exp_normalizedSpineLeaves hc hB hne ht (lam := 1) one_pos
  have hIntYY : Tendsto (fun n => ∫ s, (Y n s)^2 ∂P) atTop (𝓝 (c^2)) := by
    simp only [Y, X, P, c, ← Real.exp_nat_mul, Nat.cast_ofNat]
    simpa only [neg_mul, mul_neg] using
      tendsto_integral_exp_normalizedSpineLeaves hc hB hne ht (lam := 2) (by norm_num)
  have hIntV : Tendsto (fun n => ∫ s, (Y n s - c)^2 ∂P) atTop (𝓝 0) := by
    have hl := (hIntYY.sub (hIntY.const_mul (2 * c))).add (tendsto_const_nhds (x := c^2))
    rw [show c^2 - 2 * c * c + c^2 = 0 by ring] at hl
    refine hl.congr' ?_
    filter_upwards [hBpos] with n hn
    have hi : Integrable (Y n) P :=
      integrable_of_abs_le (hY n) fun s => (abs_of_nonneg (hY0 n s)).trans_le (hYle n hn s)
    have hii : Integrable (fun s => (Y n s)^2) P :=
      integrable_of_abs_le ((hY n).pow_const _) fun s => by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_one₀ (hY0 n s) (hYle n hn s)
    let g : (ℕ → SpineStep) → ℝ :=
      ((fun s => (Y n s)^2) - (fun s => (2 * c) * Y n s)) + fun _ => c^2
    calc
      _ = ∫ s, g s ∂P := by
        dsimp only [g]
        rw [integral_add' (hii.sub (hi.const_mul _)) (integrable_const _),
          integral_sub' hii (hi.const_mul _)]
        simp only [integral_const_mul, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
      _ = _ := by
        apply integral_congr_ae
        exact ae_of_all _ fun s => by dsimp [g]; ring
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (by simpa only [zero_div] using hIntV.div_const (δ^2))
  filter_upwards [hBpos] with n hn
  have hi : Integrable (fun s => (Y n s - c)^2) P :=
    integrable_of_abs_le (c := (1 + c)^2) (((hY n).sub measurable_const).pow_const _) fun s => by
      rw [abs_of_nonneg (sq_nonneg _)]
      have hy : 0 ≤ Y n s := hY0 n s
      have hy' : Y n s ≤ 1 := hYle n hn s
      rw [← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      rw [abs_le]
      constructor <;> linarith
  apply (le_div_iff₀ (sq_pos_of_pos hδ)).mpr
  rw [mul_comm]
  change δ^2 * P.real {s | ε < |X n s - 2 * t|} ≤ _
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg _))
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hi (δ^2))
  intro s hs
  have he : δ ≤ |Y n s - c| := exp_separation hs
  change δ^2 ≤ (Y n s - c)^2
  simpa only [sq_abs] using pow_le_pow_left₀ hδ.le he 2

end PlanarMapBoundaryLooptrees.Spine
