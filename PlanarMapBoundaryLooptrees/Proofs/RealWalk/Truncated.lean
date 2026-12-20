module

public import PlanarMapBoundaryLooptrees.Proofs.RealWalk.Survival
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Independence.Integration

/-!
# An exponential bound for survival without a large increment

The lower-clipped increments retain a negative mean. The exponential estimate splits at
a sublinear cutoff. Above that cutoff, regular variation controls the truncated moment.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open BGW.Probability.RealWalk
open scoped ENNReal Topology

namespace PlanarMapBoundaryLooptrees.RealWalk

attribute [local instance] iidIncrements_isProbabilityMeasure

private theorem exp_le_linear_add {u ε : ℝ} (hu : |u| ≤ ε) (hε : ε ≤ 1) :
    Real.exp u ≤ 1 + u + ε * |u| := by
  have h := Real.norm_exp_sub_one_sub_id_le (by simpa only [Real.norm_eq_abs] using hu.trans hε)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, pow_two] at h
  linarith [(le_abs_self _).trans h, mul_le_mul_of_nonneg_right hu (abs_nonneg u)]

private theorem tendsto_log_div_rpow {b : ℝ} (hb : 0 < b) :
    Tendsto (fun t : ℝ => Real.log t / t ^ b) atTop (𝓝 0) :=
  (isLittleO_log_rpow_atTop hb).tendsto_div_nhds_zero

/-- Without an increment at least `δ * n`, survival is negligible on the right-tail scale. -/
theorem exists_truncated_survival_negligible {ν : ProbabilityMeasure ℝ} {β γ : ℝ}
    (hν : NegativeDriftTail ν γ β) {d : ℝ} (hd : 0 < d) :
    ∃ δ : ℝ, 0 < δ ∧ δ < d ∧ Tendsto (fun n : ℕ =>
      (iidIncrements ν).real (survivesUntil n ∩ {ω | ∀ i < n - 1, ω i < δ * n}) /
        stepRightTail ν (γ * n)) atTop (𝓝 0) := by
  obtain ⟨M, hM, hYint, hYneg⟩ := exists_integrable_lowerClip_mean_neg ν hν.integrable
    (hν.mean ▸ neg_lt_zero.mpr hν.drift_pos)
  let μ := iidIncrements ν
  let Y (x : ℝ) := max x (-M)
  let a := -(∫ x, Y x ∂(ν : Measure ℝ))
  have ha : 0 < a := neg_pos.mpr hYneg
  let q := β + 1
  let c := 4 * q / a
  have hq : 0 < q := by dsimp [q]; linarith [hν.beta_gt_one]
  have hc : 0 < c := by dsimp [c]; positivity
  have hcq : a * c / 4 = q := by dsimp [c]; field_simp
  let b := (β⁻¹ + 1) / 2
  have hβ : 0 < β := zero_lt_one.trans hν.beta_gt_one
  have hβinv : β⁻¹ < 1 := (inv_lt_one₀ hβ).2 hν.beta_gt_one
  have hb : 0 < b := by dsimp [b]; positivity
  have hb1 : b < 1 := by dsimp [b]; linarith
  have hbβ : 1 < b * β := by
    dsimp [b]
    rw [div_mul_eq_mul_div, add_mul, inv_mul_cancel₀ hβ.ne', one_mul]
    linarith [hν.beta_gt_one]
  let δ := min (d / 2) ((b * β - 1) / (2 * c))
  have hδ : 0 < δ := lt_min (by positivity) (div_pos (sub_pos.mpr hbβ) (by positivity))
  have hδd : δ < d := (min_le_left _ _).trans_lt (by linarith)
  have hcδ : 1 + c * δ < b * β := by
    have h := mul_le_mul_of_nonneg_left (min_le_right (d / 2) ((b * β - 1) / (2 * c))) hc.le
    have he : c * ((b * β - 1) / (2 * c)) = (b * β - 1) / 2 := by field_simp
    linarith
  refine ⟨δ, hδ, hδd, ?_⟩
  let s (t : ℝ) := c * (Real.log t / t)
  let f (t x : ℝ) := if x < δ * t then Real.exp (s t * Y x) else 0
  have hf (t : ℝ) : Measurable (f t) := by
    have he : f t = (Iio (δ * t)).indicator (fun x => Real.exp (s t * Y x)) := by
      funext x
      rfl
    rw [he]
    exact (by dsimp [Y]; fun_prop : Measurable fun x => Real.exp (s t * Y x)).indicator
      measurableSet_Iio
  let L := ∫ x, |Y x| ∂(ν : Measure ℝ)
  let ε := min 1 (a / (4 * (L + 1)))
  have hL : 0 ≤ L := integral_nonneg (fun _ => abs_nonneg _)
  have hε : 0 < ε := lt_min one_pos (div_pos ha (by positivity))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεL : ε * L ≤ a / 4 := by
    have he := (le_div_iff₀ (show 0 < 4 * (L + 1) by positivity)).mp
      (min_le_right (1 : ℝ) (a / (4 * (L + 1))))
    nlinarith
  have hs0 : Tendsto s atTop (𝓝 0) := by
    have h := (tendsto_log_div_rpow zero_lt_one).const_mul c
    simpa only [Real.rpow_one, mul_zero] using h
  have hsb : Tendsto (fun t => s t * t ^ b) atTop (𝓝 0) := by
    have h := (tendsto_log_div_rpow (show 0 < 1 - b by linarith)).const_mul c
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp [s]
    rw [Real.rpow_sub ht, Real.rpow_one]
    field_simp [ht.ne', (Real.rpow_pos_of_pos ht b).ne']
  have hlarge :
      Tendsto (fun t : ℝ => t ^ (1 + c * δ) * stepRightTail ν (t ^ b)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_stepRightTail_zero hν.right_tail
      (q := (1 + c * δ) / b) ((div_lt_iff₀ hb).mpr (by linarith))).comp
        (tendsto_rpow_atTop hb)
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    change (t ^ b) ^ ((1 + c * δ) / b) * _ = _
    rw [← Real.rpow_mul ht.le, show b * ((1 + c * δ) / b) = 1 + c * δ by field_simp]
  have hmgf : ∀ᶠ t : ℝ in atTop, (∫ x, f t x ∂(ν : Measure ℝ)) ≤ 1 - a * s t / 2 := by
    have hsM := hs0.mul_const M
    rw [zero_mul] at hsM
    filter_upwards [eventually_ge_atTop (max 2 (Real.exp 1)),
      hsM.eventually_lt_const hε, hsb.eventually_lt_const hε,
      hlarge.eventually_lt_const (show 0 < a * c / 4 by positivity)] with t ht hsm hst htF
    have ht0 : 0 < t := by linarith [(le_max_left (2 : ℝ) (Real.exp 1)).trans ht]
    have hlog : 1 ≤ Real.log t := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans ht)
    have hs : 0 ≤ s t := by dsimp [s]; positivity
    have htδ : 0 < δ * t := mul_pos hδ ht0
    have htb : 0 < t ^ b := Real.rpow_pos_of_pos ht0 _
    have hexp : Real.exp (s t * (δ * t)) = t ^ (c * δ) := by
      rw [Real.rpow_def_of_pos ht0]
      congr 1
      dsimp [s]
      field_simp
    let H (x : ℝ) := 1 + s t * Y x + ε * s t * |Y x| +
      (Ici (t ^ b)).indicator (fun _ => t ^ (c * δ)) x
    have hYi : Integrable Y (ν : Measure ℝ) := hYint
    have hYa : Integrable (fun x => |Y x|) (ν : Measure ℝ) := hYi.abs
    have hHi : Integrable H (ν : Measure ℝ) :=
      (((integrable_const 1).add (hYi.const_mul _)).add (hYa.const_mul _)).add
        ((integrable_const _).indicator measurableSet_Ici)
    have hbound (x : ℝ) : f t x ≤ H x := by
      have hlinear : 0 ≤ ε * s t * |Y x| := by positivity
      have htail : 0 ≤ (Ici (t ^ b)).indicator (fun _ : ℝ => t ^ (c * δ)) x :=
        indicator_nonneg (fun _ _ => Real.rpow_nonneg ht0.le (c * δ)) x
      by_cases hx : x < δ * t
      · rw [show f t x = Real.exp (s t * Y x) from ite_eq_left hx]
        by_cases hxb : x < t ^ b
        · have hy : Y x ≤ t ^ b := max_le hxb.le (by linarith)
          have hyM : -M ≤ Y x := le_max_right _ _
          have hu : |s t * Y x| ≤ ε := by
            rw [abs_le]
            constructor
            · have := mul_le_mul_of_nonneg_left hyM hs
              linarith
            · exact (mul_le_mul_of_nonneg_left hy hs).trans hst.le
          have he := exp_le_linear_add hu hε1
          rw [abs_mul, abs_of_nonneg hs, ← mul_assoc] at he
          exact he.trans (le_add_of_nonneg_right htail)
        · have hy : 0 ≤ Y x := htb.le.trans ((le_of_not_gt hxb).trans (le_max_left _ _))
          have hy' : Y x ≤ δ * t := max_le hx.le (by linarith)
          have he := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy' hs)).trans_eq hexp
          have hr : 0 ≤ 1 + s t * Y x + ε * s t * |Y x| := by positivity
          exact he.trans (by
            dsimp [H]
            rw [indicator_of_mem (mem_Ici.mpr (le_of_not_gt hxb))]
            exact le_add_of_nonneg_left hr)
      · rw [show f t x = 0 from ite_eq_right hx]
        have hy : 0 ≤ Y x := htδ.le.trans ((le_of_not_gt hx).trans (le_max_left _ _))
        dsimp [H]
        positivity
    have htail : t ^ (c * δ) * stepRightTail ν (t ^ b) ≤ a * s t / 4 := by
      rw [Real.rpow_add ht0, Real.rpow_one] at htF
      have hh := (le_div_iff₀ ht0).2 (show t ^ (c * δ) * stepRightTail ν (t ^ b) * t ≤
          a * c / 4 by linarith [show t ^ (c * δ) * stepRightTail ν (t ^ b) * t =
          t * t ^ (c * δ) * stepRightTail ν (t ^ b) by ring])
      calc
        _ ≤ a * c / 4 / t := hh
        _ ≤ a * s t / 4 := by
          dsimp [s]
          calc
            a * c / 4 / t = (a * c / 4) * (1 / t) := by ring
            _ ≤ (a * c / 4) * (Real.log t / t) :=
              mul_le_mul_of_nonneg_left ((div_le_div_iff_of_pos_right ht0).2 hlog) (by positivity)
            _ = a * (c * (Real.log t / t)) / 4 := by ring
    have hinter : (∫ x, H x ∂(ν : Measure ℝ)) =
        1 - a * s t + ε * s t * L + t ^ (c * δ) * stepRightTail ν (t ^ b) := by
      dsimp [H]
      have h₁ : Integrable (fun x => 1 + s t * Y x) (ν : Measure ℝ) :=
        (integrable_const _).add (hYi.const_mul _)
      have h₂ : Integrable (fun x => ε * s t * |Y x|) (ν : Measure ℝ) := hYa.const_mul _
      have h₃ : Integrable ((Ici (t ^ b)).indicator (fun _ => t ^ (c * δ))) (ν : Measure ℝ) :=
        (integrable_const _).indicator measurableSet_Ici
      have h₄ := integral_add (h₁.add h₂) h₃
      have h₅ := integral_add h₁ h₂
      have h₆ := integral_add (integrable_const (1 : ℝ) (μ := (ν : Measure ℝ)))
        (hYi.const_mul (s t))
      simp only [Pi.add_apply] at h₄ h₅ h₆
      rw [h₄, h₅, h₆, integral_const, probReal_univ, one_smul,
        integral_const_mul, integral_const_mul, integral_indicator measurableSet_Ici,
        setIntegral_const, smul_eq_mul]
      have hYa' : (∫ x, Y x ∂(ν : Measure ℝ)) = -a := (neg_neg _).symm
      rw [hYa']
      change 1 + s t * (-a) + ε * s t * L + stepRightTail ν (t ^ b) * t ^ (c * δ) = _
      ring
    apply (integral_mono_of_nonneg (ae_of_all _ fun x => by
      dsimp [f]
      split_ifs <;> positivity) hHi (ae_of_all _ hbound)).trans
    rw [hinter]
    nlinarith [mul_le_mul_of_nonneg_right hεL hs]
  have hP := (tendsto_rpow_mul_stepRightTail_atTop hν.right_tail (show β < q by
    dsimp [q]; linarith)).comp (tendsto_natCast_atTop_atTop.const_mul_atTop hν.drift_pos)
  have hlim := hP.inv_tendsto_atTop.const_mul (γ ^ q)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => div_nonneg measureReal_nonneg ENNReal.toReal_nonneg) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hmgf,
    eventually_ge_atTop (2 : ℕ)] with n hmg hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnone : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hs : 0 ≤ s n := by
    dsimp [s]
    exact mul_nonneg hc.le (div_nonneg (Real.log_nonneg hnone) hn0.le)
  let m := n - 1
  let W := survivesUntil n ∩ {ω : ℕ → ℝ | ∀ i < m, ω i < δ * n}
  have hW : MeasurableSet W := by
    have he : W = survivesUntil n ∩ ⋂ i ∈ Finset.range m, {ω | ω i < δ * n} := by
      ext ω
      simp [W]
    rw [he]
    exact (measurableSet_survivesUntil n).inter (Finset.measurableSet_biInter _ fun i _ =>
      measurableSet_lt (measurable_pi_apply i) measurable_const)
  have hpos (x : ℝ) : 0 ≤ f n x := by
    dsimp [f]
    split_ifs <;> positivity
  have hfat (x : ℝ) : f n x ≤ Real.exp (s n * (δ * n)) := by
    dsimp [f]
    split_ifs with h
    · exact Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_left
        (max_le h.le (by linarith [mul_nonneg hδ.le hn0.le])) hs
    · positivity
  have hcoord (i : Fin m) : Measurable (fun ω : ℕ → ℝ => ω i) := measurable_pi_apply (i : ℕ)
  have hmap (i : Fin m) : μ.map (fun ω : ℕ → ℝ => ω i) = (ν : Measure ℝ) := map_coord ν i
  have hind : iIndepFun (fun (i : Fin m) (ω : ℕ → ℝ) => ω i) μ :=
    (iIndepFun_coord ν).precomp Fin.val_injective
  have he : (∫ ω : ℕ → ℝ, ∏ i : Fin m, f n (ω i) ∂μ) =
      (∫ x, f n x ∂(ν : Measure ℝ)) ^ m := by
    rw [hind.integral_fun_prod_comp (fun i => (hcoord i).aemeasurable)
      (fun i => (hf n).aestronglyMeasurable)]
    have hi (i : Fin m) : (∫ ω, f n (ω i) ∂μ) = ∫ x, f n x ∂(ν : Measure ℝ) := by
      rw [← hmap i, integral_map (hcoord i).aemeasurable (hf n).aestronglyMeasurable]
    simp only [hi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hInt : Integrable (fun ω : ℕ → ℝ => ∏ i : Fin m, f n (ω i)) μ := by
    refine (integrable_const (Real.exp (s n * (δ * n)) ^ m)).mono
      ((Finset.measurable_fun_prod _ fun i _ => (hf n).comp (hcoord i)).aestronglyMeasurable)
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (Finset.prod_nonneg (s := Finset.univ) fun (i : Fin m) _ =>
      hpos (ω i)), Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ ∏ _i : Fin m, Real.exp (s n * (δ * n)) :=
        Finset.prod_le_prod₀ (fun i _ => hpos (ω i)) (fun i _ => hfat (ω i))
      _ = _ := by simp
  have hWbound : μ.real W ≤ (∫ x, f n x ∂(ν : Measure ℝ)) ^ m := by
    rw [← he, ← integral_indicator_one hW]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator hW) hInt (fun ω => ?_)
    by_cases hω : ω ∈ W
    · rw [indicator_of_mem hω, Fin.prod_univ_eq_prod_range (fun i => f n (ω i))]
      have hprod : ∏ i ∈ Finset.range m, f n (ω i) =
          Real.exp (s n * ∑ i ∈ Finset.range m, Y (ω i)) := by
        rw [Finset.mul_sum, Real.exp_sum]
        exact Finset.prod_congr rfl fun i hi => ite_eq_left (hω.2 i (Finset.mem_range.mp hi))
      rw [hprod]
      have hS := hω.1 m (by dsimp [m]; omega)
      exact Real.one_le_exp (mul_nonneg hs (hS.trans
        (Finset.sum_le_sum fun i _ => le_max_left _ _)))
    · rw [indicator_of_notMem hω]
      exact Finset.prod_nonneg (fun i _ => hpos (ω i))
  have hbase : 0 ≤ 1 - a * s n / 2 := (integral_nonneg hpos).trans hmg
  have hB : μ.real W ≤ (n : ℝ) ^ (-q) := by
    calc
      _ ≤ (1 - a * s n / 2) ^ m := hWbound.trans (pow_le_pow_left₀ (integral_nonneg hpos) hmg _)
      _ ≤ Real.exp (-(a * s n / 2) * m) := by
        rw [mul_comm (-(a * s n / 2)), Real.exp_nat_mul]
        have hle : 1 - a * s n / 2 ≤ Real.exp (-(a * s n / 2)) := by
          linarith [Real.add_one_le_exp (-(a * s n / 2))]
        exact pow_le_pow_left₀ hbase hle _
      _ ≤ _ := by
        rw [Real.rpow_def_of_pos hn0]
        apply Real.exp_le_exp.mpr
        have hmn : (n : ℝ) / 2 ≤ m := by
          dsimp [m]
          rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
          linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]
        have hh := mul_le_mul_of_nonneg_left hmn (show 0 ≤ a * s n / 2 by positivity)
        have hcalc : a * s n / 2 * ((n : ℝ) / 2) = q * Real.log n := by
          calc
            _ = (a * c / 4) * Real.log n := by dsimp [s]; field_simp; ring
            _ = _ := by rw [hcq]
        linarith
  have hF := stepRightTail_pos hν.right_tail (γ * n)
  apply (div_le_div_of_nonneg_right hB hF.le).trans_eq
  change (n : ℝ) ^ (-q) / stepRightTail ν (γ * n) =
    γ ^ q * ((γ * (n : ℝ)) ^ q * stepRightTail ν (γ * n))⁻¹
  rw [Real.rpow_neg hn0.le, Real.mul_rpow hν.drift_pos.le hn0.le]
  field_simp [(Real.rpow_pos_of_pos hν.drift_pos _).ne', (Real.rpow_pos_of_pos hn0 _).ne', hF.ne']

end PlanarMapBoundaryLooptrees.RealWalk
