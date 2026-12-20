module

public import PlanarMapBoundaryLooptrees.Proofs.Spine.GaussianDensity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

open BGW BGW.StableTrees Filter MeasureTheory Set
open scoped ENNReal Topology

namespace PlanarMapBoundaryLooptrees.Spine

attribute [local instance] _root_.planeTreeMeasurableSpace

/-- The antiderivative of the Rayleigh density that vanishes at positive infinity. -/
theorem hasDerivAt_rayleighAntiderivative (t : ℝ) :
    HasDerivAt (fun x : ℝ => -Real.exp (-x^2)) (rayleighDensity t) t := by
  convert ((hasDerivAt_pow 2 t).neg.exp).neg using 1
  unfold rayleighDensity
  simp only [Pi.neg_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

/-- The Rayleigh tail tends to zero at positive infinity. -/
theorem tendsto_rayleighTail_zero :
    Tendsto (fun t : ℝ => Real.exp (-t^2)) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0))

private theorem integrableOn_rayleighDensity :
    IntegrableOn rayleighDensity (Ici (0 : ℝ)) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  refine integrableOn_Ioi_deriv_of_nonneg' (l := 0) (fun t _ => hasDerivAt_rayleighAntiderivative t)
    (fun t ht => mul_nonneg (by linarith [mem_Ioi.mp ht]) (Real.exp_pos _).le) ?_
  simpa only [neg_zero] using tendsto_rayleighTail_zero.neg

/-- The Rayleigh measure of an event is the integral of the density on its nonnegative part. -/
theorem rayleighLaw_apply_real {E : Set ℝ} (hE : MeasurableSet E) :
    rayleighLaw E = ENNReal.ofReal (∫ x in Ici 0 ∩ E, rayleighDensity x) := by
  rw [rayleighLaw, withDensity_apply _ hE]
  change ∫⁻ x in E, (Ici 0).indicator (fun x => ENNReal.ofReal (rayleighDensity x)) x = _
  rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
  symm
  apply ofReal_integral_eq_lintegral_ofReal
  · exact integrableOn_rayleighDensity.mono_set inter_subset_left
  · filter_upwards [ae_restrict_mem (measurableSet_Ici.inter hE)] with x hx
    exact mul_nonneg (mul_nonneg (by norm_num) hx.1) (Real.exp_pos _).le

/-- The Rayleigh survival probability at a nonnegative time. -/
theorem rayleighLaw_Ici {a : ℝ} (ha : 0 ≤ a) : rayleighLaw (Ici a) = ENNReal.ofReal (Real.exp (-a^2)) := by
  rw [rayleighLaw_apply_real measurableSet_Ici, inter_eq_right.mpr (Ici_subset_Ici.mpr ha),
    integral_Ici_eq_integral_Ioi]
  have h := integral_Ioi_of_hasDerivAt_of_nonneg'
    (a := a) (fun x _ => hasDerivAt_rayleighAntiderivative x)
    (fun x hx => mul_nonneg (mul_nonneg (by norm_num) (ha.trans (mem_Ioi.mp hx).le))
      (Real.exp_pos _).le) (by simpa only [neg_zero] using tendsto_rayleighTail_zero.neg)
  rw [h, zero_sub, neg_neg]

/-- The Rayleigh mixing law has total mass one. -/
theorem isProbabilityMeasure_rayleighLaw : IsProbabilityMeasure rayleighLaw := by
  constructor
  have he := rayleighLaw_apply_real (E := Ici (0 : ℝ)) measurableSet_Ici
  rw [inter_self] at he
  rw [rayleighLaw_apply_real MeasurableSet.univ, inter_univ, ← he, rayleighLaw_Ici le_rfl]
  simp

/-- The Rayleigh mass of a nonnegative half-open interval. -/
theorem rayleighLaw_Ico {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    rayleighLaw (Ico a b) = ENNReal.ofReal (Real.exp (-a^2) - Real.exp (-b^2)) := by
  rw [rayleighLaw_apply_real measurableSet_Ico,
    inter_eq_right.mpr (Ico_subset_Ici_self.trans (Ici_subset_Ici.mpr ha)),
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  congr 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_rayleighAntiderivative x) (continuous_rayleighDensity.intervalIntegrable a b)]
  abel

/-- The floored height is a measurable observation of time. -/
theorem measurable_spineHeight (B : ℕ → ℝ) (n : ℕ) : Measurable (spineHeight B n) :=
  Nat.measurable_floor.comp (measurable_id.mul_const _)

private theorem floorCell_inter_nonneg {B : ℕ → ℝ} {n : ℕ} (hD : 0 < (n : ℝ) / B n)
    (h : ℕ) :
    Ici 0 ∩ {t | spineHeight B n t = h} =
      Ico ((h : ℝ) / ((n : ℝ) / B n)) (((h : ℝ) + 1) / ((n : ℝ) / B n)) := by
  ext t
  constructor
  · rintro ⟨ht, hf⟩
    have := (Nat.floor_eq_iff (mul_nonneg ht hD.le)).mp hf
    exact ⟨(div_le_iff₀ hD).mpr this.1, (lt_div_iff₀ hD).mpr this.2⟩
  · intro ht
    have ht0 := (div_nonneg (Nat.cast_nonneg h) hD.le).trans ht.1
    exact ⟨ht0, (Nat.floor_eq_iff (mul_nonneg ht0 hD.le)).mpr
      ⟨(div_le_iff₀ hD).mp ht.1, (lt_div_iff₀ hD).mp ht.2⟩⟩

/-- At each height the Rayleigh mixing weight is the integral over the corresponding floor cell. -/
theorem rayleigh_floorCell_real {B : ℕ → ℝ} {n : ℕ} (hD : 0 < (n : ℝ) / B n) (h : ℕ) :
    rayleighLaw.real {t | spineHeight B n t = h} =
      ∫ x in Ico ((h : ℝ) / ((n : ℝ) / B n)) (((h : ℝ) + 1) / ((n : ℝ) / B n)),
        rayleighDensity x := by
  have hm : MeasurableSet {t | spineHeight B n t = h} :=
    measurable_spineHeight B n (measurableSet_singleton h)
  rw [measureReal_def, rayleighLaw_apply_real hm,
    floorCell_inter_nonneg hD h, ENNReal.toReal_ofReal]
  apply setIntegral_nonneg measurableSet_Ico
  intro x hx
  exact mul_nonneg (mul_nonneg (by norm_num)
    ((div_nonneg (Nat.cast_nonneg h) hD.le).trans hx.1)) (Real.exp_pos _).le

/-- Rayleigh floor-cell masses, multiplied by the height scale, approximate the density
uniformly on bounded time windows. -/
theorem eventually_rayleigh_floorCell_close {B : ℕ → ℝ}
    (hD : Tendsto (fun n : ℕ => (n : ℝ) / B n) atTop atTop)
    {T ε : ℝ} (_hT : 0 ≤ T) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, (h : ℝ) ≤ T * ((n : ℝ) / B n) →
      |((n : ℝ) / B n) * rayleighLaw.real {t | spineHeight B n t = h} -
        rayleighDensity ((h : ℝ) / ((n : ℝ) / B n))| ≤ ε := by
  obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (s := Icc 0 (T + 1)) continuous_rayleighDensity.continuousOn) ε hε
  have hd : Tendsto (fun n : ℕ => 1 / ((n : ℝ) / B n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hD
  filter_upwards [hD.eventually_gt_atTop 0,
    hd.eventually (gt_mem_nhds (lt_min hδ one_pos))]
    with n hn hsmall h hh
  let D := (n : ℝ) / B n
  let t := (h : ℝ) / D
  let u := ((h : ℝ) + 1) / D
  have hcell : u - t = 1 / D := by dsimp [t, u]; ring
  have htu : t ≤ u := sub_nonneg.mp (hcell ▸ (by positivity : 0 ≤ 1 / D))
  have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hn.le
  have htT : t ≤ T := (div_le_iff₀ hn).mpr hh
  have hsmall' : 1 / D < 1 := hsmall.trans_le (min_le_right δ 1)
  have huit : u ≤ T + 1 := by linarith only [hcell, htT, hsmall']
  have hvol : volume.real (Ico t u) = 1 / D := by
    rw [measureReal_def, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr htu), hcell]
  have hi : IntegrableOn rayleighDensity (Ico t u) :=
    continuous_rayleighDensity.integrableOn_Icc.mono_set Ico_subset_Icc_self
  have hc : (∫ _ in Ico t u, rayleighDensity t) = rayleighDensity t / D := by
    rw [setIntegral_const, smul_eq_mul, hvol, mul_comm, one_div, ← div_eq_mul_inv]
  have hnorm := norm_setIntegral_le_of_norm_le_const
    (μ := (volume : Measure ℝ)) (s := Ico t u) (f := fun x => rayleighDensity x - rayleighDensity t)
    (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top) (C := ε) (fun x hx => by
      have hxt : dist x t < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
        have hh : 1 / D < δ := hsmall.trans_le (min_le_left _ _)
        linarith [hx.2]
      exact (by simpa only [Real.dist_eq, Real.norm_eq_abs] using
        (hcont x ⟨ht0.trans hx.1, hx.2.le.trans huit⟩ t ⟨ht0, by linarith⟩ hxt).le))
  rw [integral_sub hi (integrableOn_const (hs := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)),
    hc, hvol, Real.norm_eq_abs] at hnorm
  rw [rayleigh_floorCell_real hn]
  change |D * (∫ x in Ico t u, rayleighDensity x) - rayleighDensity t| ≤ ε
  rw [show D * (∫ x in Ico t u, rayleighDensity x) - rayleighDensity t =
    D * ((∫ x in Ico t u, rayleighDensity x) - rayleighDensity t / D) by
      rw [mul_sub, mul_div_cancel₀ _ hn.ne']]
  rw [abs_mul, abs_of_pos hn]
  refine (mul_le_mul_of_nonneg_left hnorm hn.le).trans_eq ?_
  calc
    D * (ε * (1 / D)) = ε * (1 / D * D) := by ring
    _ = ε := by rw [div_mul_cancel₀ _ hn.ne', mul_one]

end PlanarMapBoundaryLooptrees.Spine
