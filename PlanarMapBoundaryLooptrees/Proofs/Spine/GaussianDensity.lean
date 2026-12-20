module

public import PlanarMapBoundaryLooptrees.Proofs.Spine.HeightTrunkLaw
public import PlanarMapBoundaryLooptrees.Proofs.Spine.GeneratingFunction
import BGW.StableTrees.ForestLocalLimitLocal
import BGW.StableTrees.Scalar.HeightTailCutting
import BGW.StableTrees.BrownianIdentification

@[expose] public section

open BGW BGW.Spine BGW.StableTrees BGW.LocallyFinite Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal Topology

namespace PlanarMapBoundaryLooptrees.Spine

/-- On nonnegative times, the Gaussian forest kernel gives this height density. -/
noncomputable def rayleighDensity (t : ℝ) : ℝ := 2 * t * Real.exp (-t^2)

/-- The Rayleigh density is continuous on the nonnegative axis and its same formula
extends continuously to all real arguments. -/
theorem continuous_rayleighDensity : Continuous rayleighDensity := by
  unfold rayleighDensity
  fun_prop

/-- The Rayleigh density on a nonnegative compact time interval is bounded by twice
the upper endpoint. -/
theorem rayleighDensity_le {t T : ℝ} (ht : t ∈ Icc 0 T) :
    0 ≤ rayleighDensity t ∧ rayleighDensity t ≤ 2 * T := by
  have h := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg t))
  exact ⟨mul_nonneg (by linarith [ht.1]) (Real.exp_pos _).le,
    (mul_le_of_le_one_right (by linarith [ht.1]) h).trans (by linarith [ht.2])⟩

private theorem qKernel_gaussian_one (t : ℝ) :
    qKernel 2 1 (2 * t) = Scalar.stableDensity 2 0 * rayleighDensity t := by
  have hv : BGW.ContinuumTrees.BrownianD.variance (NNReal.sqrt 2) 1 = 2 := by
    apply NNReal.coe_injective
    norm_num [BGW.ContinuumTrees.BrownianD.variance]
  rw [qKernel, BrownianIdentification.stableDensityAt_two one_pos, hv,
    BrownianIdentification.stableDensity_two]
  simp only [rayleighDensity, gaussianPDFReal, div_one, sub_zero, NNReal.coe_ofNat,
    neg_sq, zero_pow (by decide : (2 : ℕ) ≠ 0), neg_zero, zero_div, Real.exp_zero, mul_one]
  rw [show -(2 * t)^2 / (2 * (2 : ℝ)) = -t^2 by ring]
  ring

/-- The positive normalizer for the Gaussian forest density. -/
theorem tendsto_scaled_sizeProb {μ : PMF ℕ} {a B : ℕ → ℝ} (ha : StableDomain μ 2 a)
    (hap : Attraction.Aperiodic μ)
    (hBa : Tendsto (fun n => B n / a n) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => (n : ℝ) * B n * (bienaymeLaw μ.toMeasure).real (sizeEvent n))
      atTop (𝓝 (Scalar.stableDensity 2 0)) := by
  have h := (Attraction.sizeProb_asymp ha hap).mul hBa
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [(Survival.tendsto_B_atTop ha).eventually_gt_atTop 0] with n hn
  field_simp

private theorem eventually_heightWindow {μ : PMF ℕ} {B : ℕ → ℝ}
    (hB : GaussianNorming μ B) (T : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, (h : ℝ) ≤ T * ((n : ℝ) / B n) →
      (1 / 2 : ℝ) * (n : ℝ) ≤ (n - h : ℕ) ∧
        |((n - h : ℕ) : ℝ) / (n : ℝ) - 1| < δ := by
  have hsmall : Tendsto (fun n => T / B n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hB.tendsto_norming_atTop
  filter_upwards [hsmall.eventually (gt_mem_nhds (lt_min (by norm_num : (0 : ℝ) < 1 / 2) hδ)),
    eventually_ge_atTop (1 : ℕ), hB.tendsto_norming_atTop.eventually_gt_atTop 0]
    with n hs hn hBn h hh
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hh' : (h : ℝ) / (n : ℝ) ≤ T / B n := (div_le_iff₀ hn0).mpr (by
    convert hh using 1
    ring)
  have hhhalf := hh'.trans ((hs.trans_le (min_le_left _ _)).le)
  have hleR : (h : ℝ) ≤ n := by linarith [(div_le_iff₀ hn0).mp hhhalf]
  have hle : h ≤ n := by exact_mod_cast hleR
  rw [Nat.cast_sub hle]
  refine ⟨by linarith [(div_le_iff₀ hn0).mp hhhalf], ?_⟩
  rw [sub_div, div_self hn0.ne', sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity)]
  exact hh'.trans_lt (hs.trans_le (min_le_right _ _))

/-- The scaled detached forest density stays bounded throughout every bounded height window,
uniformly over the forest population. -/
theorem eventually_scaledTrunkDensity_bounded {μ : PMF ℕ} {a B : ℕ → ℝ}
    (ha : StableDomain μ 2 a) (hap : Attraction.Aperiodic μ) (hB : GaussianNorming μ B)
    (hBa : Tendsto (fun n => B n / a n) atTop (𝓝 1)) {T : ℝ} (_hT : 0 ≤ T) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ h j : ℕ, (h : ℝ) ≤ T * ((n : ℝ) / B n) →
      1 ≤ j → 0 ≤ scaledTrunkDensity μ B n h j ∧ scaledTrunkDensity μ B n h j ≤ K := by
  obtain ⟨C, c, hC, hc, hwalk⟩ := Scalar.exists_walkProb_neg_le_exp ha
  let d := Scalar.stableDensity 2 0
  have hd : 0 < d := Scalar.stableDensity_zero_pos (by norm_num)
  refine ⟨(2 * C / c) / (d / 2), by positivity, ?_⟩
  filter_upwards [(tendsto_scaled_sizeProb ha hap hBa).eventually
      (lt_mem_nhds (show d / 2 < d by linarith)),
    eventually_heightWindow hB T one_pos, eventually_ge_atTop (1 : ℕ)]
    with n hn hwin hn1 h j hh hj
  let r := n - h
  have hr := (hwin h hh).1
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hr0 : 0 < (r : ℝ) := lt_of_lt_of_le (by positivity) hr
  have hr1 : 1 ≤ r := by exact_mod_cast (show 0 < (r : ℝ) from hr0)
  have ha0 := ha.pos r hr1
  have hden : 0 < (n : ℝ) * B n * (bienaymeLaw μ.toMeasure).real (sizeEvent n) :=
    (half_pos hd).trans hn
  have h0 : 0 ≤ (n : ℝ) * forestMass μ j r := by
    exact mul_nonneg hn0.le ENNReal.toReal_nonneg
  have hmass : (n : ℝ) * forestMass μ j r ≤ 2 * C / c := by
    rw [forestMass, Scalar.forestWeight_toReal_eq μ hj hr1]
    have hnr : (n : ℝ) / r ≤ 2 := (div_le_iff₀ hr0).mpr (by linarith)
    let x := c * (j : ℝ) / a r
    have hx : 0 ≤ x := by dsimp [x]; positivity
    have hex : x * Real.exp (-x) ≤ 1 := by
      have hh := (mul_le_mul_of_nonneg_right (show x ≤ Real.exp x by
        linarith [Real.add_one_le_exp x]) (Real.exp_pos (-x)).le)
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hh
      exact hh
    calc
      _ ≤ (n : ℝ) * ((j : ℝ) / r * (C / a r * Real.exp (-x))) := by
        gcongr
        simpa [x, neg_mul, neg_div] using hwalk r j hr1
      _ = ((n : ℝ) / r) * (C / c) * (x * Real.exp (-x)) := by
        dsimp only [x]
        field_simp
      _ ≤ 2 * (C / c) * 1 := by gcongr
      _ = 2 * C / c := by ring
  exact ⟨div_nonneg h0 hden.le, (div_le_div_of_nonneg_left h0 (half_pos hd) hn.le).trans
    (div_le_div_of_nonneg_right hmass (half_pos hd).le)⟩

/-- Within a bounded height window the scaled forest density is close to the Rayleigh
density whenever its normalized population is close to twice the scaled height. -/
theorem eventually_scaledTrunkDensity_close {μ : PMF ℕ} {a B : ℕ → ℝ}
    (ha : StableDomain μ 2 a) (hap : Attraction.Aperiodic μ) (hB : GaussianNorming μ B)
    (hBa : Tendsto (fun n => B n / a n) atTop (𝓝 1)) {T ε : ℝ} (hT : 0 ≤ T) (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ h j : ℕ, (h : ℝ) ≤ T * ((n : ℝ) / B n) →
      |(j : ℝ) / B n - 2 * ((h : ℝ) / ((n : ℝ) / B n))| ≤ δ →
      |scaledTrunkDensity μ B n h j - rayleighDensity ((h : ℝ) / ((n : ℝ) / B n))| ≤ ε := by
  let d := Scalar.stableDensity 2 0
  let M := 4 * T + 2
  let η := ε * d / 8
  have hd : 0 < d := Scalar.stableDensity_zero_pos (by norm_num)
  have hM : 0 ≤ M := by dsimp [M]; linarith
  have hη : 0 < η := by dsimp [η]; positivity
  let K := Icc (1 / 2 : ℝ) 1 ×ˢ Icc (0 : ℝ) M
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hcu := hK.uniformContinuousOn_of_continuous
    ((continuousOn_qKernel (θ := 2) (by norm_num)).mono
      (fun z hz => (by norm_num : (0 : ℝ) < 1 / 2).trans_le hz.1.1))
  obtain ⟨ρ, hρ, hcont⟩ := Metric.uniformContinuousOn_iff.mp hcu η hη
  let δ := min (1 / 2) (ρ / 4)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδρ : δ ≤ ρ / 4 := min_le_right _ _
  refine ⟨δ, hδ, ?_⟩
  have hspan := (Attraction.aperiodic_iff_latticeSpan_eq_one ha.critical ha.nondegenerate).mp hap
  have hforest := forestLocalLimit_uniform ha (a := 1 / 2) (b := 1) (M := M)
    (by norm_num) (by norm_num) hM hη
  have hηden : 0 < η / (2 * T + 1) := div_pos hη (by linarith)
  have hden := Metric.tendsto_nhds.mp (tendsto_scaled_sizeProb ha hap hBa) _ hηden
  have hratio := Metric.tendsto_nhds.mp hBa (min 1 (ρ / (4 * (2 * T + 1))))
    (lt_min one_pos (div_pos hρ (by positivity)))
  filter_upwards [hforest, hden, hratio, eventually_heightWindow hB T hρ,
    hB.tendsto_norming_atTop.eventually_gt_atTop 0, eventually_ge_atTop (1 : ℕ),
    (tendsto_scaled_sizeProb ha hap hBa).eventually (lt_mem_nhds (show d / 2 < d by linarith))]
    with n hFn hDn hRn hwin hBn hn hDp h j hh hj
  let r := n - h
  let t := (h : ℝ) / ((n : ℝ) / B n)
  let A := (n : ℝ) * B n * (bienaymeLaw μ.toMeasure).real (sizeEvent n)
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hD0 : 0 < (n : ℝ) / B n := div_pos hn0 hBn
  have ht : t ∈ Icc 0 T := ⟨div_nonneg (Nat.cast_nonneg _) hD0.le, (div_le_iff₀ hD0).mpr hh⟩
  have hr := (hwin h hh).1
  have hrt : (r : ℝ) / (n : ℝ) ∈ Icc (1 / 2) 1 :=
    ⟨(le_div_iff₀ hn0).mpr (by simpa only [mul_comm] using hr),
      (div_le_one hn0).mpr (by exact_mod_cast Nat.sub_le n h)⟩
  have ha0 := ha.pos n hn
  have hjB0 : 0 ≤ (j : ℝ) / B n := by positivity
  have hjB : (j : ℝ) / B n ≤ 2 * T + 1 := by
    change |(j : ℝ) / B n - 2 * t| ≤ δ at hj
    linarith [(abs_le.mp hj).2, ht.2]
  rw [Real.dist_eq] at hRn
  have hja : (j : ℝ) / a n = ((j : ℝ) / B n) * (B n / a n) := by field_simp
  have hjaM : (j : ℝ) / a n ≤ M := by
    rw [hja]
    have hR' : |B n / a n - 1| < 1 := hRn.trans_le (min_le_left _ _)
    have hR : B n / a n ≤ 2 := by linarith [le_abs_self (B n / a n - 1)]
    calc
      _ ≤ (2 * T + 1) * 2 := mul_le_mul hjB hR (by positivity) (by positivity)
      _ = M := by dsimp [M]; ring
  have hz : ((r : ℝ) / (n : ℝ), (j : ℝ) / a n) ∈ K :=
    ⟨hrt, div_nonneg (Nat.cast_nonneg _) ha0.le, hjaM⟩
  have hz' : ((1 : ℝ), 2 * t) ∈ K :=
    ⟨⟨by norm_num, le_rfl⟩, by linarith [ht.1], by dsimp [M]; linarith [ht.2]⟩
  have hpop : |(j : ℝ) / a n - 2 * t| < ρ := by
    have he : (j : ℝ) / a n - 2 * t =
        ((j : ℝ) / B n) * (B n / a n - 1) + ((j : ℝ) / B n - 2 * t) := by rw [hja]; ring
    rw [he]
    have hb := abs_add_le (((j : ℝ) / B n) * (B n / a n - 1)) ((j : ℝ) / B n - 2 * t)
    rw [abs_mul, abs_of_nonneg hjB0] at hb
    have hc := (mul_le_mul_of_nonneg_right hjB (abs_nonneg (B n / a n - 1))).trans_lt
      (mul_lt_mul_of_pos_left (hRn.trans_le (min_le_right _ _))
        (show 0 < 2 * T + 1 by linarith))
    rw [show (2 * T + 1) * (ρ / (4 * (2 * T + 1))) = ρ / 4 by field_simp] at hc
    change |(j : ℝ) / B n - 2 * t| ≤ δ at hj
    exact hb.trans_lt (by linarith only [hc, hj, hδρ, hρ])
  have hnear : dist (((r : ℝ) / (n : ℝ)), (j : ℝ) / a n) (1, 2 * t) < ρ := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨(hwin h hh).2, hpop⟩
  have hq := hcont _ hz _ hz' hnear
  rw [Real.dist_eq, qKernel_gaussian_one] at hq
  have hF := hFn r j hr (by simpa using (show (r : ℝ) ≤ (n : ℝ) by exact_mod_cast Nat.sub_le n h))
    hjaM (by rw [hspan, Nat.cast_one]; exact one_dvd _)
  rw [hspan, Nat.cast_one, one_mul] at hF
  have hdA : 0 < A := (half_pos hd).trans hDp
  change |((n : ℝ) * forestMass μ j r) / A - rayleighDensity t| ≤ ε
  rw [div_sub' hdA.ne', abs_div, abs_of_pos hdA, mul_comm A (rayleighDensity t)]
  apply (div_le_iff₀ hdA).mpr
  rw [show (n : ℝ) * forestMass μ j r - rayleighDensity t * A =
    ((n : ℝ) * forestMass μ j r - qKernel 2 ((r : ℝ) / n) ((j : ℝ) / a n)) +
    (qKernel 2 ((r : ℝ) / n) ((j : ℝ) / a n) - d * rayleighDensity t) +
    rayleighDensity t * (d - A) by ring]
  have hCD : |rayleighDensity t * (d - A)| ≤ η := by
    rw [abs_mul, abs_of_nonneg (rayleighDensity_le ht).1, abs_sub_comm]
    have hA : |A - d| ≤ η / (2 * T + 1) := (Real.dist_eq _ _ ▸ hDn).le
    calc
      _ ≤ (2 * T + 1) * (η / (2 * T + 1)) :=
        mul_le_mul ((rayleighDensity_le ht).2.trans (by linarith)) hA (abs_nonneg _)
          (by positivity)
      _ = _ := by field_simp
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) hCD).trans ?_)
  change |qKernel 2 ((r : ℝ) / n) ((j : ℝ) / a n) - d * rayleighDensity t| < η at hq
  have hεden := mul_le_mul_of_nonneg_left hDp.le hε.le
  dsimp only [η] at *
  linarith only [hF, hq.le, hεden, mul_nonneg hε.le hd.le]

end PlanarMapBoundaryLooptrees.Spine
