module

public import PlanarMapBoundaryLooptrees.Proofs.Spine.Prefix
public import PlanarMapBoundaryLooptrees.Proofs.Common.Norming
import BGW.StableTrees.DiscreteHeightApproxRenewalScale
import BGW.StableTrees.RealAttractionBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Probability.ProbabilityMassFunction.Integrals

@[expose] public section

open BGW BGW.Spine BGW.StableTrees BGW.LocallyFinite Filter MeasureTheory Set
open scoped ENNReal Topology

namespace PlanarMapBoundaryLooptrees.Spine

/-- The generating function of the number of nonspinal children at one critical spinal step. -/
noncomputable def spineExcessPGF (μ : PMF ℕ) (hc : IsCritical μ) (x : ℝ) : ℝ :=
  ∫ k : ℕ, x ^ (k - 1) ∂(criticalSpineDegreeLaw μ hc).toMeasure

private theorem integrable_excess_pow (p : PMF ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    Integrable (fun k : ℕ => x ^ (k - 1)) p.toMeasure :=
  (integrable_const (1 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
    (Eventually.of_forall fun k => by
      rw [Real.norm_of_nonneg (pow_nonneg hx.1 _)]
      exact pow_le_one₀ hx.1 hx.2)

private theorem excessPGF_eq_tsum (μ : PMF ℕ) (hc : IsCritical μ) {x : ℝ}
    (hx : x ∈ Icc 0 1) :
    spineExcessPGF μ hc x = ∑' k : ℕ, ((μ k).toReal * (k : ℝ)) * x ^ (k - 1) := by
  rw [spineExcessPGF, PMF.integral_eq_tsum _ _ (integrable_excess_pow _ hx)]
  simp only [criticalSpineDegreeLaw_apply, ENNReal.toReal_mul, ENNReal.toReal_natCast, smul_eq_mul]
  apply tsum_congr
  intro k
  rw [mul_comm (k : ℝ) (μ k).toReal]

private theorem pow_secant_bounds (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    (k : ℝ) * x ^ (k - 1) * (y - x) ≤ y ^ k - x ^ k ∧
      y ^ k - x ^ k ≤ (k : ℝ) * y ^ (k - 1) * (y - x) := by
  have hd (c : ℝ) : HasDerivAt (fun z : ℝ => z ^ k) ((k : ℝ) * c ^ (k - 1)) c := by
    exact hasDerivAt_pow k c
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ => z ^ k)
    (fun z => (k : ℝ) * z ^ (k - 1)) hxy
    ((continuous_id.pow k).continuousOn) (fun c _ => hd c)
  have he' := (eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp he
  rw [← he']
  have hpow {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
      (k : ℝ) * a ^ (k - 1) * (y - x) ≤ (k : ℝ) * b ^ (k - 1) * (y - x) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab _) (Nat.cast_nonneg k))
      (sub_nonneg.mpr hxy.le)
  exact ⟨hpow hx hc.1.le, hpow (hx.trans hc.1.le) hc.2.le⟩

/-- The first-moment generating functions bound the offspring generating function's secant
from both sides. Only a finite first moment is used. -/
theorem spineExcessPGF_secant (μ : PMF ℕ) (hc : IsCritical μ) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    spineExcessPGF μ hc x * (y - x) ≤ Survival.realGF μ y - Survival.realGF μ x ∧
    Survival.realGF μ y - Survival.realGF μ x ≤ spineExcessPGF μ hc y * (y - x) := by
  have hm := (isCritical_iff_offspringMean_eq_one μ).mp hc
  have hmean : Summable (fun k : ℕ => (μ k).toReal * (k : ℝ)) := by
    simpa only [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)] using
      summable_offspringMean μ.toMeasure (by rw [hm]; exact ENNReal.one_ne_top)
  have hgf {z : ℝ} (hz : z ∈ Icc 0 1) : Summable (fun k : ℕ => (μ k).toReal * z ^ k) := by
    simpa only [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)] using
      summable_pgfReal μ.toMeasure z hz.1 hz.2
  have hbiased {z : ℝ} (hz : z ∈ Icc 0 1) :
      Summable (fun k : ℕ => ((μ k).toReal * (k : ℝ)) * z ^ (k - 1) * (y - x)) :=
    (hmean.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (pow_nonneg hz.1 _))
      (fun k => mul_le_of_le_one_right (by positivity) (pow_le_one₀ hz.1 hz.2))).mul_right _
  have hx' : x ∈ Icc 0 1 := ⟨hx, hxy.le.trans hy⟩
  have hy' : y ∈ Icc 0 1 := ⟨hx.trans hxy.le, hy⟩
  rw [excessPGF_eq_tsum μ hc hx', excessPGF_eq_tsum μ hc hy',
    Survival.realGF, Survival.realGF, ← (hgf hy').tsum_sub (hgf hx'),
    ← tsum_mul_right, ← tsum_mul_right]
  have hterm (k : ℕ) :=
    pow_secant_bounds k hx hxy
  constructor
  · apply Summable.tsum_le_tsum _ (hbiased hx') ((hgf hy').sub (hgf hx'))
    intro k
    simpa only [mul_sub, mul_assoc] using
      mul_le_mul_of_nonneg_left (hterm k).1 (ENNReal.toReal_nonneg (a := μ k))
  · apply Summable.tsum_le_tsum _ ((hgf hy').sub (hgf hx')) (hbiased hy')
    intro k
    simpa only [mul_sub, mul_assoc] using
      mul_le_mul_of_nonneg_left (hterm k).2 (ENNReal.toReal_nonneg (a := μ k))

private theorem excessPGF_monoOn (μ : PMF ℕ) (hc : IsCritical μ) :
    MonotoneOn (spineExcessPGF μ hc) (Icc 0 1) := by
  intro x hx y hy hxy
  apply integral_mono (integrable_excess_pow _ hx) (integrable_excess_pow _ hy)
  exact fun k => pow_le_pow_left₀ hx.1 hxy _

/-- The size-biased generating function has a first-order defect at any arguments on the
Gaussian scale. Its limit follows by squeezing between two offspring PGF secants. -/
theorem tendsto_spineExcessPGF_defect {μ : PMF ℕ} {a : ℕ → ℝ}
    (ha : StableDomain μ 2 a) {u : ℕ → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hu : Tendsto (fun n => a n * u n) atTop (𝓝 lam)) :
    Tendsto (fun n : ℕ => ((n : ℝ) / a n) * (1 - spineExcessPGF μ ha.critical (1 - u n)))
      atTop (𝓝 (2 * lam)) := by
  let d (u : ℝ) := Survival.realGF μ (1 - u) - (1 - u)
  let b (u : ℝ) := 1 - spineExcessPGF μ ha.critical (1 - u)
  have hb : MonotoneOn b (Icc 0 1) := by
    intro x hx y hy hxy
    apply sub_le_sub_left
    exact excessPGF_monoOn μ ha.critical ⟨by linarith [hy.2], by linarith [hy.1]⟩
      ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)
  have hsec {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
      b x * (y - x) ≤ d y - d x ∧ d y - d x ≤ b y * (y - x) := by
    have hh := spineExcessPGF_secant μ ha.critical (x := 1 - y) (y := 1 - x)
      (by linarith) (by linarith) (by linarith)
    rw [show (1 - x) - (1 - y) = y - x by ring] at hh
    dsimp [b, d]
    exact ⟨by nlinarith [hh.2], by nlinarith [hh.1]⟩
  have hlim {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
      Tendsto (fun n : ℕ => ((n : ℝ) * d (y / a n) - (n : ℝ) * d (x / a n)) / (y - x))
        atTop (𝓝 (x + y)) := by
    have h (z : ℝ) (hz : 0 < z) :
        Tendsto (fun n : ℕ => (n : ℝ) * d (z / a n)) atTop (𝓝 (z ^ 2)) := by
      simpa only [d, Real.rpow_two] using Survival.tendsto_realGF_expansion ha hz
    have he : (y ^ 2 - x ^ 2) / (y - x) = x + y := by
      apply (div_eq_iff (sub_ne_zero.mpr hxy.ne')).mpr
      ring
    rw [← he]
    exact ((h y (hx.trans hxy)).sub (h x hx)).div_const (y - x)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := min (lam / 4) (ε / 8)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδlam : δ ≤ lam / 4 := min_le_left _ _
  have hδε : δ ≤ ε / 8 := min_le_right _ _
  let p := lam - 2 * δ
  let q := lam - δ
  let r := lam + δ
  let s := lam + 2 * δ
  have hp : 0 < p := by dsimp [p]; linarith
  have hpq : p < q := by dsimp [p, q]; linarith
  have hr : 0 < r := by dsimp [r]; positivity
  have hrs : r < s := by dsimp [r, s]; linarith
  have hlow := (hlim hp hpq).eventually
    (lt_mem_nhds (show 2 * lam - ε < p + q by dsimp [p, q]; linarith))
  have hupp := (hlim hr hrs).eventually
    (gt_mem_nhds (show r + s < 2 * lam + ε by dsimp [r, s]; linarith))
  have hq := hu.eventually (lt_mem_nhds (show q < lam by dsimp [q]; linarith))
  have hr' := hu.eventually (gt_mem_nhds (show lam < r by dsimp [r]; linarith))
  filter_upwards [hlow, hupp, hq, hr', (Survival.tendsto_B_atTop ha).eventually_gt_atTop s]
    with n hnlow hnupp hnq hnr hns
  have ha0 : 0 < a n := (hr.trans hrs).trans hns
  have hp0 : 0 ≤ p / a n := div_nonneg hp.le ha0.le
  have hpq' : p / a n < q / a n := div_lt_div_of_pos_right hpq ha0
  have hrs' : r / a n < s / a n := div_lt_div_of_pos_right hrs ha0
  have hq' : q / a n < u n := (div_lt_iff₀ ha0).mpr (by simpa only [mul_comm] using hnq)
  have hr'' : u n < r / a n := (lt_div_iff₀ ha0).mpr (by simpa only [mul_comm] using hnr)
  have hs1 : s / a n ≤ 1 := (div_le_one ha0).mpr hns.le
  have huI : u n ∈ Icc 0 1 := ⟨hp0.trans (hpq'.le.trans hq'.le),
    hr''.le.trans (hrs'.le.trans hs1)⟩
  have hqI : q / a n ∈ Icc 0 1 := ⟨hp0.trans hpq'.le, hq'.le.trans huI.2⟩
  have hrI : r / a n ∈ Icc 0 1 := ⟨huI.1.trans hr''.le, hrs'.le.trans hs1⟩
  have hn0 : 0 ≤ (n : ℝ) / a n := by positivity
  have scale_secant (x y : ℝ) (_hxy : x < y) (c : ℝ) :
      (((n : ℝ) / a n) * c) * (y - x) =
        (n : ℝ) * (c * (y / a n - x / a n)) := by ring
  have hlo : ((n : ℝ) * d (q / a n) - (n : ℝ) * d (p / a n)) / (q - p) ≤
      ((n : ℝ) / a n) * b (u n) := by
    apply (div_le_iff₀ (sub_pos.mpr hpq)).mpr
    rw [scale_secant p q hpq, ← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
    exact (hsec hp0 hpq' hqI.2).2.trans
      (mul_le_mul_of_nonneg_right (hb hqI huI hq'.le) (sub_nonneg.mpr hpq'.le))
  have hhi : ((n : ℝ) / a n) * b (u n) ≤
      ((n : ℝ) * d (s / a n) - (n : ℝ) * d (r / a n)) / (s - r) := by
    apply (le_div_iff₀ (sub_pos.mpr hrs)).mpr
    rw [scale_secant r s hrs, ← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
    exact (mul_le_mul_of_nonneg_right (hb huI hrI hr''.le) (sub_nonneg.mpr hrs'.le)).trans
      (hsec hrI.1 hrs' hs1).1
  change dist (((n : ℝ) / a n) * b (u n)) (2 * lam) < ε
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hnlow.trans_le hlo], by linarith [hhi.trans_lt hnupp]⟩

/-- The height scale diverges for a norming in the Gaussian domain. -/
theorem tendsto_heightScale {μ : PMF ℕ} {a B : ℕ → ℝ}
    (ha : StableDomain μ 2 a) (hBa : Tendsto (fun n => B n / a n) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => (n : ℝ) / B n) atTop atTop := by
  have ht := (Survival.tendsto_B_div_n ha).mul hBa
  simp only [zero_mul] at ht
  have hB : Tendsto (fun n : ℕ => B n / (n : ℝ)) atTop (𝓝 0) := by
    refine ht.congr' ?_
    filter_upwards [(Survival.tendsto_B_atTop ha).eventually_gt_atTop 0] with n hn
    field_simp
  have hp : ∀ᶠ n : ℕ in atTop, 0 < B n / (n : ℝ) := by
    filter_upwards [(Survival.tendsto_B_atTop ha).eventually_gt_atTop 0,
      hBa.eventually (lt_mem_nhds zero_lt_one), eventually_ge_atTop (1 : ℕ)] with n han hban hn
    have hBn := (div_pos_iff_of_pos_right han).mp hban
    exact div_pos hBn (by exact_mod_cast (show 0 < n by omega))
  have hright : Tendsto (fun n : ℕ => B n / (n : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hB, hp⟩
  refine hright.inv_tendsto_nhdsGT_zero.congr (fun n => ?_)
  change (B n / (n : ℝ))⁻¹ = _
  exact inv_div _ _

/-- At Gaussian scale, the defect of the one-step Laplace transform of the number of
nonspinal children is asymptotic to twice the Laplace parameter divided by the height scale. -/
theorem tendsto_spineExcess_laplace_defect {μ : PMF ℕ} {a B : ℕ → ℝ}
    (ha : StableDomain μ 2 a) (hB : GaussianNorming μ B)
    (hBa : Tendsto (fun n => B n / a n) atTop (𝓝 1)) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun n : ℕ => ((n : ℝ) / B n) *
        (1 - spineExcessPGF μ ha.critical (Real.exp (-lam / B n))))
      atTop (𝓝 (2 * lam)) := by
  have hab : Tendsto (fun n => a n / B n) atTop (𝓝 1) := by
    simpa only [Pi.inv_apply, inv_div, inv_one] using hBa.inv₀ one_ne_zero
  have hu := hab.mul (DiscreteHeightApprox.tendsto_norming_one_sub_exp
    hB.tendsto_norming_atTop hlam)
  rw [one_mul] at hu
  have hu' : Tendsto (fun n => a n * (1 - Real.exp (-lam / B n))) atTop (𝓝 lam) := by
    refine hu.congr' ?_
    filter_upwards [hB.tendsto_norming_atTop.eventually_gt_atTop 0] with n hn
    field_simp
  have ht := hab.mul (tendsto_spineExcessPGF_defect ha hlam hu')
  rw [one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [(Survival.tendsto_B_atTop ha).eventually_gt_atTop 0,
    hB.tendsto_norming_atTop.eventually_gt_atTop 0] with n ha0 hB0
  simp only [sub_sub_cancel]
  field_simp

end PlanarMapBoundaryLooptrees.Spine
