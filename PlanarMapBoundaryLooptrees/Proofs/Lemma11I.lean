module

public import PlanarMapBoundaryLooptrees.Defs.Offspring
public import PlanarMapBoundaryLooptrees.Defs.Trunk
import PlanarMapBoundaryLooptrees.Proofs.Spine.CompactLeafLimit

@[expose] public section

open BGW BGW.StableTrees BGW.Spine Filter MeasureTheory
open scoped ENNReal Topology

namespace PlanarMapBoundaryLooptrees

private theorem floor_height_error {B : ℕ → ℝ} {n : ℕ} (hB : 0 < B n)
    {t : ℝ} (ht : 0 ≤ t) :
    |(spineHeight B n t : ℝ) / B n - t * ((n : ℝ) / (B n)^2)| ≤ 1 / B n := by
  let x := t * ((n : ℝ) / B n)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have he : t * ((n : ℝ) / (B n)^2) = x / B n := by dsimp [x]; ring
  rw [he, ← sub_div, abs_div, abs_of_pos hB]
  apply div_le_div_of_nonneg_right _ hB.le
  change |(⌊x⌋₊ : ℝ) - x| ≤ 1
  rw [abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le hx))]
  linarith [Nat.lt_floor_add_one x]

/-- Proof of Lemma 11(i) (`lem:drift`). -/
theorem lemma11_i_proof (μ : PMF ℕ) (hμ : OffspringAssumptions μ) (hc : IsCritical μ)
    (B : ℕ → ℝ) (hB : GaussianNorming μ B) :
    ∀ T ≥ (0 : ℝ), ∀ ε > (0 : ℝ),
      Tendsto (fun n => (infiniteSpineLaw μ hc).real {s |
        ∃ t ∈ Set.Icc (0 : ℝ) T,
          ε < |(sizeBiasedDegreeSum s (spineHeight B n t) : ℝ) / B n -
            2 * (1 + ((offspringVariance μ)⁻¹).toReal) * t|})
        atTop (𝓝 0) := by
  intro T hT ε hε
  let C := ((offspringVariance μ)⁻¹).toReal
  let P := infiniteSpineLaw μ hc
  have : IsProbabilityMeasure P := by
    rw [show P = _ from Spine.infiniteSpineLaw_eq_infinitePi μ hc]
    infer_instance
  have hne := Common.offspring_ne_one hμ
  obtain ⟨a, ha, hBa⟩ := Common.exists_domain_ratio hc hne hB
  have hab : Tendsto (fun n => a n / B n) atTop (𝓝 1) := by
    simpa only [Pi.inv_apply, inv_div, inv_one] using hBa.inv₀ one_ne_zero
  have hs : Tendsto (fun n : ℕ => (n : ℝ) / (B n)^2) atTop (𝓝 (2 * C)) := by
    have hl := (Common.tendsto_div_domain_sq ha).mul (hab.pow 2)
    simp only [one_pow, mul_one] at hl
    refine hl.congr' ?_
    filter_upwards [(Survival.tendsto_B_atTop ha).eventually_gt_atTop 0,
      hB.tendsto_norming_atTop.eventually_gt_atTop 0] with n han hBn
    field_simp
  have h1 : Tendsto (fun n => 2 / B n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hB.tendsto_norming_atTop
  have h2 := ((hs.sub (tendsto_const_nhds (x := 2 * C))).abs).const_mul T
  simp only [sub_self, abs_zero, mul_zero] at h2
  have herrorLimit := h1.add h2
  rw [add_zero] at herrorLimit
  have herror := herrorLimit.eventually (gt_mem_nhds (half_pos hε))
  have hl := Spine.tendsto_measure_uniform_normalizedSpineLeaves hc hB hne hT (half_pos hε)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hl
  filter_upwards [herror, hB.tendsto_norming_atTop.eventually_gt_atTop 0] with n hn hBn
  change P.real _ ≤ P.real _
  apply measureReal_mono (h₂ := measure_ne_top _ _)
  rintro s ⟨t, ht, herr⟩
  refine ⟨t, ht, ?_⟩
  let h := spineHeight B n t
  have he : (sizeBiasedDegreeSum s h : ℝ) =
      (trunkLeaves (spinePrefix s h) : ℝ) + (h : ℝ) - 1 := by
    have hh := congrArg (fun k : ℕ => (k : ℝ)) (Spine.sizeBiasedDegreeSum_add_one s h)
    push_cast at hh
    linarith
  change ε < |(sizeBiasedDegreeSum s h : ℝ) / B n - 2 * (1 + C) * t| at herr
  let z := Spine.normalizedSpineLeaves B n t s - 2 * t
  let w := (h : ℝ) / B n - t * ((n : ℝ) / (B n)^2)
  let v := t * ((n : ℝ) / (B n)^2 - 2 * C)
  have heq : (sizeBiasedDegreeSum s h : ℝ) / B n - 2 * (1 + C) * t =
      z + w + v - 1 / B n := by
    rw [he]
    dsimp [z, w, v, Spine.normalizedSpineLeaves, h]
    ring
  have hw : |w| ≤ 1 / B n := floor_height_error hBn ht.1
  have hv : |v| ≤ T * |(n : ℝ) / (B n)^2 - 2 * C| := by
    rw [show v = _ from rfl, abs_mul, abs_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
  have hb : |z + w + v - 1 / B n| ≤ |z| + 2 / B n + T * |(n : ℝ) / (B n)^2 - 2 * C| := by
    have htriangle := abs_add_le (z + w + v) (-(1 / B n))
    rw [← sub_eq_add_neg, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 1 / B n)] at htriangle
    rw [show 2 / B n = 1 / B n + 1 / B n by ring]
    linarith only [htriangle, hw, hv, abs_add_le z w, abs_add_le (z + w) v]
  rw [heq] at herr
  change ε / 2 < |z|
  change 2 / B n + T * |(n : ℝ) / (B n)^2 - 2 * C| < ε / 2 at hn
  linarith

end PlanarMapBoundaryLooptrees
