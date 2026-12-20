module

public import PlanarMapBoundaryLooptrees.Proofs.Common.Norming
public import PlanarMapBoundaryLooptrees.Defs.Coding
import PlanarMapBoundaryLooptrees.Proofs.Common.PathScaling
import PlanarMapBoundaryLooptrees.Proofs.Common.WeakConvergence
import BGW.Looptrees.GaussianCRT

@[expose] public section

open BGW BGW.StableTrees BGW.Looptrees Filter MeasureTheory
open scoped ENNReal Topology

namespace PlanarMapBoundaryLooptrees.Proposition13
attribute [local instance] _root_.planeTreeMeasurableSpace

open Common

private theorem scale_contourHeightLoopHeightLaw {μ : PMF ℕ} {a B : ℕ → ℝ} {n : ℕ}
    (ha : a n ≠ 0) :
    (contourHeightLoopHeightLaw μ a n).map (fun p => scalePaths p (B n / a n, B n / a n, a n / B n)) =
      contourHeightLoopHeightLaw μ B n := by
  unfold contourHeightLoopHeightLaw
  have hf : Measurable (fun τ : LocallyFinite.Tree =>
      (ExactContour.treeContourPath a n 1 τ, TailPair.treeHeightPath a n 1 τ,
        loopHeightPath a n (finiteTreeOrLeaf τ))) :=
    (ExactContour.measurable_treeContourPath a n 1).prodMk
      ((TailPair.measurable_treeHeightPath a n 1).prodMk
        ((measurable_from_top : Measurable (loopHeightPath a n)).comp measurable_finiteTreeOrLeaf))
  have hg : Measurable (fun p => scalePaths p (B n / a n, B n / a n, a n / B n)) :=
    (continuous_scalePaths.comp (continuous_id.prodMk continuous_const)).measurable
  erw [probability_map_comp _ hf hg]
  congr 1
  funext τ
  change ((B n / a n) • ExactContour.treeContourPath a n 1 τ,
    (B n / a n) • TailPair.treeHeightPath a n 1 τ,
    (a n / B n) • loopHeightPath a n (finiteTreeOrLeaf τ)) = _
  rw [treeContourPath_rescale ha, treeHeightPath_rescale ha, loopHeightPath_rescale ha]
  rfl

/-- Proposition 13 (prop:cvjointe) along every sequence of admissible sizes. -/
theorem contourHeightLoopHeight_subseq {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    {B : ℕ → ℝ} (hB : GaussianNorming μ B)
    {q : ℕ → ℕ} (htop : Tendsto q atTop atTop) (hq : ∀ k, Admissible μ (q k)) :
    Tendsto (fun k => contourHeightLoopHeightLaw μ B (q k)) atTop
      (𝓝 (excursionTripleLaw (Real.sqrt 2) (Real.sqrt 2) (kappa μ * Real.sqrt 2))) := by
  obtain ⟨a, ha, hr⟩ := exists_domain_ratio hc hne hB
  have hlim := tendsto_exactContourHeightLoopHeight_of_scale ha htop hq
    ((tendsto_div_domain_sq ha).comp htop)
  have hs : (1 / 2 + (1 - evenMass μ / 4) *
      (2 * ((offspringVariance μ)⁻¹).toReal)) = kappa μ :=
    (kappa_eq_scale hc hne).symm
  rw [hs] at hlim
  have ht : Tendsto (fun k => contourHeightLoopHeightLaw μ a (q k)) atTop
      (𝓝 (excursionTripleLaw (Real.sqrt 2) (Real.sqrt 2) (kappa μ * Real.sqrt 2))) := by
    have he := excLaw_two_map_height_scales 1 1 (kappa μ)
    simp only [one_mul, one_smul] at he
    rw [← he]
    exact hlim
  have hr' := hr.comp htop
  have hi := hr'.inv₀ one_ne_zero
  simp only [Function.comp_apply, inv_div, inv_one] at hi
  have ht' := tendsto_scalePaths ht (hr'.prodMk_nhds (hr'.prodMk_nhds hi))
  have hid : (fun p => scalePaths p (1, 1, 1)) = id := by
    funext p
    rcases p with ⟨w, h, c⟩
    simp [scalePaths]
  rw [hid, show ∀ P : ProbabilityMeasure (C(unitInterval, ℝ) × C(unitInterval, ℝ) ×
      C(unitInterval, ℝ)), P.map id = P from fun _ =>
    ProbabilityMeasure.toMeasure_injective Measure.map_id] at ht'
  exact ht'.congr (fun k => scale_contourHeightLoopHeightLaw (norming_pos_of_admissible ha (hq k)).ne')

end PlanarMapBoundaryLooptrees.Proposition13
