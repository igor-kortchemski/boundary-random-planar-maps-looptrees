module

public import PlanarMapBoundaryLooptrees.Defs.Coding
import PlanarMapBoundaryLooptrees.Proofs.Common.WeakConvergence
import BGW.StableTrees.BrownianPair

@[expose] public section

open BGW BGW.StableTrees BGW.Looptrees MeasureTheory Filter
open scoped Topology

namespace PlanarMapBoundaryLooptrees.Common

local notation "Path" => C(unitInterval, ℝ)
local notation "Paths" => Path × Path × Path
local notation "Scales" => ℝ × ℝ × ℝ

/-- Coordinatewise multiplication of three continuous paths by three real scalars. -/
def scalePaths (p : Paths) (c : Scales) : Paths :=
  (c.1 • p.1, c.2.1 • p.2.1, c.2.2 • p.2.2)

/-- Coordinatewise path scaling is jointly continuous in the paths and the scalars. -/
theorem continuous_scalePaths : Continuous (fun p : Paths × Scales => scalePaths p.1 p.2) :=
  (continuous_snd.fst.smul continuous_fst.fst).prodMk
    ((continuous_snd.snd.fst.smul continuous_fst.snd.fst).prodMk
      (continuous_snd.snd.snd.smul continuous_fst.snd.snd))

/-- Deterministic convergent scalars can vary with the index in a weak path limit. -/
theorem tendsto_scalePaths {P : ℕ → ProbabilityMeasure Paths} {Q : ProbabilityMeasure Paths}
    (hP : Tendsto P atTop (𝓝 Q)) {b : ℕ → Scales} {c : Scales}
    (hb : Tendsto b atTop (𝓝 c)) :
    Tendsto (fun n => (P n).map (fun p => scalePaths p (b n))) atTop
      (𝓝 (Q.map (fun p => scalePaths p c))) :=
  tendsto_map_with_parameter hP hb continuous_scalePaths

/-- At Gaussian index, scaled copies of the height coordinate are scaled Brownian excursions. -/
theorem excLaw_two_map_height_scales (a b c : ℝ) :
    (excLaw 2).map (fun p => (a • p.2, b • p.2, c • p.2)) =
      excursionTripleLaw (a * Real.sqrt 2) (b * Real.sqrt 2) (c * Real.sqrt 2) := by
  let f : Path → Paths := fun x => (a • x, b • x, c • x)
  have hf : Continuous f := (continuous_id.const_smul a).prodMk
    ((continuous_id.const_smul b).prodMk (continuous_id.const_smul c))
  change (excLaw 2).map (f ∘ Prod.snd) = _
  have hm : Measurable (fun e : C(unitInterval, ℝ) => Real.sqrt 2 • e) :=
    (continuous_id.const_smul (Real.sqrt 2)).measurable
  rw [← probability_map_comp _ measurable_snd hf.measurable,
    BrownianIdentification.excLaw_two_map_snd,
    probability_map_comp _ hm hf.measurable]
  unfold excursionTripleLaw
  congr 1
  funext e
  simp only [f, Function.comp_apply, smul_smul]

/-- The normalized height paths differ only by their deterministic amplitude. -/
theorem treeHeightPath_rescale {a B : ℕ → ℝ} {n : ℕ} (ha : a n ≠ 0)
    (τ : LocallyFinite.Tree) :
    (B n / a n) • TailPair.treeHeightPath a n 1 τ = TailPair.treeHeightPath B n 1 τ := by
  ext t
  simp only [TailPair.treeHeightPath, dite_eq_left (TailPair.continuous_treeHeightLin τ),
    ContinuousMap.smul_apply, ContinuousMap.coe_mk, smul_eq_mul]
  rw [← mul_assoc, ← mul_div_assoc, div_mul_cancel₀ _ ha]

/-- The normalized contour paths differ only by their deterministic amplitude. -/
theorem treeContourPath_rescale {a B : ℕ → ℝ} {n : ℕ} (ha : a n ≠ 0)
    (τ : LocallyFinite.Tree) :
    (B n / a n) • ExactContour.treeContourPath a n 1 τ =
      ExactContour.treeContourPath B n 1 τ := by
  ext t
  simp only [ExactContour.treeContourPath, dite_eq_left (ExactContour.continuous_treeContourLin τ),
    ContinuousMap.smul_apply, ContinuousMap.coe_mk, smul_eq_mul]
  rw [← mul_assoc, ← mul_div_assoc, div_mul_cancel₀ _ ha]

/-- The normalized looptree-height paths differ only by their deterministic amplitude. -/
theorem loopHeightPath_rescale {a B : ℕ → ℝ} {n : ℕ} (ha : a n ≠ 0) (τ : PlaneTree) :
    (a n / B n) • loopHeightPath a n τ = loopHeightPath B n τ := by
  ext t
  simp only [ContinuousMap.smul_apply, loopHeightPath_apply, smul_eq_mul]
  rw [← mul_assoc, mul_comm (a n / B n), ← mul_div_assoc, div_mul_cancel₀ _ ha]

end PlanarMapBoundaryLooptrees.Common
