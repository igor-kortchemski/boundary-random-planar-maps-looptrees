module

public import PlanarMapBoundaryLooptrees.Proofs.Common.MarkedTreeLaw
public import PlanarMapBoundaryLooptrees.Defs.Offspring
public import BGW.Looptrees.LoopHeight
import PlanarMapBoundaryLooptrees.Proofs.Gaussian.ContourHeightLoopHeight
import PlanarMapBoundaryLooptrees.Proofs.Gaussian.WalkHeightContour
import PlanarMapBoundaryLooptrees.Proofs.Common.WeakConvergence
import PlanarMapBoundaryLooptrees.Proofs.Common.PathScaling

@[expose] public section

open BGW BGW.StableTrees BGW.Looptrees BGW.ContinuumTrees Filter MeasureTheory Set
open scoped ENNReal Topology

namespace PlanarMapBoundaryLooptrees.Lemma15

attribute [local instance] _root_.planeTreeMeasurableSpace

open Common DiscreteForest

local notation "Path" => C(unitInterval, ℝ)
local notation "Paths" => Path × Path × Path

private theorem tendsto_residual_of_triple {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → ProbabilityMeasure Ω} {F : ℕ → Ω → Paths} (hF : ∀ n, Measurable (F n))
    {Q : ProbabilityMeasure Paths} (h : Tendsto (fun n => (P n).map (F n)) atTop (𝓝 Q))
    {f : Paths → ℝ} (hf : Continuous f) (hzero : ∀ᵐ p ∂(Q : Measure Paths), f p = 0)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => (P n : Measure Ω).real {ω | η < f (F n ω)}) atTop (𝓝 0) := by
  let K := f ⁻¹' Ici η
  have hc : IsClosed K := isClosed_Ici.preimage hf
  have hn : (Q : Measure Paths) K = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hzero] with p hp
    show ¬ η ≤ f p
    rw [hp]
    exact not_le_of_gt hη
  have ht := tendsto_measureReal_closed_null h hc hn
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    (Eventually.of_forall fun n => ?_) ht
  change _ ≤ (Measure.map (F n) (P n : Measure Ω)).real K
  rw [map_measureReal_apply (hF n) hc.measurableSet]
  exact measureReal_mono (fun _ hx => le_of_lt hx)

private theorem norm_sub_height {L H W : Path} {κ η δ : ℝ}
    (hL : ‖L - κ • H‖ ≤ η) (hW : ‖W - H‖ ≤ δ) :
    ‖L - κ • W‖ ≤ η + |κ| * δ := by
  rw [show L - κ • W = (L - κ • H) + κ • (H - W) by rw [smul_sub]; abel]
  refine (norm_add_le _ _).trans (add_le_add hL ?_)
  rw [norm_smul, Real.norm_eq_abs, norm_sub_rev H W]
  exact mul_le_mul_of_nonneg_left hW (abs_nonneg _)

/-- The marked additive residual vanishes along every admissible sequence. -/
theorem tendsto_marked_residual_subseq {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    {B : ℕ → ℝ} (hB : GaussianNorming μ B)
    {q : ℕ → ℕ} (htop : Tendsto q atTop atTop) (hq : ∀ k, Admissible μ (q k))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (uniformMarkedTreeLaw μ (q k)).real {p |
      ε < |(loopHeight p.1 p.2 : ℝ) - kappa μ * p.1.lukasiewicz p.2| / B (q k)})
      atTop (𝓝 0) := by
  let n := q
  let κ := kappa μ
  let δ := ε / (2 * (|κ| + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hb : ∀ᶠ k in atTop, 0 < B (q k) := htop.eventually hB.pos
  let W := fun k (t : PlaneTree) => lukasiewiczPath B (n k) t
  let H : ℕ → PlaneTree → Path := fun k (t : PlaneTree) => TailPair.treeHeightPath B (n k) 1 t.toLocallyFinite
  let L := fun k (t : PlaneTree) => loopHeightPath B (n k) t
  let P := fun k => exactPlaneTreeLaw μ (n k)
  let F₁ : ℕ → PlaneTree → Paths := fun k t => (W k t, H k t,
    ExactContour.treeContourPath B (n k) 1 t.toLocallyFinite)
  let F₂ : ℕ → PlaneTree → Paths := fun k t =>
    (ExactContour.treeContourPath B (n k) 1 t.toLocallyFinite, H k t, L k t)
  have he₁ (k : ℕ) : walkHeightContourLaw μ B (n k) = (P k).map (F₁ k) := by
    unfold walkHeightContourLaw P exactPlaneTreeLaw
    rw [probability_map_comp _ measurable_finiteTreeOrLeaf (measurable_from_top : Measurable (F₁ k))]
    apply probability_map_congr
    filter_upwards [ae_exactTreeLaw_planeTree (hq k)] with τ hτ
    simp only [Function.comp_apply, F₁, W, H, hτ.1]
  have he₂ (k : ℕ) : contourHeightLoopHeightLaw μ B (n k) = (P k).map (F₂ k) := by
    unfold contourHeightLoopHeightLaw P exactPlaneTreeLaw
    rw [probability_map_comp _ measurable_finiteTreeOrLeaf (measurable_from_top : Measurable (F₂ k))]
    apply probability_map_congr
    filter_upwards [ae_exactTreeLaw_planeTree (hq k)] with τ hτ
    simp only [Function.comp_apply, F₂, H, L, hτ.1]
  have ht₁ := (Proposition14.walkHeightContour_subseq hc hne hB htop hq).congr he₁
  have ht₂ := (Proposition13.contourHeightLoopHeight_subseq hc hne hB htop hq).congr he₂
  let f₁ : Paths → ℝ := fun p => ‖p.1 - p.2.1‖
  let f₂ : Paths → ℝ := fun p => ‖p.2.2 - κ • p.2.1‖
  have cf₁ : Continuous f₁ := (continuous_fst.sub continuous_snd.fst).norm
  have cf₂ : Continuous f₂ := (continuous_snd.snd.sub (continuous_snd.fst.const_smul κ)).norm
  have hz₁ : ∀ᵐ p ∂(excursionTripleLaw (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) : Measure Paths),
      f₁ p = 0 := by
    change ∀ᵐ p ∂Measure.map _ _, f₁ p = 0
    rw [ae_map_iff (by fun_prop) (measurableSet_eq_fun cf₁.measurable measurable_const)]
    exact ae_of_all _ fun e => by simp [f₁]
  have hz₂ : ∀ᵐ p ∂(excursionTripleLaw (Real.sqrt 2) (Real.sqrt 2) (κ * Real.sqrt 2) : Measure Paths),
      f₂ p = 0 := by
    change ∀ᵐ p ∂Measure.map _ _, f₂ p = 0
    rw [ae_map_iff (by fun_prop) (measurableSet_eq_fun cf₂.measurable measurable_const)]
    exact ae_of_all _ fun e => by simp [f₂, mul_smul]
  have hw := tendsto_residual_of_triple (fun _ => measurable_from_top) ht₁ cf₁ hz₁ hδ
  have hl := tendsto_residual_of_triple (fun _ => measurable_from_top) ht₂ cf₂ hz₂ (half_pos hε)
  have ht := hw.add hl
  rw [add_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ ht
  filter_upwards [hb] with k hk
  let U := uniformMarkedTreeLaw μ (q k)
  let := isProbabilityMeasure_uniformMarkedTreeLaw μ (admissible_pos (hq k))
  let A := {t : PlaneTree | δ < f₁ (F₁ k t)}
  let C := {t : PlaneTree | ε / 2 < f₂ (F₂ k t)}
  have hm : U.real (Prod.fst ⁻¹' A) + U.real (Prod.fst ⁻¹' C) =
      (P k : Measure PlaneTree).real A + (P k : Measure PlaneTree).real C := by
    rw [uniformMarkedTreeLaw_real_fst μ (admissible_pos (hq k)),
      uniformMarkedTreeLaw_real_fst μ (admissible_pos (hq k))]
  change _ ≤ (P k : Measure PlaneTree).real A + (P k : Measure PlaneTree).real C
  rw [← hm]
  refine (ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono_ae (t := Prod.fst ⁻¹' A ∪ Prod.fst ⁻¹' C) ?_)).trans
      (measureReal_union_le _ _)
  filter_upwards [ae_uniformMarkedTreeLaw_size (hq k)] with p hp
  intro hbad
  by_contra hb'
  have hW : ‖W k p.1 - H k p.1‖ ≤ δ := le_of_not_gt fun h => hb' (Or.inl h)
  have hL : ‖L k p.1 - κ • H k p.1‖ ≤ ε / 2 := le_of_not_gt fun h => hb' (Or.inr h)
  have hδ' : |κ| * δ ≤ ε / 2 := by
    dsimp [δ]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  have hs : ‖L k p.1 - κ • W k p.1‖ ≤ ε :=
    (norm_sub_height hL hW).trans (by linarith)
  let i : Fin p.1.size := ⟨p.2, hp.1.symm ▸ hp.2⟩
  let t := LeafMeasure.idxTime p.1.size i
  have hWmesh : W k p.1 t = (p.1.lukasiewicz p.2 : ℝ) / B (q k) := by
    simpa only [W, n, ← hp.1] using Proposition14.lukasiewiczPath_idxTime B p.1 i
  have hLmesh : L k p.1 t = (loopHeight p.1 p.2 : ℝ) / B (q k) := by
    have hn' : (p.1.size : ℝ) ≠ 0 := by exact_mod_cast p.1.size_pos.ne'
    change loopHeightPath B (q k) p.1 (LeafMeasure.idxTime p.1.size i) = _
    rw [← hp.1, loopHeightPath_apply, Proposition14.coe_idxTime_fin,
      show (p.1.size : ℝ) * ((i : ℝ) / p.1.size) = i by field_simp,
      loopHeightLin_natCast]
    simp [div_eq_mul_inv, mul_comm, i]
  have hp' := (ContinuousMap.norm_le _ hε.le).mp hs t
  simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul, Real.norm_eq_abs,
    hLmesh, hWmesh] at hp'
  rw [← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hk] at hp'
  exact not_lt_of_ge hp' hbad

end PlanarMapBoundaryLooptrees.Lemma15
