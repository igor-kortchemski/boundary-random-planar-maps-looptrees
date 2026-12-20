module

public import PlanarMapBoundaryLooptrees.Proofs.Gaussian.WalkInterpolation
public import PlanarMapBoundaryLooptrees.Proofs.Common.Norming
import PlanarMapBoundaryLooptrees.Proofs.Gaussian.ExactCoding
import PlanarMapBoundaryLooptrees.Proofs.Common.PathScaling
import PlanarMapBoundaryLooptrees.Proofs.Common.WeakConvergence
import BGW.Skorokhod.Continuous

@[expose] public section

open BGW BGW.StableTrees BGW.Looptrees BGW.Skorokhod Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace PlanarMapBoundaryLooptrees.Proposition14

attribute [local instance] _root_.planeTreeMeasurableSpace

open Common DiscreteForest LeafConditioning

local notation "Path" => C(unitInterval, ℝ)
local notation "Paths" => Path × Path × Path

private theorem mem_interior_close {η : ℝ} (hη : 0 < η)
    (z : D 1 ℝ × Path) (hz : ∀ t, z.2 t = z.1 t) :
    z ∈ interior {w : D 1 ℝ × Path | ∀ t, dist (w.1 t) (w.2 t) ≤ η} := by
  rw [mem_interior_iff_mem_nhds]
  have he : z.1 = ofContinuous z.2 := by
    apply BGW.Skorokhod.ext
    intro t
    exact (hz t).symm
  have hfst : Tendsto Prod.fst (𝓝 z) (𝓝 (ofContinuous z.2)) :=
    he ▸ continuous_fst.continuousAt
  have hf := (tendsto_iSup_dist_of_tendsto_ofContinuous hfst).eventually_lt_const (half_pos hη)
  have hs : Tendsto (fun w : D 1 ℝ × Path => dist w.2 z.2) (𝓝 z) (𝓝 0) := by
    have hc : Continuous (fun w : D 1 ℝ × Path => dist w.2 z.2) :=
      continuous_snd.dist continuous_const
    simpa only [dist_self] using hc.continuousAt.tendsto (x := z)
  filter_upwards [hf, hs.eventually_lt_const (half_pos hη)] with w hw hws
  intro t
  have hw' : dist (w.1 t) (z.2 t) ≤ ⨆ u, dist (w.1 u) (z.2 u) :=
    le_ciSup (bddAbove_range_dist w.1 (ofContinuous z.2) (OrderIso.refl _)) t
  have hs' : dist (z.2 t) (w.2 t) ≤ dist w.2 z.2 :=
    (dist_comm _ _).trans_le ((ContinuousMap.dist_le dist_nonneg).1 le_rfl t)
  exact (dist_triangle _ (z.2 t) _).trans (by linarith [hw'.trans_lt hw, hs'.trans_lt hws])

private theorem measurable_walkHeightContour (a : ℕ → ℝ) (n : ℕ) :
    Measurable (fun τ : LocallyFinite.Tree =>
      (lukasiewiczPath a n (finiteTreeOrLeaf τ), TailPair.treeHeightPath a n 1 τ,
        ExactContour.treeContourPath a n 1 τ)) :=
  ((measurable_from_top : Measurable (lukasiewiczPath a n)).comp measurable_finiteTreeOrLeaf).prodMk
    ((TailPair.measurable_treeHeightPath a n 1).prodMk (ExactContour.measurable_treeContourPath a n 1))

private theorem tendsto_walkHeightContour_domain {μ : PMF ℕ} {a : ℕ → ℝ} (ha : StableDomain μ 2 a)
    {q : ℕ → ℕ} (htop : Tendsto q atTop atTop) (hq : ∀ k, Admissible μ (q k)) :
    Tendsto (fun k => walkHeightContourLaw μ a (q k)) atTop
      (𝓝 (excursionTripleLaw (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2))) := by
  let P := fun k => exactTreeLaw μ (q k)
  let F : ℕ → LocallyFinite.Tree → Paths := fun k τ =>
    (lukasiewiczPath a (q k) (finiteTreeOrLeaf τ), TailPair.treeHeightPath a (q k) 1 τ,
      ExactContour.treeContourPath a (q k) 1 τ)
  let G : LocallyFinite.Tree → Paths := fun τ =>
    ((codingTriple a τ).2.2, (codingTriple a τ).2.2, (codingTriple a τ).2.1)
  have hf : ∀ k, Measurable (F k) := fun k => measurable_walkHeightContour a (q k)
  let g : D 1 ℝ × Path × Path → Paths := fun p => (p.2.2, p.2.2, p.2.1)
  have cg : Continuous g := continuous_snd.snd.prodMk
    (continuous_snd.snd.prodMk continuous_snd.fst)
  have hg : Measurable G := cg.measurable.comp (measurable_codingTriple a)
  have htrip := tendsto_exact_codingTriple ha htop hq
  have hlim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ htrip cg
  have htarget : (excTripleLaw 2).map g =
      excursionTripleLaw (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) := by
    unfold excTripleLaw
    have ho : Measurable (fun p : D 1 ℝ × Path => (p.1, p.2, p.2)) :=
      measurable_fst.prodMk (measurable_snd.prodMk measurable_snd)
    erw [probability_map_comp _ ho cg.measurable]
    have he := excLaw_two_map_height_scales 1 1 1
    simp only [one_mul, one_smul] at he
    exact he
  rw [htarget] at hlim
  have hlim' : Tendsto (fun k => (P k).map G) atTop
      (𝓝 (excursionTripleLaw (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2))) :=
    hlim.congr (fun k => probability_map_comp _ (measurable_codingTriple a) cg.measurable)
  change Tendsto (fun k => (P k).map (F k)) atTop _
  refine BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability P hf (fun _ => hg) ?_ hlim'
  intro ε hε
  let W : LocallyFinite.Tree → D 1 ℝ × Path :=
    fun τ => ((codingTriple a τ).1, (codingTriple a τ).2.2)
  let A : Set (D 1 ℝ × Path) :=
    (interior {w : D 1 ℝ × Path | ∀ t, dist (w.1 t) (w.2 t) ≤ ε / 2})ᶜ
  have hA : IsClosed A := isOpen_interior.isClosed_compl
  let u : D 1 ℝ × Path × Path → D 1 ℝ × Path := fun p => (p.1, p.2.2)
  have cu : Continuous u := continuous_fst.prodMk continuous_snd.snd
  have hw : Measurable W := cu.measurable.comp (measurable_codingTriple a)
  have hl := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ htrip cu
  have hnull : (((excTripleLaw 2).map u) : Measure (D 1 ℝ × Path)) A = 0 := by
    have he : (excTripleLaw 2).map u = excLaw 2 := by
      unfold excTripleLaw
      have hm : Measurable (fun p : D 1 ℝ × Path => (p.1, p.2, p.2)) :=
        measurable_fst.prodMk (measurable_snd.prodMk measurable_snd)
      erw [probability_map_comp _ hm cu.measurable]
      exact ProbabilityMeasure.toMeasure_injective Measure.map_id'
    rw [he, measure_eq_zero_iff_ae_notMem]
    filter_upwards [excLaw_height_eq_path_two] with z hz
    exact fun h => h (mem_interior_close (half_pos hε) z hz)
  have htA := tendsto_measureReal_closed_null hl hA hnull
  have htW : Tendsto (fun k => (P k : Measure LocallyFinite.Tree).real (W ⁻¹' A)) atTop (𝓝 0) := by
    refine htA.congr (fun k => ?_)
    rw [probability_map_comp _ (measurable_codingTriple a) cu.measurable]
    exact map_measureReal_apply hw hA.measurableSet
  let M : ℕ → Set PlaneTree := fun k => {t | ε / 4 * a (q k) < (t.maxDegree : ℝ)}
  have hm (k : ℕ) : MeasurableSet (M k) := (Set.to_countable _).measurableSet
  have htM : Tendsto (fun k => (P k : Measure LocallyFinite.Tree).real (finiteTreeOrLeaf ⁻¹' M k))
      atTop (𝓝 0) := by
    refine (tendsto_exactMaxDegree_div_norming ha htop hq (by positivity : 0 < ε / 4)).congr (fun k => ?_)
    exact map_measureReal_apply measurable_finiteTreeOrLeaf (hm k)
  have hu := htW.add htM
  rw [add_zero] at hu
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hu
  have ha_inf := (Survival.tendsto_B_atTop ha).comp htop
  filter_upwards [ha_inf.eventually_ge_atTop (4 / ε)] with k hk
  refine (ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono_ae (t := (W ⁻¹' A) ∪ (finiteTreeOrLeaf ⁻¹' M k)) ?_)).trans
      (measureReal_union_le _ _)
  filter_upwards [ae_exactTreeLaw_planeTree (hq k), ae_exactTreeLaw_finite_size (hq k)] with τ hτ hfin
  intro hbad
  by_contra hb
  have hw' : ∀ t, dist ((codingTriple a τ).1 t) ((codingTriple a τ).2.2 t) ≤ ε / 2 := by
    have hc' : W τ ∉ A := fun h => hb (Or.inl h)
    exact interior_subset (not_not.mp hc')
  have hm' : ((finiteTreeOrLeaf τ).maxDegree : ℝ) ≤ ε / 4 * a (q k) :=
    le_of_not_gt (fun h => hb (Or.inr h))
  have hs : treeSize τ = q k := by rw [← hτ.1, treeSize_toLocallyFinite, hτ.2]
  have hz : (codingTriple a τ).1 = stepPath (finiteTreeOrLeaf τ).increments (a (q k)) := by
    change rescaledLuka (treeSize τ) (a (treeSize τ)) τ = _
    rw [rescaledLuka_eq_stepPath τ hfin.1, hs]
    congr 1
    nth_rw 1 [← hτ.1]
    exact treeIncrements_toLocallyFinite _
  have hh : (codingTriple a τ).2.2 = TailPair.treeHeightPath a (q k) 1 τ := by
    change rescaledHeight (treeSize τ) (a (treeSize τ) / treeSize τ) τ = _
    rw [hs, TailPair.treeHeightPath, dite_eq_left (TailPair.continuous_treeHeightLin τ)]
    rfl
  have hc : (codingTriple a τ).2.1 = ExactContour.treeContourPath a (q k) 1 τ := by
    change rescaledContour (treeSize τ) (a (treeSize τ) / treeSize τ) τ = _
    rw [hs, ExactContour.treeContourPath, dite_eq_left (ExactContour.continuous_treeContourLin τ)]
    rfl
  have hap := norming_pos_of_admissible ha (hq k)
  have hrec : 1 ≤ ε / 4 * a (q k) := by
    have ht := (div_le_iff₀ hε).mp hk
    change (4 : ℝ) ≤ a (q k) * ε at ht
    linarith
  apply not_lt_of_ge _ hbad
  change dist (F k τ) (G τ) ≤ ε
  simp only [F, G, hh, hc, Prod.dist_eq, dist_self,
    max_le_iff, hε.le, and_true]
  apply (ContinuousMap.dist_le hε.le).mpr
  intro t
  refine (dist_triangle _ ((codingTriple a τ).1 t) _).trans ?_
  have hi := dist_lukasiewiczPath_stepPath_le a (finiteTreeOrLeaf τ) hτ.2 hap t
  have hib : ((finiteTreeOrLeaf τ).maxDegree + (1 : ℝ)) / a (q k) ≤ ε / 2 := by
    apply (div_le_iff₀ hap).mpr
    linarith
  exact add_le_add (by simpa only [hz] using hi.trans hib) (by simpa only [hh] using hw' t)
    |>.trans_eq (add_halves ε)

private theorem lukasiewiczPath_rescale {a B : ℕ → ℝ} {n : ℕ} (ha : a n ≠ 0) (τ : PlaneTree) :
    (a n / B n) • lukasiewiczPath a n τ = lukasiewiczPath B n τ := by
  ext t
  simp only [ContinuousMap.smul_apply, lukasiewiczPath_apply, smul_eq_mul]
  rw [mul_comm (a n / B n), ← mul_div_assoc, div_mul_cancel₀ _ ha]

/-- Proposition 14 (prop:cve) along every sequence of admissible sizes. -/
theorem walkHeightContour_subseq {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    {B : ℕ → ℝ} (hB : GaussianNorming μ B)
    {q : ℕ → ℕ} (htop : Tendsto q atTop atTop) (hq : ∀ k, Admissible μ (q k)) :
    Tendsto (fun k => walkHeightContourLaw μ B (q k)) atTop
      (𝓝 (excursionTripleLaw (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2))) := by
  obtain ⟨a, ha, hr⟩ := exists_domain_ratio hc hne hB
  have hr' := hr.comp htop
  have hi := hr'.inv₀ one_ne_zero
  simp only [Function.comp_apply, inv_div, inv_one] at hi
  have ht := tendsto_scalePaths (tendsto_walkHeightContour_domain ha htop hq)
    (hi.prodMk_nhds (hr'.prodMk_nhds hr'))
  have hid : (fun p => scalePaths p (1, 1, 1)) = id := by
    funext p
    rcases p with ⟨w, h, c⟩
    simp [scalePaths]
  rw [hid, show ∀ P : ProbabilityMeasure Paths, P.map id = P from fun _ =>
    ProbabilityMeasure.toMeasure_injective Measure.map_id] at ht
  refine ht.congr (fun k => ?_)
  let n := q k
  have ha0 := (norming_pos_of_admissible ha (hq k)).ne'
  have hg : Measurable (fun p => scalePaths p (a n / B n, B n / a n, B n / a n)) :=
    (continuous_scalePaths.comp (continuous_id.prodMk continuous_const)).measurable
  unfold walkHeightContourLaw
  erw [probability_map_comp _ (measurable_walkHeightContour a n) hg]
  congr 1
  funext τ
  change ((a n / B n) • lukasiewiczPath a n (finiteTreeOrLeaf τ),
    (B n / a n) • TailPair.treeHeightPath a n 1 τ,
    (B n / a n) • ExactContour.treeContourPath a n 1 τ) = _
  rw [lukasiewiczPath_rescale ha0, treeHeightPath_rescale ha0, treeContourPath_rescale ha0]
  rfl

end PlanarMapBoundaryLooptrees.Proposition14
