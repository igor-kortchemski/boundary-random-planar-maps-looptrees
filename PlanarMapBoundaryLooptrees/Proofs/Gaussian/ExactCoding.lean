module

public import BGW.StableTrees.LeafConditioning.ContourTransport
public import PlanarMapBoundaryLooptrees.Proofs.Common.ExactTreeLaw
import PlanarMapBoundaryLooptrees.Proofs.Common.WeakConvergence
import BGW.StableTrees.ExactPair

@[expose] public section

open BGW BGW.StableTrees BGW.Looptrees BGW.Skorokhod Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace PlanarMapBoundaryLooptrees.Proposition14

attribute [local instance] _root_.planeTreeMeasurableSpace

open Common DiscreteForest LeafConditioning

private theorem ae_treeSize_exact {μ : PMF ℕ} {n : ℕ} (hn : Admissible μ n) :
    ∀ᵐ τ ∂(exactTreeLaw μ n : Measure LocallyFinite.Tree), treeSize τ = n := by
  filter_upwards [ae_exactTreeLaw_planeTree hn] with τ hτ
  rw [← hτ.1, treeSize_toLocallyFinite, hτ.2]

private theorem map_codingTriple_fst {μ : PMF ℕ} {n : ℕ} (hn : Admissible μ n)
    (a : ℕ → ℝ) :
    (exactTreeLaw μ n).map (fun τ => (codingTriple a τ).1) =
      (exactPlaneTreeLaw μ n).map (fun τ => stepPath τ.increments (a n)) := by
  rw [exactPlaneTreeLaw, probability_map_comp _ measurable_finiteTreeOrLeaf measurable_from_top]
  apply probability_map_congr
  filter_upwards [ae_exactTreeLaw_finite_size hn, ae_exactTreeLaw_planeTree hn] with τ hf hτ
  change rescaledLuka (treeSize τ) (a (treeSize τ)) τ = _
  rw [rescaledLuka_eq_stepPath τ hf.1]
  have hs : treeSize τ = n := by rw [← hτ.1, treeSize_toLocallyFinite, hτ.2]
  rw [hs]
  congr 1
  nth_rw 1 [← hτ.1]
  exact treeIncrements_toLocallyFinite _

/-- The joint càdlàg walk, contour and height at deterministic admissible sizes. -/
theorem tendsto_exact_codingTriple {μ : PMF ℕ} {a : ℕ → ℝ} (ha : StableDomain μ 2 a)
    {q : ℕ → ℕ} (htop : Tendsto q atTop atTop) (hq : ∀ k, Admissible μ (q k)) :
    Tendsto (fun k => (exactTreeLaw μ (q k)).map (codingTriple a)) atTop
      (𝓝 (excTripleLaw 2)) := by
  apply tendsto_codingTriple_of_sizePair ha.critical ha.nondegenerate ha.isRealStableAttracted
  · intro N
    filter_upwards [htop.eventually_ge_atTop N] with k hk
    exact (ae_treeSize_exact (hq k)).mono fun _ hτ => hτ ▸ hk
  · exact fun k => ExactContour.map_treeMirror_exactTreeLaw μ (q k)
  · intro s hs
    refine (ExactPair.tendsto_exactPairLaw_prefix ha htop hq s hs).congr (fun k => ?_)
    apply probability_map_congr
    filter_upwards [ae_treeSize_exact (hq k)] with τ hτ
    simp only [GeneralAFunctional.sizePair, hτ]
  · simpa only [map_codingTriple_fst (hq _) a] using tendsto_exactPlaneTree_stepPath ha htop hq

end PlanarMapBoundaryLooptrees.Proposition14
