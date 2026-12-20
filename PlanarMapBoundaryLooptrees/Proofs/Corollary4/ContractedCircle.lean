module

public import PlanarMapBoundaryLooptrees.Defs.Geometry
import BGW.Looptrees.BrownianLooptreeAuxScaling
import all BGW.Looptrees.DominantCycle

/-! The circle limit for the last-child contraction of a large subcritical tree. -/

@[expose] public section

open BGW BGW.Looptrees BGW.LocallyFinite BGW.StableTrees
open BGW.Analysis.RegularVariation BGW.Probability.RandomWalk
open BGW.Looptrees.BrownianLooptreeGluing BGW.MetricMeasure
open Filter GromovHausdorff MeasureTheory Set
open scoped ENNReal Topology

namespace PlanarMapBoundaryLooptrees.Corollary4

attribute [local instance] _root_.planeTreeMeasurableSpace

private theorem vertex_length_lt_size {τ : PlaneTree} {u : List ℕ} (hu : τ.IsVertex u) :
    u.length < τ.size := by
  let f : Fin (u.length + 1) → τ.Vertex := fun i =>
    ⟨u.take i, PlaneTree.IsVertex.prefix (v := u.drop i) (by
      simpa only [List.take_append_drop] using hu)⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    have h := congrArg (fun v : τ.Vertex => v.1.length) hij
    simpa [f, List.length_take, min_eq_left (show (i : ℕ) ≤ u.length by omega),
      min_eq_left (show (j : ℕ) ≤ u.length by omega)] using h
  have h := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_fin, BGW.ContinuumTrees.FiniteTree.card_vertex, Nat.succ_le_iff] using h

/-- Each root-to-vertex path has at most one segment above the marked vertex and one in a
child subtree, each bounded in length by the largest detached component. -/
theorem treeHeight_le_largestDetachedSize (τ : PlaneTree) (w : τ.Vertex) :
    τ.treeHeight ≤ 2 * largestDetachedSize τ w + 1 := by
  rw [PlaneTree.treeHeight_eq_vertices_sup]
  apply Finset.sup_le
  intro u hu
  have huv := (PlaneTree.mem_vertices_iff τ u).mp (List.mem_toFinset.mp hu)
  have hout : outsideComponentSize τ w ≤ largestDetachedSize τ w :=
    outsideComponentSize_le_largestDetachedSize τ w
  have hcut := outsideComponentSize_add_one τ w
  by_cases hp : w.1 <+: u
  · have hwlen := vertex_length_lt_size (PlaneTree.isLeaf_cut w.2).isVertex
    obtain ⟨v, hv⟩ := hp
    cases v with
    | nil =>
      simp only [List.append_nil] at hv
      rw [← hv]
      omega
    | cons i v =>
      have huv' : τ.IsVertex ((w.1 ++ [i]) ++ v) := by simpa [List.append_assoc, hv] using huv
      obtain ⟨s, hs, hsv⟩ := (PlaneTree.isVertex_append_iff τ (w.1 ++ [i]) v).mp huv'
      have hi : i < childCount τ w.1 := by
        obtain ⟨t, ht⟩ := w.2
        have h := (PlaneTree.isVertex_append_singleton_iff ht i).mp (show τ.IsVertex (w.1 ++ [i]) from ⟨s, hs⟩)
        simpa [childCount, ht] using h
      have hchild := childComponentSize_le_largestDetachedSize τ w hi
      rw [childComponentSize_of_fringe w hs] at hchild
      have hvlen := vertex_length_lt_size hsv
      rw [← hv, List.length_append, List.length_cons]
      omega
  · have h := vertex_length_lt_size ((isVertex_cut_iff w.2).mpr (Or.inr ⟨huv, hp⟩))
    omega

/-- The subcritical circle limit persists after contracting last-child edges. -/
theorem tendsto_tailPlaneTreeLaw_loopBarGH (μ : PMF ℕ) {β : ℝ} (hβ : 1 < β)
    (hm : offspringMean μ.toMeasure < 1)
    (hreg : IsRegVaryAtTop (rightTail (stepLaw μ)) (-β)) :
    Tendsto (fun n : ℕ => (tailPlaneTreeLaw μ n).map (loopBarGH (1 / (n : ℝ)))) atTop
      (𝓝 ((paretoJumpLaw (zero_lt_one.trans hβ)
        (one_sub_toReal_offspringMean_pos hm)).map circleGH)) := by
  apply tendsto_probabilityMap_of_error_probability (tailPlaneTreeLaw μ)
    (fun _ => measurable_from_top) (fun n => measurable_tailLoopPrimeGH n) ?_
    (tendsto_tailPlaneTreeLaw_loop_gh μ hβ hm hreg)
  intro ε hε
  have hsmall : Tendsto (fun n : ℕ => 2 * (1 / (n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  have hdet := tendsto_tailPlaneTreeLaw_largestDetachedSize_div μ hβ hm hreg
    (show 0 < ε / 8 by positivity)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdet
  · exact Eventually.of_forall fun _ => measureReal_nonneg
  · filter_upwards [eventually_gt_atTop (0 : ℕ),
      hsmall.eventually_lt_const (show 0 < ε / 2 by positivity)] with n hn hsmalln
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro τ hτ
    let w : τ.Vertex := ⟨τ.maxDegreeVertex, τ.maxDegreeVertex_isVertex⟩
    change ε < dist (loopBarGH (1 / (n : ℝ)) τ) (tailLoopPrimeGH n τ) at hτ
    change ε / 8 < (largestDetachedSize τ w : ℝ) / (n : ℝ)
    have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have ha := one_div_pos.mpr hn0
    have hscale :
        (⟨1 / max (n : ℝ) 1, one_div_pos.mpr (lt_max_of_lt_right zero_lt_one)⟩ :
          Ioi (0 : ℝ)) = ⟨1 / (n : ℝ), ha⟩ :=
      Subtype.ext (by dsimp only; rw [max_eq_left hn1])
    rw [loopBarGH, dite_eq_left ha, tailLoopPrimeGH, hscale, dist_comm] at hτ
    have he := (ghDist_scaled_le (⟨1 / (n : ℝ), ha⟩ : Ioi (0 : ℝ))
      (X := LoopPrimePoint τ) (Y := ContractedLoopPoint τ)).trans
      (mul_le_mul_of_nonneg_left (ghDist_loopPrime_contracted_le τ) ha.le)
    have hH : (τ.treeHeight : ℝ) ≤ 2 * (largestDetachedSize τ w : ℝ) + 1 := by
      exact_mod_cast treeHeight_le_largestDetachedSize τ w
    have hbound := mul_le_mul_of_nonneg_left hH (show 0 ≤ 2 * (1 / (n : ℝ)) by positivity)
    change dist (toGHSpace _) (toGHSpace _) ≤
      (1 / (n : ℝ)) * (2 * (τ.treeHeight : ℝ)) at he
    have hdist : _ ≤ 4 * ((largestDetachedSize τ w : ℝ) / (n : ℝ)) +
        2 * (1 / (n : ℝ)) := calc
      _ ≤ (1 / (n : ℝ)) * (2 * (τ.treeHeight : ℝ)) := he
      _ ≤ 2 * (1 / (n : ℝ)) * (2 * (largestDetachedSize τ w : ℝ) + 1) := by
        convert hbound using 1
        ring
      _ = _ := by ring
    linarith [hτ, hdist, hsmalln]

end PlanarMapBoundaryLooptrees.Corollary4
