module

public import BGW.Tree.Weight
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Root decomposition and least fixed points for arbitrary plane-tree weights. -/

@[expose] public section

noncomputable section

open BGW
open scoped ENNReal BigOperators

namespace PlanarMapBoundaryLooptrees.Maps.Analytic

/-- The sum of the weights of all finite plane trees. -/
def treePartition (w : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' t : PlaneTree, t.weight w

private def rootEquiv : (Σ k : ℕ, Fin k → PlaneTree) ≃ PlaneTree :=
  List.equivSigmaTuple.symm.trans
    { toFun := PlaneTree.node
      invFun := PlaneTree.children
      left_inv := PlaneTree.children_node
      right_inv := PlaneTree.node_children }

private theorem tsum_fin_prod (v : PlaneTree → ℝ≥0∞) : ∀ k : ℕ,
    (∑' f : Fin k → PlaneTree, ∏ i, v (f i)) = (∑' t, v t) ^ k
  | 0 => by simp
  | k + 1 => by
    rw [← (Fin.consEquiv fun _ : Fin (k + 1) => PlaneTree).tsum_eq]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [ENNReal.tsum_prod', pow_succ']
    simp only [ENNReal.tsum_mul_left, tsum_fin_prod v k, ENNReal.tsum_mul_right]

/-- Summing over the possible root degrees and ordered lists of children. -/
theorem tsum_root_product (w : ℕ → ℝ≥0∞) (v : PlaneTree → ℝ≥0∞) :
    (∑' t : PlaneTree, w t.children.length * (t.children.map v).prod) =
      ∑' k, w k * (∑' t, v t) ^ k := by
  rw [← rootEquiv.tsum_eq, ENNReal.tsum_sigma']
  refine tsum_congr fun k => ?_
  simp only [rootEquiv, Equiv.trans_apply, List.equivSigmaTuple_symm_apply, Equiv.coe_fn_mk,
    PlaneTree.children_node, List.length_ofFn, List.map_ofFn, List.prod_ofFn, Function.comp_apply]
  rw [ENNReal.tsum_mul_left, tsum_fin_prod]

/-- M1. The total tree weight solves the generating function equation. -/
theorem treePartition_eq_tsum (w : ℕ → ℝ≥0∞) :
    treePartition w = ∑' k, w k * treePartition w ^ k := by
  unfold treePartition
  rw [← tsum_root_product]
  exact tsum_congr fun t => by
    conv_lhs => rw [← PlaneTree.node_children t, PlaneTree.weight_node]

private theorem size_le_sum_size {s : PlaneTree} {ts : List PlaneTree} (hs : s ∈ ts) :
    s.size ≤ (ts.map PlaneTree.size).sum :=
  List.le_sum_of_mem (List.mem_map.mpr ⟨s, hs, rfl⟩)

private theorem tsum_size_le (w : ℕ → ℝ≥0∞) {x : ℝ≥0∞}
    (hx : (∑' j, w j * x ^ j) ≤ x) (n : ℕ) :
    (∑' t : PlaneTree, if t.size ≤ n then t.weight w else 0) ≤ x := by
  induction n with
  | zero => simp [not_le.mpr (PlaneTree.size_pos _)]
  | succ n ih =>
    let v : PlaneTree → ℝ≥0∞ := fun t => if t.size ≤ n then t.weight w else 0
    calc
      _ ≤ ∑' t : PlaneTree, w t.children.length * (t.children.map v).prod := by
        apply ENNReal.tsum_le_tsum
        intro t
        split_ifs with ht
        · have hs (s : PlaneTree) (h : s ∈ t.children) : s.size ≤ n := by
            have hsum := size_le_sum_size h
            have he := PlaneTree.size_node t.children
            rw [PlaneTree.node_children] at he
            omega
          rw [show t.children.map v = t.children.map (PlaneTree.weight w) from
            List.map_congr_left fun s h => ite_eq_left (hs s h)]
          conv_lhs => rw [← PlaneTree.node_children t, PlaneTree.weight_node]
        · exact zero_le
      _ = ∑' j, w j * (∑' t, v t) ^ j := tsum_root_product w v
      _ ≤ ∑' j, w j * x ^ j :=
        ENNReal.tsum_le_tsum fun j => mul_le_mul_right (pow_le_pow_left' ih j) _
      _ ≤ x := hx

/-- M2. The total tree weight is bounded by every sub-fixed point, hence is the least fixed point. -/
theorem treePartition_le_of_tsum_le (w : ℕ → ℝ≥0∞) {x : ℝ≥0∞}
    (hx : (∑' j, w j * x ^ j) ≤ x) : treePartition w ≤ x := by
  classical
  rw [treePartition, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  let n := S.sup PlaneTree.size
  calc
    _ = ∑ t ∈ S, if t.size ≤ n then t.weight w else 0 :=
      Finset.sum_congr rfl fun _ ht => (ite_eq_left (Finset.le_sup ht)).symm
    _ ≤ _ := (ENNReal.sum_le_tsum S).trans (tsum_size_le w hx n)

end PlanarMapBoundaryLooptrees.Maps.Analytic
