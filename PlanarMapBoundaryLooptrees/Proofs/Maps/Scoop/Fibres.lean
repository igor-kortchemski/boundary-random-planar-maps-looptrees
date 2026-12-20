module

public import BGW.RandomMaps.ScoopLaw
public import PlanarMapBoundaryLooptrees.Proofs.Maps.Analytic.AdmissibleWeights
import PlanarMapBoundaryLooptrees.Proofs.Maps.Analytic.OddPerimeter
import BGW.Multitype.TwoType.GeometricDegrees
import all BGW.RandomMaps.ScoopLawAuxParity
import all BGW.RandomMaps.ScoopLawAuxSums

/-! Filling weights and size-refined partition sums under the scoop and JS bijections. -/

@[expose] public section

noncomputable section

open BGW BGW.Looptrees BGW.PlaneTree BGW.RandomMaps BGW.Multitype.TwoType MeasureTheory
open scoped ENNReal NNReal

namespace PlanarMapBoundaryLooptrees.Maps.Scoop

/-- The untilted JS degree weight is one at a leaf and the simple filling partition at a
positive degree. -/
def fillingDegreeWeight (q : ℕ → ℝ≥0) : ℕ → ℝ≥0∞
  | 0 => 1
  | p + 1 => fillingPartition q (p + 1)

/-- The JS degree weight carries one factor of the square-root tilt per unit of degree. -/
def tiltedDegreeWeight (q : ℕ → ℝ≥0) (ρ : ℝ≥0) (p : ℕ) : ℝ≥0∞ :=
  fillingDegreeWeight q p * (ρ : ℝ≥0∞) ^ p

/-- Q1. Summing the filling weights over a scoop fibre yields the degree product on the
JS collapse, with weight one at the leaves. -/
theorem scoopedTreeWeight_eq_fillingDegreeWeight (q : ℕ → ℝ≥0) (t : ScoopTree) :
    scoopedTreeWeight q t = (jsCollapseEven t.1).weight (fillingDegreeWeight q) := by
  let F : ℕ → ℝ≥0∞ := fun j => fillingPartition q (j + 1)
  have hblack : blackFillingWeight q t.1 = ((parityDegrees t.1).2.map F).prod := by
    change (∏ᶠ b : BlackVertex t.1, F (BGW.Looptrees.childCount t.1 b.1.1)) = _
    rw [(whiteBlackProducts_eq_parityWeights F t.1).2,
      (parityWeightsEN_eq_prod_parityDegrees F (fun _ => 1) t.1).2]
    simp
  rw [sum_scoopWeight, hblack, PlaneTree.weight]
  have hperm := (perm_degrees_jsCollapseEven t.1).map (fillingDegreeWeight q)
  rw [hperm.prod_eq, List.map_append, List.prod_append, List.map_replicate, List.prod_replicate,
    fillingDegreeWeight, one_pow, mul_one, List.map_map]
  rfl

/-- The tilt of a finite tree contributes a power indexed by its number of edges. -/
theorem weight_tiltedDegreeWeight (q : ℕ → ℝ≥0) (ρ : ℝ≥0) (t : PlaneTree) :
    t.weight (tiltedDegreeWeight q ρ) =
      (ρ : ℝ≥0∞) ^ (t.size - 1) * t.weight (fillingDegreeWeight q) := by
  unfold PlaneTree.weight
  have he : t.degrees.sum = t.size - 1 := by have := t.sum_degrees_add_one; omega
  calc
    _ = (t.degrees.map (fun p => (ρ : ℝ≥0∞) ^ p * 1 * fillingDegreeWeight q p)).prod := by
      apply congrArg List.prod
      apply List.map_congr_left
      intro p _
      simp [tiltedDegreeWeight, mul_comm]
    _ = _ := by
      rw [prod_map_scaled, he, one_pow, mul_one]

private theorem size_ge_two_iff_ne_leaf (t : PlaneTree) : 2 ≤ t.size ↔ t ≠ PlaneTree.leaf := by
  cases t with
  | node ts =>
    cases ts with
    | nil => simp [PlaneTree.leaf, PlaneTree.size_node]
    | cons t ts =>
      have h := t.size_pos
      have hh : 2 ≤ (PlaneTree.node (t :: ts)).size := by
        simp only [PlaneTree.size_node, List.map_cons, List.sum_cons]
        omega
      refine ⟨fun _ he => ?_, fun _ => hh⟩
      have he' := congrArg PlaneTree.children he
      simp [PlaneTree.leaf] at he'

private def scoopSizeEquiv : ScoopTree ≃ {t : PlaneTree // 2 ≤ t.size} :=
  { toFun := fun t => ⟨jsCollapseEven t.1, (size_jsCollapseEven t.1).symm ▸ t.2⟩
    invFun := fun t => ⟨jsExpandEven t.1, (size_jsExpandEven t.1).symm ▸ t.2⟩
    left_inv := fun t => Subtype.ext (jsExpandEven_jsCollapseEven t.1)
    right_inv := fun t => Subtype.ext (jsCollapseEven_jsExpandEven t.1) }

private theorem tsum_nontrivial_fillings (q : ℕ → ℝ≥0) (ρ : ℝ≥0)
    (P : ℕ → Prop) [DecidablePred P] :
    (∑' M : Σ m, BoundaryMap m, if P (M.2.perimeter + 1) then
      ric17FreePerimeterWeight q (ρ ^ 2) (some M) else 0) =
      ∑' t : {t : PlaneTree // 2 ≤ t.size},
        if P t.1.size then t.1.weight (tiltedDegreeWeight q ρ) else 0 := by
  classical
  let v (D : ScoopData) : ℝ≥0∞ :=
    if P D.1.1.size then (ρ : ℝ≥0∞) ^ (D.1.1.size - 1) * (scoopWeight q D : ℝ≥0∞) else 0
  calc
    _ = ∑' M : Σ m, BoundaryMap m, v (scoopEquiv M) := by
      apply tsum_congr
      intro M
      have hsize : M.2.perimeter + 1 = (scoopEquiv M).1.1.size := by
        have h := (scoopEquiv M).perimeter_glue
        rw [← scoopEquiv_symm_apply, scoopEquiv.symm_apply_apply] at h
        exact h
      dsimp only [v]
      rw [← hsize]
      by_cases hp : P (M.2.perimeter + 1)
      · rw [ite_eq_left hp, ite_eq_left hp, ric17FreePerimeterWeight,
          ScoopLaw.fillingWeight_eq_scoopEquiv_weight, ENNReal.coe_pow, ← pow_mul]
        by_cases he : Even M.2.perimeter
        · congr 2
          obtain ⟨j, hj⟩ := he
          omega
        · have hz := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞))
            (Analytic.fillingWeight_eq_zero_of_odd q M he)
          rw [ScoopLaw.fillingWeight_eq_scoopEquiv_weight, ENNReal.coe_zero] at hz
          rw [hz, mul_zero, mul_zero]
      · simp [hp]
    _ = ∑' D : ScoopData, v D := scoopEquiv.tsum_eq _
    _ = ∑' t : ScoopTree, ∑' D : ScoopFibre t, v D.1 :=
      (ENNReal.tsum_fiberwise _ (fun D : ScoopData => D.1)).symm
    _ = ∑' t : ScoopTree, if P (scoopSizeEquiv t).1.size then
        (scoopSizeEquiv t).1.weight (tiltedDegreeWeight q ρ) else 0 := by
      apply tsum_congr
      intro t
      have ht : (scoopSizeEquiv t).1.size = t.1.size := size_jsCollapseEven _
      rw [ht]
      have hv (D : ScoopFibre t) : v D.1 = if P t.1.size then
          (ρ : ℝ≥0∞) ^ (t.1.size - 1) * (scoopWeight q D.1 : ℝ≥0∞) else 0 := by
        have hD := D.2
        simp only [v, hD]
      simp_rw [hv]
      split_ifs
      · rw [ENNReal.tsum_mul_left, ← scoopedTreeWeight, scoopedTreeWeight_eq_fillingDegreeWeight,
          weight_tiltedDegreeWeight, ht]
        rfl
      · simp
    _ = _ := scoopSizeEquiv.tsum_eq (fun t => if P t.1.size then
      t.1.weight (tiltedDegreeWeight q ρ) else 0)

private theorem tsum_tree_weight_by_leaf (q : ℕ → ℝ≥0) (ρ : ℝ≥0)
    (P : ℕ → Prop) [DecidablePred P] :
    (∑' t : PlaneTree, if P t.size then t.weight (tiltedDegreeWeight q ρ) else 0) =
      (if P 1 then 1 else 0) +
        ∑' t : {t : PlaneTree // 2 ≤ t.size},
          if P t.1.size then t.1.weight (tiltedDegreeWeight q ρ) else 0 := by
  classical
  let f : PlaneTree → ℝ≥0∞ := fun t => if P t.size then t.weight (tiltedDegreeWeight q ρ) else 0
  change (∑' t, f t) = _
  rw [ENNReal.tsum_eq_add_tsum_ite PlaneTree.leaf]
  have h0 : f PlaneTree.leaf = if P 1 then 1 else 0 := by
    simp [f, PlaneTree.size_leaf, tiltedDegreeWeight, fillingDegreeWeight]
  rw [h0]
  congr 1
  refine Eq.trans ?_ (tsum_subtype {t : PlaneTree | 2 ≤ t.size} f).symm
  apply tsum_congr
  intro t
  by_cases ht : t = PlaneTree.leaf
  · simp [ht]
  · have hm : t ∈ {t : PlaneTree | 2 ≤ t.size} := (size_ge_two_iff_ne_leaf t).mpr ht
    simp [ht, Set.indicator_of_mem hm]

/-- Q2. The size-weighted tree partition equals the free-perimeter map partition. -/
theorem treePartition_tiltedDegreeWeight (q : ℕ → ℝ≥0) (ρ : ℝ≥0) :
    Analytic.treePartition (tiltedDegreeWeight q ρ) = ric17FreePerimeterPartition q (ρ ^ 2) := by
  have h := tsum_tree_weight_by_leaf q ρ (fun _ => True)
  simp only [ite_true] at h
  change (∑' t : PlaneTree, t.weight (tiltedDegreeWeight q ρ)) = _
  rw [h, ric17FreePerimeterPartition, BGW.RandomMaps.tsum_optionScoopLaw]
  congr 1
  exact (tsum_nontrivial_fillings q ρ (fun _ => True)).symm

/-- Q2. The tilted tree weights at a fixed size sum to the corresponding exact-perimeter mass. -/
theorem tsum_tiltedDegreeWeight_size (q : ℕ → ℝ≥0) (ρ : ℝ≥0) (k : ℕ) :
    (∑' t : PlaneTree, if t.size = 2 * k + 1 then t.weight (tiltedDegreeWeight q ρ) else 0) =
      ric17FreePerimeterMeasure q (ρ ^ 2) (perimeterEvent k) := by
  classical
  rw [tsum_tree_weight_by_leaf q ρ (fun n => n = 2 * k + 1),
    ScoopLaw.ric17FreePerimeterMeasure_apply_tsum _ _ _ (by trivial),
    BGW.RandomMaps.tsum_optionScoopLaw]
  congr 1
  · simp [ric17FreePerimeterWeight]
  · rw [← tsum_nontrivial_fillings q ρ (fun n => n = 2 * k + 1)]
    apply tsum_congr
    intro M
    have h : M.2.perimeter + 1 = 2 * k + 1 ↔ some M ∈ perimeterEvent k := by
      rw [some_mem_perimeterEvent]
      omega
    exact if_congr h rfl rfl

end PlanarMapBoundaryLooptrees.Maps.Scoop
