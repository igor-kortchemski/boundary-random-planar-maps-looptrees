module

public import PlanarMapBoundaryLooptrees.Proofs.Maps.Coefficients.MapEnumeration
public import PlanarMapBoundaryLooptrees.Proofs.Maps.Analytic.AdmissibleWeights
import all BGW.RandomMaps.LabelledMobileAuxBase
import all BGW.RandomMaps.LabelledMobile
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The integrated leaf-marker expression for the perimeter coefficients. -/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps BGW.PlaneTree MeasureTheory Set
open scoped ENNReal NNReal MobileShapeCell

namespace PlanarMapBoundaryLooptrees.Maps.Coefficients

open Analytic Mobiles

private theorem outdegree_eq_childCount (t : PlaneTree) (v : t.Vertex) :
    outdegree v = BGW.Looptrees.childCount t v.1 := by
  simp [BGW.Looptrees.childCount, fringe_subtree, outdegree]

private theorem prod_tail_eq_prod_index (ds : List ℕ) (w : ℕ → ℝ≥0∞) :
    (ds.tail.map w).prod =
      ∏ i : Fin ds.length, if i.val = 0 then 1 else w ds[i] := by
  cases ds with
  | nil => simp
  | cons d ds =>
    simp only [List.length_cons]
    rw [Fin.prod_univ_succ]
    simp only [List.tail_cons, Fin.val_zero, ↓reduceIte, one_mul, Fin.val_succ,
      Nat.succ_ne_zero]
    rw [← List.ofFn_getElem_eq_map ds w, List.prod_ofFn]
    rfl

private theorem rootErased_eq_prod_tail (q : ℕ → ℝ≥0) {n K : ℕ} (s : MobileShapeCell n K) :
    (rootErasedMobileThetaProduct q s : ℝ≥0∞) =
      (s.1.degrees.tail.map (leafMarkedWeight q 1)).prod := by
  classical
  let t := s.1
  let w := leafMarkedWeight q 1
  have hw (d : ℕ) : (mobileTheta q d : ℝ≥0∞) = w d := by
    cases d <;> simp [mobileTheta, w, leafMarkedWeight, bCoeff]
  have hroot :
      (∏ v : t.Vertex, if v.1 = [] then 1 else w (outdegree v)) =
        ∏ i : Fin t.degrees.length, if i.val = 0 then 1 else w t.degrees[i] := by
    let e := (finCongr t.length_degrees).trans t.dfsEquiv
    rw [← Equiv.prod_comp e]
    apply Finset.prod_congr rfl
    intro i _
    have hi : (e i).1 = [] ↔ i.val = 0 := by
      constructor
      · intro h
        have h0 := t.dfsEquiv_zero_val
        have he : e i = t.dfsEquiv ⟨0, t.size_pos⟩ := Subtype.ext (h.trans h0.symm)
        have hfin : finCongr t.length_degrees i = ⟨0, t.size_pos⟩ :=
          t.dfsEquiv.injective he
        exact congrArg Fin.val hfin
      · intro h
        have he : finCongr t.length_degrees i = ⟨0, t.size_pos⟩ := Fin.ext h
        change (t.dfsEquiv (finCongr t.length_degrees i)).1 = []
        rw [he, t.dfsEquiv_zero_val]
    have hd : outdegree (e i) = t.degrees[i] :=
      (outdegree_eq_childCount t (e i)).trans
        (BGW.Looptrees.childCount_dfsEquiv t (finCongr t.length_degrees i))
    simp only [hi, hd]
  rw [prod_tail_eq_prod_index, ← hroot, rootErasedMobileThetaProduct,
    ENNReal.ofNNReal_finsetProd, Finset.prod_filter]
  calc
    _ = ∏ v ∈ (Finset.univ : Finset t.Vertex).filter (fun v => 0 < outdegree v),
        if v.1 ≠ [] then (mobileTheta q (outdegree v) : ℝ≥0∞) else 1 := by
      exact (Finset.prod_subtype _ (fun v => by simp)
        (fun v : t.Vertex => if v.1 ≠ [] then (mobileTheta q (outdegree v) : ℝ≥0∞) else 1)).symm
    _ = _ := by
      rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro v _
      by_cases hv : 0 < outdegree v
      · by_cases hr : v.1 = [] <;> simp [hv, hr, hw]
      · have hz : outdegree v = 0 := Nat.eq_zero_of_not_pos hv
        simp [hz, w, leafMarkedWeight]

private theorem prod_leafMarkedWeight (q : ℕ → ℝ≥0) (u : ℝ≥0∞) (ds : List ℕ) :
    (ds.map (leafMarkedWeight q u)).prod =
      (ds.map (leafMarkedWeight q 1)).prod * u ^ ds.count 0 := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    cases d with
    | zero =>
      simp only [List.map_cons, List.prod_cons, leafMarkedWeight, List.count_cons_self,
        ih, one_mul, pow_succ]
      ac_rfl
    | succ d =>
      simp only [List.map_cons, List.prod_cons, ih, List.count_cons, beq_iff_eq,
        Nat.succ_ne_zero, ↓reduceIte, add_zero, leafMarkedWeight, mul_assoc]

private def markedChildren (q : ℕ → ℝ≥0) (u : ℝ≥0∞) (t : PlaneTree) : ℝ≥0∞ :=
  (t.children.map (PlaneTree.weight (leafMarkedWeight q u))).prod

private theorem markedChildren_eq (q : ℕ → ℝ≥0) (u : ℝ≥0∞)
    {n K : ℕ} (s : MobileShapeCell n K) (h : 0 < s.1.rootDegree) :
    markedChildren q u s.1 = (rootErasedMobileThetaProduct q s : ℝ≥0∞) * u ^ K := by
  have hd : s.1.degrees = s.1.rootDegree :: (s.1.children.map PlaneTree.degrees).flatten := by
    conv_lhs => rw [← PlaneTree.node_children s.1, PlaneTree.degrees_node]
    rfl
  have hcount : s.1.degrees.tail.count 0 = K := by
    have hc := s.2.2
    rw [PlaneTree.degreeCount, hd] at hc
    rw [hd, List.tail_cons]
    simpa [List.count_cons, Nat.ne_of_gt h] using hc
  rw [rootErased_eq_prod_tail]
  have hexp : u ^ K = u ^ s.1.degrees.tail.count 0 := congrArg (fun j : ℕ => u ^ j) hcount.symm
  rw [hexp, ← prod_leafMarkedWeight, hd]
  simp only [markedChildren, List.tail_cons, List.map_flatten, List.prod_flatten, List.map_map,
    Function.comp_def]
  rfl

private theorem tsum_markedChildren (q : ℕ → ℝ≥0) {k : ℕ} (hk : 0 < k) (u : ℝ≥0∞) :
    (∑' m : ℕ, ∑' K : ℕ, ∑' s : MobileShapeCell (m + 2) K,
      if s.1.rootDegree = k then markedChildren q u s.1 else 0) = leafMarkedPartition q u ^ k := by
  classical
  let e : (Σ m : ℕ, Σ K : ℕ, MobileShapeCell (m + 2) K) ≃ {t : PlaneTree // 2 ≤ t.size} :=
    { toFun := fun ⟨m, _, s⟩ => ⟨s.1, by have := s.2.1; omega⟩
      invFun := fun t => ⟨t.1.size - 2, t.1.degreeCount 0, t.1, by have := t.2; omega, rfl⟩
      left_inv := by
        rintro ⟨m, K, t, ht, hK⟩
        have hm : t.size - 2 = m := by omega
        subst m K
        rfl
      right_inv := fun _ => rfl }
  let v : PlaneTree → ℝ≥0∞ := fun t => if t.rootDegree = k then markedChildren q u t else 0
  have he : (∑' s : Σ m : ℕ, Σ K : ℕ, MobileShapeCell (m + 2) K, v (e s).1) =
      ∑' m : ℕ, ∑' K : ℕ, ∑' s : MobileShapeCell (m + 2) K, v s.1 := by
    rw [ENNReal.tsum_sigma']
    exact tsum_congr fun m => ENNReal.tsum_sigma' _
  change (∑' m : ℕ, ∑' K : ℕ, ∑' s : MobileShapeCell (m + 2) K, v s.1) = _
  rw [← he]
  rw [e.tsum_eq (fun t => v t.1)]
  refine (tsum_subtype {t : PlaneTree | 2 ≤ t.size} v).trans ?_
  have hvanish : ( {t : PlaneTree | 2 ≤ t.size} : Set PlaneTree).indicator v = v := by
    funext t
    by_cases ht : 2 ≤ t.size
    · exact Set.indicator_of_mem (s := {t : PlaneTree | 2 ≤ t.size}) ht v
    · rw [Set.indicator_of_notMem (s := {t : PlaneTree | 2 ≤ t.size}) ht]
      unfold v
      symm
      apply ite_eq_right
      intro hd
      cases t with
      | node ts =>
        cases ts with
        | nil => exact hk.ne' hd.symm
        | cons a as =>
          have ha := a.size_pos
          simp [PlaneTree.size_node] at ht
          omega
  rw [hvanish]
  let w : ℕ → ℝ≥0∞ := fun j => if j = k then 1 else 0
  have hv : v = fun t => w t.children.length * markedChildren q u t := by
    funext t
    cases t with
    | node ts => by_cases h : ts.length = k <;> simp [v, w, PlaneTree.rootDegree, h]
  rw [hv]
  unfold markedChildren
  rw [tsum_root_product w (PlaneTree.weight (leafMarkedWeight q u)), tsum_eq_single k]
  · simp [w, leafMarkedPartition, treePartition]
  · intro j hj
    simp [w, hj]

/-- Integrating the leaf marker over the unit interval yields the pointing factor. -/
theorem lintegral_marker_pow (K : ℕ) :
    (∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal u ^ K) = (K + 1 : ℝ≥0∞)⁻¹ := by
  have hc : Continuous (fun u : ℝ => u ^ K) := continuous_id.pow _
  have hi := (hc.intervalIntegrable (μ := volume) 0 1).1
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun u : ℝ => u ^ K :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun _ h => pow_nonneg h.1.le _)
  have he := ofReal_integral_eq_lintegral_ofReal hi hn
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_pow] at he
  simp only [one_pow, zero_pow (Nat.succ_ne_zero K), sub_zero] at he
  calc
    _ = ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (u ^ K) := by
      apply lintegral_congr_ae
      apply (ae_restrict_iff' measurableSet_Ioc).mpr
      exact Filter.Eventually.of_forall fun u hu => (ENNReal.ofReal_pow hu.1.le _).symm
    _ = _ := by
      rw [← he, one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
      rw [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one]
      simp

/-- M15, Equation (14). The coefficient is the central binomial factor times the integral of
the corresponding power of the leaf-marked partition. -/
theorem perimeterCoefficient_eq_lintegral (q : ℕ → ℝ≥0) (k : ℕ) :
    perimeterCoefficient q k = (Nat.choose (2 * k) k : ℝ≥0∞) *
      ∫⁻ u in Ioc (0 : ℝ) 1, leafMarkedPartition q (ENNReal.ofReal u) ^ k := by
  classical
  obtain rfl | hk := Nat.eq_zero_or_pos k
  · simp [perimeterCoefficient_zero, Real.volume_Ioc]
  rw [perimeterCoefficient_eq_tsum_shapes q hk]
  let f (m K : ℕ) (s : MobileShapeCell (m + 2) K) (u : ℝ) : ℝ≥0∞ :=
    if s.1.rootDegree = k then markedChildren q (ENNReal.ofReal u) s.1 else 0
  have hf (m K : ℕ) (s : MobileShapeCell (m + 2) K) : Measurable (f m K s) := by
    by_cases hs : s.1.rootDegree = k
    · simp only [f, hs, ite_true, markedChildren_eq q _ s (hs.symm ▸ hk)]
      exact measurable_const.mul (ENNReal.measurable_ofReal.pow_const _)
    · simp [f, hs]
  have hi (m K : ℕ) (s : MobileShapeCell (m + 2) K) :
      (∫⁻ u in Ioc (0 : ℝ) 1, f m K s u) =
        (K + 1 : ℝ≥0∞)⁻¹ * (if s.1.rootDegree = k then
          (rootErasedMobileThetaProduct q s : ℝ≥0∞) else 0) := by
    by_cases hs : s.1.rootDegree = k
    · simp only [f, hs, ite_true, markedChildren_eq q _ s (hs.symm ▸ hk)]
      rw [lintegral_const_mul _ (ENNReal.measurable_ofReal.pow_const _), lintegral_marker_pow, mul_comm]
    · simp [f, hs]
  have he (u : ℝ) : leafMarkedPartition q (ENNReal.ofReal u) ^ k =
      ∑' m : ℕ, ∑' K : ℕ, ∑' s : MobileShapeCell (m + 2) K, f m K s u :=
    (tsum_markedChildren q hk _).symm
  simp_rw [he]
  rw [lintegral_tsum (fun m => (Measurable.tsum fun K => Measurable.tsum (hf m K)).aemeasurable)]
  simp_rw [lintegral_tsum (fun K => (Measurable.tsum (hf _ K)).aemeasurable),
    lintegral_tsum (fun s => (hf _ _ s).aemeasurable), hi, ENNReal.tsum_mul_left,
    div_eq_mul_inv, mul_assoc]
  simp_rw [← ENNReal.tsum_mul_left]

end PlanarMapBoundaryLooptrees.Maps.Coefficients
