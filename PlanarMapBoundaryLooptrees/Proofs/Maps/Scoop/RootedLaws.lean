module

public import PlanarMapBoundaryLooptrees.Proofs.Maps.Scoop.ContractedLaws
import all BGW.RandomMaps.ScoopLawAuxCell
import all BGW.RandomMaps.ScoopLawAuxPartition
import Mathlib.Data.List.Rotate

/-! Exact and tail laws on rooted plane trees, including the root-child rotation. -/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps BGW.PlaneTree BGW.LocallyFinite BGW.StableTrees
open BGW.Multitype.TwoType BGW.Looptrees MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal PlanarMapBoundaryLooptrees

attribute [local instance] _root_.planeTreeMeasurableSpace

namespace PlanarMapBoundaryLooptrees.Maps.Scoop

open Coefficients

variable {q : ℕ → ℝ≥0}

private theorem rotate_add_sub_length (ts : List PlaneTree) :
    ts.rotate (1 + (ts.length - 1)) = ts := by
  cases ts with
  | nil => simp
  | cons t ts =>
    have h : 1 + ((t :: ts).length - 1) = (t :: ts).length := by simp [Nat.add_comm]
    rw [h, List.rotate_length]

private def rotateRootEquiv : PlaneTree ≃ PlaneTree where
  toFun := rotateRootChildren
  invFun t := PlaneTree.node (t.children.rotate (t.children.length - 1))
  left_inv t := by
    simp only [rotateRootChildren, children_node, List.length_rotate, List.rotate_rotate,
      rotate_add_sub_length, node_children]
  right_inv t := by
    simp only [rotateRootChildren, children_node, List.rotate_rotate]
    rw [Nat.add_comm, rotate_add_sub_length, node_children]

private theorem size_rotateRootChildren (t : PlaneTree) :
    (rotateRootChildren t).size = t.size := by
  have hp := ((t.children.rotate_perm 1).map PlaneTree.size).sum_eq
  unfold rotateRootChildren
  conv_rhs => rw [← node_children t, size_node]
  rw [size_node, hp]

private theorem weight_rotateRootChildren (w : ℕ → ℝ≥0∞) (t : PlaneTree) :
    (rotateRootChildren t).weight w = t.weight w := by
  have hp := ((t.children.rotate_perm 1).map (PlaneTree.weight w)).prod_eq
  unfold rotateRootChildren
  conv_rhs => rw [← node_children t, weight_node]
  rw [weight_node, List.length_rotate, hp]

private theorem decoded_exact_map_rotate (ν : PMF ℕ) (n : ℕ) :
    (Measure.map finiteTreeOrLeaf ((bienaymeLaw ν.toMeasure).restrict (sizeEvent n))).map
      rotateRootChildren =
      Measure.map finiteTreeOrLeaf ((bienaymeLaw ν.toMeasure).restrict (sizeEvent n)) := by
  apply Measure.ext_of_singleton
  intro t
  obtain ⟨s, rfl⟩ := rotateRootEquiv.surjective t
  rw [Measure.map_apply measurable_from_top (measurableSet_singleton (rotateRootEquiv s))]
  have hs : rotateRootChildren ⁻¹' {rotateRootEquiv s} = {s} := by
    ext x
    exact ⟨fun h => Set.mem_singleton_iff.mpr (rotateRootEquiv.injective h),
      fun h => congrArg rotateRootEquiv (Set.mem_singleton_iff.mp h)⟩
  rw [hs, decoded_bienayme_exact_atom, decoded_bienayme_exact_atom]
  change (if s.size = n then s.weight (fun d => ν d) else 0) =
    if (rotateRootChildren s).size = n then (rotateRootChildren s).weight (fun d => ν d) else 0
  rw [size_rotateRootChildren, weight_rotateRootChildren]

private theorem unrotated_raw_exact_restrict_eq (hq : IsAdmissible q) (k : ℕ) :
    Measure.map BGW.RandomMaps.scoopPlaneTree
      ((ric17FreePerimeterMeasure q (rq q)).restrict (perimeterEvent k)) =
      (freePartition q) • Measure.map finiteTreeOrLeaf
        ((bienaymeLaw (reducedOffspring hq).toMeasure).restrict (sizeEvent (2 * k + 1))) := by
  let R := ric17Identification hq
  let μ := ric17FreePerimeterMeasure q (rq q)
  have hA : (freePartition q) = (R.a : ℝ≥0∞)⁻¹ := freePartition_eq_inv hq
  apply Measure.ext_of_singleton
  intro t
  rw [Measure.smul_apply, smul_eq_mul, decoded_bienayme_exact_atom]
  obtain rfl | hk := Nat.eq_zero_or_pos k
  · rw [perimeterEvent_zero, Measure.restrict_singleton, free_measure_none, one_smul,
      Measure.map_dirac' (measurable_from_top : Measurable BGW.RandomMaps.scoopPlaneTree)]
    change Measure.dirac PlaneTree.leaf {t} =
      freePartition q * (if t.size = 2 * 0 + 1 then t.weight (reducedOffspring hq) else 0)
    change Measure.dirac PlaneTree.leaf {t} =
      freePartition q * (if t.size = 1 then t.weight (reducedOffspring hq) else 0)
    by_cases ht : t = PlaneTree.leaf
    · subst t
      simp only [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_mem,
        Set.mem_singleton, Pi.one_apply, PlaneTree.size_leaf, PlaneTree.weight_leaf,
        reducedOffspring_zero]
      exact (ENNReal.mul_inv_cancel (freePerimeter_admissibility hq).partition_pos.ne'
        (freePerimeter_admissibility hq).partition_ne_top).symm
    · rw [ite_eq_right (fun hs => ht ((planeTree_size_eq_one_iff t).mp hs)), mul_zero, Measure.dirac_apply' _ (measurableSet_singleton _)]
      exact Set.indicator_of_notMem (fun h => ht (Set.mem_singleton_iff.mp h).symm) _
  · by_cases ht : t.size = 2 * k + 1
    · rw [ite_eq_left ht]
      have he := map_exact_fibre_atom μ (ric17FreePerimeterWeight q (rq q))
        (fun S => ScoopLaw.ric17FreePerimeterMeasure_apply_tsum _ _ S (by trivial))
        q hk ((rq q : ℝ≥0∞) ^ k) (fun M hM => by
          have hp := (some_mem_perimeterEvent k M).mp hM
          simp [ric17FreePerimeterWeight, hp, ScoopLaw.fillingWeight_eq_scoopEquiv_weight])
        t ht
      rw [he, scoopedTreeWeight_eq q R]
      simp only [size_jsExpandEven, ht, Nat.add_sub_cancel, jsCollapseEven_jsExpandEven]
      have hρ : (rq q : ℝ≥0∞) ^ k * (R.ρ : ℝ≥0∞)⁻¹ ^ (2 * k) = 1 := by
        have hR : rq q = R.ρ ^ 2 := (scoopTilt_sq q).symm
        rw [hR, ENNReal.coe_pow, ← pow_mul, ← ENNReal.inv_pow,
          ENNReal.mul_inv_cancel
            (pow_ne_zero _ (ENNReal.coe_ne_zero.mpr R.ρ_pos.ne'))
            (ENNReal.pow_ne_top ENNReal.coe_ne_top)]
      rw [hA]
      calc
        _ = (R.a : ℝ≥0∞)⁻¹ * ((rq q : ℝ≥0∞) ^ k * (R.ρ : ℝ≥0∞)⁻¹ ^ (2 * k)) *
            t.weight (R.ν) := by ac_rfl
        _ = _ := by rw [hρ, mul_one]; rfl
    · rw [ite_eq_right ht, mul_zero,
        Measure.map_apply measurable_from_top (measurableSet_singleton t),
        Measure.restrict_apply (by trivial)]
      have hEmpty : BGW.RandomMaps.scoopPlaneTree ⁻¹' {t} ∩ perimeterEvent k = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro M ⟨hM, hkM⟩
        change BGW.RandomMaps.scoopPlaneTree M = t at hM
        exact ht (hM ▸ (scoopPlaneTree_size_iff M k).mpr hkM)
      rw [hEmpty, measure_empty]

private theorem raw_exact_restrict_eq (hq : IsAdmissible q) (k : ℕ) :
    Measure.map PlanarMapBoundaryLooptrees.scoopPlaneTree
      ((ric17FreePerimeterMeasure q (rq q)).restrict (perimeterEvent k)) =
      (freePartition q) • Measure.map finiteTreeOrLeaf
        ((bienaymeLaw (reducedOffspring hq).toMeasure).restrict (sizeEvent (2 * k + 1))) := by
  have he : PlanarMapBoundaryLooptrees.scoopPlaneTree =
      rotateRootChildren ∘ BGW.RandomMaps.scoopPlaneTree := by
    funext M
    cases M <;> rfl
  rw [he, ← Measure.map_map measurable_from_top measurable_from_top,
    unrotated_raw_exact_restrict_eq hq, Measure.map_smul _ measurable_from_top.aemeasurable,
    decoded_exact_map_rotate]

/-- At each exact perimeter, the rooted scoop has the reduced BGW plane-tree law conditioned
on the corresponding odd size. -/
theorem exactPerimeterLaw_map_scoopPlaneTree (hq : IsAdmissible q) (k : ℕ) :
    (exactPerimeterLaw q k).map PlanarMapBoundaryLooptrees.scoopPlaneTree =
      treeExactLaw (reducedOffspring hq) (2 * k + 1) := by
  rw [exactPerimeterLaw_eq_cond_freePerimeterMeasure q (rq_pos hq)]
  apply map_cond_of_restrict_eq _ _ _ _ (freePartition q) measurable_from_top
    measurable_finiteTreeOrLeaf (raw_exact_restrict_eq hq k)
    (freePerimeterMeasure_perimeterEvent_pos hq k).ne'
  rw [freePerimeterMeasure_perimeterEvent]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) (perimeterCoefficient_ne_top hq k)

/-- On each free-perimeter tail cell, the rooted scoop has the reduced BGW plane-tree law
conditioned on the corresponding size tail. -/
theorem atLeastPerimeterLaw_map_scoopPlaneTree (hq : IsAdmissible q) (k : ℕ) :
    (atLeastPerimeterLaw q k).map PlanarMapBoundaryLooptrees.scoopPlaneTree =
      treeAtLeastLaw (reducedOffspring hq) (2 * k + 1) := by
  have he := map_tail_restrict_eq (free_measure_ae_even q (rq q)) (ric17Identification hq) k
    (freePartition q) (f := PlanarMapBoundaryLooptrees.scoopPlaneTree) measurable_from_top
    measurable_finiteTreeOrLeaf (fun j _ => raw_exact_restrict_eq hq j)
  apply map_cond_of_restrict_eq _ _ _ _ (freePartition q)
    measurable_from_top measurable_finiteTreeOrLeaf he
    (freePerimeterMeasure_atLeastPerimeterEvent_pos hq k).ne'
  exact freePerimeterMeasure_ne_top hq _

end PlanarMapBoundaryLooptrees.Maps.Scoop
