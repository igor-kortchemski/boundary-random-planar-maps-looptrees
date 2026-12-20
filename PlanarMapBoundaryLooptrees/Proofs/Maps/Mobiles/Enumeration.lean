module

public import PlanarMapBoundaryLooptrees.Proofs.Maps.Mobiles.Pointing
public import PlanarMapBoundaryLooptrees.Proofs.Maps.Mobiles.Reroot
public import PlanarMapBoundaryLooptrees.Proofs.Maps.Mobiles.BridgeWeights
import all BGW.RandomMaps.LabelledMobile
import all BGW.RandomMaps.LabelledMobileAuxForward

/-! # Fixed-edge and fixed-leaf mobile enumeration -/

@[expose] public section

noncomputable section

namespace PlanarMapBoundaryLooptrees.Maps.Mobiles

open BGW BGW.RandomMaps
open BGW.PlaneTree
open scoped BigOperators NNReal Classical
open scoped OrientedPointedMapCell OrientedRootedMapCell LabelledMobileCell MobileShapeCell

/-- Filling weight restricted to a prescribed half-perimeter. -/
def filteredFillingWeight {m : ℕ} (q : ℕ → ℝ≥0) (M : BoundaryMap m) (k : ℕ) : ℝ≥0 :=
  if M.perimeter = 2 * k then fillingWeight q ⟨m, M⟩ else 0

/-- The shape carried by an oriented labelled mobile. -/
def labelledShape {n K : ℕ} (x : OrientedLabelledMobileCell n K) : MobileShapeCell n K :=
  ⟨x.1.1.tree, x.1.2⟩

/-- The product of transformed weights at non-root internal vertices. -/
def rootErasedMobileThetaProduct {n K : ℕ} (q : ℕ → ℝ≥0) (s : MobileShapeCell n K) : ℝ≥0 :=
  ∏ u ∈ Finset.univ.filter (fun u : InternalVertex s.1 => u.1.1 ≠ []),
    mobileTheta q (outdegree u.1)

private lemma outdegree_root (t : PlaneTree) :
    outdegree (⟨[], isVertex_nil t⟩ : t.Vertex) = t.rootDegree := by
  change t.rootDegree = t.rootDegree
  rfl

private lemma planeTree_rootDegree_pos {t : PlaneTree} (ht : 2 ≤ t.size) :
    0 < t.rootDegree := by
  cases t with
  | node ts =>
    cases ts with
    | nil => simp [PlaneTree.size] at ht
    | cons t ts => simp [PlaneTree.rootDegree]

private lemma mobile_rootDegree_pos {n K : ℕ} (hn : 2 ≤ n) (s : MobileShapeCell n K) :
    0 < outdegree (⟨[], isVertex_nil s.1⟩ : s.1.Vertex) := by
  have hsize : 2 ≤ s.1.size := hn.trans_eq s.2.1.symm
  exact planeTree_rootDegree_pos hsize

/-- The BDG/JS sign is exactly the distance-descent predicate used for rerooting. -/
theorem rootIsDescent_eq_bdgjsSign {n K : ℕ} (hn : 2 ≤ n) (P : OrientedPointedMapCell n K) :
    rootIsDescent P.1 = bdgjsSign hn P := by
  rw [← bdgjsMap_bdgjsTree hn P, bdgjsSign_bdgjsMap]
  change rootIsDescent (OrientedRootedPointedBipartiteMap.ofRaw
    (bdgjsRawMap hn (bdgjsTree hn P) (bdgjsSign hn P))) = _
  rw [rootIsDescent_ofRaw]
  exact rawRootSign_forward hn _ _

private lemma fillingWeight_rerootCellEquiv {n K : ℕ} (q : ℕ → ℝ≥0) (k : ℕ)
    (P : OrientedPointedMapCell n K) :
    filteredFillingWeight q (forgetPoint (rerootCellEquiv n K P).1 |>.toBoundaryMap) k =
      filteredFillingWeight q (forgetPoint P.1 |>.toBoundaryMap) k := by
  change filteredFillingWeight q (forgetPoint (rerootNext P.1) |>.toBoundaryMap) k = _
  unfold filteredFillingWeight
  rw [perimeter_rerootNext]
  split_ifs <;> simp [fillingWeight_rerootNext]

private lemma label_filling_eq_of_sign {n K : ℕ} (hn : 2 ≤ n) (q : ℕ → ℝ≥0) (k : ℕ)
    (x : OrientedLabelledMobileCell n K) :
    (if x.2 = true then
      filteredFillingWeight q (forgetPoint (bdgjsMap hn x.1 x.2).1 |>.toBoundaryMap) k else 0) =
      if outdegree (⟨[], isVertex_nil x.1.1.tree⟩ : x.1.1.tree.Vertex) = k ∧ x.2 = true then
        fillingWeight q ⟨n - 1, forgetPoint (bdgjsMap hn x.1 x.2).1 |>.toBoundaryMap⟩ else 0 := by
  cases x.2 with
  | false => simp
  | true =>
      have hk : 0 < outdegree (⟨[], isVertex_nil x.1.1.tree⟩ : x.1.1.tree.Vertex) := by
        have hsize : 2 ≤ x.1.1.tree.size := hn.trans_eq x.1.2.1.symm
        exact planeTree_rootDegree_pos hsize
      simp only [ite_true, and_true]
      unfold filteredFillingWeight
      rw [perimeter_bdgjsMap_true hn x.1 hk]
      split_ifs <;> simp_all

private lemma rootErasedMobileThetaProduct_eq_erase {n K : ℕ} (q : ℕ → ℝ≥0)
    (s : MobileShapeCell n K)
    (hk : 0 < outdegree (⟨[], isVertex_nil s.1⟩ : s.1.Vertex)) :
    rootErasedMobileThetaProduct q s =
      ∏ u ∈ Finset.univ.erase
        (⟨⟨[], isVertex_nil s.1⟩, hk⟩ : InternalVertex s.1), mobileTheta q (outdegree u.1) := by
  classical
  let r : InternalVertex s.1 := ⟨⟨[], isVertex_nil s.1⟩, hk⟩
  unfold rootErasedMobileThetaProduct
  apply Finset.prod_congr
  · ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · intro hu
      exact ⟨fun hur => hu (congrArg (fun v : InternalVertex s.1 => v.1.1) hur), trivial⟩
    · rintro ⟨hu, _⟩
      intro ha
      apply hu
      apply Subtype.ext
      exact Subtype.ext ha
  · intro u hu
    rfl

private lemma shape_fibre_sum {n K : ℕ} (hn : 2 ≤ n) (q : ℕ → ℝ≥0)
    (s : MobileShapeCell n K) :
    (∑ x : OrientedLabelledMobileCell n K,
        if x.1.1.tree = s.1 ∧ x.2 = true then fillingWeight q
          ⟨n - 1, forgetPoint (bdgjsMap hn x.1 x.2).1 |>.toBoundaryMap⟩ else 0) =
      Nat.choose (2 * outdegree (⟨[], isVertex_nil s.1⟩ : s.1.Vertex) - 1)
        (outdegree (⟨[], isVertex_nil s.1⟩ : s.1.Vertex) - 1) *
        rootErasedMobileThetaProduct q s := by
  rw [sum_fillingWeight_bdgjsShapeBridgeSign_true hn q s (mobile_rootDegree_pos hn s),
    rootErasedMobileThetaProduct_eq_erase q s (mobile_rootDegree_pos hn s)]

private lemma sum_fibre_eq {X Y M : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    [AddCommMonoid M] (f : X → Y) (g : X → M) (y : Y) :
    (∑ x : {x // f x = y}, g x.1) = ∑ x : X, if f x = y then g x else 0 := by
  classical
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun a ha => ⟨a, (Finset.mem_filter.mp ha).2⟩)
  · intro a ha
    exact Finset.mem_univ _
  · intro a₁ ha₁ a₂ ha₂ h
    exact Subtype.ext_iff.mp h
  · intro b hb
    refine ⟨b.1, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩
  · intro a ha
    rfl

private lemma descending_pointed_eq_mobile_shape {n K k : ℕ} (hn : 2 ≤ n)
    (q : ℕ → ℝ≥0) (_hk : 1 ≤ k) :
    (∑ P : OrientedPointedMapCell n K,
        if bdgjsSign hn P = true then
          filteredFillingWeight q (forgetPoint P.1 |>.toBoundaryMap) k else 0) =
      ∑ s : MobileShapeCell n K,
        if s.1.rootDegree = k then
          Nat.choose (2 * outdegree (⟨[], isVertex_nil s.1⟩ : s.1.Vertex) - 1)
            (outdegree (⟨[], isVertex_nil s.1⟩ : s.1.Vertex) - 1) *
            rootErasedMobileThetaProduct q s else 0 := by
  classical
  let F : OrientedLabelledMobileCell n K → ℝ≥0 := fun x =>
    if x.1.1.tree.rootDegree = k then
      (if x.2 = true then fillingWeight q
        ⟨n - 1, forgetPoint (bdgjsMap hn x.1 x.2).1 |>.toBoundaryMap⟩ else 0) else 0
  have happ (x : OrientedLabelledMobileCell n K) :
    bdgjs_orientedEquiv hn x = bdgjsMap hn x.1 x.2 := rfl
  calc
    _ = ∑ x : OrientedLabelledMobileCell n K,
        if x.2 = true then
          filteredFillingWeight q (forgetPoint (bdgjsMap hn x.1 x.2).1 |>.toBoundaryMap) k else 0 := by
      rw [← Equiv.sum_comp (bdgjs_orientedEquiv hn)]
      apply Finset.sum_congr rfl
      intro x _
      rw [happ, bdgjsSign_bdgjsMap]
    _ = ∑ x : OrientedLabelledMobileCell n K, F x := by
      apply Finset.sum_congr rfl
      intro x _
      rw [label_filling_eq_of_sign hn q k x, outdegree_root]
      unfold F
      split_ifs <;> simp_all
    _ = ∑ s : MobileShapeCell n K, ∑ x : {x // labelledShape x = s}, F x.1 :=
      (Fintype.sum_fiberwise labelledShape F).symm
    _ = ∑ s : MobileShapeCell n K,
        if s.1.rootDegree = k then
          (∑ x : OrientedLabelledMobileCell n K,
            if x.1.1.tree = s.1 ∧ x.2 = true then fillingWeight q
              ⟨n - 1, forgetPoint (bdgjsMap hn x.1 x.2).1 |>.toBoundaryMap⟩ else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      rw [sum_fibre_eq labelledShape F]
      by_cases hd : s.1.rootDegree = k
      · rw [ite_eq_left hd]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : labelledShape x = s
        · cases hx
          simp only [labelledShape, true_and, ite_true, F]
          split_ifs <;> simp_all [labelledShape]
        · rw [ite_eq_right hx]
          have ht : x.1.1.tree ≠ s.1 := fun h => hx (Subtype.ext h)
          have ht' : ¬(x.1.1.tree = s.1 ∧ x.2 = true) := fun h => ht h.1
          exact (ite_eq_right ht').symm
      · rw [ite_eq_right hd]
        apply Finset.sum_eq_zero
        intro x _
        by_cases hx : labelledShape x = s
        · rw [ite_eq_left hx]
          cases hx
          change F x = 0
          unfold F
          split_ifs <;> simp_all [labelledShape]
        · exact ite_eq_right hx
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      rw [shape_fibre_sum hn q s]

private lemma two_choose_pred {k : ℕ} (hk : 1 ≤ k) :
    2 * (2 * k - 1).choose (k - 1) = (2 * k).choose k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have hN : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
  rw [hN]
  have hs := Nat.choose_symm (n := 2 * j + 1) (k := j + 1) (by omega)
  rw [show 2 * j + 1 - (j + 1) = j by omega] at hs
  rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Nat.choose_succ_succ, Nat.succ_sub_one]
  rw [← hs]
  ring

/-- **M14.** At fixed edge count `n - 1`, unpointed vertex count `K + 1`, and half-perimeter
`k ≥ 1`, the filling-weight sum is the displayed pointing/rerooting renormalization of the
root-erased mobile weights. -/
theorem fixedEdgeLeaf_enumeration {n K : ℕ} (hn : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k)
    (q : ℕ → ℝ≥0) :
    (∑ M : OrientedRootedMapCell n K, filteredFillingWeight q M.1.toBoundaryMap k) =
      ((Nat.choose (2 * k) k : ℝ≥0) / (K + 1)) *
        ∑ s : MobileShapeCell n K, if s.1.rootDegree = k then
          rootErasedMobileThetaProduct q s else 0 := by
  classical
  let W : OrientedRootedBipartiteMap (n - 1) → ℝ≥0 := fun M =>
    filteredFillingWeight q M.toBoundaryMap k
  let D := ∑ P : OrientedPointedMapCell n K,
    if bdgjsSign hn P = true then W (forgetPoint P.1) else 0
  let A := ∑ P : OrientedPointedMapCell n K,
    if bdgjsSign hn P = true then 0 else W (forgetPoint P.1)
  let S := ∑ s : MobileShapeCell n K, if s.1.rootDegree = k then
    Nat.choose (2 * s.1.rootDegree - 1) (s.1.rootDegree - 1) *
      rootErasedMobileThetaProduct q s else 0
  let C := ∑ s : MobileShapeCell n K, if s.1.rootDegree = k then
    rootErasedMobileThetaProduct q s else 0
  have hW (P : OrientedPointedMapCell n K) :
      W (forgetPoint (rerootCellEquiv n K P).1) = W (forgetPoint P.1) :=
    fillingWeight_rerootCellEquiv q k P
  have hsign (P : OrientedPointedMapCell n K) := rootIsDescent_eq_bdgjsSign hn P
  have hD : D = A := by
    have h := sum_descending_eq_ascending_reroot (fun P => W (forgetPoint P.1)) hW
    simpa only [D, A, hsign] using h
  have htotal : D + A = (K + 1) *
      ∑ M : OrientedRootedMapCell n K, filteredFillingWeight q M.1.toBoundaryMap k := by
    unfold D A
    simp_rw [← hsign]
    exact (sum_descending_add_ascending_reroot (fun P => W (forgetPoint P.1))).trans
      (sum_pointing_multiplicity W)
  have htwo : 2 * D = (K + 1) *
      ∑ M : OrientedRootedMapCell n K, filteredFillingWeight q M.1.toBoundaryMap k := by
    calc
      2 * D = D + A := by rw [two_mul, hD]
      _ = _ := htotal
  have hDS : D = S := descending_pointed_eq_mobile_shape hn q hk
  have hSC : S = Nat.choose (2 * k - 1) (k - 1) * C := by
    unfold S C
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hd : s.1.rootDegree = k
    ·       rw [ite_eq_left hd, ite_eq_left hd, hd]
    ·       rw [ite_eq_right hd, ite_eq_right hd, MulZeroClass.mul_zero]
  have hK : (K + 1 : ℝ≥0) ≠ 0 := by positivity
  have hc : (2 * (Nat.choose (2 * k - 1) (k - 1) : ℝ≥0)) =
      (Nat.choose (2 * k) k : ℝ≥0) := by
    exact_mod_cast two_choose_pred hk
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hK).mpr
  rw [hDS, hSC] at htwo
  calc
    (∑ M : OrientedRootedMapCell n K, filteredFillingWeight q M.1.toBoundaryMap k) * (K + 1) =
        2 * ((Nat.choose (2 * k - 1) (k - 1) : ℝ≥0) * C) := by
      rw [mul_comm]
      exact htwo.symm
    _ = (Nat.choose (2 * k) k : ℝ≥0) * C := by
      rw [← mul_assoc, hc]

end PlanarMapBoundaryLooptrees.Maps.Mobiles
