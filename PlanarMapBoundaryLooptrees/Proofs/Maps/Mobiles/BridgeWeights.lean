module

public import BGW.RandomMaps.LabelledMobile
public import BGW.RandomMaps.ScoopLawAuxBase
import all BGW.RandomMaps.LabelledMobile
import all BGW.RandomMaps.LabelledMobileAuxForward
import all BGW.RandomMaps.LabelledMobileAuxBridgeLaw
import all BGW.RandomMaps.ScoopAuxSplitBase

/-! # Root-erased BDG/JS weights -/

@[expose] public section

noncomputable section

namespace PlanarMapBoundaryLooptrees.Maps.Mobiles

open BGW BGW.RandomMaps
open BGW.PlaneTree
open scoped BigOperators NNReal Classical MobileShapeCell BridgeChoices LabelledMobileCell

/-- **M12.** For the sign selecting the exterior face, the filling weight is the product of the
offspring weights at internal vertices other than the root. The proof re-indexes the erased face
product directly, so it requires no nonvanishing assumption on the root weight. -/
theorem fillingWeight_bdgjsMap_true {n K : ℕ} (hn : 2 ≤ n) (q : ℕ → ℝ≥0)
    (T : LabelledMobileCell n K)
    (hk : 0 < outdegree (⟨[], isVertex_nil T.1.tree⟩ : T.1.tree.Vertex)) :
    fillingWeight q ⟨n - 1, forgetPoint (bdgjsMap hn T true).1 |>.toBoundaryMap⟩ =
      ∏ u ∈ Finset.univ.erase
        (⟨⟨[], isVertex_nil T.1.tree⟩, hk⟩ : InternalVertex T.1.tree), q (outdegree u.1) := by
  classical
  let t := T.1.tree
  let r : InternalVertex t := ⟨⟨[], isVertex_nil t⟩, hk⟩
  let R := bdgjsRawMap hn T true
  obtain ⟨e, f, v, hf, hdeg, hlabel, hinc, hcorner, hroot⟩ :=
    bdgjs_geometry hn T true R rfl
  have hj : t.dfsEquiv.symm r.1 = ⟨0, t.size_pos⟩ := by
    apply t.dfsEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    exact (dfsEquiv_zero_val t).symm
  have hts : t.size = n := T.2.1
  have hfr : f r = R.forgetPoint.toBoundary.externalFace := by
    let j := t.dfsEquiv.symm r.1
    have hmod : j.val % (n - 1) < n - 1 := Nat.mod_lt _ (by omega)
    let i : Fin (n - 1) := ⟨j.val % (n - 1), hmod⟩
    have hfi : f r = orbit (facePerm R.rotation)
        (R.rotation.edge (bdgjsSourceDart R i)) := by
      simpa only [i, j] using hf r
    rw [hfi]
    have hi : i = ⟨0, by omega⟩ := by
      apply Fin.ext
      change j.val % (n - 1) = 0
      rw [show j.val = 0 from congrArg Fin.val hj]
      simp
    rw [hi]
    have hr : R.rootDart = bdgjsSourceDart R ⟨0, by omega⟩ := by
      simpa using (hroot (by omega)).1
    rw [RawBoundaryMap.externalFace]
    change orbit (facePerm R.rotation) (R.rotation.edge (bdgjsSourceDart R ⟨0, by omega⟩)) =
      orbit (facePerm R.rotation) (R.rotation.edge R.rootDart)
    rw [hr]
  change fillingWeight q ⟨n - 1, BoundaryMap.ofRaw R.forgetPoint.toBoundary⟩ =
    ∏ u ∈ Finset.univ.erase r, q (outdegree u.1)
  rw [fillingWeight_ofRaw, rawFillingWeight, ← hfr]
  change (∏ g ∈ (Finset.univ : Finset (OrbitClass (facePerm R.rotation))).erase (f r),
    if Even (R.forgetPoint.toBoundary.rotation.faceDegree g) then
      q (R.forgetPoint.toBoundary.rotation.faceDegree g / 2) else 0) = _
  symm
  apply Finset.prod_bij (fun u _ => f u)
  · intro u hu
    rw [Finset.mem_erase] at hu ⊢
    refine ⟨?_, Finset.mem_univ _⟩
    intro heq
    apply hu.1
    apply f.injective
    exact heq
  · intro u hu v hv huv
    exact f.injective huv
  · intro g hg
    obtain ⟨u, rfl⟩ := f.surjective g
    refine ⟨u, ?_, rfl⟩
    rw [Finset.mem_erase] at hg ⊢
    refine ⟨?_, Finset.mem_univ _⟩
    intro hur
    apply hg.1
    exact congrArg f hur
  · intro u hu
    change q (outdegree u.1) = if Even (faceDegree (f u)) then
      q (faceDegree (f u) / 2) else 0
    rw [hdeg]
    have he : Even (2 * outdegree u.1) := ⟨outdegree u.1, two_mul _⟩
    rw [ite_eq_left he]
    simp


/-- **M11, perimeter.** With the `true` root sign, the exterior perimeter is twice the mobile
root outdegree. -/
theorem perimeter_bdgjsMap_true {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K)
    (hk : 0 < outdegree (⟨[], isVertex_nil T.1.tree⟩ : T.1.tree.Vertex)) :
    (forgetPoint (bdgjsMap hn T true).1 |>.toBoundaryMap).perimeter =
      2 * outdegree (⟨[], isVertex_nil T.1.tree⟩ : T.1.tree.Vertex) := by
  classical
  let t := T.1.tree
  let r : InternalVertex t := ⟨⟨[], isVertex_nil t⟩, hk⟩
  let R := bdgjsRawMap hn T true
  obtain ⟨e, f, v, hf, hdeg, hlabel, hinc, hcorner, hroot⟩ :=
    bdgjs_geometry hn T true R rfl
  have hj : t.dfsEquiv.symm r.1 = ⟨0, t.size_pos⟩ := by
    apply t.dfsEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    exact (dfsEquiv_zero_val t).symm
  have hts : t.size = n := T.2.1
  have hfr : f r = R.forgetPoint.toBoundary.externalFace := by
    let j := t.dfsEquiv.symm r.1
    have hmod : j.val % (n - 1) < n - 1 := Nat.mod_lt _ (by omega)
    let i : Fin (n - 1) := ⟨j.val % (n - 1), hmod⟩
    have hfi : f r = orbit (facePerm R.rotation)
        (R.rotation.edge (bdgjsSourceDart R i)) := by
      simpa only [i, j] using hf r
    rw [hfi]
    have hi : i = ⟨0, by omega⟩ := by
      apply Fin.ext
      change j.val % (n - 1) = 0
      rw [show j.val = 0 from congrArg Fin.val hj]
      simp
    rw [hi]
    have hr : R.rootDart = bdgjsSourceDart R ⟨0, by omega⟩ := by
      simpa using (hroot (by omega)).1
    rw [RawBoundaryMap.externalFace]
    change orbit (facePerm R.rotation) (R.rotation.edge (bdgjsSourceDart R ⟨0, by omega⟩)) =
      orbit (facePerm R.rotation) (R.rotation.edge R.rootDart)
    rw [hr]
  change (BoundaryMap.ofRaw R.forgetPoint.toBoundary).perimeter = 2 * outdegree r.1
  rw [BoundaryMap.perimeter_ofRaw, R.forgetPoint.toBoundary.perimeter_eq_faceDegree, ← hfr]
  change faceDegree (f r) = 2 * outdegree r.1
  exact hdeg r

/-- **M13.** Fix a shape with positive root degree and sum the filling weights of all its decorated
mobiles with the descending (`true`) root sign. The sum is the root bridge count times the
root-erased product of `mobileTheta`. -/
theorem sum_fillingWeight_bdgjsShapeBridgeSign_true {n K : ℕ} (hn : 2 ≤ n)
    (q : ℕ → ℝ≥0) (s : MobileShapeCell n K)
    (hk : 0 < outdegree (⟨[], isVertex_nil s.1⟩ : s.1.Vertex)) :
    (∑ x : OrientedLabelledMobileCell n K,
        if x.1.1.tree = s.1 ∧ x.2 = true then fillingWeight q ⟨n - 1,
          forgetPoint (bdgjsMap hn x.1 x.2).1 |>.toBoundaryMap⟩ else 0) =
      Nat.choose (2 * outdegree (⟨[], isVertex_nil s.1⟩ : s.1.Vertex) - 1)
        (outdegree (⟨[], isVertex_nil s.1⟩ : s.1.Vertex) - 1) *
      ∏ u ∈ Finset.univ.erase
        (⟨⟨[], isVertex_nil s.1⟩, hk⟩ : InternalVertex s.1), mobileTheta q (outdegree u.1) := by
  classical
  let r : InternalVertex s.1 := ⟨⟨[], isVertex_nil s.1⟩, hk⟩
  let Q : ℝ≥0 := ∏ u ∈ Finset.univ.erase r, q (outdegree u.1)
  have hw (b : BridgeChoices s.1) :
      fillingWeight q ⟨n - 1,
          forgetPoint (bdgjsMap hn (bdgjsShapeBridgeSign ⟨s, b, true⟩).1 true).1 |>.toBoundaryMap⟩ =
        Q := by
    exact fillingWeight_bdgjsMap_true hn q (bdgjsShapeBridgeSign ⟨s, b, true⟩).1 hk
  have happ (x : ShapeBridgeSignCell n K) : bridgeSignEquiv n K x = bdgjsShapeBridgeSign x := rfl
  have htree (a : MobileShapeCell n K) (b : BridgeChoices a.1) (ε : Bool) :
      (bdgjsShapeBridgeSign ⟨a, b, ε⟩).1.1.tree = a.1 := rfl
  have hsign (a : MobileShapeCell n K) (b : BridgeChoices a.1) (ε : Bool) :
      (bdgjsShapeBridgeSign ⟨a, b, ε⟩).2 = ε := rfl
  rw [← Equiv.sum_comp (bridgeSignEquiv n K)]
  simp_rw [happ, Fintype.sum_sigma, Fintype.sum_prod_type]
  simp_rw [htree, hsign]
  simp
  have hshape (x : MobileShapeCell n K) : x.1 = s.1 ↔ x = s :=
    ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  simp_rw [hshape]
  simp
  simp_rw [hw]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have htheta (u : InternalVertex s.1) :
      mobileTheta q (outdegree u.1) =
        (Nat.card (LabelBridge (outdegree u.1)) : ℝ≥0) * q (outdegree u.1) := by
    cases hd : outdegree u.1 with
    | zero => exact (u.2.ne hd.symm).elim
    | succ k =>
        rw [card_labelBridge (Nat.succ_pos k)]
        simp [mobileTheta, mul_comm]
  change (Fintype.card (BridgeChoices s.1) : ℝ≥0) * Q = _
  rw [← Nat.card_eq_fintype_card]
  rw [Nat.card_pi, Nat.cast_prod]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun u : InternalVertex s.1 => (Nat.card (LabelBridge (outdegree u.1)) : ℝ≥0))
    (Finset.mem_univ r)]
  simp_rw [htheta]
  rw [Finset.prod_mul_distrib, card_labelBridge hk]
  unfold Q
  ac_rfl

end PlanarMapBoundaryLooptrees.Maps.Mobiles
