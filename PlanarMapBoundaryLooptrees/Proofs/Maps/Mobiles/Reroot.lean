module

public import BGW.RandomMaps.LabelledMobile
public import BGW.RandomMaps.ScoopLawAuxBase
import all BGW.RandomMaps.LabelledMobile
import all BGW.RandomMaps.LabelledMobileAuxBase
import all BGW.RandomMaps.LabelledMobileAuxReconstruction
import all BGW.RandomMaps.ScoopAuxSplitBase

/-! # Rerooting around the same exterior face -/

@[expose] public section

noncomputable section

namespace PlanarMapBoundaryLooptrees.Maps.Mobiles

open BGW BGW.RandomMaps
open scoped BigOperators NNReal OrientedPointedMapCell

/-- Advance the root around an exterior corner, from `d` to `edge (vertex d)`. -/
def rawRerootNext {m : ℕ} (R : RawOrientedPointedMap m) : RawOrientedPointedMap m where
  rotation := R.rotation
  rootDart := R.rotation.edge (R.rotation.vertex R.rootDart)
  point := R.point

/-- Go to the preceding corner, from `d` to `vertex.symm (edge d)`. -/
def rawRerootPrev {m : ℕ} (R : RawOrientedPointedMap m) : RawOrientedPointedMap m where
  rotation := R.rotation
  rootDart := R.rotation.vertex.symm (R.rotation.edge R.rootDart)
  point := R.point

@[simp] theorem rawRerootNext_rootDart {m : ℕ} (R : RawOrientedPointedMap m) :
    (rawRerootNext R).rootDart = R.rotation.edge (R.rotation.vertex R.rootDart) := rfl

@[simp] theorem rawRerootPrev_rootDart {m : ℕ} (R : RawOrientedPointedMap m) :
    (rawRerootPrev R).rootDart = R.rotation.vertex.symm (R.rotation.edge R.rootDart) := rfl

@[simp] theorem rawRerootNext_prev {m : ℕ} (R : RawOrientedPointedMap m) :
    rawRerootNext (rawRerootPrev R) = R := by
  cases R with
  | mk rotation root point => simp [rawRerootNext, rawRerootPrev, rotation.edge_involutive]

@[simp] theorem rawRerootPrev_next {m : ℕ} (R : RawOrientedPointedMap m) :
    rawRerootPrev (rawRerootNext R) = R := by
  cases R with
  | mk rotation root point => simp [rawRerootNext, rawRerootPrev, rotation.edge_involutive]

/-- Graph distance from a dart's vertex orbit to the distinguished point. -/
def rawDistanceToPoint {m : ℕ} (R : RawOrientedPointedMap m) (d : Fin (2 * m)) : ℤ :=
  ((mapSimpleGraph R.rotation).dist (orbit R.rotation.vertex d) R.point : ℤ)

/-- Whether the distance to the point decreases by one across the root edge. -/
def rawIsDescent {m : ℕ} (R : RawOrientedPointedMap m) : Bool :=
  decide (rawDistanceToPoint R R.rootDart =
    rawDistanceToPoint R (R.rotation.edge R.rootDart) + 1)

lemma rawRerootNext_congr {m : ℕ} {R S : RawOrientedPointedMap m}
    (h : RawOrientedMapIso R S) : RawOrientedMapIso (rawRerootNext R) (rawRerootNext S) := by
  obtain ⟨e, hα, hσ, hr, hp⟩ := h
  refine ⟨e, hα, hσ, ?_, hp⟩
  change e (R.rotation.edge (R.rotation.vertex R.rootDart)) =
    S.rotation.edge (S.rotation.vertex S.rootDart)
  rw [hα, hσ, hr]

lemma rawRerootPrev_congr {m : ℕ} {R S : RawOrientedPointedMap m}
    (h : RawOrientedMapIso R S) : RawOrientedMapIso (rawRerootPrev R) (rawRerootPrev S) := by
  obtain ⟨e, hα, hσ, hr, hp⟩ := h
  have hσ' : ∀ d, e (R.rotation.vertex.symm d) = S.rotation.vertex.symm (e d) := by
    intro d
    apply S.rotation.vertex.injective
    rw [← hσ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine ⟨e, hα, hσ, ?_, hp⟩
  change e (R.rotation.vertex.symm (R.rotation.edge R.rootDart)) =
    S.rotation.vertex.symm (S.rotation.edge S.rootDart)
  rw [hσ', hα, hr]

noncomputable def rerootNext {m : ℕ} :
    OrientedRootedPointedBipartiteMap m → OrientedRootedPointedBipartiteMap m :=
  OrientedRootedPointedBipartiteMap.elim
    (fun R => OrientedRootedPointedBipartiteMap.ofRaw (rawRerootNext R))
    (fun _ _ h => OrientedRootedPointedBipartiteMap.ofRaw_eq_iff.mpr (rawRerootNext_congr h))

noncomputable def rerootPrev {m : ℕ} :
    OrientedRootedPointedBipartiteMap m → OrientedRootedPointedBipartiteMap m :=
  OrientedRootedPointedBipartiteMap.elim
    (fun R => OrientedRootedPointedBipartiteMap.ofRaw (rawRerootPrev R))
    (fun _ _ h => OrientedRootedPointedBipartiteMap.ofRaw_eq_iff.mpr (rawRerootPrev_congr h))

lemma rerootNext_prev {m : ℕ} (M : OrientedRootedPointedBipartiteMap m) :
    rerootNext (rerootPrev M) = M := by
  induction M using Quotient.inductionOn with
  | _ R =>
      apply OrientedRootedPointedBipartiteMap.ofRaw_eq_iff.mpr
      refine ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, ?_, orbitMap_refl _⟩
      exact congrArg RawOrientedPointedMap.rootDart (rawRerootNext_prev R)

lemma rerootPrev_next {m : ℕ} (M : OrientedRootedPointedBipartiteMap m) :
    rerootPrev (rerootNext M) = M := by
  induction M using Quotient.inductionOn with
  | _ R =>
      apply OrientedRootedPointedBipartiteMap.ofRaw_eq_iff.mpr
      refine ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, ?_, orbitMap_refl _⟩
      exact congrArg RawOrientedPointedMap.rootDart (rawRerootPrev_next R)

/-- **M10, quotient equivalence.** Rerooting to the next corner is a bijection, with inverse
rerooting to the preceding corner. -/
def rerootEquiv (m : ℕ) : OrientedRootedPointedBipartiteMap m ≃
    OrientedRootedPointedBipartiteMap m where
  toFun := rerootNext
  invFun := rerootPrev
  left_inv := rerootPrev_next
  right_inv := rerootNext_prev

lemma orientedVertexCount_rerootNext {m : ℕ}
    (M : OrientedRootedPointedBipartiteMap m) :
    orientedVertexCount (rerootNext M) = orientedVertexCount M := by
  induction M using Quotient.inductionOn with
  | _ R => rfl

/-- **M10, pointed-cell equivalence.** Rerooting preserves the size-and-vertex cell. -/
def rerootCellEquiv (n K : ℕ) : OrientedPointedMapCell n K ≃ OrientedPointedMapCell n K :=
  Equiv.subtypeEquiv (rerootEquiv (n - 1)) (fun P => by
    change orientedVertexCount P = K + 1 ↔
      orientedVertexCount (rerootNext P) = K + 1
    rw [orientedVertexCount_rerootNext P])

/-- The raw root step does not move the right exterior face. -/
private theorem rawRerootNext_externalFace {m : ℕ} (R : RawOrientedPointedMap m) :
    (rawRerootNext R).forgetPoint.toBoundary.externalFace =
      R.forgetPoint.toBoundary.externalFace := by
  change orbit (facePerm R.rotation)
    (R.rotation.edge (R.rotation.edge (R.rotation.vertex R.rootDart))) =
      orbit (facePerm R.rotation) (R.rotation.edge R.rootDart)
  rw [R.rotation.edge_involutive]
  apply Quotient.sound
  have hstep : facePerm R.rotation (R.rotation.edge R.rootDart) =
      R.rotation.vertex R.rootDart := by
    change R.rotation.vertex (R.rotation.edge (R.rotation.edge R.rootDart)) = _
    rw [R.rotation.edge_involutive]
  rw [← hstep]
  exact Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _)

/-- Rerooting preserves the perimeter of the corresponding boundary map. -/
theorem perimeter_rerootNext {m : ℕ} (M : OrientedRootedPointedBipartiteMap m) :
    (forgetPoint (rerootNext M) |>.toBoundaryMap).perimeter =
      (forgetPoint M |>.toBoundaryMap).perimeter := by
  induction M using Quotient.inductionOn with
  | _ R =>
      change (BoundaryMap.ofRaw (rawRerootNext R).forgetPoint.toBoundary).perimeter =
        (BoundaryMap.ofRaw R.forgetPoint.toBoundary).perimeter
      rw [BoundaryMap.perimeter_ofRaw, BoundaryMap.perimeter_ofRaw,
        RawBoundaryMap.perimeter_eq_faceDegree, RawBoundaryMap.perimeter_eq_faceDegree,
        rawRerootNext_externalFace]
      change R.forgetPoint.toBoundary.rotation.faceDegree R.forgetPoint.toBoundary.externalFace = _
      rfl

/-- Rerooting preserves the filling weight of the corresponding boundary map. -/
theorem fillingWeight_rerootNext {m : ℕ} (q : ℕ → ℝ≥0)
    (M : OrientedRootedPointedBipartiteMap m) :
    fillingWeight q ⟨m, forgetPoint (rerootNext M) |>.toBoundaryMap⟩ =
      fillingWeight q ⟨m, forgetPoint M |>.toBoundaryMap⟩ := by
  classical
  induction M using Quotient.inductionOn with
  | _ R =>
      let _ : Fintype (OrbitClass (facePerm R.rotation)) := Fintype.ofFinite _
      change fillingWeight q ⟨m, BoundaryMap.ofRaw (rawRerootNext R).forgetPoint.toBoundary⟩ =
        fillingWeight q ⟨m, BoundaryMap.ofRaw R.forgetPoint.toBoundary⟩
      rw [fillingWeight_ofRaw, fillingWeight_ofRaw]
      rw [rawFillingWeight, rawRerootNext_externalFace]
      rw [rawFillingWeight]
      rfl

noncomputable def rootDistance {m : ℕ} :
    OrientedRootedPointedBipartiteMap m → ℤ :=
  OrientedRootedPointedBipartiteMap.elim (fun R => rawDistanceToPoint R R.rootDart) (by
    intro R S h
    obtain ⟨e, hα, hσ, hr, hp⟩ := h
    exact (rawDistance_congr e hα hσ hp R.rootDart).trans (congrArg _ hr))

noncomputable def rootEdgeDistance {m : ℕ} :
    OrientedRootedPointedBipartiteMap m → ℤ :=
  OrientedRootedPointedBipartiteMap.elim (fun R => rawDistanceToPoint R (R.rotation.edge R.rootDart)) (by
    intro R S h
    obtain ⟨e, hα, hσ, hr, hp⟩ := h
    exact (rawDistance_congr e hα hσ hp (R.rotation.edge R.rootDart)).trans
      (congrArg _ (by rw [hα, hr])))

noncomputable def rootIsDescent {m : ℕ} :
    OrientedRootedPointedBipartiteMap m → Bool :=
  OrientedRootedPointedBipartiteMap.elim (fun R => rawIsDescent R) (by
    intro R S h
    obtain ⟨e, hα, hσ, hr, hp⟩ := h
    exact (isDescent_congr e hα hσ hp R.rootDart).trans (congrArg _ hr))

@[simp] theorem rerootNext_ofRaw {m : ℕ} (R : RawOrientedPointedMap m) :
    rerootNext (OrientedRootedPointedBipartiteMap.ofRaw R) =
      OrientedRootedPointedBipartiteMap.ofRaw (rawRerootNext R) := by
  apply OrientedRootedPointedBipartiteMap.elim_ofRaw

@[simp] theorem rootDistance_ofRaw {m : ℕ} (R : RawOrientedPointedMap m) :
    rootDistance (OrientedRootedPointedBipartiteMap.ofRaw R) =
      rawDistanceToPoint R R.rootDart := by
  apply OrientedRootedPointedBipartiteMap.elim_ofRaw

@[simp] theorem rootEdgeDistance_ofRaw {m : ℕ} (R : RawOrientedPointedMap m) :
    rootEdgeDistance (OrientedRootedPointedBipartiteMap.ofRaw R) =
      rawDistanceToPoint R (R.rotation.edge R.rootDart) := by
  apply OrientedRootedPointedBipartiteMap.elim_ofRaw

@[simp] theorem rootIsDescent_ofRaw {m : ℕ} (R : RawOrientedPointedMap m) :
    rootIsDescent (OrientedRootedPointedBipartiteMap.ofRaw R) = rawIsDescent R := by
  apply OrientedRootedPointedBipartiteMap.elim_ofRaw

private lemma rawDistance_vertex {m : ℕ} (R : RawOrientedPointedMap m) (d : Fin (2 * m)) :
    rawDistanceToPoint R (R.rotation.vertex d) = rawDistanceToPoint R d := by
  change ((mapSimpleGraph R.rotation).dist
    (orbit R.rotation.vertex (R.rotation.vertex d)) R.point : ℤ) = _
  rw [show orbit R.rotation.vertex (R.rotation.vertex d) = orbit R.rotation.vertex d from
    Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _))]
  rfl

private lemma rootDistance_rerootNext {m : ℕ} (M : OrientedRootedPointedBipartiteMap m) :
    rootDistance (rerootNext M) + 1 = rootDistance M ∨
      rootDistance (rerootNext M) = rootDistance M + 1 := by
  induction M using Quotient.inductionOn with
  | _ R =>
      change rawDistanceToPoint R (R.rotation.edge (R.rotation.vertex R.rootDart)) + 1 =
          rawDistanceToPoint R R.rootDart ∨
        rawDistanceToPoint R (R.rotation.edge (R.rotation.vertex R.rootDart)) =
          rawDistanceToPoint R R.rootDart + 1
      have h := mapDistance_step R (R.rotation.vertex R.rootDart)
      change rawDistanceToPoint R (R.rotation.vertex R.rootDart) =
          rawDistanceToPoint R (R.rotation.edge (R.rotation.vertex R.rootDart)) + 1 ∨
        rawDistanceToPoint R (R.rotation.edge (R.rotation.vertex R.rootDart)) =
          rawDistanceToPoint R (R.rotation.vertex R.rootDart) + 1 at h
      rw [rawDistance_vertex] at h
      omega

private lemma rootDistance_eq_or_rootEdgeDistance {m : ℕ}
    (M : OrientedRootedPointedBipartiteMap m) :
    rootDistance M = rootEdgeDistance M + 1 ∨
      rootEdgeDistance M = rootDistance M + 1 := by
  induction M using Quotient.inductionOn with
  | _ R => exact mapDistance_step R R.rootDart

private lemma rootIsDescent_eq {m : ℕ} (M : OrientedRootedPointedBipartiteMap m) :
    rootIsDescent M = decide (rootDistance M = rootEdgeDistance M + 1) := by
  induction M using Quotient.inductionOn with
  | _ R => rfl

private lemma rootEdgeDistance_rerootNext {m : ℕ}
    (M : OrientedRootedPointedBipartiteMap m) :
    rootEdgeDistance (rerootNext M) = rootDistance M := by
  induction M using Quotient.inductionOn with
  | _ R =>
      change rootEdgeDistance (rerootNext (OrientedRootedPointedBipartiteMap.ofRaw R)) =
        rootDistance (OrientedRootedPointedBipartiteMap.ofRaw R)
      rw [rerootNext_ofRaw, rootEdgeDistance_ofRaw, rootDistance_ofRaw]
      change rawDistanceToPoint R
        (R.rotation.edge (R.rotation.edge (R.rotation.vertex R.rootDart))) = rawDistanceToPoint R R.rootDart
      rw [R.rotation.edge_involutive]
      exact rawDistance_vertex R R.rootDart

private lemma rootIsDescent_rerootNext {m : ℕ}
    (M : OrientedRootedPointedBipartiteMap m) :
    rootIsDescent (rerootNext M) =
      decide (rootDistance (rerootNext M) = rootDistance M + 1) := by
  rw [rootIsDescent_eq, rootEdgeDistance_rerootNext]

private lemma not_rootIsDescent_rerootNext {m : ℕ}
    (M : OrientedRootedPointedBipartiteMap m) :
    rootIsDescent (rerootNext M) = false ↔
      rootDistance M = rootDistance (rerootNext M) + 1 := by
  rw [rootIsDescent_rerootNext]
  have h := rootDistance_rerootNext M
  by_cases hd : decide (rootDistance (rerootNext M) = rootDistance M + 1) = true <;>
    simp_all
  all_goals omega

private lemma sum_weight_eq_of_potential_step {X : Type*} [Fintype X]
    (e : X ≃ X) (W : X → ℝ≥0) (potential : X → ℤ)
    (hW : ∀ x, W (e x) = W x)
    (hstep : ∀ x, potential (e x) + 1 = potential x ∨
      potential (e x) = potential x + 1) :
    (∑ x, if potential (e x) = potential x + 1 then W x else 0) =
      ∑ x, if potential x = potential (e x) + 1 then W x else 0 := by
  classical
  apply NNReal.eq
  simp only [NNReal.coe_sum, apply_ite, NNReal.coe_zero]
  let A : X → ℝ := fun x =>
    if potential (e x) = potential x + 1 then (W x : ℝ) else 0
  let B : X → ℝ := fun x =>
    if potential x = potential (e x) + 1 then (W x : ℝ) else 0
  have hzero : ∑ x, (W x : ℝ) * ((potential (e x) : ℝ) - (potential x : ℝ)) = 0 := by
    calc
      _ = ∑ x, ((W (e x) : ℝ) * (potential (e x) : ℝ) -
          (W x : ℝ) * (potential x : ℝ)) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [hW]
        ring
      _ = (∑ x, (W (e x) : ℝ) * (potential (e x) : ℝ)) -
          ∑ x, (W x : ℝ) * (potential x : ℝ) := Finset.sum_sub_distrib _ _
      _ = 0 := by
        rw [Equiv.sum_comp e (fun x => (W x : ℝ) * (potential x : ℝ)), sub_self]
  have hdiff : ∑ x, (W x : ℝ) * ((potential (e x) : ℝ) - (potential x : ℝ)) =
      (∑ x, A x) - ∑ x, B x := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rcases hstep x with hneg | hpos
    · have hA : potential (e x) ≠ potential x + 1 := by omega
      have hB : potential x = potential (e x) + 1 := by omega
      have hr : (potential (e x) : ℝ) - (potential x : ℝ) = -1 := by
        have hri : (potential (e x) : ℝ) + 1 = (potential x : ℝ) := by exact_mod_cast hneg
        linarith
      simp only [A, B, ite_eq_right hA, ite_eq_left hB, hr]
      ring
    · have hA : potential (e x) = potential x + 1 := by omega
      have hB : potential x ≠ potential (e x) + 1 := by omega
      have hr : (potential (e x) : ℝ) - (potential x : ℝ) = 1 := by
        have hri : (potential (e x) : ℝ) = (potential x : ℝ) + 1 := by exact_mod_cast hpos
        linarith
      simp only [A, B, ite_eq_left hA, ite_eq_right hB, hr]
      ring
  change (∑ x, A x) = ∑ x, B x
  rw [hdiff] at hzero
  linarith

/-- **M10, factor two.** For any reroot-invariant weight on a pointed cell, its descending and
ascending root contributions agree. In particular they are each half their common total. -/
theorem sum_descending_eq_ascending_reroot {n K : ℕ}
    (W : OrientedPointedMapCell n K → ℝ≥0)
    (hW : ∀ P, W (rerootCellEquiv n K P) = W P) :
    (∑ P : OrientedPointedMapCell n K, if rootIsDescent P.1 then W P else 0) =
      ∑ P : OrientedPointedMapCell n K, if rootIsDescent P.1 then 0 else W P := by
  classical
  let e := rerootCellEquiv n K
  let potential : OrientedPointedMapCell n K → ℤ := fun P => rootDistance P.1
  have hstep (P : OrientedPointedMapCell n K) : potential (e P) + 1 = potential P ∨
      potential (e P) = potential P + 1 := rootDistance_rerootNext P.1
  have he (P : OrientedPointedMapCell n K) : (e P).1 = rerootNext P.1 := rfl
  calc
    _ = ∑ P : OrientedPointedMapCell n K,
        if potential (e P) = potential P + 1 then W P else 0 := by
      rw [← Equiv.sum_comp e]
      apply Finset.sum_congr rfl
      intro P _
      rw [hW P, he P, rootIsDescent_rerootNext]
      simp only [potential, he, decide_eq_true_eq]
    _ = ∑ P : OrientedPointedMapCell n K,
        if potential P = potential (e P) + 1 then W P else 0 :=
      sum_weight_eq_of_potential_step e W potential hW hstep
    _ = ∑ P : OrientedPointedMapCell n K,
        if rootIsDescent (e P).1 then 0 else W (e P) := by
      apply Finset.sum_congr rfl
      intro P _
      rw [hW P, he P]
      have h := not_rootIsDescent_rerootNext P.1
      split_ifs <;> simp_all [potential]
    _ = _ := by
      simpa only [Equiv.apply_symm_apply] using
        (Equiv.sum_comp e.symm (fun P =>
          if rootIsDescent (e P).1 then 0 else W (e P))).symm

/-- The descending and ascending contributions sum to the total weight. -/
theorem sum_descending_add_ascending_reroot {n K : ℕ}
    (W : OrientedPointedMapCell n K → ℝ≥0) :
    (∑ P : OrientedPointedMapCell n K, if rootIsDescent P.1 then W P else 0) +
      (∑ P : OrientedPointedMapCell n K, if rootIsDescent P.1 then 0 else W P) =
        ∑ P : OrientedPointedMapCell n K, W P := by
  classical
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro P _
  cases rootIsDescent P.1 <;> simp

end PlanarMapBoundaryLooptrees.Maps.Mobiles
