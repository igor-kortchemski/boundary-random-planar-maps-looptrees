module

public import BGW.RandomMaps.LabelledMobile
import all BGW.RandomMaps.LabelledMobileAuxContour

/-! # BDG/JS root sign and exterior face -/

@[expose] public section

noncomputable section

namespace PlanarMapBoundaryLooptrees.Maps.Mobiles

open BGW BGW.RandomMaps
open BGW.PlaneTree

/-- **M11, root-sign check.** The sign recovered from the forward map is its input sign. -/
theorem bdgjsSign_eq_input {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K)
    (ε : Bool) : bdgjsSign hn (bdgjsMap hn T ε) = ε := by
  exact bdgjsSign_bdgjsMap hn T ε

/-- **M11, raw root for the external-face sign.** On any representative of the sign-`true`
BDG/JS image, the root is the zero-th source dart. Thus the exterior face is precisely the right
face of that dart, with no face reversal. -/
theorem rootDart_eq_bdgjsSourceDart_of_true {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (R : RawOrientedPointedMap (n - 1))
    (hR : OrientedRootedPointedBipartiteMap.ofRaw R = (bdgjsMap hn T true).1) :
    R.rootDart = bdgjsSourceDart R ⟨0, by omega⟩ := by
  obtain ⟨e, f, v, hf, hdeg, hlabel, hinc, hcorner, hroot⟩ :=
    bdgjs_geometry hn T true R hR
  simpa using (hroot (by omega)).1

/-- **M11, opposite raw root.** On any representative of the sign-`false` BDG/JS image, the
root is opposite the zero-th source dart. -/
theorem rootDart_eq_edge_bdgjsSourceDart_of_false {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (R : RawOrientedPointedMap (n - 1))
    (hR : OrientedRootedPointedBipartiteMap.ofRaw R = (bdgjsMap hn T false).1) :
    R.rootDart = R.rotation.edge (bdgjsSourceDart R ⟨0, by omega⟩) := by
  obtain ⟨e, f, v, hf, hdeg, hlabel, hinc, hcorner, hroot⟩ :=
    bdgjs_geometry hn T false R hR
  simpa using (hroot (by omega)).1

/-- **M11, point count.** The map cell's chosen point is in bijection with the mobile's
leaves together with the inserted point. -/
theorem orientedVertexCount_bdgjsMap {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (ε : Bool) :
    orientedVertexCount (bdgjsMap hn T ε).1 = Nat.card (LeafVertex T.1.tree) + 1 := by
  rw [(bdgjsMap hn T ε).2, natCard_leaves, T.2.2]

end PlanarMapBoundaryLooptrees.Maps.Mobiles
