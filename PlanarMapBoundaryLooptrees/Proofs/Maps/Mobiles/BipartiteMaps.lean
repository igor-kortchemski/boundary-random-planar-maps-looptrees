module

public import PlanarMapBoundaryLooptrees.Proofs.Maps.Mobiles.EvenFaces
public import BGW.RandomMaps.ScoopLawAuxBase
import all BGW.RandomMaps.ScoopAuxSplitBase

/-! # Transfer of positive filling cells to bipartite maps -/

@[expose] public section

noncomputable section

namespace PlanarMapBoundaryLooptrees.Maps.Mobiles

open BGW BGW.RandomMaps
open scoped BigOperators NNReal

/-- On a positive filling-weight raw cell, every face is even when the external perimeter is
even. Nonexternal evenness follows directly from the defining truncated product. -/
theorem even_faces_of_rawFillingWeight_ne_zero {m : ℕ} (q : ℕ → ℝ≥0)
    (R : RawBoundaryMap m) (hp : Even R.perimeter) (hw : rawFillingWeight q R ≠ 0) :
    ∀ f, Even (R.rotation.faceDegree f) := by
  classical
  intro f
  by_cases hf : f = R.externalFace
  · subst f
    rwa [R.perimeter_eq_faceDegree] at hp
  · have hfmem : f ∈ Finset.univ.erase R.externalFace := Finset.mem_erase.mpr ⟨hf, Finset.mem_univ f⟩
    have hfactor := (Finset.prod_ne_zero_iff.mp hw) f hfmem
    by_contra hn
    simp [hn] at hfactor



/-- **M8.** A positive filling-weight boundary map of even perimeter has a unique bipartite
rooted oriented representative with the same boundary map. -/
theorem existsUnique_bipartite_toBoundaryMap {m : ℕ} (q : ℕ → ℝ≥0) (M : BoundaryMap m)
    (hp : Even M.perimeter) (hw : fillingWeight q ⟨m, M⟩ ≠ 0) :
    ∃! N : OrientedRootedBipartiteMap m, N.toBoundaryMap = M := by
  classical
  obtain ⟨R, rfl⟩ := BoundaryMap.ofRaw_surjective M
  rw [fillingWeight_ofRaw] at hw
  have hp' : Even R.perimeter := by
    simpa only [BoundaryMap.perimeter_ofRaw] using hp
  have he := even_faces_of_rawFillingWeight_ne_zero q R hp' hw
  let S : RawOrientedRootedMap m :=
    { rotation := bipartitePlanarRotationEquiv m ⟨R.rotation, bipartite_of_even_faces R.rotation he⟩
      rootDart := R.rootDart }
  have hto : (OrientedRootedBipartiteMap.ofRaw S).toBoundaryMap = BoundaryMap.ofRaw R := by
    rw [OrientedRootedBipartiteMap.toBoundaryMap_ofRaw]
    apply BoundaryMap.ofRaw_eq_iff.mpr
    refine ⟨Equiv.refl _, ?_, ?_, ?_⟩
    · intro d
      change S.rotation.edge d = R.rotation.edge d
      simpa only [S] using DFunLike.congr_fun (bipartitePlanarRotationEquiv_apply_edge
        ⟨R.rotation, bipartite_of_even_faces R.rotation he⟩) d
    · intro d
      change S.rotation.vertex d = R.rotation.vertex d
      simpa only [S] using DFunLike.congr_fun (bipartitePlanarRotationEquiv_apply_vertex
        ⟨R.rotation, bipartite_of_even_faces R.rotation he⟩) d
    · change S.rootDart = R.rootDart
      rfl
  refine ⟨OrientedRootedBipartiteMap.ofRaw S, hto, fun N hN => ?_⟩
  exact OrientedRootedBipartiteMap.toBoundaryMap_injective (hN.trans hto.symm)

end PlanarMapBoundaryLooptrees.Maps.Mobiles
