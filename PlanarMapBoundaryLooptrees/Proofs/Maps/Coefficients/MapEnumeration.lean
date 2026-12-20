module

public import PlanarMapBoundaryLooptrees.Proofs.Maps.Mobiles.Enumeration
public import PlanarMapBoundaryLooptrees.Proofs.Maps.Mobiles.BipartiteMaps
public import PlanarMapBoundaryLooptrees.Defs.Maps
import all BGW.RandomMaps.LabelledMobileAuxBase
import all BGW.RandomMaps.ScoopLawAuxSums

/-! Summing the fixed-edge and fixed-leaf mobile enumeration over the map cells. -/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps MeasureTheory
open scoped ENNReal NNReal OrientedRootedMapCell MobileShapeCell

namespace PlanarMapBoundaryLooptrees.Maps.Coefficients

open Mobiles

/-- The untilted filling mass of the exact half-perimeter cell. -/
def perimeterCoefficient (q : ℕ → ℝ≥0) (k : ℕ) : ℝ≥0∞ :=
  ric17FreePerimeterMeasure q 1 (perimeterEvent k)

/-- The vertex map contributes one to the coefficient at perimeter zero. -/
theorem perimeterCoefficient_zero (q : ℕ → ℝ≥0) : perimeterCoefficient q 0 = 1 := by
  classical
  rw [perimeterCoefficient, perimeterEvent_zero,
    ScoopLaw.ric17FreePerimeterMeasure_apply_tsum _ _ _ (by trivial),
    tsum_eq_single none]
  · simp [ric17FreePerimeterWeight]
  · intro M hM
    simp [hM]

private theorem tsum_filling_eq_oriented (q : ℕ → ℝ≥0) (m k : ℕ) :
    (∑' M : BoundaryMap m, (filteredFillingWeight q M k : ℝ≥0∞)) =
      ∑' N : OrientedRootedBipartiteMap m, (filteredFillingWeight q N.toBoundaryMap k : ℝ≥0∞) := by
  classical
  let f : OrientedRootedBipartiteMap m → BoundaryMap m := OrientedRootedBipartiteMap.toBoundaryMap
  let e := Equiv.ofInjective f OrientedRootedBipartiteMap.toBoundaryMap_injective
  let w : BoundaryMap m → ℝ≥0∞ := fun M => filteredFillingWeight q M k
  change (∑' M, w M) = ∑' N, w (f N)
  have he : (∑' N, w (f N)) = ∑' M : Set.range f, w M.1 :=
    e.tsum_eq (fun M => w M.1)
  rw [he, tsum_subtype]
  apply tsum_congr
  intro M
  by_cases h : M ∈ Set.range f
  · simp [Set.indicator_of_mem h]
  · have hz : filteredFillingWeight q M k = 0 := by
      unfold filteredFillingWeight
      split_ifs with hp
      · by_contra hw
        obtain ⟨N, hN, _⟩ := existsUnique_bipartite_toBoundaryMap q M
          (by rw [hp]; exact even_two_mul k) hw
        exact h ⟨N, hN⟩
      · rfl
    rw [Set.indicator_of_notMem h]
    simp [w, hz]

private theorem unpointedVertexCount_pos {m : ℕ} (M : OrientedRootedBipartiteMap m) :
    0 < unpointedVertexCount M := by
  refine Quotient.inductionOn M (fun R => ?_)
  change 0 < Nat.card (OrbitClass R.rotation.vertex)
  let : Nonempty (OrbitClass R.rotation.vertex) := ⟨orbit _ R.rootDart⟩
  exact Nat.card_pos

/-- Summing the fixed-edge enumeration gives the coefficient as a sum over mobile shapes. -/
theorem perimeterCoefficient_eq_tsum_shapes (q : ℕ → ℝ≥0) {k : ℕ} (hk : 0 < k) :
    perimeterCoefficient q k =
      ∑' m : ℕ, ∑' K : ℕ,
        ((Nat.choose (2 * k) k : ℝ≥0∞) / (K + 1)) *
          ∑' s : MobileShapeCell (m + 2) K, if s.1.rootDegree = k then
            (rootErasedMobileThetaProduct q s : ℝ≥0∞) else 0 := by
  classical
  rw [perimeterCoefficient, ScoopLaw.ric17FreePerimeterMeasure_apply_tsum _ _ _ (by trivial)]
  let w : OptionalBoundaryMap → ℝ≥0∞ := fun M =>
    if M ∈ perimeterEvent k then ric17FreePerimeterWeight q 1 M else 0
  change (∑' M, w M) = _
  rw [BGW.RandomMaps.tsum_optionScoopLaw]
  have hw (m : ℕ) (M : BoundaryMap m) :
      w (some ⟨m, M⟩) = filteredFillingWeight q M k := by
    by_cases h : M.perimeter = 2 * k <;>
      simp [w, ric17FreePerimeterWeight, filteredFillingWeight, h]
  have hn : w none = 0 := by simp [w, hk.ne']
  rw [hn, zero_add]
  rw [ENNReal.tsum_sigma']
  simp_rw [hw, tsum_filling_eq_oriented]
  rw [tsum_eq_zero_add' ENNReal.summable]
  have hzero : (∑' N : OrientedRootedBipartiteMap 0,
      (filteredFillingWeight q N.toBoundaryMap k : ℝ≥0∞)) = 0 := by
    apply ENNReal.tsum_eq_zero.mpr
    intro N
    exact Quotient.inductionOn N (fun R => Fin.elim0 R.rootDart)
  rw [hzero, zero_add]
  apply tsum_congr
  intro m
  rw [← ENNReal.tsum_fiberwise _ (fun N : OrientedRootedBipartiteMap (m + 1) =>
    unpointedVertexCount N - 1)]
  apply tsum_congr
  intro K
  let e : {N : OrientedRootedBipartiteMap (m + 1) // unpointedVertexCount N - 1 = K} ≃
      OrientedRootedMapCell (m + 2) K :=
    { toFun := fun N => ⟨N.1, by have := unpointedVertexCount_pos N.1; omega⟩
      invFun := fun N => ⟨N.1, by have := N.2; omega⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have he : (∑' N : {N : OrientedRootedBipartiteMap (m + 1) //
        unpointedVertexCount N - 1 = K}, (filteredFillingWeight q N.1.toBoundaryMap k : ℝ≥0∞)) =
      ∑' N : OrientedRootedMapCell (m + 2) K,
        (filteredFillingWeight q N.1.toBoundaryMap k : ℝ≥0∞) :=
    e.tsum_eq (fun N => (filteredFillingWeight q N.1.toBoundaryMap k : ℝ≥0∞))
  change (∑' N : {N : OrientedRootedBipartiteMap (m + 1) // unpointedVertexCount N - 1 = K},
    (filteredFillingWeight q N.1.toBoundaryMap k : ℝ≥0∞)) = _
  rw [he]
  rw [tsum_fintype, tsum_fintype, ← ENNReal.ofNNReal_finsetSum, fixedEdgeLeaf_enumeration (by omega) hk]
  rw [ENNReal.coe_mul, ENNReal.coe_div (by positivity), ENNReal.ofNNReal_finsetSum]
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  split_ifs <;> simp

end PlanarMapBoundaryLooptrees.Maps.Coefficients
