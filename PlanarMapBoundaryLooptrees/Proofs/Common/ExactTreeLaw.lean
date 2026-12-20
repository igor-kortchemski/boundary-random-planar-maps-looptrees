module

public import BGW.StableTrees.ExactPlaneTreeLaw

@[expose] public section

open BGW BGW.StableTrees BGW.Looptrees MeasureTheory Filter
open DiscreteForest

namespace PlanarMapBoundaryLooptrees.Common

attribute [local instance] _root_.planeTreeMeasurableSpace

/-- Admissible exact sizes are positive. -/
theorem admissible_pos {μ : PMF ℕ} {n : ℕ} (hn : Admissible μ n) : 0 < n := by
  by_contra hn0
  have hz : n = 0 := by omega
  exact hn (by simp [hz, LocallyFinite.sizeEvent_zero])

/-- An admissible exact tree is almost surely a finite tree of the conditioned size. -/
theorem ae_exactTreeLaw_planeTree {μ : PMF ℕ} {n : ℕ} (hn : Admissible μ n) :
    ∀ᵐ τ ∂(exactTreeLaw μ n : Measure LocallyFinite.Tree),
      (finiteTreeOrLeaf τ).toLocallyFinite = τ ∧ (finiteTreeOrLeaf τ).size = n := by
  filter_upwards [ae_exactTreeLaw_finite_size hn] with τ hτ
  obtain ⟨t, rfl⟩ := (LocallyFinite.exists_toLocallyFinite_iff τ).mpr hτ.1
  exact ⟨congrArg PlaneTree.toLocallyFinite (finiteTreeOrLeaf_toLocallyFinite t), hτ.2⟩

/-- The decoded exact tree has the conditioned size almost surely. -/
theorem ae_exactPlaneTreeLaw_size {μ : PMF ℕ} {n : ℕ} (hn : Admissible μ n) :
    ∀ᵐ τ ∂(exactPlaneTreeLaw μ n : Measure PlaneTree), τ.size = n := by
  change ∀ᵐ τ ∂Measure.map finiteTreeOrLeaf (exactTreeLaw μ n : Measure LocallyFinite.Tree),
    τ.size = n
  exact (ae_map_iff measurable_finiteTreeOrLeaf.aemeasurable ((Set.to_countable _).measurableSet)).mpr
    ((ae_exactTreeLaw_finite_size hn).mono fun _ ht => ht.2)

end PlanarMapBoundaryLooptrees.Common
