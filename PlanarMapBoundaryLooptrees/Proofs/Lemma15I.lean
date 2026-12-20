module

public import PlanarMapBoundaryLooptrees.Proofs.Proposition13
public import PlanarMapBoundaryLooptrees.Defs.Trunk
import PlanarMapBoundaryLooptrees.Proofs.Common.WeakConvergence
import Mathlib.MeasureTheory.Measure.Prokhorov

@[expose] public section

open BGW BGW.StableTrees BGW.Looptrees Filter MeasureTheory
open scoped ENNReal Topology

namespace PlanarMapBoundaryLooptrees

attribute [local instance] _root_.planeTreeMeasurableSpace

/-- Proof of Lemma 15(i) (lem:tightfd). -/
theorem lemma15_i_proof (μ : PMF ℕ) (_hμ : OffspringAssumptions μ) (_hc : IsCritical μ)
    (B : ℕ → ℝ) (_hB : GaussianNorming μ B) :
    IsTightMeasureSet (Set.range fun n =>
      ((exactPlaneTreeLaw μ n).map (loopHeightPath B n) : Measure C(unitInterval, ℝ))) := by
  let P := fun n => (exactPlaneTreeLaw μ n).map (loopHeightPath B n)
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (proposition13_proof μ _hμ _hc B _hB) (continuous_snd.snd)
  have he (n : ℕ) : (contourHeightLoopHeightLaw μ B n).map (Prod.snd ∘ Prod.snd) = P n := by
    unfold contourHeightLoopHeightLaw P exactPlaneTreeLaw
    have hf : Measurable (fun τ : LocallyFinite.Tree => (ExactContour.treeContourPath B n 1 τ,
        TailPair.treeHeightPath B n 1 τ, loopHeightPath B n (finiteTreeOrLeaf τ))) :=
      (ExactContour.measurable_treeContourPath B n 1).prodMk
        ((TailPair.measurable_treeHeightPath B n 1).prodMk
          ((measurable_from_top : Measurable (loopHeightPath B n)).comp measurable_finiteTreeOrLeaf))
    erw [Common.probability_map_comp _ hf (measurable_snd.comp measurable_snd),
      Common.probability_map_comp _ measurable_finiteTreeOrLeaf measurable_from_top]
    rfl
  have ht' := ht.congr he
  have hK := ht'.isCompact_insert_range
  have hc : IsCompact (closure (Set.range P)) := by
    apply hK.of_isClosed_subset isClosed_closure
    exact closure_minimal (Set.subset_insert _ _) hK.isClosed
  have hs := isTightMeasureSet_of_isCompact_closure hc
  have hset : {(p : Measure C(unitInterval, ℝ)) | p ∈ Set.range P} =
      Set.range (fun n => (P n : Measure C(unitInterval, ℝ))) := by
    ext x
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨P n, ⟨n, rfl⟩, rfl⟩
  rw [hset] at hs
  exact hs

end PlanarMapBoundaryLooptrees
