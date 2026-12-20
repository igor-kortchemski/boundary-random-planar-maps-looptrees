module

public import BGW.Looptrees.LoopHeight
import PlanarMapBoundaryLooptrees.Proofs.Lemma16

@[expose] public section

open BGW BGW.Looptrees

namespace PlanarMapBoundaryLooptrees

/-- Lemma 16 (`lem:particulierementutile`). -/
theorem lemma16 (τ : PlaneTree) (i j : Fin τ.size) (_hij : i < j)
    (_hancestor : (τ.dfsEquiv i).1 <+: (τ.dfsEquiv j).1) :
    |(loopHeight τ i : ℤ) - loopHeight τ j| ≤
      (τ.lukasiewicz j - τ.lukasiewicz i) + ((τ.height j : ℤ) - τ.height i) := by
  exact lemma16_proof τ i j _hij _hancestor

end PlanarMapBoundaryLooptrees
