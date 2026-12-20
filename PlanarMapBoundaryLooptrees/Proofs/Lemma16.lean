module

public import BGW.Looptrees.LoopHeight
public import PlanarMapBoundaryLooptrees.Defs.Maps
public import PlanarMapBoundaryLooptrees.Defs.Offspring
public import PlanarMapBoundaryLooptrees.Defs.Coding
public import PlanarMapBoundaryLooptrees.Defs.NegativeDrift
public import PlanarMapBoundaryLooptrees.Defs.Skorokhod
public import PlanarMapBoundaryLooptrees.Defs.Trunk
public import PlanarMapBoundaryLooptrees.Defs.Geometry

/-!
# Proof of `lemma16`

Helper lemmas for the proof of `lemma16`, whose statement is in
`PlanarMapBoundaryLooptrees/Statements/Lemma16.lean`.
-/

@[expose] public section

open BGW BGW.Looptrees

namespace PlanarMapBoundaryLooptrees

/-- Proof of Lemma 16 (`lem:particulierementutile`). -/
theorem lemma16_proof (τ : PlaneTree) (i j : Fin τ.size) (_hij : i < j)
    (_hancestor : (τ.dfsEquiv i).1 <+: (τ.dfsEquiv j).1) :
    |(loopHeight τ i : ℤ) - loopHeight τ j| ≤
      (τ.lukasiewicz j - τ.lukasiewicz i) + ((τ.height j : ℤ) - τ.height i) := by
  have hheight := loopHeight_eq_add_dist_of_prefix τ i j _hancestor
  have hdist := dist_loopPrime_le_of_prefix τ i j _hancestor
  rw [hheight, Nat.cast_add]
  have hd0 : 0 ≤ ((loopPrimeGraph τ).dist ⟨τ.dfsEquiv i⟩ ⟨τ.dfsEquiv j⟩ : ℤ) := by
    positivity
  rw [show (loopHeight τ i : ℤ) -
      ((loopHeight τ i : ℤ) +
        ((loopPrimeGraph τ).dist ⟨τ.dfsEquiv i⟩ ⟨τ.dfsEquiv j⟩ : ℤ)) =
      -((loopPrimeGraph τ).dist ⟨τ.dfsEquiv i⟩ ⟨τ.dfsEquiv j⟩ : ℤ) by ring,
    abs_neg, abs_of_nonneg hd0]
  linarith

end PlanarMapBoundaryLooptrees
