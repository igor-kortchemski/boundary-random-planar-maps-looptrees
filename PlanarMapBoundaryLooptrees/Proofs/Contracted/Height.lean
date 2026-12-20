module

public import BGW.Looptrees.Contracted
public import BGW.Looptrees.GaussianIdentification

/-! # Heights in the last-child contraction -/

@[expose] public section

open BGW BGW.PlaneTree BGW.Looptrees BGW.Spine

namespace PlanarMapBoundaryLooptrees.Contracted

/-- The distance contribution of a spine child in its contracted parent cycle. -/
def barStep (s : SpineStep) : ℕ :=
  min s.1.2 (s.1.1 - s.1.2)

/-- The length lost by closing the parent cycle with a zero-length last-child edge. -/
def lossStep (s : SpineStep) : ℕ :=
  if 2 * s.1.2 > s.1.1 then 1 else 0

/-- The uncontracted increment is the contracted increment plus the lost length. -/
theorem spineLoopHeight_eq_barStep_add_lossStep (s : SpineStep) :
    spineLoopHeight s = barStep s + lossStep s := by
  rcases s with ⟨⟨k, j⟩, hj⟩
  rw [spineLoopHeight_eq_min]
  simp only [barStep, lossStep]
  split <;> omega

/-- The sum of the contracted increments along a vertex address. -/
def barHeight (τ : PlaneTree) (u : List ℕ) : ℕ :=
  ((trunkSteps τ u).map barStep).sum

/-- The sum of the lost lengths along a vertex address. -/
def lossHeight (τ : PlaneTree) (u : List ℕ) : ℕ :=
  ((trunkSteps τ u).map lossStep).sum

/-- The two sums recover the uncontracted loop height at each depth-first vertex. -/
theorem loopHeight_eq_barHeight_add_lossHeight (τ : PlaneTree) (i : Fin τ.size) :
    loopHeight τ i = barHeight τ (τ.dfsEquiv i).1 + lossHeight τ (τ.dfsEquiv i).1 := by
  rw [loopHeight_eq_sum_trunkSteps]
  unfold barHeight lossHeight
  generalize trunkSteps τ (τ.dfsEquiv i).1 = s
  induction s with
  | nil => simp
  | cons st s ih =>
    simp only [List.map_cons, List.sum_cons, spineLoopHeight_eq_barStep_add_lossStep st, ih]
    omega

/-- The zero-based child index is below the outdegree exactly when that child exists. -/
theorem isVertex_child_iff {τ : PlaneTree} {u : List ℕ} (hu : τ.IsVertex u) (j : ℕ) :
    τ.IsVertex (u ++ [j]) ↔ j < childCount τ u := by
  obtain ⟨t, ht⟩ := hu
  simpa [childCount, ht] using isVertex_append_singleton_iff ht j

/-- Appending a valid child adds its contracted cycle contribution to the height. -/
theorem barHeight_append_child {τ : PlaneTree} {u : List ℕ} {j : ℕ}
    (hu : τ.IsVertex (u ++ [j])) :
    barHeight τ (u ++ [j]) = barHeight τ u + min (j + 1) (childCount τ u - (j + 1)) := by
  induction τ generalizing u with
  | node ts ih =>
    cases u with
    | nil =>
      have hj := (isVertex_child_iff (isVertex_nil (PlaneTree.node ts)) j).mp hu
      simp only [childCount, fringe?_nil, Option.map_some, Option.getD_some, rootDegree,
        children_node] at hj ⊢
      simp [barHeight, trunkSteps, hj, barStep]
    | cons a u =>
      by_cases ha : a < ts.length
      · have hv : ts[a].IsVertex (u ++ [j]) := by
          simpa [IsVertex, fringe?_node_cons, ha] using hu
        have hcnt : childCount (PlaneTree.node ts) (a :: u) = childCount ts[a] u := by
          simp [childCount, ha]
        simp only [List.cons_append, barHeight, trunkSteps, children_node, ha, dite_true,
          List.map_cons, List.sum_cons]
        rw [← barHeight, ih _ (List.getElem_mem ha) hv, hcnt]
        simp only [barHeight, Nat.add_assoc]
      · simp [IsVertex, ha] at hu

/-- The height is constant under the elementary last-child contraction. -/
theorem barHeight_eq_of_lastChildRel {τ : PlaneTree} {x y : LoopPrimePoint τ}
    (h : lastChildRel τ x y) : barHeight τ x.val.1 = barHeight τ y.val.1 := by
  have hv : τ.IsVertex (x.val.1 ++ [childCount τ x.val.1 - 1]) := h.2 ▸ y.val.2
  rw [h.2, barHeight_append_child hv]
  have hk := h.1
  omega

/-- A real-valued potential that respects last-child steps descends to the quotient. -/
def descendPotential (τ : PlaneTree) (f : LoopPrimePoint τ → ℝ)
    (hf : ∀ x y, lastChildRel τ x y → f x = f y) : ContractedLoopPoint τ → ℝ :=
  Quotient.lift f fun _ _ h => by
    induction h with
    | rel x y h => exact hf x y h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Evaluation of a descended potential at a representative. -/
@[simp] theorem descendPotential_toContracted {τ : PlaneTree} (f : LoopPrimePoint τ → ℝ)
    (hf : ∀ x y, lastChildRel τ x y → f x = f y) (x : LoopPrimePoint τ) :
    descendPotential τ f hf (toContracted τ x) = f x := rfl

/-- The contracted height on quotient points. -/
def contractedHeight (τ : PlaneTree) : ContractedLoopPoint τ → ℝ :=
  descendPotential τ (fun x => barHeight τ x.val.1)
    (fun _ _ h => congrArg (fun n : ℕ => (n : ℝ)) (barHeight_eq_of_lastChildRel h))

/-- The quotient height agrees with the height of every representative. -/
@[simp] theorem contractedHeight_toContracted (τ : PlaneTree) (x : LoopPrimePoint τ) :
    contractedHeight τ (toContracted τ x) = barHeight τ x.val.1 := rfl

end PlanarMapBoundaryLooptrees.Contracted
