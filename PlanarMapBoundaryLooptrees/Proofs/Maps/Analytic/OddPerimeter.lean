module

public import BGW.RandomMaps.ScoopLawAuxFreeBase
import all BGW.RandomMaps.ScoopLawAuxPartition

/-! Vanishing of odd-perimeter contributions to the map partition functions. -/

public section

open BGW.RandomMaps
open scoped NNReal ENNReal

namespace PlanarMapBoundaryLooptrees.Maps.Analytic

/-- M20. The filling weight of a map with odd exterior perimeter vanishes. -/
theorem fillingWeight_eq_zero_of_odd (q : ℕ → ℝ≥0) (M : Σ m, BoundaryMap m)
    (hp : ¬ Even M.2.perimeter) : fillingWeight q M = 0 :=
  BGW.RandomMaps.fillingWeight_eq_zero_of_odd q M hp

/-- M20. The simple-boundary filling partition vanishes at odd full perimeter. -/
theorem fillingPartition_eq_zero_of_odd (q : ℕ → ℝ≥0) (p : ℕ)
    (hp : ¬ Even p) : fillingPartition q p = 0 :=
  BGW.RandomMaps.fillingPartition_eq_zero_of_odd q p hp

/-- M20. The perimeter tilt preserves the vanishing of the odd-perimeter weights. -/
theorem ric17FreePerimeterWeight_eq_zero_of_odd (q : ℕ → ℝ≥0) (r : ℝ≥0)
    (M : Σ m, BoundaryMap m) (hp : ¬ Even M.2.perimeter) :
    ric17FreePerimeterWeight q r (some M) = 0 := by
  rw [ric17FreePerimeterWeight, fillingWeight_eq_zero_of_odd q M hp]
  simp

end PlanarMapBoundaryLooptrees.Maps.Analytic
