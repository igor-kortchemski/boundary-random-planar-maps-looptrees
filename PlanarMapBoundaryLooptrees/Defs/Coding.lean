module

public import BGW.Looptrees.GaussianHeight
public import BGW.StableTrees.ExactContourPaths
public import BGW.ContinuumTrees.VervaatBridge

@[expose] public section

open BGW BGW.Looptrees BGW.StableTrees
open MeasureTheory

namespace PlanarMapBoundaryLooptrees

/-- The linear interpolation of the Łukasiewicz path, with terminal value minus one and
zero extension at integer times strictly beyond the size of the tree. -/
noncomputable def lukasiewiczLin (τ : PlaneTree) (s : ℝ) : ℝ :=
  let w (i : ℕ) : ℝ := if i ≤ τ.size then τ.lukasiewicz i else 0
  (1 - (s - ⌊s⌋₊)) * w ⌊s⌋₊ + (s - ⌊s⌋₊) * w (⌊s⌋₊ + 1)

/-- The normalized Łukasiewicz path on the paper's time scale, `t ↦ W_{nt}(τ) / B_n` on `[0,1]`;
junk `0` if the interpolation were discontinuous (never: it is piecewise linear). -/
noncomputable def lukasiewiczPath (B : ℕ → ℝ) (n : ℕ) (τ : PlaneTree) :
    C(unitInterval, ℝ) :=
  haveI := Classical.propDecidable (Continuous (fun t : unitInterval => lukasiewiczLin τ (n * (t : ℝ)) / B n))
  if h : Continuous (fun t : unitInterval => lukasiewiczLin τ (n * (t : ℝ)) / B n) then
    ⟨fun t => lukasiewiczLin τ (n * (t : ℝ)) / B n, h⟩
  else 0

/-- The joint law of the interpolated walk, height, and contour of the same size-conditioned
tree, with clocks nt, nt, and 2nt. -/
noncomputable def walkHeightContourLaw (μ : PMF ℕ) (B : ℕ → ℝ) (n : ℕ) :
    ProbabilityMeasure (C(unitInterval, ℝ) × C(unitInterval, ℝ) × C(unitInterval, ℝ)) :=
  (DiscreteForest.exactTreeLaw μ n).map (fun τ =>
    (lukasiewiczPath B n (finiteTreeOrLeaf τ), TailPair.treeHeightPath B n 1 τ,
      ExactContour.treeContourPath B n 1 τ))

/-- The joint law of the interpolated contour, height, and looptree height of the same
size-conditioned tree, with clocks 2nt, nt, and nt. -/
noncomputable def contourHeightLoopHeightLaw (μ : PMF ℕ) (B : ℕ → ℝ) (n : ℕ) :
    ProbabilityMeasure (C(unitInterval, ℝ) × C(unitInterval, ℝ) × C(unitInterval, ℝ)) :=
  (DiscreteForest.exactTreeLaw μ n).map (fun τ =>
    (ExactContour.treeContourPath B n 1 τ, TailPair.treeHeightPath B n 1 τ,
      loopHeightPath B n (finiteTreeOrLeaf τ)))

/-- Three paths evaluated on the same normalized Brownian excursion, with the given amplitudes. -/
noncomputable def excursionTripleLaw (a b c : ℝ) :
    ProbabilityMeasure (C(unitInterval, ℝ) × C(unitInterval, ℝ) × C(unitInterval, ℝ)) :=
  ContinuumTrees.VervaatBridge.law.map (fun e => (a • e, b • e, c • e))

end PlanarMapBoundaryLooptrees
