module

public import BGW.Spine.Trunk
public import BGW.StableTrees.ExactPlaneTreeLaw
public import Mathlib.Probability.UniformOn
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

open BGW BGW.Spine BGW.Looptrees BGW.StableTrees BGW.LocallyFinite
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarMapBoundaryLooptrees

attribute [local instance] _root_.planeTreeMeasurableSpace

/-- Assemble the tree underlying a trunk, retaining the spine child and replacing
each of its siblings by a leaf. The terminal spine vertex is a leaf. -/
def trunkTree : List SpineStep → PlaneTree
  | [] => PlaneTree.leaf
  | s :: t =>
    PlaneTree.node (List.replicate (s.1.2 - 1) PlaneTree.leaf ++
      [trunkTree t] ++ List.replicate (s.1.1 - s.1.2) PlaneTree.leaf)

/-- The joint law of the size-conditioned tree and its uniformly marked vertex, encoded
by an independent uniform index on the first n DFS ranks. -/
noncomputable def uniformMarkedTreeLaw (μ : PMF ℕ) (n : ℕ) : Measure (PlaneTree × ℕ) :=
  (exactPlaneTreeLaw μ n : Measure PlaneTree).prod (uniformOn (Iio n))

/-- Trunk steps to the marked vertex in lexicographical order. On admissible sizes the
index is almost surely valid. -/
noncomputable def markedTrunkSteps (q : PlaneTree × ℕ) : List SpineStep :=
  if hi : q.2 < q.1.size then trunkSteps q.1 (q.1.dfsEquiv ⟨q.2, hi⟩).1 else []

/-- The event that the uniform mark is at height h. -/
noncomputable def markAtHeight (h : ℕ) : Set (PlaneTree × ℕ) :=
  {q | (markedTrunkSteps q).length = h}

/-- The law of the underlying trunk tree of a uniform mark. -/
noncomputable def uniformTrunkLaw (μ : PMF ℕ) (n : ℕ) : Measure PlaneTree :=
  (uniformMarkedTreeLaw μ n).map (fun q => trunkTree (markedTrunkSteps q))

/-- The trunk law conditional on the uniformly marked vertex being at height h. -/
noncomputable def conditionalTrunkLaw (μ : PMF ℕ) (n h : ℕ) : Measure PlaneTree :=
  ((uniformMarkedTreeLaw μ n)[| markAtHeight h]).map
    (fun q => trunkTree (markedTrunkSteps q))

/-- The unmarked size-biased trunk at deterministic height h. -/
noncomputable def sizeBiasedTrunkLaw (μ : PMF ℕ) (hc : IsCritical μ) (h : ℕ) :
    Measure PlaneTree :=
  (criticalTrunkStarLaw μ hc h).map (fun s => trunkTree (List.ofFn s))

/-- The paper's height scale, rounded down to a nonnegative integer. -/
noncomputable def spineHeight (B : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℕ :=
  ⌊t * ((n : ℝ) / B n)⌋₊

/-- The mixing variable for the random-height size-biased trunk, with density
2t exp(-t²) on nonnegative times. -/
noncomputable def rayleighLaw : Measure ℝ :=
  volume.withDensity (fun t => if 0 ≤ t then ENNReal.ofReal (2 * t * Real.exp (-t ^ 2)) else 0)

/-- The size-biased trunk with independent Rayleigh-mixed height. -/
noncomputable def rayleighTrunkLaw (μ : PMF ℕ) (hc : IsCritical μ) (B : ℕ → ℝ)
    (n : ℕ) : Measure PlaneTree :=
  Measure.sum (fun h : ℕ =>
    rayleighLaw {t | spineHeight B n t = h} • sizeBiasedTrunkLaw μ hc h)

/-- The infinite spine with iid size-biased degrees and uniform spine-child positions. -/
noncomputable def infiniteSpineLaw (μ : PMF ℕ) (hc : IsCritical μ) :
    Measure (ℕ → SpineStep) := by
  have hm : offspringMean μ.toMeasure = 1 := (isCritical_iff_offspringMean_eq_one μ).mp hc
  let P := spineStepLaw μ.toMeasure (by simp [hm]) (by simp [hm])
  exact Measure.infinitePi (fun _ : ℕ => P.toMeasure)

/-- The first h steps of a common infinite size-biased spine. -/
def spinePrefix (s : ℕ → SpineStep) (h : ℕ) : List SpineStep :=
  List.ofFn (fun j : Fin h => s j)

/-- W* is the sum of the first h size-biased offspring degrees. -/
def sizeBiasedDegreeSum (s : ℕ → SpineStep) (h : ℕ) : ℕ :=
  ((spinePrefix s h).map (fun step => step.1.1)).sum

end PlanarMapBoundaryLooptrees
