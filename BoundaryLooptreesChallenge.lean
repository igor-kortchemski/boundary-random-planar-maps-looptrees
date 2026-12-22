/-
BGW code copyright (c) 2026 Igor Kortchemski. All rights reserved.
BrownianMotion code copyright (c) 2025 Rémy Degenne. All rights reserved.
KolmogorovExtension4 code copyright (c) 2023 Rémy Degenne. All rights reserved.
Authors of KolmogorovExtension4 excerpts: Rémy Degenne and Peter Pfaffelhuber.
These library excerpts are released under the Apache License, Version 2.0.
-/
module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Analysis.BoxIntegral.UnitPartition
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Data.Fin.Tuple.Take
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.NNRat.Encodable
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Data.Set.FiniteExhaustion
public import Mathlib.Data.Sym.NatCard
public import Mathlib.LinearAlgebra.SesquilinearForm.Star
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.Indicator
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.NumberTheory.Harmonic.GammaDeriv
public import Mathlib.Order.CountableSupClosed
public import Mathlib.Order.Fin.InsertNth
public import Mathlib.Probability.BorelCantelli
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Pareto
public import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.BoundedContinuousFunction
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.ZeroOne
public import Mathlib.Probability.Kernel.Representation
public import Mathlib.Probability.Martingale.OptionalSampling
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Probability.Process.Kolmogorov
public import Mathlib.Probability.StrongLaw
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.Topology.Compactness.CompactSystem
public import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported
public import Mathlib.Topology.EMetricSpace.PairReduction
public import Mathlib.Topology.Instances.CantorSet
public import Mathlib.Topology.MetricSpace.CoveringExponent
public import Mathlib.Topology.MetricSpace.GromovHausdorff
public import Mathlib.Topology.MetricSpace.GromovProduct
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Topology.Order.Cadlag
meta import Batteries.Tactic.OpenPrivate

/-!
# The boundary of random planar maps via looptrees

Statements of Theorems 1, 2, 3 (i) and (ii), and Corollaries 4 and 5 of Igor Kortchemski and Loïc
Richier, *The boundary of random planar maps via looptrees* (arXiv:1802.00647), with Mathlib
imports only (the library excerpts named in the copyright notice are inlined). Docstrings state
each correction of the paper; Lean's conventions at `k = 0` or on null events do not affect limits.

Comparator checks Theorems 1 and 2, both parts of Theorem 3, and Corollaries 4 and 5,
along with their reached definitions and the types of their construction holes.

* Statement holes (`-- statement`) are the six main declarations.
* Construction holes (`-- construction hole`) are named auxiliary facts used to build the
  definitions (some are instance proofs; `exists_firstMinimum`, stated with `IsLeast`, feeds a
  `choose` whose value is unique). The lemmas marked `-- constraint on the definition hole` are also compared by type.
* Definition holes have compared types and unchecked values. Their pins determine the values:
  `BGW.Spine.spineStepLaw` by `spineStepLaw_apply` on every atom, and
  `BGW.RandomMaps.fillingWeight` by `fillingWeight_ofRaw` on every raw representative
  (`BoundaryMap.ofRaw_surjective`; this pin is consistent because `rawFillingWeight` is invariant
  under isomorphism, which the Solution's proof of the pin uses). The pairs `none_mem_perimeterEvent` and
  `some_mem_perimeterEvent`, and `none_mem_atLeastPerimeterEvent` and
  `some_mem_atLeastPerimeterEvent`, determine membership in the respective perimeter events.

Explicit instance arguments preserve the development's instance paths. The Batteries syntax
opens Mathlib's `dist_nonneg'` locally in the two metric construction statements that use it.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option warn.sorry false
set_option linter.unusedVariables false
set_option linter.auxLemma false
set_option warn.classDefReducibility false
open MeasureTheory ProbabilityTheory Filter Set Topology GromovHausdorff
open scoped ENNReal NNReal Topology
universe u
macro "realLit[" k:num "," h:term "]" : term => `(@OfNat.ofNat ℝ (nat_lit $k) (@instOfNatAtLeastTwo ℝ (nat_lit $k) Real.instNatCast $h))
macro "smulPath[" h:term "]" : term => `(@HSMul.hSMul ℝ C(unitInterval, ℝ) C(unitInterval, ℝ)
  (@instHSMul ℝ C(unitInterval, ℝ) (@ContinuousMap.instSMul unitInterval _ ℝ ℝ _ (@instSMulOfMul ℝ Real.instMul) $h)))
local notation "ennrealMulSMul" => @instSMulOfMul ENNReal
  (@Distrib.toMul ENNReal (@instDistribOfSemiring ENNReal ENNReal.instCommSemiring.toSemiring))
local notation "ennrealAlgebraSMul" => @Algebra.toSMul ENNReal ENNReal ENNReal.instCommSemiring
  ENNReal.instCommSemiring.toSemiring (@Algebra.id ENNReal ENNReal.instCommSemiring)
macro "selfMeasureSMul[" h:term "]" : term => `(@MeasureTheory.Measure.instSMul _ ENNReal _ ennrealMulSMul $h)
local notation "metricTopology[" m "]" => @UniformSpace.toTopologicalSpace _
  (@PseudoMetricSpace.toUniformSpace _ (@MetricSpace.toPseudoMetricSpace _ m))
macro "nnLit[" k:num "," h:term "]" : term => `(@OfNat.ofNat ℝ≥0 (nat_lit $k) (@instOfNatAtLeastTwo ℝ≥0 (nat_lit $k) NNReal.instSemiring.toNonAssocSemiring.toAddCommMonoidWithOne.toAddMonoidWithOne.toNatCast $h))
namespace BGW
def PlaneTree : Type := WType (fun n : ℕ => Fin n)
namespace PlaneTree
def equivChildren : PlaneTree ≃ List PlaneTree :=
  (WType.equivSigma (fun n : ℕ => Fin n)).trans List.equivSigmaTuple.symm
def node (ts : List PlaneTree) : PlaneTree := equivChildren.symm ts
def children (t : PlaneTree) : List PlaneTree := equivChildren t
def fold {β : Type*} (g : List β → β) : PlaneTree → β :=
  WType.elim β fun ⟨_, f⟩ => g (List.ofFn f)
def leaf : PlaneTree := node []
def rootDegree (t : PlaneTree) : ℕ := t.children.length
def size : PlaneTree → ℕ := fold fun ns => 1 + @List.sum ℕ instAddNat
  (@AddZero.toZero ℕ (@AddZeroClass.toAddZero ℕ (@AddMonoid.toAddZeroClass ℕ Nat.instAddMonoid))) ns
set_option bootstrap.genMatcherCode false in
def fringe? : PlaneTree → List ℕ → Option PlaneTree
  | t, [] => some t
  | t, i :: u => t.children[i]?.bind (fun s => s.fringe? u)
def IsVertex (t : PlaneTree) (u : List ℕ) : Prop := ∃ s, t.fringe? u = some s
end PlaneTree
end BGW
namespace BGW.LocallyFinite
abbrev Address := List ℕ
abbrev Offspring := Address → ℕ
def Canonical (f : Offspring) : Prop :=
  ∀ (u : Address) (j : ℕ), ¬(1 ≤ j ∧ j ≤ f u) → f (u ++ [j]) = 0
abbrev Tree := {f : Offspring // Canonical f}
def degree (T : Tree) : ℕ := T.val []
theorem leaf._proof_1 : ∀ (_ : Address) (x : ℕ), ¬(1 ≤ x ∧ x ≤ 0) → (0 : ℕ) = 0 := by sorry -- construction hole
def leaf : Tree := ⟨fun _ => 0, leaf._proof_1⟩
theorem child._proof_1 : ∀ (T : Tree) (j : ℕ) (u : Address) (k : ℕ),
    ¬(1 ≤ k ∧ k ≤ T.val (j :: u)) → T.val (@HAppend.hAppend Address (List ℕ) Address _ (j :: u) [k]) = 0 := by sorry -- construction hole
def child (T : Tree) (j : ℕ) : Tree := ⟨fun u => T.val (j :: u), child._proof_1 T j⟩
set_option bootstrap.genMatcherCode false in
def Present (T : Tree) : Address → Prop
  | [] => True
  | j :: u => 1 ≤ j ∧ j ≤ degree T ∧ Present (child T j) u
def FiniteVertices (T : Tree) : Prop := {u | Present T u}.Finite
end BGW.LocallyFinite
namespace BGW.LocallyFinite
-- Present uses a separate matcher for the same address patterns.
def pruneRaw (f : Offspring) : Address → ℕ
  | [] => f []
  | j :: u => if 1 ≤ j ∧ j ≤ f [] then pruneRaw (fun v => f (j :: v)) u else 0
theorem canonical_pruneRaw : ∀ (f : BGW.LocallyFinite.Offspring), BGW.LocallyFinite.Canonical (BGW.LocallyFinite.pruneRaw f) := by sorry -- construction hole
def prune (f : Offspring) : Tree := ⟨pruneRaw f, canonical_pruneRaw f⟩
end BGW.LocallyFinite
namespace BGW.LocallyFinite
@[nolint unusedArguments]
noncomputable def offspringFieldLaw (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    Measure Offspring :=
  Measure.infinitePi (fun _ : Address => μ)
noncomputable def bienaymeLaw (μ : Measure ℕ) [IsProbabilityMeasure μ] : Measure Tree :=
  (offspringFieldLaw μ).map prune
end BGW.LocallyFinite
namespace BGW.PlaneTree
def vertices : PlaneTree → List (List ℕ) :=
  fold fun vs => [] :: (vs.mapIdx (fun i v => v.map (fun u => i :: u))).flatten
end BGW.PlaneTree
namespace BGW.PlaneTree
open BGW
set_option bootstrap.genMatcherCode false in
def offspringAt : PlaneTree → List ℕ → ℕ
  | t, [] => t.rootDegree
  | _, 0 :: _ => 0
  | t, (i + 1) :: u => ((t.children[i]?).map (fun s => offspringAt s u)).getD 0
theorem canonical_offspringAt : ∀ (t : BGW.PlaneTree), BGW.LocallyFinite.Canonical t.offspringAt := by sorry -- construction hole
def toLocallyFinite (t : PlaneTree) : LocallyFinite.Tree :=
  ⟨t.offspringAt, t.canonical_offspringAt⟩
theorem finiteVertices_toLocallyFinite : ∀ (t : BGW.PlaneTree), BGW.LocallyFinite.FiniteVertices t.toLocallyFinite := by sorry -- construction hole
theorem equivFiniteVertices._proof_2 :
    (Function.Injective fun t : PlaneTree => (⟨t.toLocallyFinite, t.finiteVertices_toLocallyFinite⟩ : {T : LocallyFinite.Tree // LocallyFinite.FiniteVertices T})) ∧
      Function.Surjective fun t : PlaneTree => (⟨t.toLocallyFinite, t.finiteVertices_toLocallyFinite⟩ : {T : LocallyFinite.Tree // LocallyFinite.FiniteVertices T})
    := by sorry -- construction hole
noncomputable def equivFiniteVertices : PlaneTree ≃ {T : LocallyFinite.Tree // LocallyFinite.FiniteVertices T} :=
  Equiv.ofBijective (fun t => ⟨t.toLocallyFinite, t.finiteVertices_toLocallyFinite⟩) equivFiniteVertices._proof_2
end BGW.PlaneTree
namespace BGW.LocallyFinite
noncomputable def offspringMean (μ : Measure ℕ) : ℝ≥0∞ :=
  ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ
end BGW.LocallyFinite
namespace BGW.Analysis.RegularVariation
def SlowlyVarying (ℓ : ℝ → ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → Tendsto (fun x : ℝ => ℓ (a * x) / ℓ x) atTop (𝓝 1)
end BGW.Analysis.RegularVariation
section
open BGW
open scoped Classical
namespace BGW.Looptrees
def finiteTreeOrLeaf (τ : BGW.LocallyFinite.Tree) : PlaneTree :=
  if h : BGW.LocallyFinite.FiniteVertices τ then PlaneTree.equivFiniteVertices.symm ⟨τ, h⟩
  else PlaneTree.leaf
end BGW.Looptrees
instance planeTreeMeasurableSpace : MeasurableSpace BGW.PlaneTree := ⊤
end
namespace BGW.LocallyFinite
def sizeEvent (n : ℕ) : Set Tree := {T | FiniteVertices T ∧ {u | Present T u}.ncard = n}
end BGW.LocallyFinite
section
open scoped Classical
namespace BGW.StableTrees
namespace Attraction
def sizeGeEvent (n : ℕ) : Set BGW.LocallyFinite.Tree :=
  {T | ¬ BGW.LocallyFinite.FiniteVertices T ∨ n ≤ {u | BGW.LocallyFinite.Present T u}.ncard}
end Attraction
namespace DiscreteForest
theorem tailTreeLaw._proof_1 : ∀ (μ : PMF ℕ) (n : ℕ),
  (BGW.LocallyFinite.bienaymeLaw μ.toMeasure) (BGW.StableTrees.Attraction.sizeGeEvent n) ≠ 0 →
    MeasureTheory.IsProbabilityMeasure
      (BGW.LocallyFinite.bienaymeLaw μ.toMeasure)[|BGW.StableTrees.Attraction.sizeGeEvent n] := by sorry -- construction hole
theorem tailTreeLaw._proof_2 : MeasureTheory.IsProbabilityMeasure (MeasureTheory.Measure.dirac BGW.LocallyFinite.leaf) := by sorry -- construction hole
noncomputable def tailTreeLaw : PMF ℕ → ℕ → MeasureTheory.ProbabilityMeasure BGW.LocallyFinite.Tree :=
  fun μ n =>
    if h : (BGW.LocallyFinite.bienaymeLaw μ.toMeasure) (BGW.StableTrees.Attraction.sizeGeEvent n) ≠ 0 then
      Subtype.mk (BGW.LocallyFinite.bienaymeLaw μ.toMeasure)[|BGW.StableTrees.Attraction.sizeGeEvent n]
        (BGW.StableTrees.DiscreteForest.tailTreeLaw._proof_1 μ n h)
    else
      Subtype.mk (MeasureTheory.Measure.dirac BGW.LocallyFinite.leaf)
        BGW.StableTrees.DiscreteForest.tailTreeLaw._proof_2
end DiscreteForest
end BGW.StableTrees
end
namespace BGW.Looptrees
open BGW BGW.StableTrees.DiscreteForest
noncomputable def tailPlaneTreeLaw (μ : PMF ℕ) (n : ℕ) : ProbabilityMeasure PlaneTree :=
  (tailTreeLaw μ n).map finiteTreeOrLeaf
end BGW.Looptrees
namespace BGW.MetricMeasure
def ScaledMetric (_c : Set.Ioi (0 : ℝ)) (X : Type u) : Type u := X
namespace ScaledMetric
def ofScaled (c : Set.Ioi (0 : ℝ)) {X : Type u} (x : ScaledMetric c X) : X := x
def instTopologicalSpace._aux_1.{u_1} (c : Set.Ioi (0 : ℝ)) {X : Type u_1} [TopologicalSpace X] : TopologicalSpace (ScaledMetric c X) := ‹TopologicalSpace X›
instance instTopologicalSpace (c : Set.Ioi (0 : ℝ)) {X : Type u} [TopologicalSpace X] : TopologicalSpace (ScaledMetric c X) := instTopologicalSpace._aux_1 c
theorem instMetricSpace._proof_1.{u_1} (c : Set.Ioi (0 : ℝ)) {X : Type u_1} [MetricSpace X] (x : ScaledMetric c X) :
    (c : ℝ) * dist (ofScaled c x) (ofScaled c x) = 0 := by sorry -- construction hole
theorem instMetricSpace._proof_2.{u_1} (c : Set.Ioi (0 : ℝ)) {X : Type u_1} [MetricSpace X] (x y : ScaledMetric c X) :
    (c : ℝ) * dist (ofScaled c x) (ofScaled c y) = (c : ℝ) * dist (ofScaled c y) (ofScaled c x) := by sorry -- construction hole
theorem instMetricSpace._proof_3.{u_1} (c : Set.Ioi (0 : ℝ)) {X : Type u_1} [MetricSpace X] (x y z : ScaledMetric c X) :
    (c : ℝ) * dist (ofScaled c x) (ofScaled c z) ≤ (c : ℝ) * dist (ofScaled c x) (ofScaled c y) + (c : ℝ) * dist (ofScaled c y) (ofScaled c z) := by sorry -- construction hole
theorem instMetricSpace._proof_4.{u_1} (c : Set.Ioi (0 : ℝ)) {X : Type u_1} [MetricSpace X] (s : Set (ScaledMetric c X)) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ (y : ScaledMetric c X), (c : ℝ) * dist (ofScaled c x) (ofScaled c y) < ε → y ∈ s := by sorry -- construction hole
theorem instMetricSpace._proof_5.{u_1} (c : Set.Ioi (0 : ℝ)) {X : Type u_1} [MetricSpace X] (x y : ScaledMetric c X) :
    (c : ℝ) * dist (ofScaled c x) (ofScaled c y) = 0 → x = y := by sorry -- construction hole
instance instMetricSpace (c : Set.Ioi (0 : ℝ)) {X : Type u} [MetricSpace X] : MetricSpace (ScaledMetric c X) := MetricSpace.ofDistTopology (fun x y => (c : ℝ) * dist (ofScaled c x) (ofScaled c y))
  (instMetricSpace._proof_1 c) (instMetricSpace._proof_2 c) (instMetricSpace._proof_3 c) (instMetricSpace._proof_4 c) (instMetricSpace._proof_5 c)
end ScaledMetric
end BGW.MetricMeasure
namespace BGW.PlaneTree
def Vertex (t : PlaneTree) := {u : List ℕ // t.IsVertex u}
end BGW.PlaneTree
namespace SimpleGraph
theorem Connected.metricSpace._proof_1.{u_1} : ∀ {V : Type u_1} {G : SimpleGraph V} (u : V), (G.dist u u : ℝ) = 0 := by sorry -- construction hole
theorem Connected.metricSpace._proof_2.{u_1} : ∀ {V : Type u_1} {G : SimpleGraph V} (u v : V), (G.dist u v : ℝ) = (G.dist v u : ℝ) := by sorry -- construction hole
theorem Connected.metricSpace._proof_3.{u_1} : ∀ {V : Type u_1} {G : SimpleGraph V}, G.Connected →
    ∀ (u v w : V), (G.dist u w : ℝ) ≤ (G.dist u v : ℝ) + (G.dist v w : ℝ) := by sorry -- construction hole
theorem Connected.metricSpace._proof_8.{u_1} : ∀ {V : Type u_1} {G : SimpleGraph V}, G.Connected → ∀ (x y : V), 0 ≤ (G.dist x y : ℝ) := by sorry -- construction hole
set_option backward.privateInPublic.warn false in
open private dist_nonneg' from Mathlib.Topology.MetricSpace.Pseudo.Defs in
theorem Connected.metricSpace._proof_4.{u_1} : ∀ {V : Type u_1} {G : SimpleGraph V} (hG : G.Connected) (x y : V),
    ((NNReal.mk ((fun (u v : V) => (G.dist u v : ℝ)) x y) (dist_nonneg' (x := x) (y := y) (fun (u v : V) => (G.dist u v : ℝ))
      (fun u => @SimpleGraph.Connected.metricSpace._proof_1 V G u) (fun u v => @SimpleGraph.Connected.metricSpace._proof_2 V G u v)
      (fun u v w => @SimpleGraph.Connected.metricSpace._proof_3 V G hG u v w)) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (G.dist x y : ℝ) := by sorry -- construction hole
theorem Connected.metricSpace._proof_5.{u_1} : ∀ {V : Type u_1} {G : SimpleGraph V} (hG : G.Connected),
    @uniformity V (UniformSpace.ofDist (fun (u v : V) => (G.dist u v : ℝ)) (fun u => @SimpleGraph.Connected.metricSpace._proof_1 V G u)
      (fun u v => @SimpleGraph.Connected.metricSpace._proof_2 V G u v) (fun u v w => @SimpleGraph.Connected.metricSpace._proof_3 V G hG u v w)) =
      ⨅ (ε : ℝ), ⨅ (_ : ε > 0), 𝓟 {p : V × V | (G.dist p.1 p.2 : ℝ) < ε} := by sorry -- construction hole
theorem Connected.metricSpace._proof_6.{u_1} : ∀ {V : Type u_1} {G : SimpleGraph V} (hG : G.Connected),
    (@Bornology.cobounded V (Bornology.ofDist (fun (u v : V) => (G.dist u v : ℝ)) (fun u v => @SimpleGraph.Connected.metricSpace._proof_2 V G u v)
      (fun u v w => @SimpleGraph.Connected.metricSpace._proof_3 V G hG u v w))).sets =
      {s : Set V | ∃ (C : ℝ), ∀ x ∈ sᶜ, ∀ y ∈ sᶜ, (G.dist x y : ℝ) ≤ C} := by sorry -- construction hole
theorem Connected.metricSpace._proof_9.{u_1} : ∀ {V : Type u_1} {G : SimpleGraph V}, G.Connected → ∀ {u v : V}, (G.dist u v : ℝ) = 0 → u = v := by sorry -- construction hole
@[instance_reducible] noncomputable def Connected.metricSpace {V : Type*} {G : SimpleGraph V} (hG : G.Connected) : MetricSpace V where
  dist u v := (G.dist u v : ℝ)
  dist_self u := @SimpleGraph.Connected.metricSpace._proof_1 V G u
  dist_comm u v := @SimpleGraph.Connected.metricSpace._proof_2 V G u v
  dist_triangle u v w := @SimpleGraph.Connected.metricSpace._proof_3 V G hG u v w
  edist x y := ((NNReal.mk ((fun (u v : V) => (G.dist u v : ℝ)) x y) (@SimpleGraph.Connected.metricSpace._proof_8 V G hG x y) : ℝ≥0) : ℝ≥0∞)
  edist_dist := @SimpleGraph.Connected.metricSpace._proof_4 V G hG
  toUniformSpace := UniformSpace.ofDist (fun (u v : V) => (G.dist u v : ℝ)) (fun u => @SimpleGraph.Connected.metricSpace._proof_1 V G u)
    (fun u v => @SimpleGraph.Connected.metricSpace._proof_2 V G u v) (fun u v w => @SimpleGraph.Connected.metricSpace._proof_3 V G hG u v w)
  uniformity_dist := @SimpleGraph.Connected.metricSpace._proof_5 V G hG
  toBornology := Bornology.ofDist (fun (u v : V) => (G.dist u v : ℝ)) (fun u v => @SimpleGraph.Connected.metricSpace._proof_2 V G u v)
    (fun u v w => @SimpleGraph.Connected.metricSpace._proof_3 V G hG u v w)
  cobounded_sets := @SimpleGraph.Connected.metricSpace._proof_6 V G hG
  eq_of_dist_eq_zero := @SimpleGraph.Connected.metricSpace._proof_9 V G hG
end SimpleGraph
namespace BGW.PlaneTree
open BGW
theorem dfsEquiv._proof_1 : ∀ (t : BGW.PlaneTree) (i : Fin t.size), ↑i < t.vertices.length := by sorry -- construction hole
theorem dfsEquiv._proof_3 : ∀ (t : BGW.PlaneTree) (i : Fin t.size), t.IsVertex (t.vertices[i.val]'(dfsEquiv._proof_1 t i)) := by sorry -- construction hole
theorem dfsEquiv._proof_4 : ∀ (t : BGW.PlaneTree),
  (@Function.Injective (Fin t.size) t.Vertex fun i =>
    ⟨t.vertices[i.val]'(dfsEquiv._proof_1 t i), dfsEquiv._proof_3 t i⟩) ∧
  (@Function.Surjective (Fin t.size) t.Vertex fun i =>
    ⟨t.vertices[i.val]'(dfsEquiv._proof_1 t i), dfsEquiv._proof_3 t i⟩) := by sorry -- construction hole
noncomputable def dfsEquiv (t : PlaneTree) : Fin t.size ≃ t.Vertex :=
  Equiv.ofBijective (fun i => ⟨t.vertices[i.val]'(dfsEquiv._proof_1 t i), dfsEquiv._proof_3 t i⟩)
    (dfsEquiv._proof_4 t)
end BGW.PlaneTree
namespace BGW.Looptrees
open BGW BGW.PlaneTree
def childCount (τ : PlaneTree) (u : List ℕ) : ℕ :=
  ((τ.fringe? u).map PlaneTree.rootDegree).getD 0
@[ext] structure LoopPrimePoint (τ : PlaneTree) where
  val : τ.Vertex
def loopPrimeGraph (τ : PlaneTree) : SimpleGraph (LoopPrimePoint τ) :=
  SimpleGraph.fromRel fun x y =>
    (∃ p a, x.val.1 = p ++ [a] ∧ y.val.1 = p ++ [a + 1]) ∨
      y.val.1 = x.val.1 ++ [0] ∨
      (0 < childCount τ x.val.1 ∧ y.val.1 = x.val.1 ++ [childCount τ x.val.1 - 1])
theorem loopPrimeGraph_connected : ∀ (τ : BGW.PlaneTree), (BGW.Looptrees.loopPrimeGraph τ).Connected := by sorry -- construction hole
noncomputable instance LoopPrimePoint.instMetricSpace (τ : PlaneTree) :
    MetricSpace (LoopPrimePoint τ) :=
  (loopPrimeGraph_connected τ).metricSpace
end BGW.Looptrees
namespace BGW.Probability.RealWalk
open scoped Classical
def partialSum (ω : ℕ → ℝ) (m : ℕ) : ℝ := ∑ i ∈ Finset.range m, ω i
theorem iidLaw._proof_1 : ∀ (ν : MeasureTheory.ProbabilityMeasure ℝ),
  MeasureTheory.IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ => (ν : Measure ℝ)) := by sorry -- construction hole
noncomputable def iidLaw : MeasureTheory.ProbabilityMeasure ℝ → MeasureTheory.ProbabilityMeasure (ℕ → ℝ) :=
  fun ν =>
    Subtype.mk (Measure.infinitePi fun _ : ℕ => (ν : Measure ℝ)) (BGW.Probability.RealWalk.iidLaw._proof_1 ν)
noncomputable def sumLaw (ν : ProbabilityMeasure ℝ) (m : ℕ) : ProbabilityMeasure ℝ :=
  (iidLaw ν).map (fun ω : ℕ → ℝ => partialSum ω m)
noncomputable def scaledSumLaw (ν : ProbabilityMeasure ℝ) (B : ℕ → ℝ) (m : ℕ) :
    ProbabilityMeasure ℝ :=
  (sumLaw ν m).map (fun x : ℝ => x / B m)
end BGW.Probability.RealWalk
namespace BGW.Probability.RandomWalk
noncomputable def paretoJumpLaw {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    ProbabilityMeasure ℝ :=
  ⟨paretoMeasure γ β, isProbabilityMeasure_paretoMeasure hγ hβ⟩
end BGW.Probability.RandomWalk
namespace BGW.StableTrees
def IsCritical (μ : PMF ℕ) : Prop := ∑' j : ℕ, (j : ℝ≥0∞) * μ j = 1
end BGW.StableTrees
namespace BGW.StableTrees.Scalar
noncomputable def stableCF (α θ : ℝ) : ℂ := Complex.exp ((-(θ * Complex.I)) ^ (α : ℂ))
end BGW.StableTrees.Scalar
namespace BGW.StableTrees.Scalar
theorem stableDensity._proof_1 : (1 + 1).AtLeastTwo := by sorry -- construction hole
noncomputable def stableDensity (α x : ℝ) : ℝ :=
  1 / (realLit[2, stableDensity._proof_1] * Real.pi) *
    (∫ θ : ℝ, stableCF α θ * Complex.exp (-(θ * x * Complex.I))).re
end BGW.StableTrees.Scalar
namespace BGW.StableTrees
noncomputable def stepLaw (μ : PMF ℕ) : Measure ℤ :=
  μ.toMeasure.map (fun k : ℕ => (k : ℤ) - 1)
end BGW.StableTrees
namespace BGW.StableTrees.Attraction
def Aperiodic (μ : PMF ℕ) : Prop :=
  AddSubgroup.closure (((↑) : ℕ → ℤ) '' {j : ℕ | μ j ≠ 0}) = ⊤
instance isProbabilityMeasure_stepLaw : ∀ (μ : PMF ℕ), MeasureTheory.IsProbabilityMeasure (BGW.StableTrees.stepLaw μ) := by sorry -- construction hole
end BGW.StableTrees.Attraction
namespace BGW.Looptrees
theorem one_sub_toReal_offspringMean_pos : ∀ {μ : MeasureTheory.Measure ℕ},
  BGW.LocallyFinite.offspringMean μ < 1 → 0 < 1 - (BGW.LocallyFinite.offspringMean μ).toReal := by sorry -- construction hole
end BGW.Looptrees
namespace BGW.Looptrees
open BGW BGW.MetricMeasure
theorem circleGH._proof_1 (r : ℝ) (h : 0 < r) :
  @CompactSpace (ScaledMetric ⟨r, h⟩ (AddCircle (1 : ℝ)))
    (@ScaledMetric.instTopologicalSpace ⟨r, h⟩ (AddCircle (1 : ℝ))
      metricTopology[@NormedAddCommGroup.toMetricSpace _ (AddCircle.instNormedAddCommGroupReal 1)]) := by sorry -- construction hole
theorem circleGH._proof_2 : ∀ (r : ℝ) (h : 0 < r), Nonempty (BGW.MetricMeasure.ScaledMetric (Subtype.mk r h) (AddCircle (1 : ℝ))) := by sorry -- construction hole
theorem circleGH._proof_3 : @CompactSpace PUnit.{1} (metricTopology[instMetricSpacePUnit]) := by sorry -- construction hole
noncomputable def circleGH (r : ℝ) : GHSpace :=
  if h : 0 < r then
    @toGHSpace (ScaledMetric ⟨r, h⟩ (AddCircle (1 : ℝ))) _ (circleGH._proof_1 r h) (circleGH._proof_2 r h)
  else @toGHSpace PUnit.{1} _ circleGH._proof_3 _
local notation "oneRField" => @OfNat.ofNat ℝ (nat_lit 1)
  (@One.toOfNat1 ℝ Real.instField.toSemifield.toDivisionSemiring.toGroupWithZero.toDivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne)
local notation "zeroRField" => @OfNat.ofNat ℝ (nat_lit 0)
  (@Zero.toOfNat0 ℝ Real.instField.toSemifield.toDivisionSemiring.toGroupWithZero.toMonoidWithZero.toMulZeroOneClass.toMulZeroClass.toZero)
local notation "divRField" => @HDiv.hDiv ℝ ℝ ℝ
  (@instHDiv ℝ Real.instField.toSemifield.toDivisionSemiring.toGroupWithZero.toDivInvMonoid.toDiv)
theorem tailLoopPrimeGH._proof_1 (n : ℕ) :
  @LT.lt ℝ Real.partialOrder.toPreorder.toLT zeroRField
    (divRField oneRField (max (n : ℝ) 1)) := by sorry -- construction hole
theorem tailLoopPrimeGH._proof_2 (n : ℕ) (τ : BGW.PlaneTree) :
  CompactSpace (ScaledMetric ⟨oneRField / max (n : ℝ) 1, tailLoopPrimeGH._proof_1 n⟩ (LoopPrimePoint τ)) := by sorry -- construction hole
theorem tailLoopPrimeGH._proof_3 (n : ℕ) (τ : BGW.PlaneTree) :
  Nonempty (ScaledMetric ⟨oneRField / max (n : ℝ) 1, tailLoopPrimeGH._proof_1 n⟩ (LoopPrimePoint τ)) := by sorry -- construction hole
noncomputable def tailLoopPrimeGH (n : ℕ) (τ : PlaneTree) : GHSpace :=
  @toGHSpace (ScaledMetric ⟨oneRField / max (n : ℝ) 1, tailLoopPrimeGH._proof_1 n⟩ (LoopPrimePoint τ))
    _ (tailLoopPrimeGH._proof_2 n τ) (tailLoopPrimeGH._proof_3 n τ)
end BGW.Looptrees
namespace BGW.StableTrees
theorem stableLaw._proof_2 : (1 + 1).AtLeastTwo := by sorry -- construction hole
theorem stableLaw._proof_1 : ∀ (θ : ℝ),
  1 < θ ∧ θ ≤ 2 →
    @IsProbabilityMeasure ℝ Real.measurableSpace
      (volume.withDensity fun x => ENNReal.ofReal (BGW.StableTrees.Scalar.stableDensity θ x)) := by sorry -- construction hole
theorem stableLaw._proof_3 : MeasureTheory.IsProbabilityMeasure (MeasureTheory.Measure.dirac (0 : ℝ)) := by sorry -- construction hole
noncomputable def stableLaw (θ : ℝ) : ProbabilityMeasure ℝ :=
  if hθ : 1 < θ ∧ θ ≤ realLit[2, stableLaw._proof_2] then
    ⟨volume.withDensity (fun x => ENNReal.ofReal (Scalar.stableDensity θ x)), stableLaw._proof_1 θ hθ⟩
  else ⟨Measure.dirac 0, stableLaw._proof_3⟩
end BGW.StableTrees
namespace BGW.StableTrees
structure IsRealStableAttracted (ν : ProbabilityMeasure ℝ) (θ : ℝ) (B : ℕ → ℝ) : Prop where
  index_mem : 1 < θ ∧ θ ≤ 2
  pos : ∀ᶠ n in atTop, 0 < B n
  converges : Tendsto (fun n => BGW.Probability.RealWalk.scaledSumLaw ν B n) atTop (𝓝 (stableLaw θ))
end BGW.StableTrees
namespace BGW.StableTrees
theorem castLaw._proof_1 : ∀ (ν : MeasureTheory.Measure ℤ) [MeasureTheory.IsProbabilityMeasure ν],
  MeasureTheory.IsProbabilityMeasure (Measure.map (fun z : ℤ => (z : ℝ)) ν) := by sorry -- construction hole
noncomputable def castLaw : (ν : MeasureTheory.Measure ℤ) → [MeasureTheory.IsProbabilityMeasure ν] → MeasureTheory.ProbabilityMeasure ℝ :=
  fun ν [MeasureTheory.IsProbabilityMeasure ν] =>
    Subtype.mk (Measure.map (fun z : ℤ => (z : ℝ)) ν) (BGW.StableTrees.castLaw._proof_1 ν)
noncomputable def realOffspringStepLaw (μ : PMF ℕ) : ProbabilityMeasure ℝ :=
  castLaw (stepLaw μ)
end BGW.StableTrees
namespace MeasureTheory
theorem isSigmaSubadditive_projectiveFamilyContent.{u_1, u_2} : ∀ {ι : Type u_1} {α : ι → Type u_2} [inst : (i : ι) → MeasurableSpace (α i)]
  {P : (J : Finset ι) → MeasureTheory.Measure ((j : ↥J) → α ↑j)} [inst_1 : (i : ι) → TopologicalSpace (α i)]
  [∀ (i : ι), SecondCountableTopology (α i)]
  [∀ (i : ι), TopologicalSpace.IsCompletelyPseudoMetrizableSpace (α i)] [∀ (i : ι), BorelSpace (α i)]
  [∀ (I : Finset ι), MeasureTheory.IsFiniteMeasure (P I)] (hP : MeasureTheory.IsProjectiveMeasureFamily P),
  (MeasureTheory.projectiveFamilyContent hP).IsSigmaSubadditive := by sorry -- construction hole
theorem projectiveLimit._proof_1.{u_1, u_2} : ∀ {ι : Type u_2} {α : ι → Type u_1} [inst : ∀ i, MeasurableSpace (α i)],
    @LE.le (MeasurableSpace.{max u_2 u_1} (∀ i, α i)) (@Preorder.toLE (MeasurableSpace.{max u_2 u_1} (∀ i, α i))
      (@PartialOrder.toPreorder (MeasurableSpace.{max u_2 u_1} (∀ i, α i)) MeasurableSpace.instPartialOrder))
      MeasurableSpace.pi (MeasurableSpace.generateFrom.{max u_2 u_1} (measurableCylinders α)) := by sorry -- construction hole
noncomputable def projectiveLimit.{u_1,u_2} {ι : Type u_1} {α : ι → Type u_2} [∀ i, MeasurableSpace (α i)]
    [∀ i, TopologicalSpace (α i)] [∀ i, SecondCountableTopology (α i)]
    [∀ i, TopologicalSpace.IsCompletelyPseudoMetrizableSpace (α i)] [∀ i, BorelSpace (α i)] (P : ∀ J : Finset ι, Measure (Π j : J, α j)) [∀ i, IsFiniteMeasure (P i)] (hP : IsProjectiveMeasureFamily P) :
    Measure (Π i, α i) :=
  (projectiveFamilyContent hP).measure isSetSemiring_measurableCylinders projectiveLimit._proof_1 (isSigmaSubadditive_projectiveFamilyContent hP)
end MeasureTheory
namespace BGW.StableTrees
def Admissible (μ : PMF ℕ) (n : ℕ) : Prop := BGW.LocallyFinite.bienaymeLaw μ.toMeasure (BGW.LocallyFinite.sizeEvent n) ≠ 0
end BGW.StableTrees
namespace BGW.StableTrees.DiscreteForest
open scoped Classical
theorem exactTreeLaw._proof_1 : ∀ (μ : PMF ℕ) (n : ℕ),
  BGW.StableTrees.Admissible μ n →
    MeasureTheory.IsProbabilityMeasure
      (BGW.LocallyFinite.bienaymeLaw μ.toMeasure)[|BGW.LocallyFinite.sizeEvent n] := by sorry -- construction hole
theorem exactTreeLaw._proof_2 : MeasureTheory.IsProbabilityMeasure (MeasureTheory.Measure.dirac BGW.LocallyFinite.leaf) := by sorry -- construction hole
noncomputable def exactTreeLaw (μ : PMF ℕ) (n : ℕ) : ProbabilityMeasure BGW.LocallyFinite.Tree :=
  if h : Admissible μ n then ⟨(BGW.LocallyFinite.bienaymeLaw μ.toMeasure)[|BGW.LocallyFinite.sizeEvent n], exactTreeLaw._proof_1 μ n h⟩
  else ⟨Measure.dirac BGW.LocallyFinite.leaf, exactTreeLaw._proof_2⟩
end BGW.StableTrees.DiscreteForest
namespace BGW.ContinuumTrees.Coding
noncomputable def intervalMin (g : C(unitInterval, ℝ)) (s t : unitInterval) : ℝ := sInf (g '' Set.uIcc s t)
theorem codingDist._proof_1 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry -- construction hole
noncomputable def codingDist (g : C(unitInterval, ℝ)) (s t : unitInterval) : ℝ := g s + g t - realLit[2, codingDist._proof_1] * intervalMin g s t
theorem codingDist_self (g : C(unitInterval, ℝ)) (s : unitInterval) : codingDist g s s = 0 := by sorry -- construction hole
theorem codingDist_comm (g : C(unitInterval, ℝ)) (s t : unitInterval) : codingDist g s t = codingDist g t s := by sorry -- construction hole
theorem codingDist_triangle (g : C(unitInterval, ℝ)) (s t u : unitInterval) : codingDist g s u ≤ codingDist g s t + codingDist g t u := by sorry -- construction hole
end BGW.ContinuumTrees.Coding
namespace ProbabilityTheory
def brownianCovMatrix (I : Finset ℝ≥0) : Matrix I I ℝ := Matrix.of fun s t ↦ min s.1 t.1
theorem gaussianProjectiveFamily._proof_1 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry -- construction hole
noncomputable def gaussianProjectiveFamily (I : Finset ℝ≥0) : Measure (I → ℝ) := multivariateGaussian 0 (brownianCovMatrix I) |>.map
  (MeasurableEquiv.toLp (@OfNat.ofNat ℝ≥0∞ (nat_lit 2) (@instOfNatAtLeastTwo ℝ≥0∞ (nat_lit 2) _ gaussianProjectiveFamily._proof_1)) (I → ℝ)).symm
theorem isProjectiveMeasureFamily_gaussianProjectiveFamily : IsProjectiveMeasureFamily (α := fun _ ↦ ℝ) gaussianProjectiveFamily := by sorry -- construction hole
theorem gaussianLimit._proof_1 : ∀ (i : ℝ≥0), TopologicalSpace.IsCompletelyPseudoMetrizableSpace ℝ := by sorry -- construction hole
theorem gaussianLimit._proof_2 : ∀ (i : Finset ℝ≥0), IsFiniteMeasure (gaussianProjectiveFamily i) := by sorry -- construction hole
noncomputable def gaussianLimit : Measure (ℝ≥0 → ℝ) := @projectiveLimit ℝ≥0 (fun _ => ℝ) _ _ _ gaussianLimit._proof_1 _ gaussianProjectiveFamily
  gaussianLimit._proof_2 isProjectiveMeasureFamily_gaussianProjectiveFamily
end ProbabilityTheory
namespace ProbabilityTheory
theorem IsPreBrownianReal.exists_continuous_modification.{u_2} {Ω : Type u_2} {mΩ : MeasurableSpace Ω} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (h : IsPreBrownianReal X P) : ∃ Y : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (Y t)) ∧ (∀ t, Y t =ᵐ[P] X t)
      ∧ ∀ ω t (β : ℝ≥0) (_ : 0 < β) (_ : β < ⨆ n, (((n + 2 : ℕ) : ℝ) - 1) / (2 * (n + 2 : ℕ))), ∃ U ∈ 𝓝 t, ∃ C, HolderOnWith C β (Y · ω) U := by sorry -- construction hole
theorem IsPreBrownianReal.mk._proof_1 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry -- construction hole
protected noncomputable def IsPreBrownianReal.mk.{u_2} {Ω : Type u_2} {mΩ : MeasurableSpace Ω} {P : Measure Ω} (X : ℝ≥0 → Ω → ℝ)
    (h : IsPreBrownianReal X P) : ℝ≥0 → Ω → ℝ :=
  @Exists.choose (ℝ≥0 → Ω → ℝ) (fun Y => (∀ t, Measurable (Y t)) ∧ (∀ t, Y t =ᵐ[P] X t) ∧ ∀ ω t (β : ℝ≥0) (_ : 0 < β)
      (_ : β < ⨆ n, (((n + 2 : ℕ) : ℝ) - 1) / (realLit[2, IsPreBrownianReal.mk._proof_1] * (n + 2 : ℕ))), ∃ U ∈ 𝓝 t, ∃ C, HolderOnWith C β (Y · ω) U)
    h.exists_continuous_modification
def preBrownian : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := fun t ω ↦ ω t
theorem isPreBrownianReal_preBrownian : ProbabilityTheory.IsPreBrownianReal ProbabilityTheory.preBrownian ProbabilityTheory.gaussianLimit := by sorry -- construction hole
noncomputable
def brownian : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := isPreBrownianReal_preBrownian.mk
end ProbabilityTheory
namespace BGW.ContinuumTrees.BrownianBridge
def time (t : unitInterval) : ℝ≥0 := ⟨(t : ℝ), unitInterval.nonneg t⟩
theorem path._proof_1 (ω : ℝ≥0 → ℝ) : Continuous fun t : unitInterval => brownian (time t) ω - brownian 0 ω - (t : ℝ) * (brownian 1 ω - brownian 0 ω) := by sorry -- construction hole
noncomputable def path (ω : ℝ≥0 → ℝ) : C(unitInterval, ℝ) where
  toFun t := brownian (time t) ω - brownian 0 ω - (t : ℝ) * (brownian 1 ω - brownian 0 ω)
  continuous_toFun := path._proof_1 ω
end BGW.ContinuumTrees.BrownianBridge
namespace BGW.ContinuumTrees.Coding
structure Point (g : C(unitInterval, ℝ)) where
  time : unitInterval
theorem instPseudoMetricSpacePoint._proof_4 : ∀ (g : C(unitInterval, ℝ)) (s : Point g), codingDist g s.time s.time = 0 := by sorry -- construction hole
theorem instPseudoMetricSpacePoint._proof_5 : ∀ (g : C(unitInterval, ℝ)) (s t : Point g), codingDist g s.time t.time = codingDist g t.time s.time := by sorry -- construction hole
theorem instPseudoMetricSpacePoint._proof_6 : ∀ (g : C(unitInterval, ℝ)) (s t u : Point g),
    codingDist g s.time u.time ≤ codingDist g s.time t.time + codingDist g t.time u.time := by sorry -- construction hole
theorem instPseudoMetricSpacePoint._proof_7 : ∀ (g : C(unitInterval, ℝ)) (x y : Point g), 0 ≤ codingDist g x.time y.time := by sorry -- construction hole
set_option backward.privateInPublic.warn false in
open private dist_nonneg' from Mathlib.Topology.MetricSpace.Pseudo.Defs in
theorem instPseudoMetricSpacePoint._proof_1 : ∀ (g : C(unitInterval, ℝ)) (x y : Point g), ((NNReal.mk ((fun (s t : Point g) => codingDist g s.time t.time) x y)
    (dist_nonneg' (x := x) (y := y) (fun (s t : Point g) => codingDist g s.time t.time) (fun s => codingDist_self g s.time)
      (fun s t => codingDist_comm g s.time t.time) (fun s t u => codingDist_triangle g s.time t.time u.time)) : ℝ≥0) : ℝ≥0∞) =
    ENNReal.ofReal (codingDist g x.time y.time) := by sorry -- construction hole
theorem instPseudoMetricSpacePoint._proof_2 : ∀ (g : C(unitInterval, ℝ)), @uniformity (Point g) (UniformSpace.ofDist
    (fun (s t : Point g) => codingDist g s.time t.time) (fun s => codingDist_self g s.time) (fun s t => codingDist_comm g s.time t.time)
      (fun s t u => codingDist_triangle g s.time t.time u.time)) =
    ⨅ (ε : ℝ), ⨅ (_ : ε > 0), 𝓟 {p : Point g × Point g | codingDist g p.1.time p.2.time < ε} := by sorry -- construction hole
theorem instPseudoMetricSpacePoint._proof_3 : ∀ (g : C(unitInterval, ℝ)), (@Bornology.cobounded (Point g) (Bornology.ofDist
    (fun (s t : Point g) => codingDist g s.time t.time) (fun s t => codingDist_comm g s.time t.time)
      (fun s t u => codingDist_triangle g s.time t.time u.time))).sets =
    {s : Set (Point g) | ∃ (C : ℝ), ∀ x ∈ sᶜ, ∀ y ∈ sᶜ, codingDist g x.time y.time ≤ C} := by sorry -- construction hole
noncomputable instance instPseudoMetricSpacePoint (g : C(unitInterval, ℝ)) : PseudoMetricSpace (Point g) where
  dist s t := codingDist g s.time t.time
  dist_self := instPseudoMetricSpacePoint._proof_4 g
  dist_comm := instPseudoMetricSpacePoint._proof_5 g
  dist_triangle := instPseudoMetricSpacePoint._proof_6 g
  edist x y := ((NNReal.mk ((fun (s t : Point g) => codingDist g s.time t.time) x y) (instPseudoMetricSpacePoint._proof_7 g x y) : ℝ≥0) : ℝ≥0∞)
  edist_dist := instPseudoMetricSpacePoint._proof_1 g
  toUniformSpace := UniformSpace.ofDist (fun (s t : Point g) => codingDist g s.time t.time)
    (instPseudoMetricSpacePoint._proof_4 g) (instPseudoMetricSpacePoint._proof_5 g) (instPseudoMetricSpacePoint._proof_6 g)
  uniformity_dist := instPseudoMetricSpacePoint._proof_2 g
  toBornology := Bornology.ofDist (fun (s t : Point g) => codingDist g s.time t.time)
    (instPseudoMetricSpacePoint._proof_5 g) (instPseudoMetricSpacePoint._proof_6 g)
  cobounded_sets := instPseudoMetricSpacePoint._proof_3 g
abbrev Space (g : C(unitInterval, ℝ)) : Type := SeparationQuotient (Point g)
end BGW.ContinuumTrees.Coding
namespace BGW.Looptrees
open BGW BGW.StableTrees.DiscreteForest
def exactPlaneTreeLaw (μ : PMF ℕ) (n : ℕ) : ProbabilityMeasure PlaneTree :=
  (exactTreeLaw μ n).map finiteTreeOrLeaf
end BGW.Looptrees
namespace BGW.ContinuumTrees.Coding
theorem circularShift._proof_1 : ∀ (r t : ↑unitInterval), Int.fract ((r : ℝ) + (t : ℝ)) ∈ unitInterval := by sorry -- construction hole
noncomputable def circularShift : ↑unitInterval → ↑unitInterval → ↑unitInterval :=
  fun r t => Subtype.mk (Int.fract ((r : ℝ) + (t : ℝ))) (BGW.ContinuumTrees.Coding.circularShift._proof_1 r t)
end BGW.ContinuumTrees.Coding
namespace BGW.ContinuumTrees.Vervaat
open BGW.ContinuumTrees
theorem exists_firstMinimum : ∀ (g : C(↑unitInterval, ℝ)), ∃ r, IsLeast {t | g t = BGW.ContinuumTrees.Coding.intervalMin g 0 1} r := by sorry -- construction hole
noncomputable def firstMinimum (g : C(unitInterval, ℝ)) : unitInterval :=
  (exists_firstMinimum g).choose
theorem rotate._proof_1 : ∀ (g : C(↑unitInterval, ℝ)),
  g 0 = g 1 → ∀ (r : ↑unitInterval), Continuous fun t => g (BGW.ContinuumTrees.Coding.circularShift r t) := by sorry -- construction hole
noncomputable def rotate : (g : C(↑unitInterval, ℝ)) → g 0 = g 1 → ↑unitInterval → C(↑unitInterval, ℝ) :=
  fun g hloop r =>
    ContinuousMap.mk (fun t => g (BGW.ContinuumTrees.Coding.circularShift r t))
      (BGW.ContinuumTrees.Vervaat.rotate._proof_1 g hloop r)
theorem vervaat._proof_1 : ∀ (g : {g : C(unitInterval, ℝ) // g 0 = g 1}), g.val 0 = g.val 1 := by sorry -- construction hole
theorem vervaat._proof_2 : ∀ (g : {g : C(unitInterval, ℝ) // g 0 = g 1}),
  Continuous
    (⇑(BGW.ContinuumTrees.Vervaat.rotate (↑g) (BGW.ContinuumTrees.Vervaat.vervaat._proof_1 g)
          (BGW.ContinuumTrees.Vervaat.firstMinimum ↑g)) -
      fun t => BGW.ContinuumTrees.Coding.intervalMin (↑g) 0 1) := by sorry -- construction hole
noncomputable def vervaat : {g : C(unitInterval, ℝ) // g 0 = g 1} → C(↑unitInterval, ℝ) :=
  fun g =>
    ContinuousMap.mk
      (fun t =>
        (BGW.ContinuumTrees.Vervaat.rotate (↑g) (BGW.ContinuumTrees.Vervaat.vervaat._proof_1 g)
              (BGW.ContinuumTrees.Vervaat.firstMinimum ↑g))
            t -
          BGW.ContinuumTrees.Coding.intervalMin (↑g) 0 1)
      (BGW.ContinuumTrees.Vervaat.vervaat._proof_2 g)
end BGW.ContinuumTrees.Vervaat
namespace BGW.ContinuumTrees.VervaatBridge
open BGW.ContinuumTrees
theorem path._proof_1 : ∀ (ω : NNReal → ℝ),
  (BGW.ContinuumTrees.BrownianBridge.path ω) 0 = (BGW.ContinuumTrees.BrownianBridge.path ω) 1 := by sorry -- construction hole
noncomputable def path : (NNReal → ℝ) → C(↑unitInterval, ℝ) :=
  fun ω =>
    BGW.ContinuumTrees.Vervaat.vervaat
      (Subtype.mk (BGW.ContinuumTrees.BrownianBridge.path ω) (BGW.ContinuumTrees.VervaatBridge.path._proof_1 ω))
theorem law._proof_1 : MeasureTheory.IsProbabilityMeasure
  (MeasureTheory.Measure.map BGW.ContinuumTrees.VervaatBridge.path ProbabilityTheory.gaussianLimit) := by sorry -- construction hole
noncomputable def law : MeasureTheory.ProbabilityMeasure C(↑unitInterval, ℝ) :=
  Subtype.mk (MeasureTheory.Measure.map BGW.ContinuumTrees.VervaatBridge.path ProbabilityTheory.gaussianLimit)
    BGW.ContinuumTrees.VervaatBridge.law._proof_1
end BGW.ContinuumTrees.VervaatBridge
namespace PlanarMapBoundaryLooptrees
open BGW BGW.Looptrees BGW.MetricMeasure BGW.ContinuumTrees
instance instMeasurableSpaceGHSpace_planarMapBoundaryLooptrees : MeasurableSpace GHSpace := borel GHSpace
instance instBorelSpaceGHSpace_planarMapBoundaryLooptrees : BorelSpace GromovHausdorff.GHSpace := by sorry -- construction hole
theorem loopGH._proof_1 : ∀ (a : ℝ) (τ : BGW.PlaneTree) (ha : 0 < a),
  CompactSpace (BGW.MetricMeasure.ScaledMetric (Subtype.mk a ha) (BGW.Looptrees.LoopPrimePoint τ)) := by sorry -- construction hole
theorem loopGH._proof_2 : ∀ (a : ℝ) (τ : BGW.PlaneTree) (ha : 0 < a),
  Nonempty (BGW.MetricMeasure.ScaledMetric (Subtype.mk a ha) (BGW.Looptrees.LoopPrimePoint τ)) := by sorry -- construction hole
theorem loopGH._proof_3 : @CompactSpace PUnit.{1} (metricTopology[instMetricSpacePUnit]) := by sorry -- construction hole
noncomputable def loopGH (a : ℝ) (τ : BGW.PlaneTree) : GHSpace :=
  if ha : 0 < a then
    @toGHSpace (ScaledMetric ⟨a, ha⟩ (LoopPrimePoint τ)) _ (loopGH._proof_1 a τ ha) (loopGH._proof_2 a τ ha)
  else @toGHSpace PUnit.{1} _ loopGH._proof_3 _
theorem scaledBrownianCRTLaw._proof_1 : ContinuousConstSMul ℝ ℝ := by sorry -- construction hole
theorem scaledBrownianCRTLaw._proof_2 : ∀ (a : ℝ) (e : C(↑unitInterval, ℝ)), CompactSpace (BGW.ContinuumTrees.Coding.Space (smulPath[scaledBrownianCRTLaw._proof_1] a e)) := by sorry -- construction hole
theorem scaledBrownianCRTLaw._proof_3 : ∀ (a : ℝ) (e : C(↑unitInterval, ℝ)), Nonempty (SeparationQuotient (BGW.ContinuumTrees.Coding.Point (smulPath[scaledBrownianCRTLaw._proof_1] a e))) := by sorry -- construction hole
noncomputable def scaledBrownianCRTLaw (a : ℝ) : ProbabilityMeasure GHSpace :=
  VervaatBridge.law.map (fun e => @toGHSpace (Coding.Space (smulPath[scaledBrownianCRTLaw._proof_1] a e))
    _ (scaledBrownianCRTLaw._proof_2 a e) (scaledBrownianCRTLaw._proof_3 a e))
end PlanarMapBoundaryLooptrees
namespace PlanarMapBoundaryLooptrees
open BGW BGW.StableTrees
structure OffspringAssumptions (μ : PMF ℕ) : Prop where
  mass_zero : 0 < μ 0
  mass_zero_add_one : μ 0 + μ 1 < 1
  aperiodic : Attraction.Aperiodic μ
theorem GaussianNorming._proof_1 : (1 + 1).AtLeastTwo := by sorry -- construction hole
abbrev GaussianNorming (μ : PMF ℕ) (B : ℕ → ℝ) : Prop :=
  BGW.StableTrees.IsRealStableAttracted (BGW.StableTrees.realOffspringStepLaw μ) (realLit[2, GaussianNorming._proof_1]) B
noncomputable def offspringVariance (μ : PMF ℕ) : ℝ≥0∞ :=
  ∫⁻ k, ENNReal.ofReal (((k : ℝ) - 1) ^ 2) ∂μ.toMeasure
theorem kappa._proof_1 : (3 + 1).AtLeastTwo := by sorry -- construction hole
noncomputable def kappa (μ : PMF ℕ) : ℝ :=
  if offspringVariance μ = ⊤ then 1 / realLit[2, GaussianNorming._proof_1] else
    ((offspringVariance μ).toReal + realLit[4, kappa._proof_1] - μ.toMeasure.real {k | Even k}) /
      (realLit[2, GaussianNorming._proof_1] * (offspringVariance μ).toReal)
end PlanarMapBoundaryLooptrees
namespace PlanarMapBoundaryLooptrees
open BGW.Looptrees BGW.LocallyFinite BGW.Probability.RandomWalk BGW.Analysis.RegularVariation
/-- Theorem 1 (`thm:circle`). Let `μ` be an offspring law with `μ 0 > 0`, `μ 0 + μ 1 < 1`, mean
`m < 1` and tail `μ([i, ∞)) = L(i)/i^β` with `L` slowly varying and `β > 1`. The looptree of a
`BGW_μ` tree conditioned on having at least `n` vertices, with distances divided by `n`, converges
in distribution (Gromov–Hausdorff topology) to a circle whose circumference `J` is Pareto:
`P(J ≥ x) = ((1 - m)/x)^β` for `x ≥ 1 - m`. Aperiodicity of `μ` is not assumed. -/
theorem theorem1 (μ : PMF ℕ) (_hμ0 : 0 < μ 0) (_hμ01 : μ 0 + μ 1 < 1)
    (hm : offspringMean μ.toMeasure < 1) {β : ℝ} (hβ : 1 < β)
    (_htail : ∃ L : ℝ → ℝ, Measurable L ∧ (∀ x > 0, 0 < L x) ∧ SlowlyVarying L ∧
      ∀ i : ℕ, 1 ≤ i → μ.toMeasure.real (Ici i) = L i / (i : ℝ) ^ β) :
    Tendsto (fun n => (tailPlaneTreeLaw μ n).map (tailLoopPrimeGH n)) atTop
      (𝓝 ((paretoJumpLaw (lt_trans zero_lt_one hβ)
        (one_sub_toReal_offspringMean_pos hm)).map circleGH)) := by
  sorry -- statement
end PlanarMapBoundaryLooptrees
namespace PlanarMapBoundaryLooptrees
open BGW BGW.StableTrees BGW.Looptrees
/-- Theorem 2 (`thm:CRT`), corrected constant. Let `μ` be critical, aperiodic, with `μ 0 > 0` and
`μ 0 + μ 1 < 1`, and let `B` normalize the centered offspring sums to the Gaussian law of variance
two (`GaussianNorming`). The looptree of a `BGW_μ` tree conditioned on having `n` vertices, with
distances divided by `B n`, converges in law to the Brownian CRT coded by `κ_μ · √2 · e`. Correction: for finite variance the paper's constant `c_μ` is replaced by
`κ_μ = 2 c_μ / σ² = (σ² + 4 - μ(2ℤ₊)) / (2 σ²)`; for infinite variance `κ_μ = 1/2`, as printed. -/
theorem theorem2 (μ : PMF ℕ) (_hμ : OffspringAssumptions μ) (_hc : IsCritical μ)
    (B : ℕ → ℝ) (_hB : GaussianNorming μ B) :
    Tendsto (fun n => (exactPlaneTreeLaw μ n).map (loopGH (1 / B n))) atTop
      (𝓝 (scaledBrownianCRTLaw (kappa μ * Real.sqrt 2))) := by
  sorry -- statement
end PlanarMapBoundaryLooptrees
namespace BGW.Spine
open BGW.LocallyFinite
abbrev SpineStep := {p : ℕ × ℕ // 1 ≤ p.2 ∧ p.2 ≤ p.1}
/-- Definition hole. Comparator skips the value. `spineStepLaw_apply` fixes the atom masses. -/
noncomputable def spineStepLaw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) : PMF SpineStep := by
  sorry -- definition hole
theorem spineStepLaw_apply (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) (p : SpineStep) :
    spineStepLaw μ hm0 hmfin p = μ {p.1.1} / offspringMean μ := by
  sorry -- constraint on the definition hole
end BGW.Spine
namespace BGW.Spine
open BGW BGW.PlaneTree BGW.LocallyFinite
open scoped Classical
theorem trunkSteps._proof_4 : ∀ (τ : BGW.PlaneTree),
  ∀ i < τ.children.length,
    1 ≤ (τ.children.length, i + 1).2 ∧ (τ.children.length, i + 1).2 ≤ (τ.children.length, i + 1).1 := by sorry -- construction hole
theorem trunkSteps._unary._proof_1 : ∀ (τ : BGW.PlaneTree) (i : ℕ) (v : List ℕ) (hi : i < τ.children.length),
  @InvImage ((_ : PlaneTree) ×' List ℕ) ℕ (fun x y => x < y)
    (fun x => PSigma.casesOn x fun a _ => a.size) ⟨τ.children[i], v⟩ ⟨τ, i :: v⟩ := by sorry -- construction hole
abbrev trunkSteps.match_1.{u_1} (motive : PlaneTree → List ℕ → Sort u_1) (τ : PlaneTree) (u : List ℕ)
    (nil : (x : PlaneTree) → motive x [])
    (cons : (x : PlaneTree) → (i : ℕ) → (v : List ℕ) → motive x (i :: v)) : motive τ u :=
  List.casesOn (motive := fun v => motive τ v) u (nil τ) (fun i v => cons τ i v)
noncomputable def trunkSteps._unary : ((_ : PlaneTree) ×' List ℕ) → List SpineStep :=
  WellFounded.Nat.fix (fun x : (_ : PlaneTree) ×' List ℕ => PSigma.casesOn (motive := fun _ => ℕ) x fun t _ => t.size) fun x ih =>
    PSigma.casesOn (motive := fun x =>
      ((y : (_ : PlaneTree) ×' List ℕ) →
        InvImage (fun x₁ x₂ => x₁ < x₂) (fun x : (_ : PlaneTree) ×' List ℕ => PSigma.casesOn (motive := fun _ => ℕ) x fun t _ => t.size) y x →
        List SpineStep) → List SpineStep) x
      (fun t u ih =>
        trunkSteps.match_1 (fun t u =>
          ((y : (_ : PlaneTree) ×' List ℕ) →
            InvImage (fun x₁ x₂ => x₁ < x₂) (fun x : (_ : PlaneTree) ×' List ℕ => PSigma.casesOn (motive := fun _ => ℕ) x fun t _ => t.size) y ⟨t, u⟩ →
            List SpineStep) → List SpineStep) t u
          (fun _ _ => [])
          (fun t i v recur =>
            if hi : i < t.children.length then
              ⟨(t.children.length, i + 1), trunkSteps._proof_4 t i hi⟩ ::
                recur ⟨t.children[i], v⟩ (trunkSteps._unary._proof_1 t i v hi)
            else []) ih) ih
def trunkSteps (τ : PlaneTree) (u : List ℕ) : List SpineStep := trunkSteps._unary ⟨τ, u⟩
@[no_expose]
noncomputable def trunkStarLaw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) (h : ℕ) :
    Measure (Fin h → SpineStep) :=
  Measure.pi (fun _ : Fin h => (spineStepLaw μ hm0 hmfin).toMeasure)
theorem criticalTrunkStarLaw._proof_1 : ∀ (μ : PMF ℕ), BGW.StableTrees.IsCritical μ → BGW.LocallyFinite.offspringMean μ.toMeasure ≠ 0 := by sorry -- construction hole
theorem criticalTrunkStarLaw._proof_2 : ∀ (μ : PMF ℕ), BGW.StableTrees.IsCritical μ → BGW.LocallyFinite.offspringMean μ.toMeasure ≠ ⊤ := by sorry -- construction hole
noncomputable def criticalTrunkStarLaw : (μ : PMF ℕ) → BGW.StableTrees.IsCritical μ → (h : ℕ) → MeasureTheory.Measure (Fin h → BGW.Spine.SpineStep) :=
  fun μ hμ h =>
    BGW.Spine.trunkStarLaw μ.toMeasure (BGW.Spine.criticalTrunkStarLaw._proof_1 μ hμ)
      (BGW.Spine.criticalTrunkStarLaw._proof_2 μ hμ) h
end BGW.Spine
namespace PlanarMapBoundaryLooptrees
open BGW BGW.Spine BGW.Looptrees BGW.StableTrees BGW.LocallyFinite
set_option bootstrap.genMatcherCode false in
def trunkTree : List SpineStep → PlaneTree
  | [] => PlaneTree.leaf
  | s :: t =>
    PlaneTree.node (List.replicate (s.1.2 - 1) PlaneTree.leaf ++
      [trunkTree t] ++ List.replicate (s.1.1 - s.1.2) PlaneTree.leaf)
noncomputable def uniformMarkedTreeLaw (μ : PMF ℕ) (n : ℕ) : Measure (PlaneTree × ℕ) :=
  (exactPlaneTreeLaw μ n : Measure PlaneTree).prod (uniformOn (Iio n))
noncomputable def markedTrunkSteps (q : PlaneTree × ℕ) : List SpineStep :=
  if hi : q.2 < q.1.size then trunkSteps q.1 (q.1.dfsEquiv ⟨q.2, hi⟩).1 else []
noncomputable def markAtHeight (h : ℕ) : Set (PlaneTree × ℕ) :=
  {q | (markedTrunkSteps q).length = h}
noncomputable def uniformTrunkLaw (μ : PMF ℕ) (n : ℕ) : Measure PlaneTree :=
  (uniformMarkedTreeLaw μ n).map (fun q => trunkTree (markedTrunkSteps q))
noncomputable def conditionalTrunkLaw (μ : PMF ℕ) (n h : ℕ) : Measure PlaneTree :=
  ((uniformMarkedTreeLaw μ n)[| markAtHeight h]).map
    (fun q => trunkTree (markedTrunkSteps q))
noncomputable def sizeBiasedTrunkLaw (μ : PMF ℕ) (hc : IsCritical μ) (h : ℕ) :
    Measure PlaneTree :=
  (criticalTrunkStarLaw μ hc h).map (fun s => trunkTree (List.ofFn s))
noncomputable def spineHeight (B : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℕ :=
  ⌊t * ((n : ℝ) / B n)⌋₊
theorem rayleighLaw._proof_1 : (1 + 1).AtLeastTwo := by sorry -- construction hole
noncomputable def rayleighLaw : Measure ℝ :=
  volume.withDensity (fun t => if 0 ≤ t then ENNReal.ofReal (realLit[2, rayleighLaw._proof_1] * t * Real.exp (-t ^ 2)) else 0)
theorem rayleighTrunkLaw._proof_1 :
  @IsScalarTower ENNReal ENNReal ENNReal ennrealAlgebraSMul ennrealMulSMul ennrealAlgebraSMul := by sorry -- construction hole
noncomputable def rayleighTrunkLaw (μ : PMF ℕ) (hc : BGW.StableTrees.IsCritical μ)
    (B : ℕ → ℝ) (n : ℕ) : Measure BGW.PlaneTree :=
  Measure.sum fun h : ℕ =>
    @HSMul.hSMul ℝ≥0∞ _ _ (@instHSMul _ _ (selfMeasureSMul[rayleighTrunkLaw._proof_1]))
      (rayleighLaw {t | spineHeight B n t = h}) (sizeBiasedTrunkLaw μ hc h)
end PlanarMapBoundaryLooptrees
namespace PlanarMapBoundaryLooptrees
open BGW BGW.StableTrees
/-- Theorem 3 (i) (`thm:trunk2`). For fixed `t > 0` and `h = ⌊t n / B n⌋`, the total variation
distance between the trunk law of a uniform vertex of `T_n` conditioned to have height `h` and the
size-biased trunk law at height `h` tends to zero as `n` tends to infinity. Both laws are on the
underlying plane trees after forgetting the terminal vertex mark.
Reading: the paper's vertex of `T_n` at height `h` is the uniform vertex conditioned on its height,
as in the paper's proof (the tree-first reading is undefined when level `h` is empty). Mathlib's
`tvDist` is twice the paper's `d_TV`, hence `/ 2`. -/
theorem theorem3_i (μ : PMF ℕ) (_hμ : OffspringAssumptions μ) (hc : IsCritical μ)
    (B : ℕ → ℝ) (_hB : GaussianNorming μ B) (t : ℝ) (_ht : 0 < t) :
    Tendsto (fun n =>
      tvDist (conditionalTrunkLaw μ n (spineHeight B n t))
        (sizeBiasedTrunkLaw μ hc (spineHeight B n t)) / 2) atTop (𝓝 0) := by
  sorry -- statement
/-- Theorem 3 (ii) (`thm:trunk2`). The total variation distance between the trunk law of a uniform
vertex of the size-conditioned tree `T_n` and the mixture of size-biased trunk laws at heights
`⌊R n / B n⌋`, where `R` has density `2 x e^{-x²}` on `x ≥ 0`, tends to zero as `n` tends to
infinity. Both laws are on the underlying plane trees after forgetting the terminal vertex mark. -/
theorem theorem3_ii (μ : PMF ℕ) (_hμ : OffspringAssumptions μ) (hc : IsCritical μ)
    (B : ℕ → ℝ) (_hB : GaussianNorming μ B) :
    Tendsto (fun n => tvDist (uniformTrunkLaw μ n) (rayleighTrunkLaw μ hc B n) / 2) atTop (𝓝 0) := by
  sorry -- statement
end PlanarMapBoundaryLooptrees
namespace BGW.RandomMaps
abbrev OrbitClass {D : Type*} (f : Equiv.Perm D) :=
  Quotient (Equiv.Perm.SameCycle.setoid f)
def orbit {D : Type*} (f : Equiv.Perm D) (d : D) : OrbitClass f :=
  Quotient.mk (Equiv.Perm.SameCycle.setoid f) d
def RotationConnected {D : Type*} (α σ : Equiv.Perm D) : Prop :=
  ∀ d e : D, ∃ gs : List (Equiv.Perm D),
    (∀ g ∈ gs, g = α ∨ g = α.symm ∨ g = σ ∨ g = σ.symm) ∧
      (gs.foldl (fun x g => g x) d = e)
end BGW.RandomMaps
section
open scoped Classical
namespace BGW.RandomMaps
structure PlanarRotationSystem (m : ℕ) where
  edge : Equiv.Perm (Fin (2 * m))
  vertex : Equiv.Perm (Fin (2 * m))
  edge_involutive : ∀ d, edge (edge d) = d
  edge_fixedPointFree : ∀ d, edge d ≠ d
  connected : RotationConnected edge vertex
  genus_zero : Nat.card (OrbitClass vertex) +
    Nat.card (OrbitClass (edge.trans vertex)) = m + 2
noncomputable def PlanarRotationSystem.facePerm : {m : ℕ} → BGW.RandomMaps.PlanarRotationSystem m → Equiv.Perm (Fin (2 * m)) :=
  fun {m} R => Equiv.trans R.edge R.vertex
noncomputable def PlanarRotationSystem.faceDegree : {m : ℕ} → (R : BGW.RandomMaps.PlanarRotationSystem m) → BGW.RandomMaps.OrbitClass R.facePerm → ℕ :=
  fun {m} R f => Nat.card { d // BGW.RandomMaps.orbit R.facePerm d = f }
structure RawBoundaryMap (m : ℕ) where
  rotation : PlanarRotationSystem m
  rootDart : Fin (2 * m)
def RawBoundaryMapIso {m : ℕ} (R S : RawBoundaryMap m) : Prop :=
  ∃ (e : Fin (2 * m) ≃ Fin (2 * m))
    (_hα : ∀ d, e (R.rotation.edge d) = S.rotation.edge (e d))
    (_hσ : ∀ d, e (R.rotation.vertex d) = S.rotation.vertex (e d)),
    e R.rootDart = S.rootDart
theorem rawBoundaryMapIso_equivalence : ∀ (m : ℕ), Equivalence (@RawBoundaryMapIso m) := by sorry -- construction hole
def boundaryMapSetoid (m : ℕ) : Setoid (RawBoundaryMap m) where
  r := RawBoundaryMapIso
  iseqv := rawBoundaryMapIso_equivalence m
def BoundaryMap (m : ℕ) := Quotient (boundaryMapSetoid m)
namespace BoundaryMap
def ofRaw {m : ℕ} (R : RawBoundaryMap m) : BoundaryMap m := Quotient.mk _ R
theorem ofRaw_surjective {m : ℕ} : Function.Surjective (@ofRaw m) := by
  intro M
  exact Quotient.inductionOn M fun R => ⟨R, rfl⟩
protected def elim {m : ℕ} {α : Sort*} (f : RawBoundaryMap m → α)
    (h : ∀ R S, RawBoundaryMapIso R S → f R = f S) : BoundaryMap m → α :=
  Quotient.lift f (fun _ _ hRS => h _ _ hRS)
end BoundaryMap
noncomputable def RawBoundaryMap.IsExternal : {m : ℕ} → BGW.RandomMaps.RawBoundaryMap m → Fin (2 * m) → Prop :=
  fun {m} R d => R.rotation.facePerm.SameCycle (R.rotation.edge R.rootDart) d
noncomputable def RawBoundaryMap.externalFace : {m : ℕ} → (R : BGW.RandomMaps.RawBoundaryMap m) → BGW.RandomMaps.OrbitClass R.rotation.facePerm :=
  fun {m} R => BGW.RandomMaps.orbit R.rotation.facePerm (R.rotation.edge R.rootDart)
abbrev RawBoundaryMap.ExternalDart : {m : ℕ} → BGW.RandomMaps.RawBoundaryMap m → Type :=
  fun {m} R => { d // R.IsExternal d }
noncomputable def RawBoundaryMap.perimeter : {m : ℕ} → BGW.RandomMaps.RawBoundaryMap m → ℕ :=
  fun {m} R => Nat.card R.ExternalDart
abbrev RawBoundaryMap.ExteriorVertex : {m : ℕ} → BGW.RandomMaps.RawBoundaryMap m → Type :=
  fun {m} R => { v // ∃ d, R.IsExternal d ∧ BGW.RandomMaps.orbit R.rotation.vertex d = v }
end BGW.RandomMaps
end
namespace BGW.RandomMaps
open scoped Classical
theorem RawBoundaryMap.perimeter_eq_of_iso : ∀ {m : ℕ} (R : BGW.RandomMaps.RawBoundaryMap m) {S : BGW.RandomMaps.RawBoundaryMap m},
  BGW.RandomMaps.RawBoundaryMapIso R S → R.perimeter = S.perimeter := by sorry -- construction hole
noncomputable def BoundaryMap.perimeter : {m : ℕ} → BGW.RandomMaps.BoundaryMap m → ℕ :=
  fun {m} =>
    BGW.RandomMaps.BoundaryMap.elim BGW.RandomMaps.RawBoundaryMap.perimeter fun R x =>
      BGW.RandomMaps.RawBoundaryMap.perimeter_eq_of_iso R
end BGW.RandomMaps
namespace BGW.RandomMaps
noncomputable def RawBoundaryMap.scoopGraph : {m : ℕ} → (R : BGW.RandomMaps.RawBoundaryMap m) → SimpleGraph R.ExteriorVertex :=
  fun {m} R =>
    SimpleGraph.fromRel fun x y =>
      ∃ d : R.ExternalDart,
        BGW.RandomMaps.orbit R.rotation.vertex ↑d = ↑x ∧
          BGW.RandomMaps.orbit R.rotation.vertex (R.rotation.edge ↑d) = ↑y
theorem RawBoundaryMap.scoopGraph_connected : ∀ {m : ℕ} (R : BGW.RandomMaps.RawBoundaryMap m), R.scoopGraph.Connected := by sorry -- construction hole
end BGW.RandomMaps
namespace BGW.RandomMaps
open scoped Classical
abbrev OptionalBoundaryMap : Type :=
  Option ((Σ m : ℕ, BGW.RandomMaps.BoundaryMap m))
open scoped Classical in
def rawFillingWeight (q : ℕ → ℝ≥0) {m : ℕ} (R : RawBoundaryMap m) : ℝ≥0 :=
  ∏ f ∈ Finset.univ.erase R.externalFace,
    if Even (R.rotation.faceDegree f) then q (R.rotation.faceDegree f / 2) else 0
/-- Definition hole. Comparator skips the value. `fillingWeight_ofRaw` fixes it on representatives. -/
noncomputable def fillingWeight (q : ℕ → ℝ≥0) (M : Σ m, BoundaryMap m) : ℝ≥0 := by
  sorry -- definition hole
theorem fillingWeight_ofRaw (q : ℕ → ℝ≥0) {m : ℕ} (R : RawBoundaryMap m) :
    fillingWeight q ⟨m, BoundaryMap.ofRaw R⟩ = rawFillingWeight q R := by
  sorry -- constraint on the definition hole
/-- Definition hole. Comparator skips the value. The membership lemmas fix the exact perimeter event. -/
noncomputable def perimeterEvent (k : ℕ) : Set OptionalBoundaryMap := by
  sorry -- definition hole
theorem none_mem_perimeterEvent (k : ℕ) : none ∈ perimeterEvent k ↔ k = 0 := by
  sorry -- constraint on the definition hole
theorem some_mem_perimeterEvent (k : ℕ) (M : Σ m, BoundaryMap m) :
    some M ∈ perimeterEvent k ↔ M.2.perimeter = 2 * k := by
  sorry -- constraint on the definition hole
/-- Definition hole. Comparator skips the value. The membership lemmas fix the perimeter tail event. -/
noncomputable def atLeastPerimeterEvent (k : ℕ) : Set OptionalBoundaryMap := by
  sorry -- definition hole
theorem none_mem_atLeastPerimeterEvent (k : ℕ) : none ∈ atLeastPerimeterEvent k ↔ k = 0 := by
  sorry -- constraint on the definition hole
theorem some_mem_atLeastPerimeterEvent (k : ℕ) (M : Σ m, BoundaryMap m) :
    some M ∈ atLeastPerimeterEvent k ↔ 2 * k ≤ M.2.perimeter := by
  sorry -- constraint on the definition hole
end BGW.RandomMaps
namespace BGW.RandomMaps
abbrev RawBoundaryMap.exteriorMetricSpace {m : ℕ} (R : RawBoundaryMap m) :
    MetricSpace R.ExteriorVertex :=
  R.scoopGraph_connected.metricSpace
theorem rawScoopGH._proof_1 : ∀ {m : ℕ} (R : BGW.RandomMaps.RawBoundaryMap m), @CompactSpace R.ExteriorVertex R.exteriorMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by sorry -- construction hole
theorem rawScoopGH._proof_2 : ∀ {m : ℕ} (R : BGW.RandomMaps.RawBoundaryMap m), Nonempty R.ExteriorVertex := by sorry -- construction hole
noncomputable def rawScoopGH {m : ℕ} (R : RawBoundaryMap m) : GHSpace :=
  @toGHSpace R.ExteriorVertex R.exteriorMetricSpace (rawScoopGH._proof_1 R) (rawScoopGH._proof_2 R)
theorem rawScoopGH_eq_of_iso : ∀ {m : ℕ} {R S : BGW.RandomMaps.RawBoundaryMap m},
  BGW.RandomMaps.RawBoundaryMapIso R S → BGW.RandomMaps.rawScoopGH R = BGW.RandomMaps.rawScoopGH S := by sorry -- construction hole
def boundaryScoopGH {m : ℕ} : BoundaryMap m → GHSpace :=
  BoundaryMap.elim rawScoopGH fun _ _ => rawScoopGH_eq_of_iso
theorem scoopGH._proof_1 : @CompactSpace PUnit.{1} (metricTopology[instMetricSpacePUnit]) := by sorry -- construction hole
abbrev scoopGH.match_1.{u_1} (motive : OptionalBoundaryMap → Sort u_1) (M : OptionalBoundaryMap)
    (none : Unit → motive Option.none) (some : (N : Σ m, BoundaryMap m) → motive (Option.some N)) : motive M :=
  Option.casesOn (motive := fun M : OptionalBoundaryMap => motive M) M (none ()) (fun N => some N)
noncomputable def scoopGH (M : OptionalBoundaryMap) : GHSpace :=
  scoopGH.match_1 (fun _ => GHSpace) M (fun _ => @toGHSpace PUnit.{1} _ scoopGH._proof_1 _)
    (fun N => boundaryScoopGH N.2)
end BGW.RandomMaps
namespace BGW.RandomMaps
open scoped Classical
local instance optionalBoundaryMapFreeBaseMeasurableSpace : MeasurableSpace OptionalBoundaryMap := ⊤
abbrev ric17FreePerimeterWeight.match_1.{u_1} (motive : OptionalBoundaryMap → Sort u_1) (M : OptionalBoundaryMap)
    (none : Unit → motive Option.none) (some : (N : Σ m, BoundaryMap m) → motive (Option.some N)) : motive M :=
  Option.casesOn (motive := fun M : OptionalBoundaryMap => motive M) M (none ()) (fun N => some N)
noncomputable def ric17FreePerimeterWeight (q : ℕ → ℝ≥0) (r : ℝ≥0) (M : OptionalBoundaryMap) : ℝ≥0∞ :=
  ric17FreePerimeterWeight.match_1 (fun _ => ℝ≥0∞) M (fun _ => 1)
    (fun M => (r : ℝ≥0∞) ^ (M.2.perimeter / 2) * (fillingWeight q M : ℝ≥0∞))
theorem ric17FreePerimeterMeasure._proof_1 :
  @IsScalarTower ENNReal ENNReal ENNReal ennrealAlgebraSMul ennrealMulSMul ennrealAlgebraSMul := by sorry -- construction hole
noncomputable def ric17FreePerimeterMeasure (q : ℕ → ℝ≥0) (r : ℝ≥0) : Measure OptionalBoundaryMap :=
  Measure.sum fun M : OptionalBoundaryMap =>
    @HSMul.hSMul ℝ≥0∞ _ _ (@instHSMul _ _ (selfMeasureSMul[ric17FreePerimeterMeasure._proof_1]))
      (ric17FreePerimeterWeight q r M) (Measure.dirac M)
end BGW.RandomMaps
namespace PlanarMapBoundaryLooptrees
open BGW BGW.RandomMaps BGW.MetricMeasure BGW.StableTrees
open scoped BoundedContinuousFunction
instance instMeasurableSpaceOptionalBoundaryMap_planarMapBoundaryLooptrees : MeasurableSpace OptionalBoundaryMap := ⊤
def bCoeff (q : ℕ → ℝ≥0) (k : ℕ) : ℝ≥0 :=
  (Nat.choose (2 * k - 1) (k - 1) : ℝ≥0) * q k
def fq (q : ℕ → ℝ≥0) (x : ℝ≥0) : ℝ≥0∞ :=
  ∑' k : ℕ, ((bCoeff q (k + 1) * x ^ k : ℝ≥0) : ℝ≥0∞)
def fqSolutions (q : ℕ → ℝ≥0) : Set ℝ≥0 :=
  {x | 1 ≤ x ∧ fq q x = ((1 - x⁻¹ : ℝ≥0) : ℝ≥0∞)}
def IsAdmissible (q : ℕ → ℝ≥0) : Prop :=
  (fqSolutions q).Nonempty
def zq (q : ℕ → ℝ≥0) : ℝ≥0 :=
  sInf (fqSolutions q)
theorem rq._proof_1 : (3 + 1).AtLeastTwo := by sorry -- construction hole
def rq (q : ℕ → ℝ≥0) : ℝ≥0 :=
  ((nnLit[4, rq._proof_1]) * zq q)⁻¹
def meanProduct (q : ℕ → ℝ≥0) : ℝ≥0∞ :=
  ∑' k : ℕ, (((k : ℝ≥0) * bCoeff q (k + 1) * zq q ^ (k + 1) : ℝ≥0) : ℝ≥0∞)
theorem faceDegreeLaw._proof_1 :
  @IsScalarTower ENNReal ENNReal ENNReal ennrealAlgebraSMul ennrealMulSMul ennrealAlgebraSMul := by sorry -- construction hole
noncomputable def faceDegreeLaw (q : ℕ → ℝ≥0) : Measure ℕ :=
  Measure.sum fun j : ℕ =>
    @HSMul.hSMul ℝ≥0∞ _ _ (@instHSMul _ _ (selfMeasureSMul[faceDegreeLaw._proof_1]))
      ((↑(bCoeff q (j + 1) * zq q ^ j) : ℝ≥0∞) / fq q (zq q)) (Measure.dirac j)
def IsCriticalWeight (q : ℕ → ℝ≥0) : Prop :=
  IsAdmissible q ∧ meanProduct q = 1
def IsSubcriticalWeight (q : ℕ → ℝ≥0) : Prop :=
  IsAdmissible q ∧ meanProduct q < 1
def IsGenericCritical (q : ℕ → ℝ≥0) : Prop :=
  IsCriticalWeight q ∧ ∫⁻ j, ((j : ℝ≥0∞) ^ 2) ∂(faceDegreeLaw q) < ∞
theorem IsNonGenericCritical._proof_1 : (1 + 1).AtLeastTwo := by sorry -- construction hole
def IsNonGenericCritical (q : ℕ → ℝ≥0) (α : ℝ) : Prop :=
  IsCriticalWeight q ∧ 1 < α ∧ α < realLit[2, IsNonGenericCritical._proof_1] ∧
    ∃ (h : IsProbabilityMeasure ((faceDegreeLaw q).map fun j : ℕ =>
        (j : ℝ) - ∫ i, (i : ℝ) ∂(faceDegreeLaw q))) (B : ℕ → ℝ),
      BGW.StableTrees.IsRealStableAttracted ⟨_, h⟩ α B
def exactPerimeterLaw (q : ℕ → ℝ≥0) (k : ℕ) : Measure OptionalBoundaryMap :=
  (ric17FreePerimeterMeasure q 1)[|perimeterEvent k]
def atLeastPerimeterLaw (q : ℕ → ℝ≥0) (k : ℕ) : Measure OptionalBoundaryMap :=
  (ric17FreePerimeterMeasure q (rq q))[|atLeastPerimeterEvent k]
theorem ghScale._proof_1 : ∀ (c : ℝ) (X : GromovHausdorff.GHSpace) (h : 0 < c),
  CompactSpace (BGW.MetricMeasure.ScaledMetric (Subtype.mk c h) X.Rep) := by sorry -- construction hole
theorem ghScale._proof_2 : ∀ (c : ℝ) (X : GromovHausdorff.GHSpace) (h : 0 < c),
  Nonempty (BGW.MetricMeasure.ScaledMetric (Subtype.mk c h) X.Rep) := by sorry -- construction hole
theorem ghScale._proof_3 : @CompactSpace PUnit.{1} (metricTopology[instMetricSpacePUnit]) := by sorry -- construction hole
noncomputable def ghScale (c : ℝ) (X : GHSpace) : GHSpace :=
  if h : 0 < c then
    @toGHSpace (ScaledMetric ⟨c, h⟩ X.Rep) _ (ghScale._proof_1 c X h) (ghScale._proof_2 c X h)
  else @toGHSpace PUnit.{1} _ ghScale._proof_3 _
def scaledBoundaryLaw (P : Measure OptionalBoundaryMap) (s : ℝ) : Measure GHSpace :=
  P.map fun M => ghScale s (scoopGH M)
def ConvergesInDistribution {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (P : ℕ → Measure X) (L : Measure X) : Prop :=
  ∀ f : X →ᵇ ℝ, Tendsto (fun n => ∫ x, f x ∂P n) atTop (𝓝 (∫ x, f x ∂L))
end PlanarMapBoundaryLooptrees
namespace PlanarMapBoundaryLooptrees
open BGW.RandomMaps BGW.Looptrees
/-- Corollary 4 (`cor:ScalingDilute`), corrected law. For a critical weight sequence `q`, generic or
non-generic with parameter `α ∈ (3/2, 2)`, the boundary of a Boltzmann map conditioned on having
perimeter at least `2k`, with distances divided by `2k`, converges in distribution to a circle of
random circumference `J`, whose law is not a Dirac mass and is carried by `(0, ∞)`. Correction: the
map has Richier's free-perimeter law `P_{q, r_q}` (`atLeastPerimeterLaw`), not the paper's `P_q`. -/
theorem corollary4 (q : ℕ → ℝ≥0)
    (_hq : IsGenericCritical q ∨ ∃ α : ℝ, 3 / 2 < α ∧ α < 2 ∧ IsNonGenericCritical q α) :
    ∃ J : ProbabilityMeasure ℝ, (∀ c : ℝ, (J : Measure ℝ) ≠ Measure.dirac c) ∧
      (J : Measure ℝ) (Set.Iic 0) = 0 ∧
      ConvergesInDistribution
        (fun k => scaledBoundaryLaw (atLeastPerimeterLaw q k) (1 / (2 * k)))
        ((J : Measure ℝ).map circleGH) := by
  sorry -- statement
end PlanarMapBoundaryLooptrees
namespace PlanarMapBoundaryLooptrees
/-- Corollary 5 (`cor:ScalingSubcritical`). For a subcritical weight sequence `q`, the boundary of a
Boltzmann map conditioned on having perimeter `2k`, with distances divided by `√(2k)`, converges
in distribution to the Brownian CRT coded by `K · e` for some `K > 0`. The root face carries no
weight (`exactPerimeterLaw`); this is the paper's `P_q(· | #∂m = 2k)` whenever `q_k > 0`. -/
theorem corollary5 (q : ℕ → ℝ≥0) (_hq : IsSubcriticalWeight q) :
    ∃ K : ℝ, 0 < K ∧
      ConvergesInDistribution
        (fun k => scaledBoundaryLaw (exactPerimeterLaw q k) (1 / Real.sqrt (2 * k)))
        (scaledBrownianCRTLaw K : Measure GromovHausdorff.GHSpace) := by
  sorry -- statement
end PlanarMapBoundaryLooptrees
