module

public import BGW.RandomMaps.ScoopLaw
public import BGW.StableTrees.RealAttraction
public import PlanarMapBoundaryLooptrees.Defs.Geometry

/-!
# Boltzmann maps, weight sequences and boundary laws (Section 5.2)

Definitions for Lemma 19 and Corollaries 4 and 5.

* Bipartite maps with a boundary are the library's `BGW.RandomMaps.OptionalBoundaryMap` (`none` is
  the vertex map `†`); a weight sequence is `q : ℕ → ℝ≥0`, `q k` being the weight of a face of
  degree `2k` (`q 0` is never used).
* `fq q x` is the function `f_q` of Section 5.2.2, `IsAdmissible q` the admissibility of `q`, and
  `zq q` the smallest solution `Z_q` of `f_q(x) = 1 - 1/x`.
* `IsCriticalWeight`, `IsSubcriticalWeight`, `IsGenericCritical`, `IsNonGenericCritical`: the
  classification of Section 5.2.2, in the analytic form of Marckert–Miermont: the two-type
  BGW tree of the Bouttier–Di Francesco–Guitter bijection has white offspring law geometric with
  parameter `f_q(Z_q)` and black (odd-height) offspring law `j ↦ b_{j+1} Z_q^j / f_q(Z_q)`, where
  `b_k = C(2k-1, k-1) q_k`; the product of the two means is `Z_q² f_q'(Z_q)`. Hence the tree (and
  the map) has infinite expected size iff `Z_q² f_q'(Z_q) = 1`, and the law of the degrees of the
  faces is the black offspring law `faceDegreeLaw q`.
* The laws of the boundary: `exactPerimeterLaw q k` (a Boltzmann map conditioned to have
  perimeter `2k`) and `atLeastPerimeterLaw q k` (perimeter at least `2k`, under Richier's
  free-perimeter law, the reading of the corrected Lemma 19).
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps BGW.Looptrees BGW.MetricMeasure BGW.StableTrees
open GromovHausdorff MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace PlanarMapBoundaryLooptrees

/-- Maps form a countable type; every set of maps is measurable. -/
scoped instance : MeasurableSpace OptionalBoundaryMap := ⊤

/-! ### Weight sequences -/

/-- `b_k = C(2k-1, k-1) q_k`, the coefficients of `f_q`. -/
def bCoeff (q : ℕ → ℝ≥0) (k : ℕ) : ℝ≥0 :=
  (Nat.choose (2 * k - 1) (k - 1) : ℝ≥0) * q k

/-- `f_q(x) = ∑_{k ≥ 1} C(2k-1, k-1) q_k x^{k-1}`, with value `∞` where the series diverges. -/
def fq (q : ℕ → ℝ≥0) (x : ℝ≥0) : ℝ≥0∞ :=
  ∑' k : ℕ, ((bCoeff q (k + 1) * x ^ k : ℝ≥0) : ℝ≥0∞)

/-- The positive solutions of `f_q(x) = 1 - 1/x`. Since `f_q ≥ 0`, every solution satisfies
`x ≥ 1`, where `1 - 1/x` is computed exactly in `ℝ≥0`. -/
def fqSolutions (q : ℕ → ℝ≥0) : Set ℝ≥0 :=
  {x | 1 ≤ x ∧ fq q x = ((1 - x⁻¹ : ℝ≥0) : ℝ≥0∞)}

/-- A weight sequence is admissible if `f_q(x) = 1 - 1/x` has a solution `x > 0`. -/
def IsAdmissible (q : ℕ → ℝ≥0) : Prop :=
  (fqSolutions q).Nonempty

/-- `Z_q`, the smallest solution of `f_q(x) = 1 - 1/x` (the infimum of the solutions). -/
def zq (q : ℕ → ℝ≥0) : ℝ≥0 :=
  sInf (fqSolutions q)

/-- `r_q = (4 Z_q)⁻¹`, the radius of convergence of the perimeter generating function `F`. -/
def rq (q : ℕ → ℝ≥0) : ℝ≥0 :=
  (4 * zq q)⁻¹

/-- `Z_q² f_q'(Z_q) = ∑_{k ≥ 1} (k-1) b_k Z_q^k`, the mean number of grandchildren of the root
in the two-type BGW tree of the BDG bijection (with value `∞` if the series diverges). -/
def meanProduct (q : ℕ → ℝ≥0) : ℝ≥0∞ :=
  ∑' k : ℕ, (((k : ℝ≥0) * bCoeff q (k + 1) * zq q ^ (k + 1) : ℝ≥0) : ℝ≥0∞)

/-- The offspring law of the vertices at odd height of the two-type BGW tree associated with a
Boltzmann map by the BDG bijection, `j ↦ b_{j+1} Z_q^j / f_q(Z_q)`: a black vertex with `j`
children corresponds to a face of degree `2(j+1)`. -/
def faceDegreeLaw (q : ℕ → ℝ≥0) : Measure ℕ :=
  Measure.sum fun j : ℕ =>
    (((bCoeff q (j + 1) * zq q ^ j : ℝ≥0) : ℝ≥0∞) / fq q (zq q)) • Measure.dirac j

/-- `q` is critical: admissible, and the expected number of vertices of the two-type tree
associated with a pointed Boltzmann map is infinite, i.e. `Z_q² f_q'(Z_q) = 1`. -/
def IsCriticalWeight (q : ℕ → ℝ≥0) : Prop :=
  IsAdmissible q ∧ meanProduct q = 1

/-- `q` is subcritical: admissible and not critical, i.e. `Z_q² f_q'(Z_q) < 1`. -/
def IsSubcriticalWeight (q : ℕ → ℝ≥0) : Prop :=
  IsAdmissible q ∧ meanProduct q < 1

/-- `q` is generic critical: critical, and the face-degree law has finite variance. -/
def IsGenericCritical (q : ℕ → ℝ≥0) : Prop :=
  IsCriticalWeight q ∧ ∫⁻ j, ((j : ℝ≥0∞) ^ 2) ∂(faceDegreeLaw q) < ∞

/-- `q` is non-generic critical with parameter `α ∈ (1, 2)`: critical, and the face-degree law is
in the domain of attraction of a stable law of index `α`: for some positive norming sequence,
the centered sums of i.i.d. face degrees, normalized, converge to the library's `α`-stable law. -/
def IsNonGenericCritical (q : ℕ → ℝ≥0) (α : ℝ) : Prop :=
  IsCriticalWeight q ∧ 1 < α ∧ α < 2 ∧
    ∃ (h : IsProbabilityMeasure ((faceDegreeLaw q).map fun j : ℕ =>
        (j : ℝ) - ∫ i, (i : ℝ) ∂(faceDegreeLaw q))) (B : ℕ → ℝ),
      IsRealStableAttracted ⟨_, h⟩ α B

/-! ### Laws of the boundary -/

/-- A Boltzmann map with weight sequence `q` conditioned to have perimeter `2k`: the weight of a
map of perimeter `2k` is the product of `q_{deg(f)/2}` over its faces other than the root face.
This is the paper's `P_q(· | #∂m = 2k)` whenever `q_k > 0` (the root-face factor `q_k` is
constant on the event and cancels; see `exactPerimeterLaw_eq_cond`), and it is also defined when
`q_k = 0`. -/
def exactPerimeterLaw (q : ℕ → ℝ≥0) (k : ℕ) : Measure OptionalBoundaryMap :=
  (ric17FreePerimeterMeasure q 1)[|perimeterEvent k]

/-- A map of Richier's free-perimeter Boltzmann law `P_{q, r_q}` (weight `r_q^{#∂m/2}` times the
product of `q_{deg(f)/2}` over the faces other than the root face), conditioned to have perimeter
at least `2k`. -/
def atLeastPerimeterLaw (q : ℕ → ℝ≥0) (k : ℕ) : Measure OptionalBoundaryMap :=
  (ric17FreePerimeterMeasure q (rq q))[|atLeastPerimeterEvent k]

/-- Scaling of a GH class: `c · X` multiplies all distances by `c > 0`; the one-point class for
`c ≤ 0` (convention, never used). -/
def ghScale (c : ℝ) (X : GHSpace) : GHSpace :=
  if h : 0 < c then toGHSpace (ScaledMetric ⟨c, h⟩ X.Rep) else toGHSpace PUnit.{1}

/-- The law of `s · ∂M` for a random map `M` of law `P`, where the boundary `∂M` is the set of
vertices of the root face with the graph distance of the boundary (the library's `scoopGH`;
`∂M` and `Scoop(M)` are the same metric space; `∂† ` is the one-point space). -/
def scaledBoundaryLaw (P : Measure OptionalBoundaryMap) (s : ℝ) : Measure GHSpace :=
  P.map fun M => ghScale s (scoopGH M)

/-- Moves the first child of the root to the last place: `[T₁, …, T_d] ↦ [T₂, …, T_d, T₁]`;
the one-vertex tree is unchanged. -/
def rotateRootChildren (t : PlaneTree) : PlaneTree :=
  PlaneTree.node (t.children.rotate 1)

/-- The plane tree encoding the scoop of a map, with Richier's root convention (Richier 2017,
Section 3.2): the tree of components of `Scoop(M)` is rooted at the origin of the root edge, the
component of the root edge being the first child of the root, and the map `†` is sent to the
one-vertex tree; the tree is then collapsed by the Janson–Stefánsson bijection. The library's
`BoundaryMap.scoopTree` roots the same tree at the target of the root edge; after the collapse
the two encodings differ by `rotateRootChildren`. The contracted looptree of `scoopPlaneTree M`
is `Scoop(M)` up to isometry, and it has `2k+1` vertices exactly when `M` has perimeter `2k`. -/
def scoopPlaneTree : OptionalBoundaryMap → PlaneTree
  | none => PlaneTree.leaf
  | some M => rotateRootChildren (BGW.Multitype.TwoType.jsCollapseEven M.2.scoopTree)

attribute [local instance] _root_.planeTreeMeasurableSpace in
/-- The law of a `BGW_ν` tree conditioned on having exactly `n` vertices, as a plane tree. -/
def treeExactLaw (ν : PMF ℕ) (n : ℕ) : Measure PlaneTree :=
  ((LocallyFinite.bienaymeLaw ν.toMeasure)[|LocallyFinite.sizeEvent n]).map finiteTreeOrLeaf

attribute [local instance] _root_.planeTreeMeasurableSpace in
/-- The law of a `BGW_ν` tree conditioned on having at least `n` vertices, as a plane tree. -/
def treeAtLeastLaw (ν : PMF ℕ) (n : ℕ) : Measure PlaneTree :=
  ((LocallyFinite.bienaymeLaw ν.toMeasure)[|Attraction.sizeGeEvent n]).map finiteTreeOrLeaf

/-- Convergence in distribution: the integrals of every bounded continuous function converge. -/
def ConvergesInDistribution {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (P : ℕ → Measure X) (L : Measure X) : Prop :=
  ∀ f : X →ᵇ ℝ, Tendsto (fun n => ∫ x, f x ∂P n) atTop (𝓝 (∫ x, f x ∂L))

/-- The law of the contracted looptree `Loopbar(T)` of a `BGW_ν` tree conditioned on having
exactly `n` vertices. -/
def loopBarExactLaw (ν : PMF ℕ) (n : ℕ) : Measure GHSpace :=
  ((LocallyFinite.bienaymeLaw ν.toMeasure)[|LocallyFinite.sizeEvent n]).map
    (contractedGH ∘ finiteTreeOrLeaf)

/-- The law of the contracted looptree `Loopbar(T)` of a `BGW_ν` tree conditioned on having at
least `n` vertices. -/
def loopBarAtLeastLaw (ν : PMF ℕ) (n : ℕ) : Measure GHSpace :=
  ((LocallyFinite.bienaymeLaw ν.toMeasure)[|Attraction.sizeGeEvent n]).map
    (contractedGH ∘ finiteTreeOrLeaf)

end PlanarMapBoundaryLooptrees
