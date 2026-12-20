module

public import PlanarMapBoundaryLooptrees.Proofs.Common.MarkedTreeLaw
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

@[expose] public section

open BGW BGW.Spine BGW.StableTrees BGW.StableTrees.DiscreteForest BGW.Looptrees BGW.LocallyFinite
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarMapBoundaryLooptrees.Spine

attribute [local instance] _root_.planeTreeMeasurableSpace

local instance : MeasurableSpace (List SpineStep) := ⊤
local instance : MeasurableSingletonClass (List SpineStep) := ⟨fun _ => trivial⟩

private theorem exactPlaneTreeLaw_atom {μ : PMF ℕ} {n : ℕ} (hn : Admissible μ n)
    (τ : PlaneTree) :
    (exactPlaneTreeLaw μ n : Measure PlaneTree) {τ} =
      (bienaymeLaw μ.toMeasure)[|sizeEvent n] {τ.toLocallyFinite} := by
  rw [← exactTreeLaw_toMeasure μ n hn]
  change ((exactTreeLaw μ n : Measure LocallyFinite.Tree).map finiteTreeOrLeaf) {τ} = _
  rw [Measure.map_apply measurable_finiteTreeOrLeaf (measurableSet_singleton _)]
  apply measure_congr
  filter_upwards [Common.ae_exactTreeLaw_planeTree hn] with t ht
  simp only [Set.mem_preimage, Set.mem_singleton_iff, eq_iff_iff]
  exact ⟨fun h => (congrArg PlaneTree.toLocallyFinite h).symm.trans ht.1 |>.symm,
    fun h => by rw [h, finiteTreeOrLeaf_toLocallyFinite]⟩

private theorem uniformRank_trunkSteps (τ : PlaneTree) (l : List SpineStep) :
    uniformOn (Iio τ.size) {i | markedTrunkSteps (τ, i) = l} =
      (τ.size : ℝ≥0∞)⁻¹ *
        (Finset.univ.filter (fun v : τ.Vertex => trunkSteps τ v.1 = l)).card := by
  classical
  let A := (Finset.range τ.size).filter (fun i => markedTrunkSteps (τ, i) = l)
  have he : Iio τ.size ∩ {i | markedTrunkSteps (τ, i) = l} = (A : Set ℕ) := by
    ext i
    simp [A]
  have hs : Iio τ.size = (Finset.range τ.size : Set ℕ) := by ext i; simp
  rw [uniformOn, cond_apply measurableSet_Iio, he, hs, Measure.count_apply_finset,
    Measure.count_apply_finset, Finset.card_range]
  congr 1
  let e : (A : Set ℕ) ≃
      (Finset.univ.filter (fun v : τ.Vertex => trunkSteps τ v.1 = l) : Set τ.Vertex) :=
    { toFun := fun i =>
        let hi : i.val < τ.size := (Finset.mem_filter.mp i.property).1 |> Finset.mem_range.mp
        ⟨τ.dfsEquiv ⟨i.val, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [markedTrunkSteps, hi] using (Finset.mem_filter.mp i.property).2⟩⟩
      invFun := fun v =>
        let i := τ.dfsEquiv.symm v.val
        ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, by
          simpa [markedTrunkSteps, i.isLt, i] using (Finset.mem_filter.mp v.property).2⟩⟩
      left_inv := fun i => by simp
      right_inv := fun v => by simp }
  have hcard := Fintype.card_congr e
  change Fintype.card ↥A = Fintype.card ↥(Finset.univ.filter
    (fun v : τ.Vertex => trunkSteps τ v.1 = l)) at hcard
  rw [Fintype.card_coe, Fintype.card_coe] at hcard
  exact_mod_cast hcard

/-- The probability of a specified marked trunk at an admissible size, before forgetting
the marked branch. The quotient is the detached forest's weight divided by the size normalizer. -/
theorem uniformMarkedTreeLaw_trunkSteps_atom {μ : PMF ℕ} (hc : IsCritical μ)
    {n : ℕ} (hn : Admissible μ n) {h : ℕ} (s : Fin h → SpineStep) :
    uniformMarkedTreeLaw μ n {q | markedTrunkSteps q = List.ofFn s} =
      criticalTrunkStarLaw μ hc h {s} *
        forestWeight μ (trunkLeaves (List.ofFn s)) (n - h) /
          ((n : ℝ≥0∞) * bienaymeLaw μ.toMeasure (sizeEvent n)) := by
  classical
  rw [uniformMarkedTreeLaw, Measure.prod_apply (Set.to_countable _).measurableSet]
  have hrestrict : (exactPlaneTreeLaw μ n : Measure PlaneTree).restrict {τ | τ.size = n} =
      (exactPlaneTreeLaw μ n : Measure PlaneTree) :=
    Measure.restrict_eq_self_of_ae_mem (Common.ae_exactPlaneTreeLaw_size hn)
  rw [← hrestrict, lintegral_countable _ (Set.to_countable _),
    ← exactUniformVertex_trunkSteps_eq hc hn s, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro τ
  have ht : τ.val.size = n := τ.property
  change uniformOn (Iio n) {i | markedTrunkSteps (τ.val, i) = List.ofFn s} *
      (exactPlaneTreeLaw μ n : Measure PlaneTree) {τ.val} = _
  have hr := uniformRank_trunkSteps τ.val (List.ofFn s)
  rw [ht] at hr
  rw [exactPlaneTreeLaw_atom hn, hr]
  ac_rfl

/-- The density of the marked trunk at height `h` against the independent trunk law,
as a function of its detached forest's population. -/
noncomputable def trunkForestDensity (μ : PMF ℕ) (n h j : ℕ) : ℝ≥0∞ :=
  forestWeight μ j (n - h) / ((n : ℝ≥0∞) * bienaymeLaw μ.toMeasure (sizeEvent n))

/-- The law of the step list restricted to a specified height is the independent trunk law
weighted by the detached forest's size probability. -/
private theorem map_markedTrunkSteps_restrict {μ : PMF ℕ} (hc : IsCritical μ)
    {n : ℕ} (hn : Admissible μ n) (h : ℕ) :
    ((uniformMarkedTreeLaw μ n).restrict (markAtHeight h)).map markedTrunkSteps =
      ((criticalTrunkStarLaw μ hc h).withDensity
        (fun s => trunkForestDensity μ n h (trunkLeaves (List.ofFn s)))).map List.ofFn := by
  apply Measure.ext_of_singleton
  intro l
  have hm : MeasurableSet (markedTrunkSteps ⁻¹' {l}) := (Set.to_countable _).measurableSet
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    Measure.restrict_apply hm,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  by_cases hl : l.length = h
  · have hpre : markedTrunkSteps ⁻¹' {l} ∩ markAtHeight h = markedTrunkSteps ⁻¹' {l} := by
      apply Set.inter_eq_left.mpr
      intro q hq
      have hq' : markedTrunkSteps q = l := Set.mem_singleton_iff.mp hq
      simpa only [markAtHeight, Set.mem_ofPred_eq, hq'] using hl
    let s : Fin h → SpineStep := fun i => l[i.val]'(by rw [hl]; exact i.isLt)
    have hs : List.ofFn s = l := by
      subst h
      exact List.ofFn_getElem
    have hsingle : List.ofFn ⁻¹' {l} = ({s} : Set (Fin h → SpineStep)) := by
      ext t
      simp only [Set.mem_preimage, Set.mem_singleton_iff, ← hs]
      exact List.ofFn_injective.eq_iff
    rw [hpre, hsingle, withDensity_apply _ (measurableSet_singleton _), lintegral_singleton]
    have hatom := uniformMarkedTreeLaw_trunkSteps_atom hc hn s
    rw [hs] at hatom
    change uniformMarkedTreeLaw μ n {q | markedTrunkSteps q = l} = _
    rw [hatom, trunkForestDensity, hs]
    simp only [div_eq_mul_inv]
    ac_rfl
  · have hpre : markedTrunkSteps ⁻¹' {l} ∩ markAtHeight h = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro q hq
      have hq' : markedTrunkSteps q = l := Set.mem_singleton_iff.mp hq.1
      exact hl (hq' ▸ hq.2)
    have hempty : (List.ofFn : (Fin h → SpineStep) → List SpineStep) ⁻¹' {l} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro s hs
      have hs' := congrArg List.length (Set.mem_singleton_iff.mp hs)
      exact hl (by simpa only [List.length_ofFn] using hs'.symm)
    rw [hpre, hempty, measure_empty, measure_empty]

/-- Proposition 10 (`prop:bias`) in forest-weight form, for functionals that may retain
the distinguished branch through the entire trunk step list. -/
theorem lintegral_markedTrunkSteps {μ : PMF ℕ} (hc : IsCritical μ)
    {n : ℕ} (hn : Admissible μ n) (h : ℕ) (G : List SpineStep → ℝ≥0∞) :
    ∫⁻ q, (markAtHeight h).indicator (fun q => G (markedTrunkSteps q)) q
        ∂uniformMarkedTreeLaw μ n =
      ∫⁻ s, G (List.ofFn s) * trunkForestDensity μ n h (trunkLeaves (List.ofFn s))
        ∂criticalTrunkStarLaw μ hc h := by
  have hG : Measurable G := measurable_of_countable _
  rw [lintegral_indicator (Set.to_countable _).measurableSet,
    ← lintegral_map hG (measurable_of_countable _), map_markedTrunkSteps_restrict hc hn h,
    lintegral_map hG (measurable_of_countable _),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_of_countable _) (measurable_of_countable _)]
  apply lintegral_congr
  intro s
  exact mul_comm _ _

/-- The subprobability law of the unmarked trunk from marks of height `h`. -/
noncomputable def heightTrunkLaw (μ : PMF ℕ) (n h : ℕ) : Measure PlaneTree :=
  ((uniformMarkedTreeLaw μ n).restrict (markAtHeight h)).map
    (fun q => trunkTree (markedTrunkSteps q))

/-- The forest density represents the unmarked height-restricted law after forgetting the
distinguished branch. -/
theorem heightTrunkLaw_eq_map_withDensity {μ : PMF ℕ} (hc : IsCritical μ)
    {n : ℕ} (hn : Admissible μ n) (h : ℕ) :
    heightTrunkLaw μ n h =
      ((criticalTrunkStarLaw μ hc h).withDensity
        (fun s => trunkForestDensity μ n h (trunkLeaves (List.ofFn s)))).map
        (fun s => trunkTree (List.ofFn s)) := by
  change ((uniformMarkedTreeLaw μ n).restrict (markAtHeight h)).map
    (trunkTree ∘ markedTrunkSteps) = _
  rw [← Measure.map_map (f := markedTrunkSteps) (g := trunkTree)
      (measurable_of_countable _) (measurable_of_countable _),
    map_markedTrunkSteps_restrict hc hn h,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  rfl

end PlanarMapBoundaryLooptrees.Spine
