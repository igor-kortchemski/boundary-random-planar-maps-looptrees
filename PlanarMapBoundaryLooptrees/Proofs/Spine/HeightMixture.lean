module

public import PlanarMapBoundaryLooptrees.Proofs.Spine.Rayleigh

@[expose] public section

open BGW BGW.StableTrees MeasureTheory Set
open scoped ENNReal Function

namespace PlanarMapBoundaryLooptrees.Spine

attribute [local instance] _root_.planeTreeMeasurableSpace

/-- The different height fibers of any observation are disjoint. -/
theorem pairwiseDisjoint_fibers {α β : Type*} (f : α → β) :
    Pairwise (Disjoint on fun y : β => {x | f x = y}) := by
  intro i j hij
  exact disjoint_left.mpr fun x hi hj => hij (hi.symm.trans hj)

private theorem measurable_markedHeight :
    Measurable (fun q : PlaneTree × ℕ => (markedTrunkSteps q).length) :=
  measurable_of_countable _

/-- The trunk of a uniform mark is the sum of its restrictions to each height. -/
theorem uniformTrunkLaw_eq_sum_heightTrunkLaw (μ : PMF ℕ) (n : ℕ) :
    uniformTrunkLaw μ n = Measure.sum (heightTrunkLaw μ n) := by
  let f (q : PlaneTree × ℕ) := trunkTree (markedTrunkSteps q)
  apply Measure.ext
  intro E hE
  have hfE : MeasurableSet (f ⁻¹' E) := (measurable_of_countable f) hE
  rw [uniformTrunkLaw, Measure.map_apply (measurable_of_countable _) hE, Measure.sum_apply _ hE]
  change uniformMarkedTreeLaw μ n (f ⁻¹' E) =
    ∑' h, (((uniformMarkedTreeLaw μ n).restrict (markAtHeight h)).map f) E
  simp_rw [Measure.map_apply (measurable_of_countable f) hE, Measure.restrict_apply hfE]
  have he : f ⁻¹' E = ⋃ h, f ⁻¹' E ∩ markAtHeight h := by
    ext q
    simp only [mem_iUnion, mem_inter_iff]
    exact ⟨fun hq => ⟨(markedTrunkSteps q).length, hq, rfl⟩, fun ⟨_, hq, _⟩ => hq⟩
  conv_lhs => rw [he]
  apply measure_iUnion
  · intro i j hij
    exact (pairwiseDisjoint_fibers (fun q => (markedTrunkSteps q).length) hij).mono
      inter_subset_right inter_subset_right
  · exact fun h => hfE.inter (measurable_markedHeight (measurableSet_singleton h))

/-- The law of the unmarked uniform trunk is a probability at positive sizes. -/
theorem isProbabilityMeasure_uniformTrunkLaw (μ : PMF ℕ) {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (uniformTrunkLaw μ n) := by
  have := Common.isProbabilityMeasure_uniformMarkedTreeLaw μ hn
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
    inferInstance

/-- The part of the Rayleigh mixture at a deterministic height. -/
noncomputable def rayleighHeightTrunkLaw (μ : PMF ℕ) (hc : IsCritical μ)
    (B : ℕ → ℝ) (n h : ℕ) : Measure PlaneTree :=
  rayleighLaw {t | spineHeight B n t = h} • sizeBiasedTrunkLaw μ hc h

/-- Each Rayleigh mixture term has mass equal to its floor-cell probability. -/
theorem rayleighHeightTrunkLaw_univ (μ : PMF ℕ) (hc : IsCritical μ)
    (B : ℕ → ℝ) (n h : ℕ) :
    rayleighHeightTrunkLaw μ hc B n h univ = rayleighLaw {t | spineHeight B n t = h} := by
  have := isProbabilityMeasure_sizeBiasedTrunkLaw μ hc h
  rw [rayleighHeightTrunkLaw, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]

/-- The Rayleigh mixture is a probability, since its weights partition the time law. -/
theorem isProbabilityMeasure_rayleighTrunkLaw (μ : PMF ℕ) (hc : IsCritical μ)
    (B : ℕ → ℝ) (n : ℕ) : IsProbabilityMeasure (rayleighTrunkLaw μ hc B n) := by
  have := isProbabilityMeasure_rayleighLaw
  constructor
  change Measure.sum (rayleighHeightTrunkLaw μ hc B n) univ = 1
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [rayleighHeightTrunkLaw_univ]
  have hmeas (h : ℕ) : MeasurableSet {t | spineHeight B n t = h} :=
    measurable_spineHeight B n (measurableSet_singleton h)
  rw [← measure_iUnion (pairwiseDisjoint_fibers (spineHeight B n)) hmeas,
    show (⋃ h, {t | spineHeight B n t = h}) = univ by ext; simp, measure_univ]

/-- The Rayleigh mixture above the first `m` heights has the Rayleigh tail at the
right endpoint of those cells. -/
theorem rayleighHeightTrunkLaw_partial_tail (μ : PMF ℕ) (hc : IsCritical μ)
    {B : ℕ → ℝ} {n : ℕ} (hD : 0 < (n : ℝ) / B n) {m : ℕ} (hm : 0 < m) :
    1 - (∑ h ∈ Finset.range m, rayleighHeightTrunkLaw μ hc B n h).real univ =
      Real.exp (-((m : ℝ) / ((n : ℝ) / B n))^2) := by
  let F (t : ℝ) := spineHeight B n t
  let A := {t : ℝ | F t < m}
  have : IsProbabilityMeasure rayleighLaw := isProbabilityMeasure_rayleighLaw
  have hA : MeasurableSet A := measurable_spineHeight B n (Set.to_countable (Iio m)).measurableSet
  have hmeas (h : ℕ) : MeasurableSet {t | F t = h} :=
    measurable_spineHeight B n (measurableSet_singleton h)
  have he : A = ⋃ h ∈ Finset.range m, {t | F t = h} := by
    ext t
    simp only [A, mem_ofPred_eq, mem_iUnion, Finset.mem_range]
    exact ⟨fun ht => ⟨F t, ht, rfl⟩, fun ⟨h, hh, ht⟩ => ht ▸ hh⟩
  have hmass : (∑ h ∈ Finset.range m, rayleighHeightTrunkLaw μ hc B n h).real univ =
      rayleighLaw.real A := by
    rw [measureReal_def, Measure.finsetSum_apply]
    simp_rw [rayleighHeightTrunkLaw_univ]
    rw [measureReal_def, he, measure_biUnion_finset
      ((pairwiseDisjoint_fibers F).pairwiseDisjoint _) (fun h _ => hmeas h)]
  have he' : Aᶜ = Ici ((m : ℝ) / ((n : ℝ) / B n)) := by
    ext t
    change ¬ spineHeight B n t < m ↔ (m : ℝ) / ((n : ℝ) / B n) ≤ t
    rw [spineHeight, Nat.floor_lt' hm.ne', not_lt, div_le_iff₀ hD]
  have hcompl := measureReal_add_measureReal_compl (μ := rayleighLaw) hA
  rw [hmass, ← show rayleighLaw.real univ = 1 by simp [measureReal_def], ← hcompl, add_sub_cancel_left,
    he', measureReal_def, rayleighLaw_Ici (by positivity), ENNReal.toReal_ofReal (Real.exp_pos _).le]

end PlanarMapBoundaryLooptrees.Spine
