module

public import PlanarMapBoundaryLooptrees.Proofs.Spine.ExactDecomposition
public import PlanarMapBoundaryLooptrees.Proofs.Spine.Prefix
import BGW.StableTrees.Scalar.ForestBounds

@[expose] public section

open BGW BGW.Spine BGW.StableTrees BGW.LocallyFinite Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace PlanarMapBoundaryLooptrees.Spine

attribute [local instance] _root_.planeTreeMeasurableSpace

/-- The independent critical trunk law is a probability law, including at height zero. -/
theorem isProbabilityMeasure_criticalTrunkStarLaw (μ : PMF ℕ) (hc : IsCritical μ) (h : ℕ) :
    IsProbabilityMeasure (criticalTrunkStarLaw μ hc h) := by
  rw [← map_spinePrefix_eq_criticalTrunkStarLaw, infiniteSpineLaw_eq_infinitePi]
  exact (Measure.isProbabilityMeasure_map_iff (Measurable.of_eval
    (f := fun (s : ℕ → SpineStep) (i : Fin h) => s i)
    fun i => measurable_pi_apply (i : ℕ)).aemeasurable).mpr inferInstance

/-- Forgetting the distinguished branch of the independent trunk preserves its total mass. -/
theorem isProbabilityMeasure_sizeBiasedTrunkLaw (μ : PMF ℕ) (hc : IsCritical μ) (h : ℕ) :
    IsProbabilityMeasure (sizeBiasedTrunkLaw μ hc h) := by
  have := isProbabilityMeasure_criticalTrunkStarLaw μ hc h
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_of_countable _).aemeasurable).mpr inferInstance

/-- The two normalizing factors in the real density are the size probability and the
height mesh `B n / n`. -/
noncomputable def scaledTrunkDensity (μ : PMF ℕ) (B : ℕ → ℝ) (n h j : ℕ) : ℝ :=
  ((n : ℝ) * forestMass μ j (n - h)) /
    ((n : ℝ) * B n * (bienaymeLaw μ.toMeasure).real (sizeEvent n))

private theorem trunkForestDensity_lt_top {μ : PMF ℕ} {n : ℕ} (hn : Admissible μ n) (h j : ℕ) :
    trunkForestDensity μ n h j < ⊤ := by
  unfold trunkForestDensity
  apply ENNReal.div_lt_top (Scalar.forestWeight_ne_top μ j (n - h))
  have hn0 := (Common.admissible_pos hn).ne'
  exact mul_ne_zero (by exact_mod_cast hn0) hn

/-- Multiplying the height-restricted trunk probability by the height scale gives an integral
of the scaled detached forest density. -/
theorem scaled_heightTrunkLaw_real {μ : PMF ℕ} (hc : IsCritical μ)
    {n : ℕ} (hn : Admissible μ n) (B : ℕ → ℝ) (h : ℕ) (E : Set PlaneTree) :
    ((n : ℝ) / B n) * (heightTrunkLaw μ n h).real E =
      ∫ s in (fun s => trunkTree (List.ofFn s)) ⁻¹' E,
        scaledTrunkDensity μ B n h (trunkLeaves (List.ofFn s)) ∂criticalTrunkStarLaw μ hc h := by
  let U : Set (Fin h → SpineStep) := (fun s => trunkTree (List.ofFn s)) ⁻¹' E
  have hU : MeasurableSet U := (Set.to_countable _).measurableSet
  have hE : MeasurableSet E := (Set.to_countable _).measurableSet
  rw [heightTrunkLaw_eq_map_withDensity hc hn h, measureReal_def,
    Measure.map_apply (measurable_of_countable _) hE]
  change ((n : ℝ) / B n) * ((criticalTrunkStarLaw μ hc h).withDensity
    (fun s => trunkForestDensity μ n h (trunkLeaves (List.ofFn s)))).real U = _
  rw [withDensity_real_apply_eq_integral (measurable_of_countable _).aemeasurable
    (ae_of_all _ fun s _ => trunkForestDensity_lt_top hn _ _) hU.nullMeasurableSet,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s
  simp only [trunkForestDensity, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    scaledTrunkDensity, forestMass, measureReal_def]
  ring

/-- The mass of a height-restricted trunk law is the probability of that height. -/
theorem heightTrunkLaw_univ (μ : PMF ℕ) (n h : ℕ) :
    heightTrunkLaw μ n h univ = uniformMarkedTreeLaw μ n (markAtHeight h) := by
  rw [heightTrunkLaw, Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ]

/-- At prescribed height the conditional trunk law is the normalized restricted trunk law. -/
theorem conditionalTrunkLaw_eq_smul (μ : PMF ℕ) (n h : ℕ) :
    conditionalTrunkLaw μ n h = (heightTrunkLaw μ n h univ)⁻¹ • heightTrunkLaw μ n h := by
  rw [conditionalTrunkLaw, ProbabilityTheory.cond, Measure.map_smul,
    heightTrunkLaw_univ, heightTrunkLaw]
  exact (measurable_of_countable _).aemeasurable

end PlanarMapBoundaryLooptrees.Spine
