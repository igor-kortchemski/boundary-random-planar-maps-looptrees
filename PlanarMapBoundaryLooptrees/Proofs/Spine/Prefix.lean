module

public import PlanarMapBoundaryLooptrees.Defs.Trunk
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

open BGW BGW.Spine BGW.StableTrees MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PlanarMapBoundaryLooptrees.Spine

/-- The probability mass function of one critical spinal step. -/
noncomputable def criticalSpineStepLaw (μ : PMF ℕ) (hc : IsCritical μ) : PMF SpineStep :=
  spineStepLaw μ.toMeasure
    (by rw [(isCritical_iff_offspringMean_eq_one μ).mp hc]; exact one_ne_zero)
    (by rw [(isCritical_iff_offspringMean_eq_one μ).mp hc]; exact ENNReal.one_ne_top)

/-- The probability mass function of one critical size-biased offspring degree. -/
noncomputable def criticalSpineDegreeLaw (μ : PMF ℕ) (hc : IsCritical μ) : PMF ℕ :=
  (criticalSpineStepLaw μ hc).map (fun p => p.1.1)

/-- The degree probabilities for a critical spinal step are the size-biased offspring masses. -/
theorem criticalSpineDegreeLaw_apply (μ : PMF ℕ) (hc : IsCritical μ) (k : ℕ) :
    criticalSpineDegreeLaw μ hc k = (k : ℝ≥0∞) * μ k := by
  rw [criticalSpineDegreeLaw, criticalSpineStepLaw, spineStepLaw_map_fst,
    sizeBiased_apply, (isCritical_iff_offspringMean_eq_one μ).mp hc, div_one,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

/-- The infinite spine is the product of the one-step critical law. -/
theorem infiniteSpineLaw_eq_infinitePi (μ : PMF ℕ) (hc : IsCritical μ) :
    infiniteSpineLaw μ hc =
      Measure.infinitePi (fun _ : ℕ => (criticalSpineStepLaw μ hc).toMeasure) := rfl

/-- Truncating the infinite spine at height `h` gives the independent trunk law. -/
theorem map_spinePrefix_eq_criticalTrunkStarLaw (μ : PMF ℕ) (hc : IsCritical μ) (h : ℕ) :
    (infiniteSpineLaw μ hc).map (fun (s : ℕ → SpineStep) (i : Fin h) => s i) =
      criticalTrunkStarLaw μ hc h := by
  rw [infiniteSpineLaw_eq_infinitePi,
    Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]
  apply Measure.ext_of_singleton
  intro s
  rw [Measure.pi_singleton, criticalTrunkStarLaw_apply_singleton, trunkWeight,
    List.map_ofFn, List.prod_ofFn]
  apply Finset.prod_congr rfl
  intro i _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), criticalSpineStepLaw,
    spineStepLaw_apply, (isCritical_iff_offspringMean_eq_one μ).mp hc, div_one,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rfl

/-- The detached forest has one terminal component and one for each nonspinal child. -/
theorem trunkLeaves_spinePrefix (s : ℕ → SpineStep) (h : ℕ) :
    trunkLeaves (spinePrefix s h) = 1 + ∑ i ∈ Finset.range h, ((s i).1.1 - 1) := by
  rw [spinePrefix, trunkLeaves, List.map_ofFn, List.sum_ofFn]
  exact congrArg (1 + ·) (Fin.sum_univ_eq_sum_range (fun i => (s i).1.1 - 1) h)

/-- The sum of the spinal degrees exceeds the detached forest's population by `h - 1`
in the corresponding additive identity. -/
theorem sizeBiasedDegreeSum_add_one (s : ℕ → SpineStep) (h : ℕ) :
    sizeBiasedDegreeSum s h + 1 = trunkLeaves (spinePrefix s h) + h := by
  rw [sizeBiasedDegreeSum, spinePrefix, trunkLeaves, List.map_ofFn, List.map_ofFn,
    List.sum_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply]
  have hstep (i : Fin h) : (s i).1.1 = ((s i).1.1 - 1) + 1 := by
    have := (s i).2
    omega
  conv_lhs => congr; rw [Finset.sum_congr rfl fun i _ => hstep i, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  omega

end PlanarMapBoundaryLooptrees.Spine
