module

public import PlanarMapBoundaryLooptrees.Proofs.Maps.Scoop.LaplaceTransfer
public import PlanarMapBoundaryLooptrees.Proofs.Maps.Scoop.TailVariation

/-! Regularly varying reduced offspring tails in the critical map regimes. -/

@[expose] public section

noncomputable section

open BGW BGW.LocallyFinite BGW.StableTrees BGW.StableTrees.Attraction
open BGW.Analysis.RegularVariation MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace PlanarMapBoundaryLooptrees.Maps.Scoop

variable {q : ℕ → ℝ≥0}

/-- The inclusive integer tail is obtained by shifting the strict real step tail. -/
theorem exists_reducedOffspring_tail_factor (hq : IsAdmissible q) {β : ℝ} (hβ : 0 < β)
    (h : IsRegVaryAtTop (fun x : ℝ => (stepLaw (reducedOffspring hq)).real
      {z : ℤ | x < (z : ℝ)}) (-β)) :
    ∃ L : ℝ → ℝ, Measurable L ∧ (∀ x > 0, 0 < L x) ∧ SlowlyVarying L ∧
      ∀ i : ℕ, 1 ≤ i → (reducedOffspring hq).toMeasure.real (Ici i) = L i / (i : ℝ) ^ β := by
  let ν := reducedOffspring hq
  let ξ := stepLaw ν
  let T (x : ℝ) := ξ.real {z : ℤ | x < (z : ℝ)}
  have hd := QuantileInversion.tailData_of_regVary ξ hβ h
  have hshift := isRegVaryAtTop_add_const h hd.nonneg (Or.inr hd.anti) (-2)
  obtain ⟨L, hL, hpos, hslow, hfactor⟩ := exists_slowlyVarying_factor hshift
    (fun x _ => hd.pos (x + -2)) (hd.anti.measurable.comp (measurable_id.add_const (-2)))
  refine ⟨L, hL, hpos, hslow, fun i hi => ?_⟩
  have hi' : 0 < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
  rw [← hfactor i hi']
  change ν.toMeasure.real (Ici i) = T ((i : ℝ) + -2)
  unfold T
  simp only [measureReal_def]
  rw [show ξ = stepLaw ν from rfl, stepLaw,
    Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  congr 2
  ext j
  change i ≤ j ↔ (i : ℝ) + -2 < ((j : ℤ) - 1 : ℤ)
  push_cast
  constructor
  · intro h
    have hh : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast h
    linarith
  · intro h
    by_contra! hji
    have hh : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast (show j + 1 ≤ i by omega)
    linarith

/-- A regularly varying reduced progeny tail yields the offspring tail factor and strict
subcriticality of the reduced law. -/
theorem reducedOffspring_tail_of_progeny_tail (hq : IsAdmissible q)
    (hN : offspringMean (reducedProgenyPMF hq).toMeasure ≠ ∞)
    {β : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2)
    (hTail : IsRegVaryAtTop (fun x : ℝ => (progenyIntegerLaw hq).real {n : ℤ | x < (n : ℝ)}) (-β)) :
    offspringMean (reducedOffspring hq).toMeasure < 1 ∧
      ∃ L : ℝ → ℝ, Measurable L ∧ (∀ x > 0, 0 < L x) ∧ SlowlyVarying L ∧
        ∀ i : ℕ, 1 ≤ i → (reducedOffspring hq).toMeasure.real (Ici i) = L i / (i : ℝ) ^ β :=
  ⟨reducedOffspring_mean_lt_one_of_finite_progeny hq hN,
    exists_reducedOffspring_tail_factor hq (zero_lt_one.trans hβ1)
      (reducedOffspring_step_tail_of_progeny_tail hq hN hβ1 hβ2 hTail)⟩

/-- For generic critical map weights the offspring tail has index minus three halves. -/
theorem reducedOffspring_tail_of_genericCritical (hq : IsGenericCritical q) :
    offspringMean (reducedOffspring hq.1.1).toMeasure < 1 ∧
      ∃ L : ℝ → ℝ, Measurable L ∧ (∀ x > 0, 0 < L x) ∧ SlowlyVarying L ∧
        ∀ i : ℕ, 1 ≤ i → (reducedOffspring hq.1.1).toMeasure.real (Ici i) =
          L i / (i : ℝ) ^ (3 / 2 : ℝ) := by
  obtain ⟨C, hC, hlimit⟩ := genericCritical_progenyTail_asymptotic hq
  exact reducedOffspring_tail_of_progeny_tail hq.1.1 (genericCritical_progenyMean_ne_top hq)
    (by norm_num) (by norm_num) (isRegVaryAtTop_of_tendsto_mul_rpow hC hlimit)

end PlanarMapBoundaryLooptrees.Maps.Scoop
