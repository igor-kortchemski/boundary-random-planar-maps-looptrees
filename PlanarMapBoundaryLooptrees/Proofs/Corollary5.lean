module

public import PlanarMapBoundaryLooptrees.Defs.Maps
import PlanarMapBoundaryLooptrees.Proofs.Corollary5.Moments
import PlanarMapBoundaryLooptrees.Proofs.Corollary5.Scaling
import PlanarMapBoundaryLooptrees.Proofs.Corollary5.BoundaryLaw

/-! The exact-perimeter Brownian CRT limit of Corollary 5. -/

@[expose] public section

open BGW BGW.RandomMaps MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PlanarMapBoundaryLooptrees

open GromovHausdorff Set
open Corollary5 Maps.Scoop

private theorem reducedOffspring_evenMass {q : ℕ → ℝ≥0} (hq : IsAdmissible q) :
    (reducedOffspring hq).toMeasure.real {j | Even j} = 1 := by
  let e : Set ℕ := {j | Even j}
  let ν := reducedOffspring hq
  have he : ν.toMeasure eᶜ = 0 := by
    refine (measure_null_iff_singleton (to_countable eᶜ)).mpr fun j hj => ?_
    have hj' : ¬ Even j := hj
    have hodd : Odd j := Nat.not_even_iff_odd.mp hj'
    obtain ⟨i, rfl⟩ := hodd
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), reducedOffspring_odd]
  change ν.toMeasure.real e = 1
  have h := measureReal_add_measureReal_compl (μ := ν.toMeasure) (to_countable e).measurableSet
  rw [measureReal_def (s := eᶜ), he, ENNReal.toReal_zero, add_zero, probReal_univ] at h
  exact h

/-- Corollary 5 (cor:ScalingSubcritical). At square-root perimeter scale the boundary of
a subcritical Boltzmann map converges in distribution to a positive multiple of the Brownian CRT. -/
theorem corollary5_proof (q : ℕ → ℝ≥0) (_hq : IsSubcriticalWeight q) :
    ∃ K : ℝ, 0 < K ∧
      ConvergesInDistribution
        (fun k => scaledBoundaryLaw (exactPerimeterLaw q k) (1 / Real.sqrt (2 * k)))
        (scaledBrownianCRTLaw K : Measure GromovHausdorff.GHSpace) := by
  let μ := reducedOffspring _hq.1
  let σ := Real.sqrt (offspringVariance μ).toReal
  have hv := reducedOffspring_variance _hq
  have hσ : 0 < σ := Real.sqrt_pos.mpr (ENNReal.toReal_pos hv.1.ne' hv.2.ne)
  let K := ((offspringVariance μ).toReal + 1) / (2 * σ)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  have hne : μ 1 ≠ 1 := by simp [μ, reducedOffspring_one]
  have ht := contracted_crt_perimeter_scale (reducedOffspring_critical _hq) hne hv
    (reducedOffspring_admissible_odd _hq.1)
  rw [reducedOffspring_evenMass _hq.1] at ht
  have hscale : 2 / σ * (1 / 4 * ((offspringVariance μ).toReal + 1)) = K := by
    dsimp only [K]
    field_simp
    ring
  change Filter.Tendsto _ Filter.atTop (nhds (scaledBrownianCRTLaw
    (2 / σ * (1 / 4 * ((offspringVariance μ).toReal + 1))))) at ht
  rw [hscale] at ht
  intro f
  simpa only [scaledBoundaryLaw_eq_contracted _hq.1] using
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht) f

end PlanarMapBoundaryLooptrees
