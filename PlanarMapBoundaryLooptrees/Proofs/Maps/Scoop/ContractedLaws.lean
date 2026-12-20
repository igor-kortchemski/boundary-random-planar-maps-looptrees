module

public import PlanarMapBoundaryLooptrees.Proofs.Maps.Scoop.Offspring
import all BGW.RandomMaps.ScoopLawAuxCell
import all BGW.RandomMaps.ScoopLawAuxPartition

/-! Exact and tail laws for the contracted looptree of the reduced offspring law. -/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps BGW.LocallyFinite BGW.StableTrees
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal PlanarMapBoundaryLooptrees

namespace PlanarMapBoundaryLooptrees.Maps.Scoop

open Coefficients

variable {q : ℕ → ℝ≥0}

private theorem normalize_restrict_smul {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} {s : Set α} {c : ℝ≥0∞}
    (hc : c ≠ 0) (hct : c ≠ ∞) (h : μ.restrict s = c • ν.restrict s) :
    μ[|s] = ν[|s] := by
  have hm : μ s = c * ν s := by
    rw [← Measure.restrict_apply_univ, h, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, hm, h, smul_smul]
  congr 1
  rw [ENNReal.mul_inv (Or.inl hc) (Or.inl hct), mul_comm c⁻¹, mul_assoc,
    ENNReal.inv_mul_cancel hc hct, mul_one]

/-- Q7. The conditional law on an exact cell is independent of every positive perimeter tilt. -/
theorem exactPerimeterLaw_eq_cond_freePerimeterMeasure (q : ℕ → ℝ≥0) {r : ℝ≥0} (hr : 0 < r)
    (k : ℕ) :
    exactPerimeterLaw q k = (ric17FreePerimeterMeasure q r)[|perimeterEvent k] := by
  symm
  exact normalize_restrict_smul (pow_ne_zero _ (ENNReal.coe_ne_zero.mpr hr.ne'))
    (ENNReal.pow_ne_top ENNReal.coe_ne_top) (freePerimeterMeasure_restrict_perimeterEvent q r k)

/-- Q8. At any exact even perimeter the scoop has the contracted looptree law conditioned
on the corresponding odd size. -/
theorem exactPerimeterLaw_map_scoopGH (hq : IsAdmissible q) (k : ℕ) :
    (exactPerimeterLaw q k).map scoopGH = loopBarExactLaw (reducedOffspring hq) (2 * k + 1) := by
  rw [exactPerimeterLaw_eq_cond_freePerimeterMeasure q (rq_pos hq)]
  apply map_cond_of_restrict_eq _ _ _ _ (((ric17Identification hq).a : ℝ≥0∞)⁻¹)
    measurable_scoopGH measurable_contractedGH_finiteTreeOrLeaf
  · exact free_raw_exact_restrict_eq q (rq q) (ric17Identification hq) (scoopTilt_sq q).symm k
  · exact (freePerimeterMeasure_perimeterEvent_pos hq k).ne'
  · rw [freePerimeterMeasure_perimeterEvent]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) (perimeterCoefficient_ne_top hq k)

/-- Q9. On a free-perimeter tail cell the scoop has the contracted looptree law conditioned
on the corresponding size tail. -/
theorem atLeastPerimeterLaw_map_scoopGH (hq : IsAdmissible q) (k : ℕ) :
    (atLeastPerimeterLaw q k).map scoopGH = loopBarAtLeastLaw (reducedOffspring hq) (2 * k + 1) := by
  let R := ric17Identification hq
  exact map_cond_of_restrict_eq _ _ _ _ (R.a : ℝ≥0∞)⁻¹
    measurable_scoopGH measurable_contractedGH_finiteTreeOrLeaf
    (free_raw_tail_restrict_eq q (rq q) R (scoopTilt_sq q).symm k)
    (freePerimeterMeasure_atLeastPerimeterEvent_pos hq k).ne'
    (freePerimeterMeasure_ne_top hq _)

end PlanarMapBoundaryLooptrees.Maps.Scoop
