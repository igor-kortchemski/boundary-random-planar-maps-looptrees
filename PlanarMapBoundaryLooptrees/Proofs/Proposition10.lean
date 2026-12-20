module

public import PlanarMapBoundaryLooptrees.Defs.Offspring
public import PlanarMapBoundaryLooptrees.Defs.Trunk
import PlanarMapBoundaryLooptrees.Proofs.Spine.ExactDecomposition
import BGW.StableTrees.Scalar.ForestWalkBridge

@[expose] public section

open BGW BGW.Spine BGW.StableTrees BGW.StableTrees.DiscreteForest MeasureTheory Set
open scoped ENNReal

namespace PlanarMapBoundaryLooptrees

attribute [local instance] _root_.planeTreeMeasurableSpace

open BGW.LocallyFinite

private theorem exactSizeNormalizer_eq_walkLaw (μ : PMF ℕ) (n : ℕ) :
    (n : ℝ≥0∞) * bienaymeLaw μ.toMeasure (sizeEvent n) = walkLaw μ n {(-1 : ℤ)} := by
  have hf := forestWeight_one_eq_bienaymeLaw_sizeEvent μ.toMeasure n
  simp only [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)] at hf
  rw [← hf]
  simpa using Scalar.natCast_mul_forestWeight_eq_walkLaw μ (ℓ := 1) le_rfl n

/-- Proof of Proposition 10 (`prop:bias`) with walk endpoints minus the forest population
and minus one. -/
theorem proposition10_proof (μ : PMF ℕ) (_hμ : OffspringAssumptions μ)
    (hc : IsCritical μ) (n : ℕ) (hn : Admissible μ n) (h : ℕ) (F : PlaneTree → ℝ≥0∞) :
    ∫⁻ q, (markAtHeight h).indicator (fun q => F (trunkTree (markedTrunkSteps q))) q
        ∂uniformMarkedTreeLaw μ n =
      ∫⁻ s, (let Λ := trunkLeaves (List.ofFn s)
        F (trunkTree (List.ofFn s)) * (Λ : ℝ≥0∞) * walkLaw μ (n - h) {-(Λ : ℤ)} /
          (((n - h : ℕ) : ℝ≥0∞) * walkLaw μ n {(-1 : ℤ)})) ∂criticalTrunkStarLaw μ hc h := by
  rw [Spine.lintegral_markedTrunkSteps hc hn h (fun s => F (trunkTree s))]
  apply lintegral_congr
  intro s
  let j := trunkLeaves (List.ofFn s)
  let r := n - h
  let a := F (trunkTree (List.ofFn s))
  have hj : 1 ≤ j := one_le_trunkLeaves _
  change a * (forestWeight μ j r / ((n : ℝ≥0∞) * bienaymeLaw μ.toMeasure (sizeEvent n))) =
    (a * (j : ℝ≥0∞)) * walkLaw μ r {-(j : ℤ)} /
      ((r : ℝ≥0∞) * walkLaw μ n {(-1 : ℤ)})
  rw [exactSizeNormalizer_eq_walkLaw, mul_assoc a, ← Scalar.natCast_mul_forestWeight_eq_walkLaw μ hj]
  by_cases hr : r = 0
  · have hf := forestWeight_eq_zero_of_lt (fun k => μ k) (ℓ := j) (n := 0) (by omega)
    simp [hr, hf]
  · rw [mul_left_comm a, ENNReal.mul_div_mul_left _ _ (by exact_mod_cast hr) (by simp)]
    simp only [div_eq_mul_inv, mul_assoc]

end PlanarMapBoundaryLooptrees
