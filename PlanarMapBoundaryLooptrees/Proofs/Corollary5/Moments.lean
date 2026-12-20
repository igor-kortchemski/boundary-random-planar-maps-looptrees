module

public import PlanarMapBoundaryLooptrees.Proofs.Corollary5.ProgenyGF
public import PlanarMapBoundaryLooptrees.Defs.Offspring
import PlanarMapBoundaryLooptrees.Proofs.Maps.Scoop.Moments
import PlanarMapBoundaryLooptrees.Proofs.Maps.Scoop.GeneratingFunctionMoments
import BGW.StableTrees.OffspringMean
import Mathlib.Analysis.PSeries

/-! The reduced offspring law of a subcritical map has critical finite-variance scaling. -/

@[expose] public section

open BGW BGW.LocallyFinite BGW.StableTrees Set
open scoped ENNReal NNReal

namespace PlanarMapBoundaryLooptrees.Corollary5

open Maps.Scoop Maps.Coefficients

/-- R5a. The probabilities of all odd total progeny sizes are bounded above and below by
positive multiples of the inverse three-halves power of the half-perimeter index plus one. -/
theorem reducedProgenyPMF_bounds {q : ℕ → ℝ≥0} (hq : IsSubcriticalWeight q) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ,
      c / ((k : ℝ) + 1) ^ (3 / 2 : ℝ) ≤ (reducedProgenyPMF hq.1 (2 * k + 1)).toReal ∧
        (reducedProgenyPMF hq.1 (2 * k + 1)).toReal ≤ C / ((k : ℝ) + 1) ^ (3 / 2 : ℝ) := by
  obtain ⟨c, hc, hlower⟩ := reducedProgenyPMF_lower hq
  let a := (freePartition q)⁻¹.toReal
  have ha : 0 < a := ENNReal.toReal_pos
    (ENNReal.inv_ne_zero.mpr (freePerimeter_admissibility hq.1).partition_ne_top)
    (ENNReal.inv_ne_top.mpr (freePerimeter_admissibility hq.1).partition_pos.ne')
  have hz : 0 < (zq q : ℝ) :=
    NNReal.coe_pos.mpr (zero_lt_one.trans_le (one_le_zq hq.1))
  have h0 : 0 < (reducedProgenyPMF hq.1 (2 * 0 + 1)).toReal := by
    apply ENNReal.toReal_pos _ (PMF.apply_ne_top _ _)
    rw [reducedProgenyPMF_apply]
    exact (bienaymeLaw_reducedOffspring_sizeEvent_pos hq.1 0).ne'
  refine ⟨min c (reducedProgenyPMF hq.1 (2 * 0 + 1)).toReal, a * (zq q : ℝ),
    lt_min hc h0, mul_pos ha hz, fun k => ⟨?_, ?_⟩⟩
  · obtain rfl | hk := Nat.eq_zero_or_pos k
    · simpa only [Nat.cast_zero, zero_add, Real.one_rpow, div_one] using
        min_le_right c (reducedProgenyPMF hq.1 (2 * 0 + 1)).toReal
    · have hk' : 0 < (k : ℝ) + 1 := by positivity
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hk',
        Real.rpow_one, ← Real.sqrt_eq_rpow]
      exact (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)).trans (hlower k hk)
  · rw [reducedProgenyPMF_apply, bienaymeLaw_reducedOffspring_sizeEvent,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal,
      mul_comm ((rq q : ℝ) ^ k), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (tilted_perimeterCoefficient_le hq.1 k) ha.le

/-- R5a. The total progeny of the reduced tree has infinite expectation. -/
theorem reducedProgenyMean_eq_top {q : ℕ → ℝ≥0} (hq : IsSubcriticalWeight q) :
    offspringMean (reducedProgenyPMF hq.1).toMeasure = ⊤ := by
  by_contra hfinite
  obtain ⟨c, _, hc, _, hbounds⟩ := reducedProgenyPMF_bounds hq
  let p := reducedProgenyPMF hq.1
  have hs := (hasSum_real_offspringMean p hfinite).summable.comp_injective
    (show Function.Injective (fun k : ℕ => 2 * k + 1) from fun i j h => by
      change 2 * i + 1 = 2 * j + 1 at h
      omega)
  have hharmonic : Summable (fun k : ℕ => c * (1 / ((k : ℝ) + 1))) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hs
    let x := (k : ℝ) + 1
    have hx : 0 < x := by dsimp [x]; positivity
    have hx1 : 1 ≤ x := by dsimp [x]; linarith only [Nat.cast_nonneg (α := ℝ) k]
    have hpow : x ^ (3 / 2 : ℝ) ≤ x ^ 2 := by
      simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hx1
        (show (3 / 2 : ℝ) ≤ (2 : ℕ) by norm_num)
    have hsize : x ≤ ((2 * k + 1 : ℕ) : ℝ) := by
      dsimp [x]
      push_cast
      linarith only [Nat.cast_nonneg (α := ℝ) k]
    calc
      _ = c / x ^ 2 * x := by
        change c * (1 / x) = _
        field_simp
      _ ≤ (p (2 * k + 1)).toReal * x := by
        apply mul_le_mul_of_nonneg_right _ hx.le
        exact (div_le_div_of_nonneg_left hc.le (Real.rpow_pos_of_pos hx _)
          hpow).trans (hbounds k).1
      _ ≤ _ := mul_le_mul_of_nonneg_left hsize ENNReal.toReal_nonneg
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff (f := fun k : ℕ => 1 / (k : ℝ)) 1).mp
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_mul_left_iff hc.ne').mp hharmonic

/-- R5d. The progeny PGF deficit in the subcritical map regime has a uniform square-root
lower bound on the half-open unit interval. -/
theorem progenyGF_sqrt_bound {q : ℕ → ℝ≥0} (hq : IsSubcriticalWeight q) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ Ico (0 : ℝ) 1,
      c * Real.sqrt (1 - z) ≤ 1 - progenyGF hq.1 z :=
  progenyGF_deficit_lower hq

/-- R5c. Subcritical Boltzmann map weights yield a critical reduced offspring law. -/
theorem reducedOffspring_critical {q : ℕ → ℝ≥0} (hq : IsSubcriticalWeight q) :
    IsCritical (reducedOffspring hq.1) :=
  (isCritical_iff_offspringMean_eq_one _).mpr (reducedOffspring_mean_eq_one_of_subcritical hq)

/-- R5e. The reduced offspring distribution has finite and strictly positive variance. -/
theorem reducedOffspring_variance {q : ℕ → ℝ≥0} (hq : IsSubcriticalWeight q) :
    0 < offspringVariance (reducedOffspring hq.1) ∧
      offspringVariance (reducedOffspring hq.1) < ⊤ :=
  reducedOffspring_variance_of_subcritical hq

end PlanarMapBoundaryLooptrees.Corollary5
