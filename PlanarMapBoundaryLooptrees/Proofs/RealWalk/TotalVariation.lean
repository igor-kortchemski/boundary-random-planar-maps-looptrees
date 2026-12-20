module

public import PlanarMapBoundaryLooptrees.Proofs.RealWalk.SurvivalAsymptotic
import BGW.Probability.TotalVariation.Bounds

/-!
# Total variation for conditioned real increments
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open BGW.Probability.TotalVariation
open scoped ENNReal Topology

namespace PlanarMapBoundaryLooptrees.RealWalk

attribute [local instance] iidIncrements_isProbabilityMeasure

private theorem intersect_survivesUntil_eq {γ : ℝ} {n : ℕ} (S : Set (ℕ → ℝ)) :
    survivesUntil n ∩ (S ∩ goodIncrementsEvent γ n) = S ∩ goodIncrementsEvent γ n := by
  apply inter_eq_right.mpr
  intro ω hω k hk
  exact (mem_goodIncrementsEvent_iff.mp hω.2).1 k (by omega)

/-- On the good event the conditioned law and the good submeasure differ only by normalization. -/
theorem goodSubmeasure_real_apply_eq_conditioned {ν : ProbabilityMeasure ℝ} {γ β : ℝ}
    (hν : NegativeDriftTail ν γ β) (n : ℕ) {S : Set (ℕ → ℝ)} (hS : MeasurableSet S) :
    (goodSubmeasure ν γ n).real S =
      ((iidIncrements ν).real (survivesUntil n) /
        ((survivalSum ν).toReal * stepRightTail ν (γ * n))) *
        (conditionedIncrements ν n).real (S ∩ goodIncrementsEvent γ n) := by
  rw [goodSubmeasure_real_apply ν γ n hS, conditionedIncrements]
  have hc : ((iidIncrements ν)[| survivesUntil n]).real (S ∩ goodIncrementsEvent γ n) =
      ((iidIncrements ν).real (survivesUntil n))⁻¹ *
        (iidIncrements ν).real (S ∩ goodIncrementsEvent γ n) := by
    simp only [measureReal_def, cond_apply' (hS.inter (measurableSet_goodIncrementsEvent _ _)),
      intersect_survivesUntil_eq, ENNReal.toReal_mul, ENNReal.toReal_inv]
  rw [hc]
  have hP : (iidIncrements ν).real (survivesUntil n) ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨measure_survivesUntil_ne_zero hν.right_tail n, measure_ne_top _ _⟩
  field_simp

/-- The good submeasure yields a uniform discrepancy bound for every measurable event. -/
theorem abs_conditioned_sub_oneBigJump_le {ν : ProbabilityMeasure ℝ} {γ β : ℝ}
    (hν : NegativeDriftTail ν γ β) (n : ℕ) {S : Set (ℕ → ℝ)} (hS : MeasurableSet S) :
    |(conditionedIncrements ν n).real S - (oneBigJumpIncrements ν γ n).real S| ≤
      |(iidIncrements ν).real (survivesUntil n) /
        ((survivalSum ν).toReal * stepRightTail ν (γ * n)) - 1| +
        (1 - (goodSubmeasure ν γ n).real univ) := by
  let P := conditionedIncrements ν n
  let Q := oneBigJumpIncrements ν γ n
  let L := goodSubmeasure ν γ n
  let G := goodIncrementsEvent γ n
  let r := (iidIncrements ν).real (survivesUntil n) /
    ((survivalSum ν).toReal * stepRightTail ν (γ * n))
  let : IsProbabilityMeasure P := conditionedIncrements_isProbabilityMeasure hν.right_tail n
  let : IsProbabilityMeasure Q := oneBigJumpIncrements_isProbabilityMeasure hν n
  have hr : 0 ≤ r := div_nonneg measureReal_nonneg
    (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hd (A : Set (ℕ → ℝ)) (hA : MeasurableSet A) : L.real A = r * P.real (A ∩ G) :=
    goodSubmeasure_real_apply_eq_conditioned hν n hA
  have hupper (A : Set (ℕ → ℝ)) (hA : MeasurableSet A) :
      Q.real A - P.real A ≤ |r - 1| + (1 - L.real univ) := by
    have hcomp : L.real Aᶜ ≤ Q.real Aᶜ :=
      ENNReal.toReal_mono (measure_ne_top Q _) ((goodSubmeasure_le_oneBigJump hν n) _)
    have hsum : L.real A + L.real Aᶜ = L.real univ := by
      rw [hd A hA, hd Aᶜ hA.compl, hd univ MeasurableSet.univ, univ_inter, ← mul_add,
        inter_comm A G, ← sdiff_eq_compl_inter (s := G) (t := A),
        measureReal_inter_add_sdiff hA (measure_ne_top P G)]
    have hstay : L.real A ≤ r * P.real A :=
      (hd A hA).trans_le (mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_left) hr)
    have hratio : (r - 1) * P.real A ≤ |r - 1| :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) measureReal_nonneg).trans
        (mul_le_of_le_one_right (abs_nonneg _) measureReal_le_one)
    have htotal : Q.real A + Q.real Aᶜ = 1 := by
      rw [measureReal_add_measureReal_compl hA, probReal_univ]
    linarith
  have hp : P.real S + P.real Sᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hS, probReal_univ]
  have hq : Q.real S + Q.real Sᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hS, probReal_univ]
  exact abs_sub_le_iff.mpr ⟨by linarith [hupper Sᶜ hS.compl], hupper S hS⟩

/-- The conditioned and one-large-jump increment laws approach each other in total variation. -/
theorem tendsto_tvDist_conditioned_oneBigJump {ν : ProbabilityMeasure ℝ} {γ β : ℝ}
    (hν : NegativeDriftTail ν γ β) :
    Tendsto (fun n => tvDist (conditionedIncrements ν n) (oneBigJumpIncrements ν γ n))
      atTop (𝓝 0) := by
  have h := ((((tendsto_survival_ratio hν).sub_const 1).abs).add
    ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_goodSubmeasure_mass hν))).const_mul 2
  simp only [sub_self, abs_zero, add_zero, mul_zero] at h
  refine squeeze_zero (fun _ => tvDist_nonneg) (fun n => ?_) h
  let := conditionedIncrements_isProbabilityMeasure hν.right_tail n
  let := oneBigJumpIncrements_isProbabilityMeasure hν n
  exact tvDist_le_of_forall_set_prob _ _ _ (fun S hS => abs_conditioned_sub_oneBigJump_le hν n hS)

end PlanarMapBoundaryLooptrees.RealWalk
