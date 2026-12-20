module

public import PlanarMapBoundaryLooptrees.Proofs.RealWalk.GoodEvent

/-!
# Common mass on the good event

For a good path the unique large jump identifies its mixture component among the indices below n.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace PlanarMapBoundaryLooptrees.RealWalk

attribute [local instance] iidIncrements_isProbabilityMeasure

/-- The good-event part of the iid law, normalized by the survival sum and jump tail. -/
@[expose] noncomputable def goodSubmeasure (ν : ProbabilityMeasure ℝ) (γ : ℝ) (n : ℕ) :
    Measure (ℕ → ℝ) :=
  (survivalSum ν * (ν : Measure ℝ) (Ici (γ * n)))⁻¹ •
    (iidIncrements ν).restrict (goodIncrementsEvent γ n)

/-- On the good event the truncated mixture is exactly the normalized iid restriction. -/
theorem goodSubmeasure_apply_eq_sum {ν : ProbabilityMeasure ℝ} {β γ : ℝ}
    (hν : NegativeDriftTail ν γ β) (n : ℕ) {S : Set (ℕ → ℝ)} (hS : MeasurableSet S) :
    goodSubmeasure ν γ n S = ∑ k ∈ Finset.range n,
      jumpWeight ν k * spliceLaw ν k (γ * n) (S ∩ goodIncrementsEvent γ n) := by
  let μ := iidIncrements ν
  let G := goodIncrementsEvent γ n
  let D k := (S ∩ G) ∩ jumpPrefixEvent k (γ * n)
  have hG := measurableSet_goodIncrementsEvent γ n
  have hD (k : ℕ) : MeasurableSet (D k) := (hS.inter hG).inter (measurableSet_jumpPrefixEvent _ _)
  have hd : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint D := by
    intro k hk j hj hne
    refine disjoint_left.mpr fun ω hω hω' => ?_
    have hk' : k < n := Finset.mem_range.mp hk
    have hj' : j < n := Finset.mem_range.mp hj
    obtain ⟨i, _, hi⟩ := (mem_goodIncrementsEvent_iff.mp hω.1.2).2
    exact hne ((hi k ⟨hk', hω.2.2⟩).trans (hi j ⟨hj', hω'.2.2⟩).symm)
  have hu : ⋃ k ∈ Finset.range n, D k = S ∩ G := by
    ext ω
    constructor
    · intro h
      exact (mem_iUnion₂.mp h).choose_spec.choose_spec.1
    · intro h
      obtain ⟨k, hk, _⟩ := (mem_goodIncrementsEvent_iff.mp h.2).2
      refine mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk.1, h, ?_, hk.2⟩
      exact fun i hi => (mem_goodIncrementsEvent_iff.mp h.2).1 i (by omega)
  have hsum : ∑ k ∈ Finset.range n, μ (D k) = μ (S ∩ G) :=
    (measure_biUnion_finset hd (fun k _ => hD k)).symm.trans (congrArg μ hu)
  rw [goodSubmeasure, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hS]
  change _ * μ (S ∩ G) = _
  rw [← hsum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hp := measure_survivesUntil_ne_zero hν.right_tail (k + 1)
  have he := survivalSum_ne_top ν hν.integrable (hν.mean ▸ neg_lt_zero.mpr hν.drift_pos)
  have he0 := ne_of_gt (zero_lt_one.trans_le (one_le_survivalSum ν))
  rw [jumpWeight, spliceLaw_eq_smul_restrict, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply (hS.inter hG), ENNReal.mul_inv
      (Or.inl he0) (Or.inl he)]
  change (survivalSum ν)⁻¹ * ((ν : Measure ℝ) (Ici (γ * n)))⁻¹ * μ (D k) =
    μ (survivesUntil (k + 1)) / survivalSum ν *
      ((μ (survivesUntil (k + 1)))⁻¹ * ((ν : Measure ℝ) (Ici (γ * n)))⁻¹ * μ (D k))
  rw [div_eq_mul_inv]
  calc
    _ = (μ (survivesUntil (k + 1)) * (μ (survivesUntil (k + 1)))⁻¹) *
        (survivalSum ν)⁻¹ * ((ν : Measure ℝ) (Ici (γ * n)))⁻¹ * μ (D k) := by
          rw [ENNReal.mul_inv_cancel hp (measure_ne_top μ _), one_mul]
    _ = _ := by simp only [mul_assoc, mul_comm, mul_left_comm]

/-- The good submeasure is dominated by the full one-large-jump mixture. -/
theorem goodSubmeasure_le_oneBigJump {ν : ProbabilityMeasure ℝ} {β γ : ℝ}
    (hν : NegativeDriftTail ν γ β) (n : ℕ) :
    goodSubmeasure ν γ n ≤ oneBigJumpIncrements ν γ n := by
  apply Measure.le_iff.2
  intro S hS
  rw [goodSubmeasure_apply_eq_sum hν n hS, oneBigJumpIncrements_eq_sum,
    Measure.sum_apply _ hS]
  simp only [Measure.smul_apply, smul_eq_mul]
  have h (k : ℕ) : jumpWeight ν k * spliceLaw ν k (γ * n) (S ∩ goodIncrementsEvent γ n) ≤
      jumpWeight ν k * spliceLaw ν k (γ * n) S := by
    gcongr
    exact inter_subset_left
  exact (Finset.sum_le_sum fun k _ => h k).trans (ENNReal.sum_le_tsum _)

/-- The normalized good submeasure has asymptotically full mass. -/
theorem tendsto_goodSubmeasure_mass {ν : ProbabilityMeasure ℝ} {β γ : ℝ}
    (hν : NegativeDriftTail ν γ β) :
    Tendsto (fun n => (goodSubmeasure ν γ n).real univ) atTop (𝓝 1) := by
  apply (tendsto_goodIncrements_truncated_mass hν).congr
  intro n
  have hE0 := ne_of_gt (zero_lt_one.trans_le (one_le_survivalSum ν))
  let (k : ℕ) := spliceLaw_isProbabilityMeasure hν.right_tail k (γ * n)
  rw [measureReal_def, goodSubmeasure_apply_eq_sum hν n MeasurableSet.univ]
  simp only [univ_inter]
  have hf (k : ℕ) : jumpWeight ν k * spliceLaw ν k (γ * n) (goodIncrementsEvent γ n) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (measure_ne_top _ _) (ENNReal.inv_ne_top.mpr hE0))
      (measure_ne_top _ _)
  rw [ENNReal.toReal_sum (fun k _ => hf k)]
  simp only [ENNReal.toReal_mul, measureReal_def]

/-- The real mass of a measurable set in the good submeasure. -/
theorem goodSubmeasure_real_apply (ν : ProbabilityMeasure ℝ) (γ : ℝ) (n : ℕ)
    {S : Set (ℕ → ℝ)} (hS : MeasurableSet S) :
    (goodSubmeasure ν γ n).real S =
      (iidIncrements ν).real (S ∩ goodIncrementsEvent γ n) /
        ((survivalSum ν).toReal * stepRightTail ν (γ * n)) := by
  rw [measureReal_def, goodSubmeasure, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hS,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_mul, div_eq_inv_mul]
  rfl

/-- The good mass gives the lower bound in the survival-tail asymptotic. -/
theorem goodSubmeasure_mass_le_survival_ratio (ν : ProbabilityMeasure ℝ) (γ : ℝ) (n : ℕ) :
    (goodSubmeasure ν γ n).real univ ≤
      (iidIncrements ν).real (survivesUntil n) /
        ((survivalSum ν).toReal * stepRightTail ν (γ * n)) := by
  rw [goodSubmeasure_real_apply ν γ n MeasurableSet.univ, univ_inter]
  apply div_le_div_of_nonneg_right _ (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  exact measureReal_mono fun ω hω j hj =>
    (mem_goodIncrementsEvent_iff.mp hω).1 j (by omega)

end PlanarMapBoundaryLooptrees.RealWalk
