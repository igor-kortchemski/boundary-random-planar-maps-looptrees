module

public import PlanarMapBoundaryLooptrees.Proofs.RealWalk.Basic
public import PlanarMapBoundaryLooptrees.Proofs.RealWalk.Tail
import Mathlib.Probability.Independence.Integration

/-!
# Survival probabilities for a real walk with negative mean

The finite mean passage-time bound uses a lower-clipped increment with negative mean.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open BGW.Probability.RealWalk BGW.Analysis.RegularVariation
open scoped ENNReal Topology

namespace PlanarMapBoundaryLooptrees.RealWalk

attribute [local instance] iidIncrements_isProbabilityMeasure

/-- The expected passage time written as a sum of survival probabilities. -/
@[expose] noncomputable def survivalSum (ν : ProbabilityMeasure ℝ) : ℝ≥0∞ :=
  ∑' i : ℕ, iidIncrements ν (survivesUntil (i + 1))

/-- The first step has not yet been taken at time zero. -/
theorem survivesUntil_one : survivesUntil 1 = univ := by
  ext ω
  simp [survivesUntil, partialSum]

/-- Every walk has passage time at least one. -/
theorem one_le_survivalSum (ν : ProbabilityMeasure ℝ) : 1 ≤ survivalSum ν := by
  have h := ENNReal.le_tsum (f := fun i : ℕ => iidIncrements ν (survivesUntil (i + 1))) 0
  simpa [survivalSum, survivesUntil_one] using h

/-- A positive right tail gives positive probability of survival to any fixed time. -/
theorem measure_survivesUntil_ne_zero {ν : ProbabilityMeasure ℝ} {β : ℝ}
    (hreg : IsRegVaryAtTop (stepRightTail ν) (-β)) (n : ℕ) :
    iidIncrements ν (survivesUntil n) ≠ 0 := by
  let R := Finset.range n
  let C := (↑R : Set ℕ).pi (fun _ => Ici (0 : ℝ))
  have hs : C ⊆ survivesUntil n := by
    intro ω hω k hk
    exact Finset.sum_nonneg fun i hi => hω i
      (Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans hk))
  have hm := measure_mono (μ := iidIncrements ν) hs
  change (Measure.infinitePi (fun _ : ℕ => (ν : Measure ℝ))) C ≤ _ at hm
  rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_Ici)] at hm
  exact ne_of_gt ((pos_iff_ne_zero.mpr
    (Finset.prod_ne_zero_iff.mpr (fun _ _ => measure_Ici_ne_zero hreg 0))).trans_le hm)

/-- Survival conditioning gives a probability measure. -/
theorem conditionedIncrements_isProbabilityMeasure {ν : ProbabilityMeasure ℝ} {β : ℝ}
    (hreg : IsRegVaryAtTop (stepRightTail ν) (-β)) (n : ℕ) :
    IsProbabilityMeasure (conditionedIncrements ν n) :=
  cond_isProbabilityMeasure (measure_survivesUntil_ne_zero hreg n)

/-- Under survival conditioning, the walk almost surely has a nonnegative prefix. -/
theorem ae_mem_survivesUntil_conditioned (ν : ProbabilityMeasure ℝ) (n : ℕ) :
    ∀ᵐ ω ∂conditionedIncrements ν n, ω ∈ survivesUntil n := by
  rw [ae_iff]
  change ((iidIncrements ν)[| survivesUntil n]) (survivesUntil n)ᶜ = 0
  rw [cond_apply' (measurableSet_survivesUntil n).compl, inter_compl_self, measure_empty,
    mul_zero]

/-- Survival before step `i+1` is determined by the first `i` increments. -/
theorem exists_prefix_event (i : ℕ) :
    ∃ A : Set (Fin i → ℝ), MeasurableSet A ∧ survivesUntil (i + 1) = prefixVec i ⁻¹' A := by
  let lift (a : Fin i → ℝ) (j : ℕ) := if h : j < i then a ⟨j, h⟩ else 0
  have hl : Measurable lift := by
    apply Measurable.of_eval
    intro j
    by_cases h : j < i
    · simpa only [lift, dite_eq_left h] using measurable_pi_apply (⟨j, h⟩ : Fin i)
    · simp [lift, h]
  refine ⟨lift ⁻¹' survivesUntil (i + 1), hl (measurableSet_survivesUntil _), ?_⟩
  ext ω
  have he (k : ℕ) (hk : k < i + 1) :
      partialSum (lift (prefixVec i ω)) k = partialSum ω k := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    simp [lift, prefixVec, show j < i by omega]
  exact ⟨fun h k hk => (he k hk).symm ▸ h k hk, fun h k hk => he k hk ▸ h k hk⟩

/-- Lower clipping preserves integrability and can be chosen to preserve a negative mean. -/
theorem exists_integrable_lowerClip_mean_neg (ν : ProbabilityMeasure ℝ)
    (hint : Integrable (fun x : ℝ => x) (ν : Measure ℝ))
    (hmean : (∫ x, x ∂(ν : Measure ℝ)) < 0) :
    ∃ M : ℝ, 0 ≤ M ∧ Integrable (fun x => max x (-M)) (ν : Measure ℝ) ∧
      (∫ x, max x (-M) ∂(ν : Measure ℝ)) < 0 := by
  have hnorm (M : ℝ) (hM : 0 ≤ M) (x : ℝ) : ‖max x (-M)‖ ≤ ‖x‖ := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
    refine ⟨(neg_abs_le x).trans (le_max_left _ _), max_le (le_abs_self x) ?_⟩
    exact (neg_nonpos.mpr hM).trans (abs_nonneg x)
  have hmeas (M : ℝ) : Measurable (fun x : ℝ => max x (-M)) :=
    measurable_id.max measurable_const
  have hlim := tendsto_integral_of_dominated_convergence (μ := (ν : Measure ℝ)) (F := fun n : ℕ =>
    fun x => max x (-(n : ℝ))) (fun x => ‖x‖)
    (fun n => (hmeas n).aestronglyMeasurable) hint.norm
    (fun n => Eventually.of_forall (hnorm n (Nat.cast_nonneg n))) (f := fun x => x) (by
      filter_upwards [] with x
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (-x)] with n hn
      exact (max_eq_left (by linarith)).symm)
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const hmean).exists
  exact ⟨n, Nat.cast_nonneg _, hint.mono ((hmeas n).aestronglyMeasurable)
    (Eventually.of_forall (hnorm n (Nat.cast_nonneg _))), hn⟩

/-- A stopped clipped walk is bounded below by the clipping level. -/
private theorem stopped_sum_lower (ω : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M) (n : ℕ) :
    -M ≤ ∑ i ∈ Finset.range n, (survivesUntil (i + 1)).indicator
      (fun ω : ℕ → ℝ => max (ω i) (-M)) ω := by
  induction n with
  | zero => simpa using hM
  | succ n ih =>
    rw [Finset.sum_range_succ]
    by_cases h : ω ∈ survivesUntil (n + 1)
    · rw [indicator_of_mem h]
      have hsum : 0 ≤ ∑ i ∈ Finset.range n,
          (survivesUntil (i + 1)).indicator (fun ω : ℕ → ℝ => max (ω i) (-M)) ω := by
        refine (h n (Nat.lt_succ_self n)).trans ?_
        apply Finset.sum_le_sum
        intro i hi
        have hpre : ω ∈ survivesUntil (i + 1) := fun j hj =>
          h j (by have := Finset.mem_range.mp hi; omega)
        rw [indicator_of_mem hpre]
        exact le_max_left _ _
      exact (le_max_right _ _).trans (le_add_of_nonneg_left hsum)
    · simpa only [indicator_of_notMem h, add_zero] using ih

/-- Survival probabilities have a finite sum for integrable real increments of negative mean. -/
theorem survivalSum_ne_top (ν : ProbabilityMeasure ℝ)
    (hint : Integrable (fun x : ℝ => x) (ν : Measure ℝ))
    (hmean : (∫ x, x ∂(ν : Measure ℝ)) < 0) : survivalSum ν ≠ ⊤ := by
  obtain ⟨M, hM, hclip, hneg⟩ := exists_integrable_lowerClip_mean_neg ν hint hmean
  let μ := iidIncrements ν
  let Y (i : ℕ) (ω : ℕ → ℝ) := max (ω i) (-M)
  let Z (i : ℕ) := (survivesUntil (i + 1)).indicator (Y i)
  let a := -(∫ x, max x (-M) ∂(ν : Measure ℝ))
  have ha : 0 < a := neg_pos.mpr hneg
  have hm (i : ℕ) : μ.map (fun ω => ω i) = (ν : Measure ℝ) := map_coord ν i
  have hintY (i : ℕ) : Integrable (Y i) μ := by
    have hi := hclip
    rw [← hm i] at hi
    exact hi.comp_aemeasurable (measurable_pi_apply i).aemeasurable
  have hZ (i : ℕ) : Integrable (Z i) μ :=
    (hintY i).indicator (measurableSet_survivesUntil _)
  have hE (i : ℕ) : (∫ ω, Z i ω ∂μ) = -a * μ.real (survivesUntil (i + 1)) := by
    obtain ⟨A, hA, he⟩ := exists_prefix_event i
    let B := (survivesUntil (i + 1)).indicator (fun _ : ℕ → ℝ => (1 : ℝ))
    have hB : Measurable B := measurable_const.indicator (measurableSet_survivesUntil _)
    have hBY : IndepFun B (Y i) μ := by
      let f : (Fin i → ℝ) → ℝ := A.indicator (fun _ => 1)
      let g (ω : ℕ → ℝ) := max (ω 0) (-M)
      have hf : Measurable f := measurable_const.indicator hA
      have hg : Measurable g := by dsimp [g]; fun_prop
      have hfB : f ∘ prefixVec i = B := by
        funext ω
        change A.indicator (fun _ => (1 : ℝ)) (prefixVec i ω) =
          (survivesUntil (i + 1)).indicator (fun _ => 1) ω
        rw [he]
        rfl
      have hgY : g ∘ shift i = Y i := by
        funext ω
        simp [g, Y, shift]
      rw [← hfB, ← hgY]
      exact (indepFun_prefix_shift ν i).comp hf hg
    have hz : Z i = fun ω => B ω * Y i ω := by
      funext ω
      by_cases hp : ω ∈ survivesUntil (i + 1) <;> simp [Z, B, hp]
    have hy : (∫ ω, Y i ω ∂μ) = -a := by
      dsimp [Y, a]
      rw [neg_neg, ← hm i]
      have hf : Measurable (fun x : ℝ => max x (-M)) := by fun_prop
      have hcoord : Measurable (fun ω : ℕ → ℝ => ω i) := measurable_pi_apply i
      exact (integral_map hcoord.aemeasurable hf.aestronglyMeasurable).symm
    rw [hz, hBY.integral_fun_mul_eq_mul_integral hB.aestronglyMeasurable
      (hintY i).aestronglyMeasurable, hy, mul_comm]
    congr 1
    exact integral_indicator_one (measurableSet_survivesUntil _)
  have hbound (n : ℕ) : ∑ i ∈ Finset.range n, μ.real (survivesUntil (i + 1)) ≤ M / a := by
    have h := integral_mono (μ := μ) (integrable_const (-M))
      (integrable_finsetSum _ (fun i _ => hZ i)) (fun ω => stopped_sum_lower ω M hM n)
    rw [integral_const, probReal_univ, one_smul, integral_finsetSum _ (fun i _ => hZ i)] at h
    simp only [hE, ← Finset.mul_sum] at h
    exact (le_div_iff₀ ha).mpr (by linarith)
  have hb : survivalSum ν ≤ ENNReal.ofReal (M / a) := by
    apply ENNReal.tsum_le_of_sum_range_le
    intro n
    rw [← ENNReal.toReal_le_toReal (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _)
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (div_nonneg hM ha.le),
      ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
    exact hbound n
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb

/-- Almost surely the first descent of an integrable negative-drift walk is finite. -/
theorem ae_firstNegativeTime_ne_top {ν : ProbabilityMeasure ℝ} {γ β : ℝ}
    (hν : NegativeDriftTail ν γ β) :
    ∀ᵐ ω ∂iidIncrements ν, firstNegativeTime ω ≠ ⊤ := by
  filter_upwards [ae_partialSum_div_tendsto ν hν.integrable] with ω hω
  rw [hν.mean] at hω
  obtain ⟨n, hn, hn0⟩ :=
    ((hω.eventually_lt_const (neg_lt_zero.mpr hν.drift_pos)).and (eventually_gt_atTop 0)).exists
  intro he
  have hs : ω ∈ survivesUntil (n + 1) := mem_survivesUntil_iff.mpr (he ▸ le_top)
  exact hn.not_ge (div_nonneg (hs n (Nat.lt_succ_self n)) (Nat.cast_nonneg _))

end PlanarMapBoundaryLooptrees.RealWalk
