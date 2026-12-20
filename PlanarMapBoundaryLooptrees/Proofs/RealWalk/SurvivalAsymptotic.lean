module

public import PlanarMapBoundaryLooptrees.Proofs.RealWalk.GoodSubmeasure
public import PlanarMapBoundaryLooptrees.Proofs.RealWalk.Truncated
import BGW.Probability.RandomWalk.NegativeDriftHittingTailAux
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.Indicator

/-!
# The survival-tail asymptotic for real increments
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open BGW.Probability.RealWalk BGW.Probability.RandomWalk
open scoped ENNReal Topology

namespace PlanarMapBoundaryLooptrees.RealWalk

attribute [local instance] iidIncrements_isProbabilityMeasure

/-- Zero one increment while retaining all other coordinates. -/
@[expose] def withoutStep (j : ℕ) (ω : ℕ → ℝ) : ℕ → ℝ :=
  fun i => if i = j then 0 else ω i

/-- Independence factors the mass of a coordinate condition and a `withoutStep`-invariant event. -/
theorem real_eval_inter_withoutStep (ν : ProbabilityMeasure ℝ)
    (j : ℕ) {s : Set ℝ} (hs : MeasurableSet s) {A : Set (ℕ → ℝ)} (hA : MeasurableSet A)
    (hinv : ∀ ω, withoutStep j ω ∈ A ↔ ω ∈ A) :
    (iidIncrements ν).real ({ω | ω j ∈ s} ∩ A) =
      (ν : Measure ℝ).real s * (iidIncrements ν).real A := by
  let μ := iidIncrements ν
  let extend (x : {i : ℕ // i ∈ ({j} : Set ℕ)ᶜ} → ℝ) (i : ℕ) : ℝ :=
    if hi : i ∈ ({j} : Set ℕ)ᶜ then x ⟨i, hi⟩ else 0
  have hm : Measurable extend := by
    apply measurable_pi_iff.mpr
    intro i
    by_cases hi : i ∈ ({j} : Set ℕ)ᶜ
    · have he : Measurable (fun x : ↥(({j} : Set ℕ)ᶜ) → ℝ => x ⟨i, hi⟩) :=
        measurable_pi_apply _
      simpa only [extend, dite_eq_left hi] using he
    · have he : Measurable (fun _ : ↥(({j} : Set ℕ)ᶜ) → ℝ => (0 : ℝ)) :=
        measurable_const
      simpa only [extend, dite_eq_right hi] using he
  have hcoord : iIndepFun (fun i (ω : ℕ → ℝ) => ω i) μ :=
    iIndepFun_coord ν
  have hind := hcoord.indepFun_set {j} {j}ᶜ disjoint_compl_right (fun i => measurable_pi_apply i)
  have hind' := hind.comp (measurable_pi_apply (⟨j, by simp⟩ : ↥({j} : Set ℕ))) hm
  have hind'' : IndepFun (fun ω : ℕ → ℝ => ω j) (withoutStep j) μ := by
    have he : extend ∘ (fun (ω : ℕ → ℝ) (i : ↥(({j} : Set ℕ)ᶜ)) => ω i) =
        withoutStep j := by
      funext ω i
      by_cases hi : i = j <;> simp [withoutStep, extend, hi]
    rw [he] at hind'
    exact hind'
  have hpre : withoutStep j ⁻¹' A = A := Set.ext hinv
  have heval : μ {ω | ω j ∈ s} = (ν : Measure ℝ) s := by
    change μ ((fun ω : ℕ → ℝ => ω j) ⁻¹' s) = (ν : Measure ℝ) s
    rw [← Measure.map_apply (measurable_pi_apply j) hs]
    rw [show μ.map (fun ω => ω j) = (ν : Measure ℝ) from map_coord ν j]
  have h := hind''.measure_inter_preimage_eq_mul s A hs hA
  rw [hpre] at h
  change μ ({ω | ω j ∈ s} ∩ A) = μ {ω | ω j ∈ s} * μ A at h
  rw [heval] at h
  change (μ ({ω | ω j ∈ s} ∩ A)).toReal = ((ν : Measure ℝ) s).toReal * (μ A).toReal
  rw [h, ENNReal.toReal_mul]

/-- Zeroing a step preserves survival before that step. -/
theorem survives_withoutStep (j : ℕ) (ω : ℕ → ℝ) :
    withoutStep j ω ∈ survivesUntil (j + 1) ↔ ω ∈ survivesUntil (j + 1) := by
  have he (k : ℕ) (hk : k < j + 1) :
      partialSum (withoutStep j ω) k = partialSum ω k := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    simp [withoutStep, show i ≠ j by omega]
  exact ⟨fun h k hk => he k hk ▸ h k hk, fun h k hk => (he k hk).symm ▸ h k hk⟩

/-- Zeroing an increment subtracts it from each later partial sum. -/
theorem partialSum_withoutStep (ω : ℕ → ℝ) {j n : ℕ} (hj : j < n) :
    partialSum (withoutStep j ω) n = partialSum ω n - ω j := by
  have he : (∑ i ∈ Finset.range n,
      (withoutStep j ω i + if i = j then ω j else 0)) =
      partialSum ω n := by
    unfold partialSum
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i = j <;> simp [withoutStep, hi]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr hj)] at he
  exact eq_sub_of_add_eq he

/-- Replacing one increment by zero is measurable. -/
theorem measurable_withoutStep (j : ℕ) : Measurable (withoutStep j) := by
  apply measurable_pi_iff.mpr
  intro i
  by_cases hi : i = j
  · simp [withoutStep, hi]
  · simpa [withoutStep, hi] using (measurable_pi_apply i : Measurable fun ω : ℕ → ℝ => ω i)

/-- The survival sum is the sum of the real survival probabilities. -/
theorem survivalSum_toReal {ν : ProbabilityMeasure ℝ} :
    (survivalSum ν).toReal = ∑' k : ℕ, (iidIncrements ν).real (survivesUntil (k + 1)) :=
  ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _)

/-- The real survival probabilities form a summable sequence. -/
theorem summable_survival_probability {ν : ProbabilityMeasure ℝ} {β γ : ℝ}
    (hν : NegativeDriftTail ν γ β) :
    Summable (fun k : ℕ => (iidIncrements ν).real (survivesUntil (k + 1))) :=
  ENNReal.summable_toReal (survivalSum_ne_top ν hν.integrable
    (hν.mean ▸ neg_lt_zero.mpr hν.drift_pos))

private theorem tendsto_natCast_pred_div :
    Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ) / n) atTop (𝓝 1) := by
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [Nat.cast_sub hn, Nat.cast_one]
  field_simp

private def highResidual (c : ℝ) (n k : ℕ) : Set (ℕ → ℝ) :=
  survivesUntil (k + 1) ∩ {ω | -c * n ≤ partialSum (withoutStep k ω) (n - 1)}

private theorem measurableSet_highResidual (c : ℝ) (n k : ℕ) :
    MeasurableSet (highResidual c n k) :=
  (measurableSet_survivesUntil _).inter <| measurableSet_le measurable_const
    ((measurable_partialSum _).comp (measurable_withoutStep _))

private theorem highResidual_withoutStep (c : ℝ) (n k : ℕ) (ω : ℕ → ℝ) :
    withoutStep k ω ∈ highResidual c n k ↔ ω ∈ highResidual c n k := by
  have he : withoutStep k (withoutStep k ω) = withoutStep k ω := by
    funext i
    by_cases hi : i = k <;> simp [withoutStep, hi]
  change (_ ∈ survivesUntil (k + 1) ∧ -c * n ≤ partialSum (_ : ℕ → ℝ) _) ↔ _
  rw [survives_withoutStep, he]
  rfl

private theorem tendsto_highResidual {ν : ProbabilityMeasure ℝ} {β γ c : ℝ}
    (hν : NegativeDriftTail ν γ β) (hc : c < γ) (k : ℕ) :
    Tendsto (fun n => (iidIncrements ν).real (highResidual c n k)) atTop (𝓝 0) := by
  have ht := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure
    (μ := iidIncrements ν) atTop (A := ∅) MeasurableSet.empty
      (fun n => measurableSet_highResidual c n k) ?_
  · rw [measure_empty] at ht
    simpa only [measureReal_def, ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  · filter_upwards [ae_partialSum_div_tendsto ν hν.integrable] with ω hω
    rw [hν.mean] at hω
    have hpred := (hω.comp (tendsto_sub_atTop_nat 1)).mul tendsto_natCast_pred_div
    rw [mul_one] at hpred
    have h := hpred.sub ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (ω k))
    rw [mul_zero, sub_zero] at h
    filter_upwards [h.eventually_lt_const (neg_lt_neg hc), eventually_gt_atTop (k + 1)] with n hn hn'
    have hkn : k < n - 1 := by omega
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    simp only [Function.comp_def] at hn
    have hlim : (partialSum ω (n - 1) - ω k) / (n : ℝ) < -c := by
      convert hn using 1
      have hm0 : (((n - 1 : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast (show n - 1 ≠ 0 by omega)
      field_simp
    have hneg : partialSum (withoutStep k ω) (n - 1) < -c * n := by
      rw [partialSum_withoutStep _ hkn]
      exact (div_lt_iff₀ hn0).mp hlim
    exact iff_of_false (fun h => hneg.not_ge h.2) (notMem_empty _)

private theorem tendsto_sum_highResidual {ν : ProbabilityMeasure ℝ} {β γ c : ℝ}
    (hν : NegativeDriftTail ν γ β) (hc : c < γ) :
    Tendsto (fun n => ∑ k ∈ Finset.range (n - 1),
      (iidIncrements ν).real (highResidual c n k)) atTop (𝓝 0) := by
  let μ := iidIncrements ν
  let f (n k : ℕ) := if k < n - 1 then μ.real (highResidual c n k) else 0
  have h := tendsto_tsum_of_dominated_convergence (summable_survival_probability hν)
    (f := f) (g := fun _ => 0)
    (fun k => (tendsto_highResidual hν hc k).congr'
      ((eventually_gt_atTop (k + 1)).mono fun n hn =>
        show _ = f n k from (ite_eq_left (show k < n - 1 by omega)).symm))
    (Eventually.of_forall fun n k => by
      by_cases hk : k < n - 1
      · rw [show f n k = _ from ite_eq_left hk, Real.norm_of_nonneg measureReal_nonneg]
        exact measureReal_mono inter_subset_left
      · simpa only [f, ite_eq_right hk, norm_zero] using
          (measureReal_nonneg (μ := μ) (s := survivesUntil (k + 1))))
  rw [tsum_zero] at h
  apply h.congr
  intro n
  rw [tsum_eq_sum (s := Finset.range (n - 1)) (fun k hk => by
    simp [f, show ¬k < n - 1 by simpa using hk])]
  exact Finset.sum_congr rfl fun k hk => ite_eq_left (Finset.mem_range.mp hk)

private theorem survival_probability_upper_bound {ν : ProbabilityMeasure ℝ} (n : ℕ)
    (δ c : ℝ) :
    (iidIncrements ν).real (survivesUntil n) ≤
      (iidIncrements ν).real (survivesUntil n ∩ {ω | ∀ i < n - 1, ω i < δ * n}) +
        stepRightTail ν (c * n) * ∑ k ∈ Finset.range (n - 1),
          (iidIncrements ν).real (survivesUntil (k + 1)) +
        stepRightTail ν (δ * n) * ∑ k ∈ Finset.range (n - 1),
          (iidIncrements ν).real (highResidual c n k) := by
  let μ := iidIncrements ν
  let m := n - 1
  let D := survivesUntil n ∩ {ω : ℕ → ℝ | ∀ i < m, ω i < δ * n}
  let B (k : ℕ) : Set (ℕ → ℝ) := {ω | ω k ∈ Ici (c * n)} ∩ survivesUntil (k + 1)
  let C (k : ℕ) : Set (ℕ → ℝ) := {ω | ω k ∈ Ici (δ * n)} ∩ highResidual c n k
  have hcover : survivesUntil n ⊆
      (D ∪ ⋃ k ∈ Finset.range m, B k) ∪ ⋃ k ∈ Finset.range m, C k := by
    intro ω hω
    by_cases h : ∀ i < m, ω i < δ * n
    · exact Or.inl (Or.inl ⟨hω, h⟩)
    · push Not at h
      obtain ⟨k, hk, hδ⟩ := h
      have hsurv : ω ∈ survivesUntil (k + 1) := fun j hj => hω j (by dsimp [m] at hk; omega)
      by_cases hc : c * n ≤ ω k
      · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk, hc, hsurv⟩))
      · have he := hω m (by dsimp [m] at hk ⊢; omega)
        have hres : -c * n ≤ partialSum (withoutStep k ω) m := by
          rw [partialSum_withoutStep _ hk]
          linarith
        exact Or.inr (mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk, hδ, hsurv, hres⟩)
  have hB (k : ℕ) : μ.real (B k) = stepRightTail ν (c * n) * μ.real (survivesUntil (k + 1)) :=
    real_eval_inter_withoutStep ν k measurableSet_Ici (measurableSet_survivesUntil _)
      (survives_withoutStep k)
  have hC (k : ℕ) : μ.real (C k) = stepRightTail ν (δ * n) * μ.real (highResidual c n k) :=
    real_eval_inter_withoutStep ν k measurableSet_Ici (measurableSet_highResidual c n k)
      (highResidual_withoutStep c n k)
  calc
    _ ≤ μ.real ((D ∪ ⋃ k ∈ Finset.range m, B k) ∪ ⋃ k ∈ Finset.range m, C k) :=
      measureReal_mono hcover
    _ ≤ μ.real D + (∑ k ∈ Finset.range m, μ.real (B k)) +
        ∑ k ∈ Finset.range m, μ.real (C k) :=
      (measureReal_union_le _ _).trans (add_le_add
        ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_biUnion_finset_le _ _)))
        (measureReal_biUnion_finset_le _ _))
    _ = _ := by simp only [hB, hC, Finset.mul_sum, D, m, μ]

/-- Survival has probability asymptotic to the mean passage time times the drift-scale tail. -/
theorem tendsto_survival_ratio {ν : ProbabilityMeasure ℝ} {β γ : ℝ}
    (hν : NegativeDriftTail ν γ β) :
    Tendsto (fun n => (iidIncrements ν).real (survivesUntil n) /
      ((survivalSum ν).toReal * stepRightTail ν (γ * n))) atTop (𝓝 1) := by
  let H := (survivalSum ν).toReal
  let μ := iidIncrements ν
  have hEt := survivalSum_ne_top ν hν.integrable (hν.mean ▸ neg_lt_zero.mpr hν.drift_pos)
  have hH : 0 < H := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le (one_le_survivalSum ν))) hEt
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [(tendsto_goodSubmeasure_mass hν).eventually_const_lt ha] with n hn
    exact hn.trans_le (goodSubmeasure_mass_le_survival_ratio ν γ n)
  · obtain ⟨l, u, hlu, hsub⟩ :=
      ((tendsto_linear_ratio_rpow (ρ := -β) hν.drift_pos).eventually_lt_const hb).exists_Ioo_subset
    obtain ⟨c, hcl, hcg⟩ := exists_between (max_lt hlu.1 hν.drift_pos)
    have hc : 0 < c := (le_max_right l _).trans_lt hcl
    have hcb : (c / γ) ^ (-β) < b := hsub ⟨(le_max_left _ _).trans_lt hcl, hcg.trans hlu.2⟩
    obtain ⟨δ, hδ, _, htr⟩ := exists_truncated_survival_negligible hν hc
    have hlarge := tendsto_regVary_linear_ratio hν.right_tail hν.drift_pos hc
    have hmiddle := (tendsto_regVary_linear_ratio hν.right_tail hν.drift_pos hδ).mul
      (tendsto_sum_highResidual hν hcg)
    have hbound := ((htr.div_const H).add hlarge).add (hmiddle.div_const H)
    rw [zero_div, zero_add, mul_zero, zero_div, add_zero] at hbound
    filter_upwards [hbound.eventually_lt_const hcb] with n hn
    apply lt_of_le_of_lt _ hn
    have hF := stepRightTail_pos hν.right_tail (γ * n)
    have hS : ∑ k ∈ Finset.range (n - 1), μ.real (survivesUntil (k + 1)) ≤ H := by
      rw [show H = _ from survivalSum_toReal]
      exact (summable_survival_probability hν).sum_le_tsum _ (fun _ _ => measureReal_nonneg)
    have hup := (survival_probability_upper_bound (ν := ν) n δ c).trans
      (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hS
        (show 0 ≤ stepRightTail ν (c * n) from ENNReal.toReal_nonneg))) le_rfl)
    change μ.real (survivesUntil n) / (H * stepRightTail ν (γ * n)) ≤ _
    apply (div_le_div_of_nonneg_right hup (mul_nonneg hH.le hF.le)).trans_eq
    field_simp [hH.ne', hF.ne']

end PlanarMapBoundaryLooptrees.RealWalk
