module

public import PlanarMapBoundaryLooptrees.Proofs.RealWalk.Splice
import BGW.Probability.RandomWalk.NegativeDriftHittingTailAux
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.Indicator

/-!
# The good event under a real one-large-jump splice
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open BGW.Probability.RealWalk BGW.Probability.RandomWalk
open scoped ENNReal Topology

namespace PlanarMapBoundaryLooptrees.RealWalk

attribute [local instance] iidIncrements_isProbabilityMeasure

/-- The good event expressed on the increment space. -/
@[expose] def goodIncrementsEvent (γ : ℝ) (n : ℕ) : Set (ℕ → ℝ) :=
  (fun ω k => partialSum ω k) ⁻¹' goodPathEvent γ n

/-- Good increments give survival through n and exactly one large step. -/
theorem mem_goodIncrementsEvent_iff {γ : ℝ} {n : ℕ} {ω : ℕ → ℝ} :
    ω ∈ goodIncrementsEvent γ n ↔
      ω ∈ survivesUntil (n + 1) ∧ ∃! k : ℕ, k < n ∧ γ * n ≤ ω k :=
  positions_mem_goodPathEvent_iff

/-- The good event is measurable on the increment space. -/
theorem measurableSet_goodIncrementsEvent (γ : ℝ) (n : ℕ) :
    MeasurableSet (goodIncrementsEvent γ n) :=
  measurable_positions (measurableSet_goodPathEvent γ n)

/-- Events that eventually hold almost surely have probabilities tending to one. -/
theorem tendsto_measureReal_univ_of_ae_eventually
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Set Ω) (hA : ∀ n, MeasurableSet (A n))
    (h : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ A n) :
    Tendsto (fun n => μ.real (A n)) atTop (𝓝 1) := by
  have ht := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure
    (μ := μ) (L := atTop) MeasurableSet.univ hA (by simpa only [mem_univ, iff_true] using h)
  simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, Function.comp_def] using
    (ENNReal.tendsto_toReal (measure_ne_top μ univ)).comp ht

/-- Uniform suffix bounds for the first n positions and increments from the strong law. -/
theorem eventually_suffix_controls {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    {b : ℕ → ℝ}
    (hb : Tendsto (fun i : ℕ => partialSum b i / (i : ℝ)) atTop (𝓝 (-γ))) :
    ∀ᶠ n : ℕ in atTop, (∀ i ≤ n, -(γ + δ) * n ≤ partialSum b i) ∧
      ∀ i < n, b i < γ * n := by
  let ε := min (δ / 2) (γ / 4)
  have heps : 0 < ε := lt_min (by linarith) (by linarith)
  have hεδ : 2 * ε ≤ δ := by have := min_le_left (δ / 2) (γ / 4); linarith
  have hεγ : 4 * ε ≤ γ := by have := min_le_right (δ / 2) (γ / 4); linarith
  obtain ⟨C, _, hC⟩ := partialSum_error_bound heps hb
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop heps).eventually_gt_atTop C]
      with n hn
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have hi' : (i : ℝ) ≤ n := by exact_mod_cast hi
    have h1 := mul_le_mul_of_nonneg_left hi' heps.le
    have h2 := mul_le_mul_of_nonneg_left hi' hγ.le
    have h3 := mul_le_mul_of_nonneg_right hεδ (Nat.cast_nonneg (α := ℝ) n)
    linarith [(abs_le.mp (hC i)).1]
  · have hi' : ((i + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hi
    have hi'' : (i : ℝ) ≤ n := by exact_mod_cast hi.le
    have h1 := mul_le_mul_of_nonneg_left hi' heps.le
    have h2 := mul_le_mul_of_nonneg_left hi'' heps.le
    have h3 := mul_le_mul_of_nonneg_right hεγ (Nat.cast_nonneg (α := ℝ) n)
    have h4 := (abs_le.mp (hC (i + 1))).2
    have h5 := (abs_le.mp (hC i)).1
    rw [partialSum_succ, Nat.cast_add, Nat.cast_one] at h4
    linarith

private theorem splice_mem_goodEvent {γ δ : ℝ} {n k : ℕ} (hk : k < n)
    (hδ : 0 ≤ δ) {a b : ℕ → ℝ} {x : ℝ} (ha : a ∈ survivesUntil (k + 1))
    (ha' : ∀ i < k, a i < γ * n) (hx : (γ + δ) * n ≤ x)
    (hb : ∀ i ≤ n, -(γ + δ) * n ≤ partialSum b i)
    (hb' : ∀ i < n, b i < γ * n) :
    insertJump k a x b ∈ goodIncrementsEvent γ n := by
  rw [mem_goodIncrementsEvent_iff]
  refine ⟨fun i hi => ?_, ⟨k, ⟨hk, ?_⟩, fun j hj => ?_⟩⟩
  · change i < n + 1 at hi
    by_cases hik : i ≤ k
    · rw [partialSum_insertJump_before hik]
      exact ha i (Nat.lt_succ_of_le hik)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ i by omega)
      rw [partialSum_insertJump_after]
      have h0 := ha k (Nat.lt_succ_self k)
      have h1 := hb j (by omega)
      linarith
  · simp only [insertJump, lt_irrefl, ite_false, ite_true]
    exact (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)).trans hx
  · rcases lt_trichotomy j k with h | h | h
    · exact ((ha' j h).not_ge (by simpa [insertJump, h] using hj.2)).elim
    · exact h
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ j by omega)
      have hlt : ¬k + 1 + l < k := by omega
      have hne : k + 1 + l ≠ k := by omega
      have hidx : k + 1 + l - k - 1 = l := by omega
      simp only [insertJump, hlt, hne, ite_false, hidx] at hj
      exact ((hb' l (by omega)).not_ge hj.2).elim

/-- For each fixed jump index, the splice law asymptotically concentrates on the good event. -/
theorem tendsto_spliceLaw_goodEvent {ν : ProbabilityMeasure ℝ} {β γ : ℝ}
    (hν : NegativeDriftTail ν γ β) (k : ℕ) :
    Tendsto (fun n : ℕ => (spliceLaw ν k (γ * n)).real (goodIncrementsEvent γ n))
      atTop (𝓝 1) := by
  let P := conditionedIncrements ν (k + 1)
  let Q := iidIncrements ν
  let : IsProbabilityMeasure P := conditionedIncrements_isProbabilityMeasure hν.right_tail _
  let A (n : ℕ) : Set (ℕ → ℝ) :=
    survivesUntil (k + 1) ∩ ⋂ i ∈ Finset.range k, {a | a i < γ * n}
  have hA (n : ℕ) : MeasurableSet (A n) :=
    (measurableSet_survivesUntil _).inter (Finset.measurableSet_biInter _ fun i _ =>
      measurableSet_lt (measurable_pi_apply i) measurable_const)
  have htop := tendsto_natCast_atTop_atTop.const_mul_atTop hν.drift_pos
  have hPA := tendsto_measureReal_univ_of_ae_eventually P A hA (by
    filter_upwards [ae_mem_survivesUntil_conditioned ν (k + 1)] with a ha
    have hsmall : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Finset.range k, a i < γ * (n : ℝ) := by
      rw [Finset.eventually_all]
      exact fun i _ => htop.eventually_gt_atTop _
    exact hsmall.mono fun n hn => ⟨ha, by simpa only [mem_iInter, mem_ofPred_eq] using hn⟩)
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun b hb => Eventually.of_forall fun n => ?_⟩
  swap
  · let := spliceLaw_isProbabilityMeasure hν.right_tail k (γ * n)
    exact measureReal_le_one.trans_lt hb
  obtain ⟨l, u, hlu, hsub⟩ :=
    ((tendsto_linear_ratio_rpow (ρ := -β) hν.drift_pos).eventually_const_lt ha).exists_Ioo_subset
  obtain ⟨c, hγc, hcu⟩ := exists_between hlu.2
  let δ := c - γ
  have hδ : 0 < δ := sub_pos.mpr hγc
  have hc : γ + δ = c := by dsimp [δ]; ring
  let B (n : ℕ) : Set (ℕ → ℝ) :=
    (⋂ i ∈ Finset.range (n + 1), {b | -c * n ≤ partialSum b i}) ∩
      ⋂ i ∈ Finset.range n, {b | b i < γ * n}
  have hB (n : ℕ) : MeasurableSet (B n) :=
    (Finset.measurableSet_biInter _ fun i _ =>
      measurableSet_le measurable_const (measurable_partialSum i)).inter
        (Finset.measurableSet_biInter _ fun i _ =>
          measurableSet_lt (measurable_pi_apply i) measurable_const)
  have hQB := tendsto_measureReal_univ_of_ae_eventually Q B hB (by
    filter_upwards [ae_partialSum_div_tendsto ν hν.integrable] with b hb
    rw [hν.mean] at hb
    filter_upwards [eventually_suffix_controls hν.drift_pos hδ hb] with n hn
    simpa [B, hc] using hn)
  have hratio := tendsto_regVary_linear_ratio hν.right_tail hν.drift_pos
    (hν.drift_pos.trans hγc)
  have hprod := hPA.mul (hratio.mul hQB)
  rw [mul_one, one_mul] at hprod
  filter_upwards [hprod.eventually_const_lt (hsub ⟨hlu.1.trans hγc, hcu⟩),
    eventually_gt_atTop k] with n hn hk
  refine hn.trans_le ?_
  let R := (ν : Measure ℝ)[| Ici (γ * (n : ℝ))]
  let : IsProbabilityMeasure R := cond_isProbabilityMeasure
    (measure_Ici_ne_zero hν.right_tail _)
  have hR : R.real (Ici (c * (n : ℝ))) =
      stepRightTail ν (c * n) / stepRightTail ν (γ * n) :=
    cond_Ici_real_Ici ν (mul_le_mul_of_nonneg_right hγc.le (Nat.cast_nonneg n))
  change P.real (A n) * (_ * Q.real (B n)) ≤ _
  rw [← hR, ← measureReal_prod_prod, ← measureReal_prod_prod, spliceLaw,
    map_measureReal_apply (measurable_insertJump k) (measurableSet_goodIncrementsEvent _ _)]
  refine measureReal_mono ?_ (measure_ne_top (P.prod (R.prod Q)) _)
  rintro ⟨a, x, b⟩ ⟨ha, hx, hb⟩
  have ha' : ∀ i < k, a i < γ * n := by simpa using ha.2
  have hb₁ : ∀ i ≤ n, -c * n ≤ partialSum b i := by simpa using hb.1
  have hb₂ : ∀ i < n, b i < γ * n := by simpa using hb.2
  exact splice_mem_goodEvent hk hδ.le ha.1 ha' (by simpa only [hc] using mem_Ici.mp hx)
    (by simpa only [hc] using hb₁) hb₂

/-- The good-event mass contributed by mixture components with jump index below n. -/
theorem tendsto_goodIncrements_truncated_mass {ν : ProbabilityMeasure ℝ} {β γ : ℝ}
    (hν : NegativeDriftTail ν γ β) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, (jumpWeight ν k).toReal *
      (spliceLaw ν k (γ * n)).real (goodIncrementsEvent γ n)) atTop (𝓝 1) := by
  have hE := survivalSum_ne_top ν hν.integrable (hν.mean ▸ neg_lt_zero.mpr hν.drift_pos)
  have hE0 := ne_of_gt (zero_lt_one.trans_le (one_le_survivalSum ν))
  let w (k : ℕ) := (jumpWeight ν k).toReal
  have hw (k : ℕ) : 0 ≤ w k := ENNReal.toReal_nonneg
  have hwt (k : ℕ) : jumpWeight ν k ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_ne_top _ _) (ENNReal.inv_ne_top.mpr hE0)
  have hsum : Summable w := ENNReal.summable_toReal (tsum_jumpWeight hE ▸ ENNReal.one_ne_top)
  have hsum1 : ∑' k, w k = 1 := by
    rw [← ENNReal.tsum_toReal_eq hwt, tsum_jumpWeight hE, ENNReal.toReal_one]
  let f (n k : ℕ) := if k < n then w k *
    (spliceLaw ν k (γ * n)).real (goodIncrementsEvent γ n) else 0
  have ht := tendsto_tsum_of_dominated_convergence hsum (f := f) (g := w)
    (fun k => by
      have hk := ((tendsto_spliceLaw_goodEvent hν k).const_mul (w k)).congr'
        ((eventually_gt_atTop k).mono fun n hn => show _ = f n k from (ite_eq_left hn).symm)
      simpa only [mul_one] using hk)
    (Eventually.of_forall fun n k => by
      let := spliceLaw_isProbabilityMeasure hν.right_tail k (γ * n)
      by_cases h : k < n
      · rw [show f n k = _ from ite_eq_left h,
          Real.norm_of_nonneg (mul_nonneg (hw k) measureReal_nonneg)]
        exact mul_le_of_le_one_right (hw k) measureReal_le_one
      · simpa only [f, ite_eq_right h, norm_zero] using hw k)
  rw [hsum1] at ht
  apply ht.congr
  intro n
  rw [tsum_eq_sum (s := Finset.range n) (fun i hi => by
    simp [f, show ¬i < n by simpa using hi])]
  exact Finset.sum_congr rfl fun k hk => ite_eq_left (Finset.mem_range.mp hk)

/-- Under the full one-large-jump mixture, the good-event probability tends to one. -/
theorem tendsto_goodIncrements_mass {ν : ProbabilityMeasure ℝ} {β γ : ℝ}
    (hν : NegativeDriftTail ν γ β) :
    Tendsto (fun n : ℕ => oneBigJumpIncrements ν γ n (goodIncrementsEvent γ n))
      atTop (𝓝 1) := by
  have ht : Tendsto (fun n => (oneBigJumpIncrements ν γ n).real (goodIncrementsEvent γ n))
      atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_goodIncrements_truncated_mass hν)
      tendsto_const_nhds (fun n => ?_) (fun n => ?_)
    · let Q (k : ℕ) := jumpWeight ν k • spliceLaw ν k (γ * n)
      have hQ (k : ℕ) : Q k (goodIncrementsEvent γ n) ≠ ⊤ := by
        let := oneBigJumpIncrements_isProbabilityMeasure hν n
        apply ne_top_of_le_ne_top (measure_ne_top (oneBigJumpIncrements ν γ n) _)
        rw [oneBigJumpIncrements_eq_sum, Measure.sum_apply _ (measurableSet_goodIncrementsEvent _ _)]
        exact ENNReal.le_tsum (f := fun k => Q k (goodIncrementsEvent γ n)) k
      let := oneBigJumpIncrements_isProbabilityMeasure hν n
      have hfin := measure_ne_top (oneBigJumpIncrements ν γ n) (goodIncrementsEvent γ n)
      have hle : ∑ k ∈ Finset.range n, Q k (goodIncrementsEvent γ n) ≤
          oneBigJumpIncrements ν γ n (goodIncrementsEvent γ n) := by
        rw [oneBigJumpIncrements_eq_sum, Measure.sum_apply _ (measurableSet_goodIncrementsEvent _ _)]
        exact ENNReal.sum_le_tsum _
      have h := ENNReal.toReal_mono hfin hle
      rw [ENNReal.toReal_sum (fun k _ => hQ k)] at h
      simpa only [Q, Measure.smul_apply, smul_eq_mul,
        ENNReal.toReal_mul, ← measureReal_def] using h
    · let := oneBigJumpIncrements_isProbabilityMeasure hν n
      exact measureReal_le_one
  have hr := ENNReal.tendsto_ofReal ht
  simp only [ENNReal.ofReal_one] at hr
  apply hr.congr
  intro n
  let := oneBigJumpIncrements_isProbabilityMeasure hν n
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

end PlanarMapBoundaryLooptrees.RealWalk
