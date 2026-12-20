module

public import PlanarMapBoundaryLooptrees.Defs.NegativeDrift
import Mathlib.Probability.StrongLaw

/-!
# Real random walk preliminaries

Measurability, splicing identities, survival, and the strong law on the canonical space.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open BGW.Probability.RealWalk
open scoped ENNReal Topology

namespace PlanarMapBoundaryLooptrees.RealWalk

/-- The canonical increment measure agrees with the library's iid law. -/
theorem iidIncrements_eq (ν : ProbabilityMeasure ℝ) :
    iidIncrements ν = (iidLaw ν : Measure (ℕ → ℝ)) := rfl

/-- The canonical increment measure is a probability measure. -/
theorem iidIncrements_isProbabilityMeasure (ν : ProbabilityMeasure ℝ) :
    IsProbabilityMeasure (iidIncrements ν) := by
  rw [iidIncrements_eq]
  infer_instance

attribute [local instance] iidIncrements_isProbabilityMeasure

/-- The partial sums as a measurable path-valued function. -/
theorem measurable_positions : Measurable (fun (ω : ℕ → ℝ) k => partialSum ω k) :=
  Measurable.of_eval measurable_partialSum

/-- Adding one step to the real walk. -/
theorem partialSum_succ (ω : ℕ → ℝ) (i : ℕ) :
    partialSum ω (i + 1) = partialSum ω i + ω i :=
  Finset.sum_range_succ _ _

/-- A survival event is a finite intersection of closed position conditions. -/
theorem measurableSet_survivesUntil (n : ℕ) : MeasurableSet (survivesUntil n) := by
  have he : survivesUntil n = ⋂ i ∈ Finset.range n, {ω | 0 ≤ partialSum ω i} := by
    ext ω
    simp [survivesUntil]
  rw [he]
  exact Finset.measurableSet_biInter _ fun i _ =>
    measurableSet_le measurable_const (measurable_partialSum i)

/-- The first strict descent has not occurred before `n` exactly on the survival event. -/
theorem mem_survivesUntil_iff {n : ℕ} {ω : ℕ → ℝ} :
    ω ∈ survivesUntil n ↔ (n : ℕ∞) ≤ firstNegativeTime ω := by
  classical
  rw [firstNegativeTime, le_iInf_iff]
  constructor
  · intro h k
    split_ifs with hk
    · exact_mod_cast le_of_not_gt (fun hkn => hk.2.not_ge (h k hkn))
    · exact le_top
  · intro h k hk
    by_contra! hneg
    have hk0 : 0 < k := by
      by_contra! hz
      have he : k = 0 := by omega
      simp [he, partialSum] at hneg
    have hnk := h k
    rw [ite_eq_left ⟨hk0, hneg⟩] at hnk
    exact hk.not_ge (by exact_mod_cast hnk)

/-- A finite first descent is attained at a strictly negative position. -/
theorem firstNegativeTime_eq_iff {ω : ℕ → ℝ} {k : ℕ} :
    firstNegativeTime ω = k ↔
      (0 < k ∧ partialSum ω k < 0) ∧ ω ∈ survivesUntil k := by
  classical
  rw [mem_survivesUntil_iff]
  rw [firstNegativeTime, ENat.iInf_eq_natCast_iff, le_iInf_iff]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨j, hj⟩
    split_ifs at hj with h
    · have he : j = k := by exact_mod_cast hj
      simpa only [he] using h
    · exact (ENat.natCast_ne_top _ hj.symm).elim
  · intro h
    exact ⟨k, ite_eq_left h⟩

/-- The first negative time is a measurable extended-natural observation. -/
theorem measurable_firstNegativeTime : Measurable firstNegativeTime := by
  apply ENat.measurable_iff.mpr
  intro k
  have he : firstNegativeTime ⁻¹' {(k : ℕ∞)} =
      ({ω | partialSum ω k < 0} ∩ survivesUntil k) ∩ {ω | 0 < k} := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, firstNegativeTime_eq_iff, mem_inter_iff,
      mem_ofPred_eq]
    tauto
  rw [he]
  exact ((measurableSet_lt (measurable_partialSum k) measurable_const).inter
    (measurableSet_survivesUntil k)).inter (by by_cases h : 0 < k <;> simp [h])

/-- The splice of a prefix, a single jump, and a suffix is measurable. -/
theorem measurable_insertJump (k : ℕ) :
    Measurable (fun q : (ℕ → ℝ) × ℝ × (ℕ → ℝ) => insertJump k q.1 q.2.1 q.2.2) := by
  apply Measurable.of_eval
  intro i
  by_cases h₁ : i < k <;> by_cases h₂ : i = k <;>
    simp only [insertJump, h₁, h₂, ite_true, ite_false] <;> fun_prop

/-- Up to the splice index, the positions agree with the prefix. -/
theorem partialSum_insertJump_before {k m : ℕ} (hm : m ≤ k) (a b : ℕ → ℝ) (x : ℝ) :
    partialSum (insertJump k a x b) m = partialSum a m := by
  apply Finset.sum_congr rfl
  intro i hi
  simp [insertJump, (Finset.mem_range.mp hi).trans_le hm]

/-- After the inserted jump, positions equal the post-jump height plus the suffix walk. -/
theorem partialSum_insertJump_after (k m : ℕ) (a b : ℕ → ℝ) (x : ℝ) :
    partialSum (insertJump k a x b) (k + 1 + m) = partialSum a k + x + partialSum b m := by
  induction m with
  | zero =>
    rw [Nat.add_zero, partialSum_succ, partialSum_insertJump_before le_rfl]
    simp [insertJump, partialSum]
  | succ m ih =>
    rw [show k + 1 + (m + 1) = (k + 1 + m) + 1 by omega, partialSum_succ, ih,
      partialSum_succ, add_assoc]
    simp [insertJump, show ¬k + 1 + m < k by omega, show k + 1 + m ≠ k by omega,
      show k + 1 + m - k - 1 = m by omega]

/-- On a position path the jump condition is exactly the corresponding increment condition. -/
theorem positions_mem_goodPathEvent_iff {γ : ℝ} {n : ℕ} {ω : ℕ → ℝ} :
    (fun k => partialSum ω k) ∈ goodPathEvent γ n ↔
      ω ∈ survivesUntil (n + 1) ∧ ∃! k : ℕ, k < n ∧ γ * n ≤ ω k := by
  simp [goodPathEvent, survivesUntil, partialSum_succ]

/-- A good position path has a nonnegative prefix and a unique large increment. -/
theorem measurableSet_goodPathEvent (γ : ℝ) (n : ℕ) :
    MeasurableSet (goodPathEvent γ n) := by
  classical
  let L (k : ℕ) : Set (ℕ → ℝ) := {w | γ * n ≤ w (k + 1) - w k}
  have hL (k : ℕ) : MeasurableSet (L k) :=
    measurableSet_le measurable_const ((measurable_pi_apply (k + 1)).sub (measurable_pi_apply k))
  have he : goodPathEvent γ n =
      (⋂ k ∈ Finset.range (n + 1), {w | 0 ≤ w k}) ∩
        ⋃ k ∈ Finset.range n, L k ∩ ⋂ l ∈ (Finset.range n).erase k, (L l)ᶜ := by
    ext w
    simp only [goodPathEvent, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion,
      Finset.mem_range, Nat.lt_succ_iff, Finset.mem_erase, mem_compl_iff, L]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨k, ⟨hk, hLk⟩, hu⟩
      exact ⟨k, hk, hLk, fun l hl hLl => hl.1 (hu l ⟨hl.2, hLl⟩)⟩
    · rintro ⟨k, hk, hLk, hu⟩
      exact ⟨k, ⟨hk, hLk⟩, fun l hl => by
        by_contra hne
        exact hu l ⟨hne, hl.1⟩ hl.2⟩
  rw [he]
  exact (Finset.measurableSet_biInter _ fun k _ =>
    measurableSet_le measurable_const (measurable_pi_apply k)).inter
      (Finset.measurableSet_biUnion _ fun k _ => (hL k).inter
        (Finset.measurableSet_biInter _ fun l _ => (hL l).compl))

/-- The strong law for the canonical real walk. -/
theorem ae_partialSum_div_tendsto (ν : ProbabilityMeasure ℝ)
    (hint : Integrable (fun x : ℝ => x) (ν : Measure ℝ)) :
    ∀ᵐ ω ∂iidIncrements ν,
      Tendsto (fun n : ℕ => partialSum ω n / n) atTop (𝓝 (∫ x, x ∂(ν : Measure ℝ))) := by
  rw [iidIncrements_eq]
  let X (i : ℕ) (ω : ℕ → ℝ) := ω i
  have hm (i : ℕ) : Measurable (X i) := measurable_pi_apply i
  have hi : Integrable (X 0) (iidLaw ν : Measure (ℕ → ℝ)) := by
    rw [← map_coord ν 0] at hint
    exact hint.comp_aemeasurable (hm 0).aemeasurable
  have hid (i : ℕ) : IdentDistrib (X i) (X 0) (iidLaw ν : Measure (ℕ → ℝ))
      (iidLaw ν : Measure (ℕ → ℝ)) :=
    ⟨(hm i).aemeasurable, (hm 0).aemeasurable, (map_coord ν i).trans (map_coord ν 0).symm⟩
  have hmean : (∫ ω, X 0 ω ∂(iidLaw ν : Measure (ℕ → ℝ))) = ∫ x, x ∂(ν : Measure ℝ) := by
    change (∫ ω, X 0 ω ∂(iidLaw ν : Measure (ℕ → ℝ))) = ∫ x, id x ∂(ν : Measure ℝ)
    rw [← map_coord ν 0]
    exact (integral_map (hm 0).aemeasurable aestronglyMeasurable_id).symm
  simpa only [hmean, X, partialSum] using
    strong_law_ae_real X hi (fun _ _ hne => (iIndepFun_coord ν).indepFun hne) hid

/-- The strong-law error is bounded by an arbitrarily small linear term plus a constant. -/
theorem partialSum_error_bound {b : ℕ → ℝ} {γ ε : ℝ} (hε : 0 < ε)
    (hb : Tendsto (fun i : ℕ => partialSum b i / i) atTop (𝓝 (-γ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ℕ, |partialSum b i + γ * i| ≤ ε * i + C := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp <|
    (Metric.tendsto_nhds.mp hb ε hε).and (eventually_gt_atTop 0)
  let C : ℝ := ∑ i ∈ Finset.range N, |partialSum b i + γ * i|
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨C, hC, fun i => ?_⟩
  by_cases hi : i < N
  · exact (Finset.single_le_sum (fun j _ => abs_nonneg (partialSum b j + γ * j))
      (Finset.mem_range.mpr hi)).trans (le_add_of_nonneg_left (by positivity))
  · obtain ⟨herr, hip⟩ := hN i (le_of_not_gt hi)
    have hip' : 0 < (i : ℝ) := by exact_mod_cast hip
    rw [Real.dist_eq, sub_neg_eq_add] at herr
    have he : partialSum b i / i + γ = (partialSum b i + γ * i) / i := by
      field_simp
    rw [he, abs_div, abs_of_pos hip', div_lt_iff₀ hip'] at herr
    linarith

end PlanarMapBoundaryLooptrees.RealWalk
