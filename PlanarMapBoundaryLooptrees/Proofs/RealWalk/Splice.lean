module

public import PlanarMapBoundaryLooptrees.Proofs.RealWalk.Survival

/-!
# Disintegration of the real one-large-jump law
-/

public section

open MeasureTheory ProbabilityTheory Set
open BGW.Probability.RealWalk BGW.Analysis.RegularVariation
open scoped ENNReal

namespace PlanarMapBoundaryLooptrees.RealWalk

attribute [local instance] iidIncrements_isProbabilityMeasure

/-- The probability of choosing the large-jump index `k`. -/
@[expose] noncomputable def jumpWeight (ν : ProbabilityMeasure ℝ) (k : ℕ) : ℝ≥0∞ :=
  iidIncrements ν (survivesUntil (k + 1)) / survivalSum ν

/-- The one-large-jump component at fixed index `k` and threshold `x`. -/
@[expose] noncomputable def spliceLaw (ν : ProbabilityMeasure ℝ) (k : ℕ) (x : ℝ) : Measure (ℕ → ℝ) :=
  ((conditionedIncrements ν (k + 1)).prod (((ν : Measure ℝ)[| Ici x]).prod
    (iidIncrements ν))).map (fun q => insertJump k q.1 q.2.1 q.2.2)

/-- The mixture is the weighted sum of the fixed-index laws. -/
theorem oneBigJumpIncrements_eq_sum (ν : ProbabilityMeasure ℝ) (γ : ℝ) (n : ℕ) :
    oneBigJumpIncrements ν γ n =
      Measure.sum (fun k => jumpWeight ν k • spliceLaw ν k (γ * n)) := by
  unfold oneBigJumpIncrements jumpWeight spliceLaw conditionedIncrements survivalSum
  rfl

/-- The fixed-index splice is a probability law. -/
theorem spliceLaw_isProbabilityMeasure {ν : ProbabilityMeasure ℝ} {β : ℝ}
    (hreg : IsRegVaryAtTop (stepRightTail ν) (-β)) (k : ℕ) (x : ℝ) :
    IsProbabilityMeasure (spliceLaw ν k x) := by
  let := conditionedIncrements_isProbabilityMeasure hreg (k + 1)
  let := cond_isProbabilityMeasure (measure_Ici_ne_zero hreg x)
  rw [spliceLaw, Measure.isProbabilityMeasure_map_iff (measurable_insertJump k).aemeasurable]
  infer_instance

/-- The weights sum to one when the expected passage time is finite. -/
theorem tsum_jumpWeight {ν : ProbabilityMeasure ℝ} (hE : survivalSum ν ≠ ⊤) :
    ∑' k, jumpWeight ν k = 1 := by
  simp only [jumpWeight, div_eq_mul_inv, ENNReal.tsum_mul_right]
  change survivalSum ν * (survivalSum ν)⁻¹ = 1
  exact ENNReal.mul_inv_cancel (ne_of_gt (zero_lt_one.trans_le (one_le_survivalSum ν))) hE

/-- The one-large-jump mixture is a probability law. -/
theorem oneBigJumpIncrements_isProbabilityMeasure {ν : ProbabilityMeasure ℝ} {γ β : ℝ}
    (hν : NegativeDriftTail ν γ β) (n : ℕ) :
    IsProbabilityMeasure (oneBigJumpIncrements ν γ n) := by
  have hE := survivalSum_ne_top ν hν.integrable (hν.mean ▸ neg_lt_zero.mpr hν.drift_pos)
  let (k : ℕ) := spliceLaw_isProbabilityMeasure hν.right_tail k (γ * n)
  refine ⟨?_⟩
  rw [oneBigJumpIncrements_eq_sum, Measure.sum_apply _ MeasurableSet.univ]
  simpa only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one] using tsum_jumpWeight hE

/-- Splicing an unconditioned iid prefix, step, and suffix gives the original iid law. -/
theorem map_splice_iid (ν : ProbabilityMeasure ℝ) (k : ℕ) :
    ((iidIncrements ν).prod ((ν : Measure ℝ).prod (iidIncrements ν))).map
      (fun q => insertJump k q.1 q.2.1 q.2.2) = iidIncrements ν := by
  let μ := iidIncrements ν
  let A (ω : ℕ → ℝ) (i : ℕ) := if i < k then ω i else 0
  let X (ω : ℕ → ℝ) := ω k
  let B (ω : ℕ → ℝ) (i : ℕ) := ω (k + 1 + i)
  let XB (ω : ℕ → ℝ) := (X ω, B ω)
  let AXB (ω : ℕ → ℝ) := (A ω, XB ω)
  let F (q : (ℕ → ℝ) × ℝ × (ℕ → ℝ)) := insertJump k q.1 q.2.1 q.2.2
  have hA : Measurable A := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i < k <;> simp [A, hi, measurable_pi_apply]
  have hX : Measurable X := measurable_pi_apply k
  have hB : Measurable B := by
    dsimp [B]
    fun_prop
  have hXB : Measurable XB := hX.prodMk hB
  have hF : Measurable F := measurable_insertJump k
  have hi : iIndepFun (fun i (ω : ℕ → ℝ) => ω i) μ := iIndepFun_coord ν
  have hXlaw : μ.map X = (ν : Measure ℝ) := map_coord ν k
  have hBlaw : μ.map B = μ :=
    Measure.map_infinitePi_infinitePi_of_inj
      (fun i j (h : k + 1 + i = k + 1 + j) => by omega)
  have hlaw : μ.map XB = (ν : Measure ℝ).prod μ := by
    let f (a : ({k} : Set ℕ) → ℝ) := a ⟨k, rfl⟩
    let g (a : Ioi k → ℝ) (i : ℕ) := a ⟨k + 1 + i, by
      change k < k + 1 + i
      omega⟩
    have hind := hi.indepFun_set {k} (Ioi k) (by simp) (fun i => measurable_pi_apply i)
    have hind' : IndepFun X B μ := hind.comp (measurable_pi_apply _ : Measurable f)
      (by dsimp [g]; fun_prop : Measurable g)
    exact (hind'.map_prod_eq_prod_map_map hX.aemeasurable hB.aemeasurable).trans
      (by rw [hXlaw, hBlaw])
  have hsplit : μ.map AXB = (μ.map A).prod ((ν : Measure ℝ).prod μ) := by
    let f (a : Iio k → ℝ) (i : ℕ) := if h : i < k then a ⟨i, h⟩ else 0
    let g (a : Ici k → ℝ) := (a ⟨k, mem_Ici.mpr le_rfl⟩, fun i => a ⟨k + 1 + i, by
      change k ≤ k + 1 + i
      omega⟩)
    have hf : Measurable f := by
      apply Measurable.of_eval
      intro i
      by_cases h : i < k
      · simpa only [f, dite_eq_left h] using (measurable_pi_apply (⟨i, h⟩ : Iio k))
      · simp [f, h]
    have hg : Measurable g := by
      dsimp [g]
      fun_prop
    have hind := hi.indepFun_set (Iio k) (Ici k) (by simp) (fun i => measurable_pi_apply i)
    have hind' : IndepFun A XB μ := hind.comp hf hg
    exact (hind'.map_prod_eq_prod_map_map hA.aemeasurable hXB.aemeasurable).trans
      (by rw [hlaw])
  have hleft : F ∘ Prod.map A (id : ℝ × (ℕ → ℝ) → _) = F := by
    funext q i
    by_cases h : i < k <;> simp [F, A, insertJump, h]
  have hright : F ∘ AXB = id := by
    funext ω i
    change insertJump k (A ω) (X ω) (B ω) i = ω i
    rcases lt_trichotomy i k with h | rfl | h
    · simp [A, insertJump, h]
    · simp [X, insertJump]
    · have he : k + 1 + (i - k - 1) = i := by omega
      simp [insertJump, not_lt.mpr h.le, h.ne', B, he]
  change (μ.prod ((ν : Measure ℝ).prod μ)).map F = μ
  calc
    _ = ((μ.map A).prod ((ν : Measure ℝ).prod μ)).map F := by
      have hm := Measure.map_prod_map μ ((ν : Measure ℝ).prod μ) hA measurable_id
      rw [Measure.map_id] at hm
      rw [hm, Measure.map_map hF (hA.prodMap measurable_id), hleft]
    _ = μ := by
      rw [← hsplit, Measure.map_map hF (hA.prodMk hXB), hright, Measure.map_id]

/-- The walk survives to the designated jump and reaches its threshold at that jump. -/
@[expose] def jumpPrefixEvent (k : ℕ) (x : ℝ) : Set (ℕ → ℝ) :=
  survivesUntil (k + 1) ∩ {ω | x ≤ ω k}

/-- The event specifying the survival prefix and the designated jump is measurable. -/
theorem measurableSet_jumpPrefixEvent (k : ℕ) (x : ℝ) :
    MeasurableSet (jumpPrefixEvent k x) :=
  (measurableSet_survivesUntil _).inter (measurableSet_le measurable_const (measurable_pi_apply k))

/-- The splice law is a scalar multiple of the iid law restricted to its jump-prefix event. -/
theorem spliceLaw_eq_smul_restrict (ν : ProbabilityMeasure ℝ) (k : ℕ) (x : ℝ) :
    spliceLaw ν k x =
      ((iidIncrements ν (survivesUntil (k + 1)))⁻¹ * ((ν : Measure ℝ) (Ici x))⁻¹) •
        (iidIncrements ν).restrict (jumpPrefixEvent k x) := by
  let μ := iidIncrements ν
  let P := survivesUntil (k + 1)
  let V := Ici x
  let E := jumpPrefixEvent k x
  let F (q : (ℕ → ℝ) × ℝ × (ℕ → ℝ)) := insertJump k q.1 q.2.1 q.2.2
  have hF : Measurable F := measurable_insertJump k
  have hpre : F ⁻¹' E = P ×ˢ (V ×ˢ univ) := by
    ext q
    change (F q ∈ P ∧ x ≤ F q k) ↔ q.1 ∈ P ∧ q.2.1 ∈ V ∧ q.2.2 ∈ (univ : Set (ℕ → ℝ))
    have hp : F q ∈ P ↔ q.1 ∈ P := by
      change (∀ i < k + 1, 0 ≤ partialSum (F q) i) ↔ (∀ i < k + 1, 0 ≤ partialSum q.1 i)
      simp only [Nat.lt_succ_iff]
      exact ⟨fun h i hi => partialSum_insertJump_before hi q.1 q.2.2 q.2.1 ▸ h i hi,
        fun h i hi => (partialSum_insertJump_before hi q.1 q.2.2 q.2.1).symm ▸ h i hi⟩
    simp [F, insertJump, V] at hp ⊢
    exact fun _ => hp
  have hr : ((μ.restrict P).prod (((ν : Measure ℝ).restrict V).prod μ)).map F =
      μ.restrict E := by
    rw [← Measure.restrict_univ (μ := μ), Measure.prod_restrict, Measure.prod_restrict,
      ← hpre, ← Measure.restrict_map hF (measurableSet_jumpPrefixEvent _ _),
      Measure.restrict_univ, map_splice_iid]
  change (((μ P)⁻¹ • μ.restrict P).prod
    ((((ν : Measure ℝ) V)⁻¹ • (ν : Measure ℝ).restrict V).prod μ)).map F = _
  rw [Measure.prod_smul_left (ν := μ) (((ν : Measure ℝ) V)⁻¹), Measure.prod_smul_left,
    Measure.prod_smul_right, smul_smul, Measure.map_smul _ hF.aemeasurable, hr]

end PlanarMapBoundaryLooptrees.RealWalk
