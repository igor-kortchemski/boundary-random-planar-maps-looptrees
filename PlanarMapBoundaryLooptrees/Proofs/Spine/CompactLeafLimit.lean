module

public import PlanarMapBoundaryLooptrees.Proofs.Spine.LeafLimit

@[expose] public section

open BGW BGW.Spine BGW.StableTrees Filter MeasureTheory Set
open scoped ENNReal Topology

namespace PlanarMapBoundaryLooptrees.Spine

/-- At positive norming the normalized leaf count is nondecreasing in time. -/
theorem monotone_normalizedSpineLeaves {B : ℕ → ℝ} {n : ℕ} (hB : 0 < B n)
    (s : ℕ → SpineStep) :
    Monotone (fun t => normalizedSpineLeaves B n t s) := by
  intro t u htu
  have hh : spineHeight B n t ≤ spineHeight B n u :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right htu (by positivity))
  unfold normalizedSpineLeaves
  apply div_le_div_of_nonneg_right _ hB.le
  exact_mod_cast (by
    simp only [trunkLeaves_spinePrefix]
    exact Nat.add_le_add_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hh) (fun _ _ _ => Nat.zero_le _)) 1 :
    trunkLeaves (spinePrefix s (spineHeight B n t)) ≤
      trunkLeaves (spinePrefix s (spineHeight B n u)))

/-- The uniform leaf-count deviation over a time interval is measurable. The event is the
countable union over the possible observed heights and leaf counts. -/
theorem measurableSet_normalizedSpineLeaves_deviation (B : ℕ → ℝ) (n : ℕ) (T ε : ℝ) :
    MeasurableSet {s | ∃ t ∈ Icc 0 T, ε < |normalizedSpineLeaves B n t s - 2 * t|} := by
  let A (p : ℕ × ℕ) := {s : ℕ → SpineStep | trunkLeaves (spinePrefix s p.1) = p.2}
  let C (p : ℕ × ℕ) :=
    ∃ t ∈ Icc (0 : ℝ) T, spineHeight B n t = p.1 ∧ ε < |(p.2 : ℝ) / B n - 2 * t|
  have hA (p : ℕ × ℕ) : MeasurableSet (A p) :=
    (measurable_of_countable (fun s : Fin p.1 → SpineStep => trunkLeaves (List.ofFn s))).comp
      (Measurable.of_eval fun i => measurable_pi_apply (i : ℕ)) (measurableSet_singleton p.2)
  have he : {s | ∃ t ∈ Icc 0 T, ε < |normalizedSpineLeaves B n t s - 2 * t|} =
      ⋃ p, A p ∩ {s | C p} := by
    ext s
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨t, ht, herr⟩
      exact ⟨⟨spineHeight B n t, trunkLeaves (spinePrefix s (spineHeight B n t))⟩,
        rfl, t, ht, rfl, herr⟩
    · rintro ⟨⟨h, j⟩, hA, t, ht, hheight, herr⟩
      change trunkLeaves (spinePrefix s h) = j at hA
      exact ⟨t, ht, by simpa only [normalizedSpineLeaves, hheight, hA] using herr⟩
  rw [he]
  apply MeasurableSet.iUnion
  intro p
  by_cases hp : C p <;> simp [hp, hA p]

private theorem grid_bound {T δ : ℝ} (hδ : 0 < δ)
    {f : ℝ → ℝ} (hf : Monotone f) (ε : ℝ)
    (hgrid : ∀ i : Fin (⌊T / δ⌋₊ + 2),
      |f ((i : ℝ) * δ) - 2 * ((i : ℝ) * δ)| ≤ ε) :
    ∀ t ∈ Icc 0 T, |f t - 2 * t| ≤ ε + 2 * δ := by
  intro t ht
  let k := ⌊t / δ⌋₊
  have hk : k ≤ ⌊T / δ⌋₊ := Nat.floor_mono (div_le_div_of_nonneg_right ht.2 hδ.le)
  let i : Fin (⌊T / δ⌋₊ + 2) := ⟨k, by omega⟩
  let j : Fin (⌊T / δ⌋₊ + 2) := ⟨k + 1, by omega⟩
  have hlow : (k : ℝ) * δ ≤ t :=
    (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg ht.1 hδ.le))
  have hupp : t ≤ ((k : ℝ) + 1) * δ :=
    (div_le_iff₀ hδ).mp (Nat.lt_floor_add_one (t / δ)).le
  have hleft := (abs_le.mp (hgrid i)).1
  have hright := (abs_le.mp (hgrid j)).2
  change -ε ≤ f ((k : ℝ) * δ) - 2 * ((k : ℝ) * δ) at hleft
  change f ((↑(k + 1) : ℝ) * δ) - 2 * ((↑(k + 1) : ℝ) * δ) ≤ ε at hright
  rw [Nat.cast_add_one] at hright
  rw [abs_le]
  exact ⟨by linarith [hf hlow], by linarith [hf hupp]⟩

/-- The normalized leaf count converges in probability uniformly on compact time intervals. -/
theorem tendsto_measure_uniform_normalizedSpineLeaves {μ : PMF ℕ} (hc : IsCritical μ)
    {B : ℕ → ℝ} (hB : GaussianNorming μ B) (hne : μ 1 ≠ 1)
    {T ε : ℝ} (_hT : 0 ≤ T) (hε : 0 < ε) :
    Tendsto (fun n => (infiniteSpineLaw μ hc).real
      {s | ∃ t ∈ Icc 0 T, ε < |normalizedSpineLeaves B n t s - 2 * t|}) atTop (𝓝 0) := by
  let P := infiniteSpineLaw μ hc
  have : IsProbabilityMeasure P := by
    rw [show P = _ from infiniteSpineLaw_eq_infinitePi μ hc]
    infer_instance
  let δ := ε / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let t (i : Fin (⌊T / δ⌋₊ + 2)) : ℝ := (i : ℝ) * δ
  let A (n : ℕ) (i : Fin (⌊T / δ⌋₊ + 2)) :=
    {s | ε / 2 < |normalizedSpineLeaves B n (t i) s - 2 * t i|}
  have ht (i : Fin (⌊T / δ⌋₊ + 2)) : 0 ≤ t i := mul_nonneg (Nat.cast_nonneg _) hδ.le
  have hlim (i : Fin (⌊T / δ⌋₊ + 2)) :
      Tendsto (fun n => P.real (A n i)) atTop (𝓝 0) :=
    tendsto_measure_normalizedSpineLeaves hc hB hne (ht i) (half_pos hε)
  have hsum : Tendsto (fun n => ∑ i, P.real (A n i)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => hlim i)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hsum
  filter_upwards [hB.tendsto_norming_atTop.eventually_gt_atTop 0] with n hn
  change P.real {s | ∃ t ∈ Icc 0 T, ε < |normalizedSpineLeaves B n t s - 2 * t|} ≤ _
  refine (measureReal_mono (s₂ := ⋃ i, A n i) ?_).trans (measureReal_iUnion_fintype_le _)
  intro s hs
  by_contra hbad
  have hg (i : Fin (⌊T / δ⌋₊ + 2)) : |normalizedSpineLeaves B n (t i) s - 2 * t i| ≤ ε / 2 :=
    not_lt.mp fun hi => hbad (mem_iUnion.mpr ⟨i, hi⟩)
  obtain ⟨u, hu, herr⟩ := hs
  have hb := grid_bound hδ (monotone_normalizedSpineLeaves hn s) (ε / 2) hg u hu
  exact (not_lt_of_ge (hb.trans (by dsimp [δ]; linarith))) herr

end PlanarMapBoundaryLooptrees.Spine
