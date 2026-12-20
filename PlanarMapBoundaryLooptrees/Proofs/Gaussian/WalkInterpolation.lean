module

public import PlanarMapBoundaryLooptrees.Defs.Coding
public import BGW.Skorokhod.VervaatStep
public import BGW.ContinuumTrees.LeafMeasure
import BGW.Tree.AttachedForestHeight

@[expose] public section

open BGW BGW.Skorokhod BGW.ContinuumTrees Set

namespace PlanarMapBoundaryLooptrees.Proposition14

private theorem interpolation_cell (a : ℕ → ℝ) (n : ℕ) {t : ℝ}
    (ht : t ∈ Icc (n : ℝ) (n + 1)) :
    (fun t : ℝ => (1 - (t - ⌊t⌋₊)) * a ⌊t⌋₊ + (t - ⌊t⌋₊) * a (⌊t⌋₊ + 1)) t =
      (1 - (t - n)) * (a n) + (t - n) * (a (n + 1)) := by
  by_cases he : t = n + 1
  · subst t
    have hf : ⌊(n : ℝ) + 1⌋₊ = n + 1 := by
      rw [← Nat.cast_add_one, Nat.floor_natCast]
    simp [hf]
  · have hf : ⌊t⌋₊ = n := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg n) ht.1)).2
      ⟨ht.1, lt_of_le_of_ne ht.2 he⟩
    simp only [hf]

private theorem continuousOn_interpolation_cell (a : ℕ → ℝ) (n : ℕ) :
    ContinuousOn (fun t : ℝ =>
      (1 - (t - ⌊t⌋₊)) * a ⌊t⌋₊ + (t - ⌊t⌋₊) * a (⌊t⌋₊ + 1))
      (Icc (n : ℝ) (n + 1)) := by
  apply ContinuousOn.congr (f := fun t : ℝ =>
    (1 - (t - n)) * (a n) + (t - n) * (a (n + 1)))
      (by fun_prop)
  intro t ht
  exact interpolation_cell a n ht

private theorem continuousOn_interpolation_Iic (a : ℕ → ℝ) (n : ℕ) :
    ContinuousOn (fun t : ℝ =>
      (1 - (t - ⌊t⌋₊)) * a ⌊t⌋₊ + (t - ⌊t⌋₊) * a (⌊t⌋₊ + 1)) (Iic (n : ℝ)) := by
  induction n with
  | zero =>
    apply ContinuousOn.congr (f := fun t : ℝ =>
      (1 - t) * (a 0) + t * (a 1)) (by fun_prop)
    intro t ht
    have ht0 : t ≤ 0 := by simpa using ht
    have hf : ⌊t⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    simp [hf]
  | succ n ih =>
    have hu : Iic (n : ℝ) ∪ Icc (n : ℝ) (n + 1) = Iic ((n + 1 : ℕ) : ℝ) := by
      ext t
      simp only [mem_union, mem_Iic, mem_Icc, Nat.cast_add, Nat.cast_one]
      constructor
      · rintro (h | h) <;> linarith [h]
      · intro h
        rcases le_total t (n : ℝ) with hn | hn
        · exact Or.inl hn
        · exact Or.inr ⟨hn, h⟩
    rw [← hu]
    exact ih.union_of_isClosed (continuousOn_interpolation_cell a n) isClosed_Iic isClosed_Icc

/-- The interpolated height is continuous. -/
private theorem continuous_interpolation (a : ℕ → ℝ) :
    Continuous (fun t : ℝ =>
      (1 - (t - ⌊t⌋₊)) * a ⌊t⌋₊ + (t - ⌊t⌋₊) * a (⌊t⌋₊ + 1)) := by
  rw [continuous_iff_continuousAt]
  intro t
  have ht : t < ((⌊t⌋₊ + 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one t
  exact (continuousOn_interpolation_Iic a (⌊t⌋₊ + 1)).continuousAt (Iic_mem_nhds ht)

/-- The guarded Łukasiewicz path always uses its continuous interpolation. -/
theorem lukasiewiczPath_apply (B : ℕ → ℝ) (n : ℕ) (τ : PlaneTree) (t : unitInterval) :
    lukasiewiczPath B n τ t = lukasiewiczLin τ (n * (t : ℝ)) / B n := by
  have hc : Continuous (lukasiewiczLin τ) :=
    continuous_interpolation (fun i => if i ≤ τ.size then (τ.lukasiewicz i : ℝ) else 0)
  have hh : Continuous (fun t : unitInterval => lukasiewiczLin τ (n * (t : ℝ)) / B n) :=
    (hc.comp (continuous_const.mul continuous_subtype_val)).div_const _
  rw [lukasiewiczPath, dite_eq_left hh]
  rfl

/-- At fixed size the interpolated and step walks are within one maximal increment. -/
theorem dist_lukasiewiczPath_stepPath_le (a : ℕ → ℝ) (τ : PlaneTree)
    {n : ℕ} (hn : τ.size = n) (ha : 0 < a n) (t : unitInterval) :
    dist (lukasiewiczPath a n τ t) (stepPath τ.increments (a n) t) ≤
      ((τ.maxDegree : ℝ) + 1) / a n := by
  rw [lukasiewiczPath_apply, Real.dist_eq]
  let s : ℝ := n * (t : ℝ)
  let i := ⌊s⌋₊
  have hs0 : 0 ≤ s := mul_nonneg (Nat.cast_nonneg n) t.2.1
  have hsn : s ≤ n := mul_le_of_le_one_right (Nat.cast_nonneg n) t.2.2
  have his : (i : ℝ) ≤ s := Nat.floor_le hs0
  have hi : i ≤ n := by exact_mod_cast his.trans hsn
  change |lukasiewiczLin τ s / a n -
      ((τ.increments.take ⌊(τ.increments.length : ℝ) * (t : ℝ)⌋₊).sum : ℝ) / a n| ≤ _
  rw [PlaneTree.length_increments, hn]
  change |lukasiewiczLin τ s / a n - (τ.lukasiewicz i : ℝ) / a n| ≤ _
  rw [← sub_div, abs_div, abs_of_pos ha, div_le_div_iff_of_pos_right ha]
  by_cases h : i < n
  · have hlen : i < τ.increments.length := by simpa [hn] using h
    have hdlen : i < τ.degrees.length := by simpa [hn] using h
    have hi0 : i ≤ τ.size := hn ▸ hi
    have hi1 : i + 1 ≤ τ.size := hn ▸ h
    have hw : τ.lukasiewicz (i + 1) =
        τ.lukasiewicz i + ((τ.degrees[i] : ℤ) - 1) := by
      rw [PlaneTree.lukasiewicz, List.sum_take_succ _ _ hlen]
      simp only [PlaneTree.increments, List.getElem_map]
      rfl
    have hdeg : τ.degrees[i] ≤ τ.maxDegree := by
      rw [PlaneTree.maxDegree_eq_degrees_sup]
      exact Finset.le_sup (f := id) (List.mem_toFinset.mpr (List.getElem_mem _))
    change |(1 - (s - i)) * (if i ≤ τ.size then (τ.lukasiewicz i : ℝ) else 0) +
      (s - i) * (if i + 1 ≤ τ.size then (τ.lukasiewicz (i + 1) : ℝ) else 0) -
        (τ.lukasiewicz i : ℝ)| ≤ _
    rw [ite_eq_left hi0, ite_eq_left hi1, hw]
    push_cast
    rw [show (1 - (s - i)) * (τ.lukasiewicz i : ℝ) +
      (s - i) * ((τ.lukasiewicz i : ℝ) + ((τ.degrees[i] : ℝ) - 1)) -
        (τ.lukasiewicz i : ℝ) = (s - i) * ((τ.degrees[i] : ℝ) - 1) by ring,
      abs_mul, abs_of_nonneg (sub_nonneg.mpr his)]
    have hf := Nat.lt_floor_add_one s
    have hb : |(τ.degrees[i] : ℝ) - 1| ≤ (τ.maxDegree : ℝ) + 1 := by
      rw [abs_le]
      have hm : (τ.degrees[i] : ℝ) ≤ τ.maxDegree := by exact_mod_cast hdeg
      have hm0 : (0 : ℝ) ≤ τ.degrees[i] := Nat.cast_nonneg _
      have hmax : (0 : ℝ) ≤ τ.maxDegree := Nat.cast_nonneg _
      constructor <;> linarith
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans hb
  · have hin : i = n := le_antisymm hi (le_of_not_gt h)
    have hsi : s = i := le_antisymm (hin ▸ hsn) his
    have hi0 : i ≤ τ.size := hn ▸ hi
    change |(1 - (s - i)) * (if i ≤ τ.size then (τ.lukasiewicz i : ℝ) else 0) +
      (s - i) * (if i + 1 ≤ τ.size then (τ.lukasiewicz (i + 1) : ℝ) else 0) -
        (τ.lukasiewicz i : ℝ)| ≤ _
    rw [sub_eq_zero.mpr hsi, ite_eq_left hi0]
    simp
    positivity

/-- A valid DFS rank occurs at its unclamped mesh time. -/
theorem coe_idxTime_fin (τ : PlaneTree) (i : Fin τ.size) :
    (LeafMeasure.idxTime τ.size i : ℝ) = (i : ℝ) / τ.size := by
  have hn : (0 : ℝ) < τ.size := by exact_mod_cast τ.size_pos
  have h0 : 0 ≤ (i : ℝ) / τ.size := by positivity
  have h1 : (i : ℝ) / τ.size ≤ 1 :=
    (div_le_one hn).mpr (by exact_mod_cast i.isLt.le)
  simp only [LeafMeasure.idxTime, Set.coe_projIcc, min_eq_right h1, max_eq_right h0]

/-- At a mesh point the interpolation equals the discrete Łukasiewicz value. -/
theorem lukasiewiczPath_idxTime (B : ℕ → ℝ) (τ : PlaneTree) (i : Fin τ.size) :
    lukasiewiczPath B τ.size τ (LeafMeasure.idxTime τ.size i) =
      (τ.lukasiewicz i : ℝ) / B τ.size := by
  have hn : (τ.size : ℝ) ≠ 0 := by exact_mod_cast τ.size_pos.ne'
  rw [lukasiewiczPath_apply]
  have hi : (τ.size : ℝ) * (LeafMeasure.idxTime τ.size i : ℝ) = i := by
    rw [coe_idxTime_fin]
    field_simp
  rw [hi]
  unfold lukasiewiczLin
  simp [i.isLt.le]

end PlanarMapBoundaryLooptrees.Proposition14
