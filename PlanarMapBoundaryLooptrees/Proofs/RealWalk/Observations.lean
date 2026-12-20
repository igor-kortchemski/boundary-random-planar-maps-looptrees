module

public import PlanarMapBoundaryLooptrees.Defs.Skorokhod
public import PlanarMapBoundaryLooptrees.Proofs.RealWalk.Basic
import BGW.Probability.RealWalkExitCount

/-!
# Measurable observations of real walks at compact horizons
-/

public section

open MeasureTheory Set
open BGW.Skorokhod BGW.Probability.RealWalk BGW.Probability.RandomWalk
open scoped ENNReal NNReal

namespace PlanarMapBoundaryLooptrees.RealWalk

/-- Pad an increment sequence by n initial zeros. -/
@[expose] def paddedIncrements (n : ℕ) (ω : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i < n then 0 else ω (i - n)

/-- Padding the initial increments is measurable. -/
theorem measurable_paddedIncrements (n : ℕ) : Measurable (paddedIncrements n) := by
  apply Measurable.of_eval
  intro i
  by_cases h : i < n <;> simp only [paddedIncrements, h, ite_true, ite_false] <;> fun_prop

/-- A partial sum after padding is the original partial sum at the translated index. -/
theorem partialSum_paddedIncrements (n m : ℕ) (ω : ℕ → ℝ) :
    partialSum (paddedIncrements n ω) m = partialSum ω (m - n) := by
  have hzero (j : ℕ) (hj : j ≤ n) : partialSum (paddedIncrements n ω) j = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [paddedIncrements, (Finset.mem_range.mp hi).trans_le hj]
  by_cases hm : m ≤ n
  · rw [hzero m hm, Nat.sub_eq_zero_of_le hm]
    simp [partialSum]
  · have hm' : n ≤ m := le_of_lt (lt_of_not_ge hm)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm'
    rw [partialSum_add, hzero n le_rfl, zero_add]
    simp [blockSum, paddedIncrements, partialSum]

/-- At every compact horizon the shifted real walk is the step path of its padded increments. -/
theorem restrict_shiftedRealWalk (T : ℝ≥0) (n : ℕ) (ω : ℕ → ℝ) :
    DLoc.restrict T (shiftedRealWalk n ω) = realStepPath T n n (paddedIncrements n ω) := by
  apply BGW.Skorokhod.ext
  intro t
  let k := ⌈(T : ℝ)⌉₊
  let u : Icc (0 : ℝ) ((k : ℝ) + 1) :=
    ⟨t, t.2.1, t.2.2.trans ((Nat.le_ceil (T : ℝ)).trans (by linarith))⟩
  let p : CompatiblePaths (fun j : ℕ => (j : ℝ) + 1) strictMono_succHorizon :=
    ⟨fun j => realStepPath ((j : ℝ) + 1) n n (paddedIncrements n ω), by
      intro j
      apply BGW.Skorokhod.ext
      intro x
      rfl⟩
  change (DLoc.glue p).1 ⟨u, u.2.1⟩ = _
  rw [DLoc.restrict_glue p k u]
  rfl

/-- At every compact horizon the shifted Pareto walk is the corresponding single-jump path. -/
theorem restrict_shiftedParetoWalk (T : ℝ≥0) (γ J : ℝ) :
    DLoc.restrict T (shiftedParetoWalk γ J) = shiftedParetoPath T γ J := by
  apply BGW.Skorokhod.ext
  intro t
  let k := ⌈(T : ℝ)⌉₊
  let u : Icc (0 : ℝ) ((k : ℝ) + 1) :=
    ⟨t, t.2.1, t.2.2.trans ((Nat.le_ceil (T : ℝ)).trans (by linarith))⟩
  let p : CompatiblePaths (fun j : ℕ => (j : ℝ) + 1) strictMono_succHorizon :=
    ⟨fun j => shiftedParetoPath ((j : ℝ) + 1) γ J, by
      intro j
      apply BGW.Skorokhod.ext
      intro x
      simp [BGW.Skorokhod.restrict]⟩
  change (DLoc.glue p).1 ⟨u, u.2.1⟩ = _
  rw [DLoc.restrict_glue p k u]
  change shiftedParetoPath ((k : ℝ) + 1) γ J u = _
  rw [shiftedParetoPath_apply, shiftedParetoPath_apply]

/-- Evaluation of the shifted real walk in terms of its unpadded positions. -/
theorem restrict_shiftedRealWalk_apply (T : ℝ≥0) (n : ℕ) (ω : ℕ → ℝ)
    (t : Icc (0 : ℝ) (T : ℝ)) :
    DLoc.restrict T (shiftedRealWalk n ω) t =
      if 1 ≤ (t : ℝ) then partialSum ω ⌊(n : ℝ) * ((t : ℝ) - 1)⌋₊ / n else 0 := by
  rw [restrict_shiftedRealWalk, realStepPath_apply, partialSum_paddedIncrements,
    ← Nat.floor_sub_natCast, ← mul_sub_one]
  split_ifs with ht
  · rfl
  · rw [Nat.floor_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (sub_nonpos.mpr (le_of_not_ge ht)))]
    simp [partialSum]

/-- The shifted real walk is a measurable local path. -/
theorem measurable_shiftedRealWalk (n : ℕ) : Measurable (shiftedRealWalk n) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (shiftedRealWalk n) (inferInstance : MeasurableSpace DLoc) ≤ _
  rw [DLoc.measurableSpace_eq_iSup_comap_restrict, MeasurableSpace.comap_iSup, iSup_le_iff]
  intro k
  rw [MeasurableSpace.comap_comp]
  apply Measurable.comap_le
  simpa only [Function.comp_def, restrict_shiftedRealWalk] using
    (measurable_realStepPath ((k : ℝ≥0) : ℝ) n n).comp (measurable_paddedIncrements n)

/-- The shifted Pareto walk is measurable in the jump size. -/
theorem measurable_shiftedParetoWalk (γ : ℝ) : Measurable (shiftedParetoWalk γ) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (shiftedParetoWalk γ) (inferInstance : MeasurableSpace DLoc) ≤ _
  rw [DLoc.measurableSpace_eq_iSup_comap_restrict, MeasurableSpace.comap_iSup, iSup_le_iff]
  intro k
  rw [MeasurableSpace.comap_comp]
  apply Measurable.comap_le
  simpa only [Function.comp_def, restrict_shiftedParetoWalk] using
    measurable_shiftedParetoPath ((k : ℝ≥0) : ℝ) γ

/-- A strictly negative position is an upper bound on the first negative time. -/
theorem firstNegativeTime_le_of_partialSum_neg {ω : ℕ → ℝ} {k : ℕ} (hk : 0 < k)
    (h : partialSum ω k < 0) : firstNegativeTime ω ≤ (k : ℕ∞) := by
  classical
  unfold firstNegativeTime
  exact iInf_le_of_le k (by rw [ite_eq_left ⟨hk, h⟩])

/-- The first negative time as a real observation divided by n. -/
@[expose] noncomputable def scaledFirstNegativeTime (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  (firstNegativeTime ω).toENNReal.toReal / n

/-- The real-valued passage observation is measurable. -/
theorem measurable_scaledFirstNegativeTime (n : ℕ) : Measurable (scaledFirstNegativeTime n) :=
  ((measurable_of_countable (fun k : ℕ∞ => k.toENNReal.toReal)).comp
    measurable_firstNegativeTime).div_const _

/-- The compact path and the scaled passage time of a real walk, observed jointly. -/
@[expose] noncomputable def jointRealObservation (T : ℝ≥0) (n : ℕ) (ω : ℕ → ℝ) : D T ℝ × ℝ :=
  (DLoc.restrict T (shiftedRealWalk n ω), scaledFirstNegativeTime n ω)

/-- The compact path and passage observation is measurable on the increment space. -/
theorem measurable_jointRealObservation (T : ℝ≥0) (n : ℕ) :
    Measurable (jointRealObservation T n) :=
  ((DLoc.measurable_restrict T).comp (measurable_shiftedRealWalk n)).prodMk
    (measurable_scaledFirstNegativeTime n)

end PlanarMapBoundaryLooptrees.RealWalk
