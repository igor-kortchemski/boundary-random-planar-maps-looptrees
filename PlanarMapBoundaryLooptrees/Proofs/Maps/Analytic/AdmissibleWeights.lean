module

public import PlanarMapBoundaryLooptrees.Defs.Maps
public import PlanarMapBoundaryLooptrees.Proofs.Maps.Analytic.TreeWeights

/-! The leaf-marked tree partition and attainment of the admissibility infimum. -/

@[expose] public section

noncomputable section

open BGW
open scoped ENNReal NNReal

namespace PlanarMapBoundaryLooptrees

open Maps.Analytic

/-- The degree weights with leaf marker `u` and internal weights `bCoeff q`. -/
def leafMarkedWeight (q : ℕ → ℝ≥0) (u : ℝ≥0∞) : ℕ → ℝ≥0∞
  | 0 => u
  | j + 1 => bCoeff q (j + 1)

/-- The leaf-marked tree partition `U(u)`. -/
def leafMarkedPartition (q : ℕ → ℝ≥0) (u : ℝ≥0∞) : ℝ≥0∞ :=
  treePartition (leafMarkedWeight q u)

private theorem tsum_leafMarkedWeight_mul_pow (q : ℕ → ℝ≥0) (u : ℝ≥0∞) (x : ℝ≥0) :
    (∑' j, leafMarkedWeight q u j * (x : ℝ≥0∞) ^ j) = u + (x : ℝ≥0∞) * fq q x := by
  rw [tsum_eq_zero_add' ENNReal.summable, fq, ← ENNReal.tsum_mul_left]
  simp only [leafMarkedWeight, pow_zero, mul_one]
  congr 1
  refine tsum_congr fun j => ?_
  push_cast
  ring

/-- The leaf-marked root equation at any finite value of the partition. -/
theorem leafMarkedPartition_eq (q : ℕ → ℝ≥0) {u : ℝ≥0∞} {x : ℝ≥0}
    (hx : leafMarkedPartition q u = x) : (x : ℝ≥0∞) = u + (x : ℝ≥0∞) * fq q x := by
  have h := treePartition_eq_tsum (leafMarkedWeight q u)
  change leafMarkedPartition q u = ∑' j, leafMarkedWeight q u j * leafMarkedPartition q u ^ j at h
  rwa [hx, tsum_leafMarkedWeight_mul_pow] at h

/-- A one-vertex tree alone contributes the full leaf marker. -/
theorem le_leafMarkedPartition (q : ℕ → ℝ≥0) (u : ℝ≥0∞) : u ≤ leafMarkedPartition q u := by
  calc
    u = PlaneTree.leaf.weight (leafMarkedWeight q u) := by
      rw [PlaneTree.weight_leaf]
      rfl
    _ ≤ leafMarkedPartition q u := ENNReal.le_tsum PlaneTree.leaf

private theorem mem_fqSolutions_iff (q : ℕ → ℝ≥0) {x : ℝ≥0} (hx : 1 ≤ x) :
    x ∈ fqSolutions q ↔ (x : ℝ≥0∞) = 1 + (x : ℝ≥0∞) * fq q x := by
  have hx0 : x ≠ 0 := (zero_lt_one.trans_le hx).ne'
  have he : x * (1 - x⁻¹) = x - 1 := by rw [mul_tsub, mul_one, mul_inv_cancel₀ hx0]
  constructor
  · intro hm
    rw [hm.2, ← ENNReal.coe_mul, he, ← ENNReal.coe_one, ← ENNReal.coe_add,
      add_comm, tsub_add_cancel_of_le hx]
  · intro hm
    have hf : fq q x ≠ ∞ := by
      intro ht
      rw [ht, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hx0), add_top] at hm
      exact ENNReal.coe_ne_top hm
    have hsum : x = 1 + x * (fq q x).toNNReal := by
      apply ENNReal.coe_inj.mp
      simpa only [ENNReal.coe_add, ENNReal.coe_one, ENNReal.coe_mul, ENNReal.coe_toNNReal hf] using hm
    have hmul : x * (fq q x).toNNReal = x * (1 - x⁻¹) := by
      rw [he]
      have h := congrArg (fun y : ℝ≥0 => y - 1) hsum
      simpa only [add_tsub_cancel_left] using h.symm
    refine ⟨hx, ?_⟩
    rw [← ENNReal.coe_toNNReal hf]
    exact congrArg (fun y : ℝ≥0 => (y : ℝ≥0∞)) (mul_left_cancel₀ hx0 hmul)

private theorem leafMarkedPartition_one_le_solution (q : ℕ → ℝ≥0) {x : ℝ≥0}
    (hx : x ∈ fqSolutions q) : leafMarkedPartition q 1 ≤ x := by
  apply treePartition_le_of_tsum_le
  rw [tsum_leafMarkedWeight_mul_pow, ← (mem_fqSolutions_iff q hx.1).mp hx]

private theorem leafMarkedPartition_one_toNNReal_mem {q : ℕ → ℝ≥0} (hq : IsAdmissible q) :
    (leafMarkedPartition q 1).toNNReal ∈ fqSolutions q := by
  obtain ⟨x, hx⟩ := hq
  have hfinite := ne_top_of_le_ne_top ENNReal.coe_ne_top (leafMarkedPartition_one_le_solution q hx)
  have he := ENNReal.coe_toNNReal hfinite
  have hge : 1 ≤ (leafMarkedPartition q 1).toNNReal := by
    exact ENNReal.coe_le_coe.mp (by simpa only [ENNReal.coe_one, he] using le_leafMarkedPartition q 1)
  exact (mem_fqSolutions_iff q hge).mpr (leafMarkedPartition_eq q he.symm)

private theorem zq_eq_toNNReal {q : ℕ → ℝ≥0} (hq : IsAdmissible q) :
    zq q = (leafMarkedPartition q 1).toNNReal := by
  apply le_antisymm
  · exact csInf_le ⟨0, fun _ _ => zero_le⟩ (leafMarkedPartition_one_toNNReal_mem hq)
  · refine le_csInf hq fun x hx => ?_
    exact ENNReal.coe_le_coe.mp (ENNReal.coe_toNNReal_le_self.trans
      (leafMarkedPartition_one_le_solution q hx))

/-- M3. The infimum of the admissibility solutions is attained. -/
theorem zq_mem {q : ℕ → ℝ≥0} (hq : IsAdmissible q) : zq q ∈ fqSolutions q :=
  zq_eq_toNNReal hq ▸ leafMarkedPartition_one_toNNReal_mem hq

/-- M3. The least admissibility solution is the total tree weight at leaf marker one. -/
theorem leafMarkedPartition_one {q : ℕ → ℝ≥0} (hq : IsAdmissible q) :
    leafMarkedPartition q 1 = zq q := by
  obtain ⟨x, hx⟩ := hq
  rw [zq_eq_toNNReal ⟨x, hx⟩, ENNReal.coe_toNNReal
    (ne_top_of_le_ne_top ENNReal.coe_ne_top (leafMarkedPartition_one_le_solution q hx))]

/-- M3. The least admissibility solution is at least one. -/
theorem one_le_zq {q : ℕ → ℝ≥0} (hq : IsAdmissible q) : 1 ≤ zq q :=
  (zq_mem hq).1

/-- M3. The perimeter parameter of admissible weights is strictly positive. -/
theorem rq_pos {q : ℕ → ℝ≥0} (hq : IsAdmissible q) : 0 < rq q :=
  inv_pos.mpr (mul_pos (by norm_num) (zero_lt_one.trans_le (one_le_zq hq)))

/-- M3. The admissibility series is finite at the least solution. -/
theorem fq_zq_lt_top {q : ℕ → ℝ≥0} (hq : IsAdmissible q) : fq q (zq q) < ∞ := by
  rw [(zq_mem hq).2]
  exact ENNReal.coe_lt_top

/-- On the unit interval the leaf-marked partition is bounded by the value at one. -/
theorem leafMarkedPartition_le_zq {q : ℕ → ℝ≥0} (hq : IsAdmissible q) {u : ℝ≥0∞}
    (hu : u ≤ 1) : leafMarkedPartition q u ≤ zq q := by
  apply treePartition_le_of_tsum_le
  rw [tsum_leafMarkedWeight_mul_pow]
  exact (add_le_add_left hu _).trans_eq ((mem_fqSolutions_iff q (one_le_zq hq)).mp (zq_mem hq)).symm

end PlanarMapBoundaryLooptrees
