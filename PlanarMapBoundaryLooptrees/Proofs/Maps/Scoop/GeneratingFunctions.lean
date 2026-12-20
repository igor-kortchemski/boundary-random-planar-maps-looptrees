module

public import PlanarMapBoundaryLooptrees.Proofs.Maps.Scoop.Offspring
import Mathlib.Analysis.Normed.Group.Tannery

/-! Generating functions of the reduced offspring law and its total progeny. -/

@[expose] public section

noncomputable section

open BGW BGW.PlaneTree BGW.LocallyFinite Filter Set MeasureTheory
open scoped ENNReal NNReal Topology

namespace PlanarMapBoundaryLooptrees.Maps.Scoop

open Analytic Coefficients

variable {q : ℕ → ℝ≥0}

/-- The probability mass function of the finite reduced Bienaymé tree. -/
def reducedTreePMF (hq : IsAdmissible q) : PMF PlaneTree :=
  ⟨fun t => t.weight (reducedOffspring hq), by
    refine ENNReal.summable.hasSum_iff.mpr ?_
    have h := bienaymeLaw_reducedOffspring_finiteVertices hq
    simpa only [bienaymeLaw_finiteVertices,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] using h⟩

/-- The probability mass function of the total progeny of the reduced Bienaymé tree. -/
def reducedProgenyPMF (hq : IsAdmissible q) : PMF ℕ :=
  (reducedTreePMF hq).map PlaneTree.size

/-- The progeny PMF has the size probabilities of the Bienaymé law. -/
theorem reducedProgenyPMF_apply (hq : IsAdmissible q) (n : ℕ) :
    reducedProgenyPMF hq n = bienaymeLaw (reducedOffspring hq).toMeasure (sizeEvent n) := by
  rw [reducedProgenyPMF, PMF.map_apply, bienaymeLaw_sizeEvent]
  apply tsum_congr
  intro t
  by_cases ht : t.size = n
  · simp only [ht, ite_true, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    rfl
  · simp [ht, eq_comm (a := n)]

/-- The real probability generating function of a PMF on the natural numbers. -/
def probabilityGF (μ : PMF ℕ) (z : ℝ) : ℝ :=
  ∑' j, (μ j).toReal * z ^ j

/-- The PGF of the reduced tree's total progeny. -/
def progenyGF (hq : IsAdmissible q) (z : ℝ) : ℝ :=
  probabilityGF (reducedProgenyPMF hq) z

private theorem probabilityGF_ennreal_le_one (μ : PMF ℕ) {z : ℝ≥0∞} (hz : z ≤ 1) :
    (∑' j, μ j * z ^ j) ≤ 1 := by
  calc
    _ ≤ ∑' j, μ j := ENNReal.tsum_le_tsum fun j => by
      simpa [mul_comm] using mul_le_mul_left (pow_le_pow_left' hz j) (μ j)
    _ = _ := μ.tsum_coe

private theorem probabilityGF_eq_toReal (μ : PMF ℕ) {z : ℝ≥0∞} (hz : z ≤ 1) :
    probabilityGF μ z.toReal = (∑' j, μ j * z ^ j).toReal := by
  rw [ENNReal.tsum_toReal_eq (fun j => ENNReal.mul_ne_top (μ.apply_ne_top j)
      (ENNReal.pow_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hz)))]
  simp only [probabilityGF, ENNReal.toReal_mul, ENNReal.toReal_pow]

/-- Every PGF term series is summable on the unit interval. -/
theorem summable_probabilityGF (μ : PMF ℕ) {z : ℝ} (hz : z ∈ Icc 0 1) :
    Summable (fun j => (μ j).toReal * z ^ j) := by
  have he := ENNReal.summable_toReal (f := fun j => μ j * ENNReal.ofReal z ^ j)
    (ne_top_of_le_ne_top ENNReal.one_ne_top
      (probabilityGF_ennreal_le_one μ (ENNReal.ofReal_le_one.mpr hz.2)))
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hz.1] using he

/-- Every PGF equals one at the boundary of the unit interval. -/
theorem probabilityGF_one (μ : PMF ℕ) : probabilityGF μ 1 = 1 := by
  simpa only [ENNReal.toReal_one, one_pow, mul_one, μ.tsum_coe] using
    probabilityGF_eq_toReal μ (z := 1) le_rfl

/-- Every PGF is continuous from below at one. -/
theorem tendsto_probabilityGF_one (μ : PMF ℕ) :
    Tendsto (probabilityGF μ) (𝓝[<] 1) (𝓝 1) := by
  have h : Tendsto (probabilityGF μ) (𝓝[<] 1) (𝓝 (probabilityGF μ 1)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun j => (μ j).toReal)
      (ENNReal.summable_toReal (f := μ) (μ.tsum_coe ▸ ENNReal.one_ne_top)) ?_ ?_
    · intro j
      have hh : Continuous (fun z : ℝ => (μ j).toReal * z ^ j) :=
        continuous_const.mul (continuous_id.pow j)
      exact hh.continuousAt.continuousWithinAt
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with z hz j
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hz.1.le j))]
      exact mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ hz.1.le hz.2.le)
  simpa only [probabilityGF_one] using h

private theorem weight_const_mul (z : ℝ≥0∞) (w : ℕ → ℝ≥0∞) (t : PlaneTree) :
    t.weight (fun j => z * w j) = z ^ t.size * t.weight w := by
  simp only [PlaneTree.weight, List.prod_map_mul, List.map_const', List.prod_replicate, length_degrees]

private theorem progenyGF_ennreal_eq (hq : IsAdmissible q) (z : ℝ≥0∞) :
    (∑' n, reducedProgenyPMF hq n * z ^ n) =
      treePartition (fun j => z * reducedOffspring hq j) := by
  simp only [treePartition, weight_const_mul]
  rw [← ENNReal.tsum_fiberwise _ PlaneTree.size]
  apply tsum_congr
  intro n
  rw [reducedProgenyPMF, PMF.map_apply, ← ENNReal.tsum_mul_right]
  calc
    _ = ∑' t : PlaneTree, if t.size = n then z ^ t.size * t.weight (reducedOffspring hq) else 0 := by
      apply tsum_congr
      intro t
      by_cases ht : t.size = n
      · simp only [ht, ite_true, mul_comm (reducedTreePMF hq t)]
        rfl
      · simp [ht, eq_comm (a := n)]
    _ = _ := by
      simpa only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff] using
        (tsum_subtype (PlaneTree.size ⁻¹' {n})
          (fun t => z ^ t.size * t.weight (reducedOffspring hq))).symm

/-- The branching equation for the reduced progeny PGF. -/
theorem progenyGF_eq (hq : IsAdmissible q) {z : ℝ} (hz : z ∈ Icc 0 1) :
    progenyGF hq z = z * probabilityGF (reducedOffspring hq) (progenyGF hq z) := by
  let r := ENNReal.ofReal z
  let T := treePartition (fun j => r * reducedOffspring hq j)
  have hr : r ≤ 1 := ENNReal.ofReal_le_one.mpr hz.2
  have hT : T ≤ 1 := by
    dsimp only [T]
    rw [← progenyGF_ennreal_eq hq r]
    exact probabilityGF_ennreal_le_one (reducedProgenyPMF hq) hr
  have he : progenyGF hq z = T.toReal := by
    have hr' : r.toReal = z := ENNReal.toReal_ofReal hz.1
    rw [progenyGF, ← hr', probabilityGF_eq_toReal _ hr, progenyGF_ennreal_eq]
  have hT' : T = r * ∑' j, reducedOffspring hq j * T ^ j := by
    have h := treePartition_eq_tsum (fun j => r * reducedOffspring hq j)
    change T = ∑' j, (r * reducedOffspring hq j) * T ^ j at h
    simpa only [mul_assoc, ENNReal.tsum_mul_left] using h
  rw [he, probabilityGF_eq_toReal _ hT, ← ENNReal.toReal_ofReal hz.1,
    ← ENNReal.toReal_mul]
  exact congrArg ENNReal.toReal hT'

/-- The PGF deficit of a probability law is the weighted sum of its atomwise deficits. -/
theorem one_sub_probabilityGF (μ : PMF ℕ) {z : ℝ} (hz : z ∈ Icc 0 1) :
    1 - probabilityGF μ z = ∑' j, (μ j).toReal * (1 - z ^ j) := by
  have h := (summable_probabilityGF μ (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)).tsum_sub
    (summable_probabilityGF μ hz)
  calc
    _ = probabilityGF μ 1 - probabilityGF μ z := by rw [probabilityGF_one]
    _ = _ := by
      unfold probabilityGF
      rw [← h]
      simp_rw [one_pow, ← mul_sub]

/-- The progeny PGF lies in the unit interval and is bounded above by its argument. -/
theorem progenyGF_le (hq : IsAdmissible q) {z : ℝ} (hz : z ∈ Icc 0 1) :
    0 ≤ progenyGF hq z ∧ progenyGF hq z ≤ z := by
  refine ⟨tsum_nonneg (fun _ => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hz.1 _)), ?_⟩
  calc
    progenyGF hq z = z * probabilityGF (reducedOffspring hq) (progenyGF hq z) :=
      progenyGF_eq hq hz
    _ ≤ z := by
      have hnonneg : 0 ≤ progenyGF hq z :=
        tsum_nonneg (fun _ => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hz.1 _))
      have hle : progenyGF hq z ≤ 1 := by
        rw [progenyGF, ← ENNReal.toReal_ofReal hz.1,
          probabilityGF_eq_toReal _ (ENNReal.ofReal_le_one.mpr hz.2)]
        simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top
          (probabilityGF_ennreal_le_one _ (ENNReal.ofReal_le_one.mpr hz.2))
      have hp : probabilityGF (reducedOffspring hq) (progenyGF hq z) ≤ 1 := by
        rw [← ENNReal.toReal_ofReal hnonneg,
          probabilityGF_eq_toReal _ (ENNReal.ofReal_le_one.mpr hle)]
        simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top
          (probabilityGF_ennreal_le_one _ (ENNReal.ofReal_le_one.mpr hle))
      exact mul_le_of_le_one_right hz.1 hp

end PlanarMapBoundaryLooptrees.Maps.Scoop
