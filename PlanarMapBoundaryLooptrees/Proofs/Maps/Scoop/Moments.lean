module

public import PlanarMapBoundaryLooptrees.Proofs.Maps.Scoop.Subcritical
import PlanarMapBoundaryLooptrees.Proofs.Maps.Scoop.GeneratingFunctionMoments
import Mathlib.Algebra.Ring.GeomSum

/-! First and second offspring moments in the subcritical map regime. -/

@[expose] public section

noncomputable section

open BGW BGW.LocallyFinite Filter Set MeasureTheory
open scoped ENNReal NNReal Topology

namespace PlanarMapBoundaryLooptrees.Maps.Scoop

variable {q : ℕ → ℝ≥0}

private def secondKernel (j : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range j, ∑ l ∈ Finset.range i, x ^ l

private theorem secondKernel_nonneg (j : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ secondKernel j x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg hx _

private theorem continuous_secondKernel (j : ℕ) : Continuous (secondKernel j) := by
  unfold secondKernel
  fun_prop

private theorem secondKernel_one (j : ℕ) : 2 * secondKernel j 1 = (j : ℝ) * ((j : ℝ) - 1) := by
  induction j with
  | zero => simp [secondKernel]
  | succ j ih =>
    rw [show secondKernel (j + 1) 1 = secondKernel j 1 +
      ∑ l ∈ Finset.range j, (1 : ℝ) ^ l from Finset.sum_range_succ _ _, mul_add, ih]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_succ]
    ring

private theorem secondKernel_eq (j : ℕ) (x : ℝ) :
    x ^ j - 1 + (j : ℝ) * (1 - x) = (1 - x) ^ 2 * secondKernel j x := by
  induction j with
  | zero => simp [secondKernel]
  | succ j ih =>
    rw [show secondKernel (j + 1) x = secondKernel j x +
      ∑ l ∈ Finset.range j, x ^ l from Finset.sum_range_succ _ _, mul_add, ← ih]
    have hg := geom_sum_mul_neg x j
    rw [show (1 - x) ^ 2 * (∑ l ∈ Finset.range j, x ^ l) =
      (1 - x) * ((∑ l ∈ Finset.range j, x ^ l) * (1 - x)) by ring, hg,
      Nat.cast_succ, pow_succ]
    ring

private theorem realRemainder_hasSum (ν : PMF ℕ) (hν : offspringMean ν.toMeasure ≠ ∞)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    HasSum (fun j : ℕ => (ν j).toReal * (x ^ j - 1 + (j : ℝ) * (1 - x)))
      (probabilityGF ν x - 1 + (offspringMean ν.toMeasure).toReal * (1 - x)) := by
  have hpx : HasSum (fun j => (ν j).toReal * x ^ j) (probabilityGF ν x) :=
    (summable_probabilityGF ν hx).hasSum
  have h1 : HasSum (fun j => (ν j).toReal) 1 := by
    simpa only [← ENNReal.tsum_toReal_eq (ν.apply_ne_top), ν.tsum_coe, ENNReal.toReal_one] using
      ENNReal.hasSum_toReal (f := ν) (ν.tsum_coe ▸ ENNReal.one_ne_top)
  convert (hpx.sub h1).add ((hasSum_real_offspringMean ν hν).mul_right (1 - x)) using 1
  ext j
  ring

private theorem progenyGF_remainder_upper (hq : IsAdmissible q) {z : ℝ} (hz : z ∈ Ico (1 / 2) 1) :
    probabilityGF (reducedOffspring hq) (progenyGF hq z) - progenyGF hq z ≤ 2 * (1 - z) := by
  have hz0 : 0 < z := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hz.1
  have hz01 : z ∈ Icc 0 1 := ⟨hz0.le, hz.2.le⟩
  have ht := progenyGF_eq hq hz01
  have he : probabilityGF (reducedOffspring hq) (progenyGF hq z) = progenyGF hq z / z :=
    (eq_div_iff hz0.ne').mpr (by rw [mul_comm]; exact ht.symm)
  rw [he, div_sub' hz0.ne']
  have hT := (progenyGF_le hq hz01).2.trans hz.2.le
  apply (div_le_iff₀ hz0).mpr
  calc
    _ = progenyGF hq z * (1 - z) := by ring
    _ ≤ 1 - z := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hT (sub_nonneg.mpr hz.2.le)
    _ ≤ _ := by nlinarith only [hz.1, hz.2]

/-- Subcritical Boltzmann map weights give a critical reduced offspring law. -/
theorem reducedOffspring_mean_eq_one_of_subcritical (hq : IsSubcriticalWeight q) :
    offspringMean (reducedOffspring hq.1).toMeasure = 1 := by
  let ν := reducedOffspring hq.1
  let m := (offspringMean ν.toMeasure).toReal
  have hν := reducedOffspring_mean_le_one hq.1
  have hm : m ≤ 1 := by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hν
  have hn := ne_top_of_le_ne_top ENNReal.one_ne_top hν
  obtain ⟨c, hc, hlow⟩ := progenyGF_deficit_lower hq
  have hineq : ∀ᶠ z : ℝ in 𝓝[<] 1, (1 - m) * c ≤ 2 * Real.sqrt (1 - z) := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with z hz
    have hz0 : 0 ≤ z := (by norm_num : 0 ≤ (1 / 2 : ℝ)).trans hz.1.le
    have hT := progenyGF_le hq.1 ⟨hz0, hz.2.le⟩
    let x := progenyGF hq.1 z
    have hx : x ∈ Icc 0 1 := ⟨hT.1, hT.2.trans hz.2.le⟩
    have hrem := realRemainder_hasSum ν hn hx
    have hnonneg : 0 ≤ probabilityGF ν x - 1 + m * (1 - x) := by
      rw [← hrem.tsum_eq]
      apply tsum_nonneg
      intro j
      rw [secondKernel_eq]
      exact mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (sq_nonneg _) (secondKernel_nonneg j hx.1))
    have hup := progenyGF_remainder_upper hq.1 (show z ∈ Ico (1 / 2) 1 from ⟨hz.1.le, hz.2⟩)
    have h := mul_le_mul_of_nonneg_left (hlow z ⟨hz0, hz.2⟩) (sub_nonneg.mpr hm)
    have he : (1 - m) * (c * Real.sqrt (1 - z)) ≤ 2 * (1 - z) :=
      h.trans (by change probabilityGF ν x - x ≤ _ at hup; nlinarith only [hnonneg, hup])
    have hr : 2 * (1 - z) = (2 * Real.sqrt (1 - z)) * Real.sqrt (1 - z) := by
      rw [mul_assoc, ← pow_two, Real.sq_sqrt (sub_nonneg.mpr hz.2.le)]
    rw [hr, ← mul_assoc] at he
    exact le_of_mul_le_mul_right he (Real.sqrt_pos.mpr (sub_pos.mpr hz.2))
  have hl : Tendsto (fun z : ℝ => 2 * Real.sqrt (1 - z)) (𝓝[<] 1) (𝓝 0) := by
    have hh : Continuous (fun z : ℝ => 2 * Real.sqrt (1 - z)) := by fun_prop
    have hh' : Tendsto (fun z : ℝ => 2 * Real.sqrt (1 - z)) (𝓝[<] 1)
        (𝓝 (2 * Real.sqrt (1 - (1 : ℝ)))) := hh.continuousAt.continuousWithinAt
    simpa using hh' 
  have hle : (1 - m) * c ≤ 0 := ge_of_tendsto hl hineq
  have hm' : m = 1 := by
    have := nonpos_of_mul_nonpos_left hle hc
    linarith
  exact (ENNReal.toReal_eq_toReal_iff' hn ENNReal.one_ne_top).mp (by simpa only [ENNReal.toReal_one] using hm')

private theorem partial_second_moment_bound (hq : IsSubcriticalWeight q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : Finset ℕ,
      (∑ j ∈ s, (reducedOffspring hq.1 j).toReal * secondKernel j 1) ≤ C := by
  obtain ⟨c, hc, hlow⟩ := progenyGF_deficit_lower hq
  let ν := reducedOffspring hq.1
  have hmean := reducedOffspring_mean_eq_one_of_subcritical hq
  refine ⟨2 / c ^ 2, by positivity, fun s => ?_⟩
  have hp := tendsto_probabilityGF_one (reducedProgenyPMF hq.1)
  have he : Continuous (fun x : ℝ => ∑ j ∈ s, (ν j).toReal * secondKernel j x) :=
    continuous_finsetSum s (fun j _ => continuous_const.mul (continuous_secondKernel j))
  apply le_of_tendsto (he.continuousAt.tendsto.comp hp)
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with z hz
  have hz0 : 0 ≤ z := (by norm_num : 0 ≤ (1 / 2 : ℝ)).trans hz.1.le
  let x := progenyGF hq.1 z
  have hT := progenyGF_le hq.1 ⟨hz0, hz.2.le⟩
  have hx : x ∈ Icc 0 1 := ⟨hT.1, hT.2.trans hz.2.le⟩
  have hrem := realRemainder_hasSum ν (hmean ▸ ENNReal.one_ne_top) hx
  have hv : 0 < 1 - z := sub_pos.mpr hz.2
  have hineq := hlow z ⟨hz0, hz.2⟩
  have hu : c ^ 2 * (1 - z) ≤ (1 - x) ^ 2 := by
    have h := (sq_le_sq₀ (by positivity) (sub_nonneg.mpr hx.2)).mpr hineq
    rwa [mul_pow, Real.sq_sqrt hv.le] at h
  have hsum : (∑ j ∈ s, (ν j).toReal * secondKernel j x) * (1 - x) ^ 2 ≤ 2 * (1 - z) := by
    simp_rw [Finset.sum_mul, mul_assoc, mul_comm (secondKernel _ x) ((1 - x) ^ 2), ← secondKernel_eq]
    refine (hrem.summable.sum_le_tsum s (fun j _ => ?_)).trans ?_
    · rw [secondKernel_eq]
      exact mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (sq_nonneg _) (secondKernel_nonneg j hx.1))
    · rw [hrem.tsum_eq, hmean, ENNReal.toReal_one, one_mul]
      have h := progenyGF_remainder_upper hq.1 (show z ∈ Ico (1 / 2) 1 from ⟨hz.1.le, hz.2⟩)
      change probabilityGF ν x - x ≤ _ at h
      linarith only [h]
  have hnn : 0 ≤ ∑ j ∈ s, (ν j).toReal * secondKernel j x :=
    Finset.sum_nonneg fun j _ => mul_nonneg ENNReal.toReal_nonneg (secondKernel_nonneg j hx.1)
  change (∑ j ∈ s, (ν j).toReal * secondKernel j x) ≤ 2 / c ^ 2
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right _ hv
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hu hnn).trans hsum

/-- Subcritical Boltzmann map weights give finite and positive reduced offspring variance. -/
theorem reducedOffspring_variance_of_subcritical (hq : IsSubcriticalWeight q) :
    0 < offspringVariance (reducedOffspring hq.1) ∧ offspringVariance (reducedOffspring hq.1) < ∞ := by
  let ν := reducedOffspring hq.1
  rw [offspringVariance, lintegral_countable']
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  constructor
  · have h0 : 0 < ν 0 := by
      rw [show ν 0 = (freePartition q)⁻¹ from reducedOffspring_zero hq.1]
      exact ENNReal.inv_pos.mpr (freePerimeter_admissibility hq.1).partition_ne_top
    calc
      _ < ν 0 := h0
      _ = ENNReal.ofReal (((0 : ℝ) - 1) ^ 2) * ν 0 := by norm_num
      _ ≤ _ := by
        have h := ENNReal.le_tsum (f := fun j : ℕ => ENNReal.ofReal (((j : ℝ) - 1) ^ 2) * ν j) 0
        norm_num at h ⊢
        exact h
  · obtain ⟨C, _, hbound⟩ := partial_second_moment_bound hq
    refine lt_of_le_of_lt (b := ENNReal.ofReal (1 + 2 * C)) ?_ ENNReal.ofReal_lt_top
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    have ht (j : ℕ) : ENNReal.ofReal (((j : ℝ) - 1) ^ 2) * ν j =
        ENNReal.ofReal ((ν j).toReal * ((j : ℝ) - 1) ^ 2) := by
      rw [mul_comm, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ν.apply_ne_top _)]
    change (∑ j ∈ s, ENNReal.ofReal (((j : ℝ) - 1) ^ 2) * ν j) ≤ _
    simp_rw [ht]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j (_ : j ∈ s) =>
      mul_nonneg (ENNReal.toReal_nonneg (a := ν j)) (sq_nonneg ((j : ℝ) - 1)))]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ∑ j ∈ s, (ν j).toReal * (1 + 2 * secondKernel j 1) := by
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
        rw [secondKernel_one]
        nlinarith only [Nat.cast_nonneg (α := ℝ) j]
      _ = (∑ j ∈ s, (ν j).toReal) + 2 * (∑ j ∈ s, (ν j).toReal * secondKernel j 1) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ ≤ 1 + 2 * C := by
        have hμ : Summable (fun j => (ν j).toReal) :=
          ENNReal.summable_toReal (ν.tsum_coe ▸ ENNReal.one_ne_top)
        have hsum := hμ.sum_le_tsum s fun j _ => (ν j).toReal_nonneg
        rw [← ENNReal.tsum_toReal_eq (ν.apply_ne_top), ν.tsum_coe, ENNReal.toReal_one] at hsum
        exact add_le_add hsum (mul_le_mul_of_nonneg_left (hbound s) (by norm_num))

end PlanarMapBoundaryLooptrees.Maps.Scoop
