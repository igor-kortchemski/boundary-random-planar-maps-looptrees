module

public import PlanarMapBoundaryLooptrees.Proofs.Maps.Scoop.GeneratingFunctions
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Normed.Group.Tannery

/-! A finite total-progeny mean determines the reduced offspring mean. -/

@[expose] public section

noncomputable section

open BGW BGW.LocallyFinite Filter Set MeasureTheory
open scoped ENNReal NNReal Topology

namespace PlanarMapBoundaryLooptrees.Maps.Scoop

variable {q : ℕ → ℝ≥0}

/-- The extended natural-number expectation, rendered as a real summable series when finite. -/
theorem hasSum_real_offspringMean (ν : PMF ℕ) (hν : offspringMean ν.toMeasure ≠ ∞) :
    HasSum (fun j : ℕ => (ν j).toReal * (j : ℝ)) (offspringMean ν.toMeasure).toReal := by
  rw [offspringMean_toMeasure] at hν ⊢
  have he (j : ℕ) : (j : ℝ≥0∞) * ν j ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ν.apply_ne_top _)
  rw [ENNReal.tsum_toReal_eq he]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_comm] using ENNReal.hasSum_toReal hν

/-- The left secants of the PGF converge to the mean whenever it is finite. -/
theorem tendsto_probabilityGF_secant (ν : PMF ℕ) (hν : offspringMean ν.toMeasure ≠ ∞) :
    Tendsto (fun z : ℝ => (1 - probabilityGF ν z) / (1 - z)) (𝓝[<] 1)
      (𝓝 (offspringMean ν.toMeasure).toReal) := by
  let f (z : ℝ) (j : ℕ) := (ν j).toReal * ∑ i ∈ Finset.range j, z ^ i
  have h := hasSum_real_offspringMean ν hν
  have hlim : Tendsto (fun z : ℝ => ∑' j, f z j) (𝓝[<] 1)
      (𝓝 (offspringMean ν.toMeasure).toReal) := by
    rw [← h.tsum_eq]
    refine tendsto_tsum_of_dominated_convergence h.summable (fun j => ?_) ?_
    · have hcont : Continuous (fun z => f z j) := by dsimp [f]; fun_prop
      have hh : Tendsto (fun z => f z j) (𝓝[<] 1) (𝓝 (f 1 j)) :=
        hcont.continuousAt.continuousWithinAt
      simpa only [f, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using hh
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with z hz j
      dsimp only [f]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun _ _ => pow_nonneg hz.1.le _))]
      apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      calc
        _ ≤ ∑ i ∈ Finset.range j, (1 : ℝ) := Finset.sum_le_sum fun i _ => pow_le_one₀ hz.1.le hz.2.le
        _ = _ := by simp
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with z hz
  rw [one_sub_probabilityGF ν ⟨hz.1.le, hz.2.le⟩, div_eq_mul_inv, ← tsum_mul_right]
  apply tsum_congr fun j => ?_
  dsimp only [f]
  rw [← geom_sum_mul_neg z j, ← mul_assoc, mul_assoc ((ν j).toReal * _) (1 - z),
    mul_inv_cancel₀ (sub_pos.mpr hz.2).ne', mul_one]

/-- The reduced progeny PGF tends to one through values strictly below one. -/
theorem tendsto_progenyGF_nhdsLT_one (hq : IsAdmissible q) :
    Tendsto (progenyGF hq) (𝓝[<] 1) (𝓝[<] 1) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨tendsto_probabilityGF_one _, ?_⟩
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with z hz
  exact ((progenyGF_le hq ⟨hz.1.le, hz.2.le⟩).2.trans_lt hz.2)

/-- The reduced progeny mean is positive, since at least the vertex-map size has positive mass. -/
theorem reducedProgenyMean_toReal_pos (hq : IsAdmissible q)
    (hN : offspringMean (reducedProgenyPMF hq).toMeasure ≠ ∞) :
    0 < (offspringMean (reducedProgenyPMF hq).toMeasure).toReal := by
  apply ENNReal.toReal_pos _ hN
  rw [offspringMean_toMeasure]
  have h1 := ENNReal.le_tsum (f := fun j : ℕ => (j : ℝ≥0∞) * reducedProgenyPMF hq j) 1
  push_cast at h1
  rw [one_mul, ← show 2 * 0 + 1 = 1 by rfl, reducedProgenyPMF_apply] at h1
  exact (lt_of_lt_of_le (bienaymeLaw_reducedOffspring_sizeEvent_pos hq 0) h1).ne'

/-- The PGF branching equation determines the reduced offspring mean from the progeny mean. -/
theorem reducedOffspring_mean_of_finite_progeny (hq : IsAdmissible q)
    (hN : offspringMean (reducedProgenyPMF hq).toMeasure ≠ ∞) :
    (offspringMean (reducedOffspring hq).toMeasure).toReal =
      1 - ((offspringMean (reducedProgenyPMF hq).toMeasure).toReal)⁻¹ := by
  let hν := ne_top_of_le_ne_top ENNReal.one_ne_top (reducedOffspring_mean_le_one hq)
  let M := (offspringMean (reducedProgenyPMF hq).toMeasure).toReal
  have hM : 0 < M := reducedProgenyMean_toReal_pos hq hN
  have hP := tendsto_progenyGF_nhdsLT_one hq
  have hL := (tendsto_probabilityGF_secant (reducedOffspring hq) hν).comp hP
  have hR : Tendsto (fun z : ℝ => 1 - progenyGF hq z /
      (z * ((1 - progenyGF hq z) / (1 - z)))) (𝓝[<] 1) (𝓝 (1 - M⁻¹)) := by
    have hz : Tendsto (fun z : ℝ => z) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_probabilityGF_one (reducedProgenyPMF hq)).div
        (hz.mul (tendsto_probabilityGF_secant (reducedProgenyPMF hq) hN))
        (by simpa only [one_mul] using hM.ne'))
    simpa only [progenyGF, Pi.div_apply, one_mul, one_div, M] using h
  apply tendsto_nhds_unique hL (hR.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with z hz
  let T := progenyGF hq z
  have hT : T < 1 := (progenyGF_le hq ⟨hz.1.le, hz.2.le⟩).2.trans_lt hz.2
  have he : probabilityGF (reducedOffspring hq) T = T / z :=
    (eq_div_iff hz.1.ne').mpr (by
      rw [mul_comm]
      exact (progenyGF_eq hq ⟨hz.1.le, hz.2.le⟩).symm)
  change 1 - T / (z * ((1 - T) / (1 - z))) =
    (1 - probabilityGF (reducedOffspring hq) T) / (1 - T)
  rw [he]
  field_simp [hz.1.ne', (sub_pos.mpr hz.2).ne', (sub_pos.mpr hT).ne']
  ring

/-- Finite mean progeny implies strict subcriticality of the reduced offspring law. -/
theorem reducedOffspring_mean_lt_one_of_finite_progeny (hq : IsAdmissible q)
    (hN : offspringMean (reducedProgenyPMF hq).toMeasure ≠ ∞) :
    offspringMean (reducedOffspring hq).toMeasure < 1 := by
  have hmean := reducedOffspring_mean_le_one hq
  apply (ENNReal.toReal_lt_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hmean) ENNReal.one_ne_top).mp
  rw [reducedOffspring_mean_of_finite_progeny hq hN, ENNReal.toReal_one]
  exact sub_lt_self _ (inv_pos.mpr (reducedProgenyMean_toReal_pos hq hN))

end PlanarMapBoundaryLooptrees.Maps.Scoop
