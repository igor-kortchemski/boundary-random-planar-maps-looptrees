module

public import PlanarMapBoundaryLooptrees.Defs.Offspring
public import PlanarMapBoundaryLooptrees.Defs.Trunk
import PlanarMapBoundaryLooptrees.Proofs.Spine.HeightComparison
import PlanarMapBoundaryLooptrees.Proofs.Spine.HeightMixture
import BGW.Probability.TotalVariation.Bounds

@[expose] public section

open BGW BGW.StableTrees Filter MeasureTheory
open scoped Topology

namespace PlanarMapBoundaryLooptrees

open Spine Set

attribute [local instance] _root_.planeTreeMeasurableSpace

private theorem finiteSum_le_measureSum {α : Type*} [MeasurableSpace α]
    (M : ℕ → Measure α) (I : Finset ℕ) : (∑ i ∈ I, M i) ≤ Measure.sum M := by
  apply Measure.le_iff.mpr
  intro E hE
  rw [Measure.finsetSum_apply, Measure.sum_apply _ hE]
  exact ENNReal.sum_le_tsum _

private theorem finiteSum_real_apply {α : Type*} [MeasurableSpace α]
    (M : ℕ → Measure α) [∀ i, IsFiniteMeasure (M i)] (I : Finset ℕ) (E : Set α) :
    (∑ i ∈ I, M i).real E = ∑ i ∈ I, (M i).real E := by
  rw [measureReal_def, Measure.finsetSum_apply,
    ENNReal.toReal_sum (fun i _ => measure_ne_top (M i) E)]
  rfl

private theorem measureReal_gap_of_le {α : Type*} [MeasurableSpace α]
    {P P' : Measure α} [IsProbabilityMeasure P] (hP : P' ≤ P)
    (E : Set α) (hE : MeasurableSet E) :
    0 ≤ P.real E - P'.real E ∧ P.real E - P'.real E ≤ 1 - P'.real univ := by
  have := isFiniteMeasure_of_le P hP
  have hle (A : Set α) : P'.real A ≤ P.real A :=
    ENNReal.toReal_mono (measure_ne_top P A) (hP A)
  have he := measureReal_add_measureReal_compl (μ := P) hE
  have he' := measureReal_add_measureReal_compl (μ := P') hE
  rw [show P.real univ = 1 by simp [measureReal_def]] at he
  exact ⟨sub_nonneg.mpr (hle E), by linarith only [he, he', hle Eᶜ]⟩

private theorem probMeasure_close_of_partial {α : Type*} [MeasurableSpace α]
    {P Q P' Q' : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : P' ≤ P) (hQ : Q' ≤ Q) {δ τ : ℝ} (hτ : 1 - Q'.real univ ≤ τ)
    (hclose : ∀ E : Set α, MeasurableSet E → |P'.real E - Q'.real E| ≤ δ)
    (E : Set α) (hE : MeasurableSet E) :
    |P.real E - Q.real E| ≤ 2 * δ + 2 * τ := by
  have hp := measureReal_gap_of_le hP E hE
  have hq := measureReal_gap_of_le hQ E hE
  have hu := (abs_le.mp (hclose univ MeasurableSet.univ)).1
  have hE' := abs_le.mp (hclose E hE)
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hclose E hE)
  have hτ' : 0 ≤ τ := (measureReal_gap_of_le hQ univ MeasurableSet.univ).1.trans (by
    simpa [measureReal_def] using hτ)
  rw [abs_le]
  exact ⟨by linarith only [hp.1, hq.2, hE'.1, hτ, hδ, hτ'],
    by linarith only [hp.2, hq.1, hE'.2, hu, hτ, hτ']⟩

/-- Proof of Theorem 3(ii) (`thm:trunk2`) by comparing the mixtures on a finite
height window and then using their total masses to bound the omitted parts. -/
theorem theorem3_ii_proof (μ : PMF ℕ) (hμ : OffspringAssumptions μ) (hc : IsCritical μ)
    (B : ℕ → ℝ) (hB : GaussianNorming μ B) :
    Tendsto (fun n => tvDist (uniformTrunkLaw μ n) (rayleighTrunkLaw μ hc B n) / 2)
      atTop (𝓝 0) := by
  obtain ⟨a, ha, hBa⟩ := Common.exists_domain_ratio hc (Common.offspring_ne_one hμ) hB
  let D (n : ℕ) := (n : ℝ) / B n
  have hD : Tendsto D atTop atTop := tendsto_heightScale ha hBa
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨T, htail, hT⟩ := ((tendsto_rayleighTail_zero.eventually
    (gt_mem_nhds (show 0 < ε / 8 by positivity))).and (eventually_gt_atTop (0 : ℝ))).exists
  let η := ε / (32 * (T + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  filter_upwards [eventually_scaled_heightTrunkLaw_close hc hμ hB hT.le hη,
    eventually_rayleigh_floorCell_close hD hT.le hη, hD.eventually_gt_atTop 1,
    Common.eventually_admissible ha hμ.aperiodic] with n hn hR hnD had
  have hDpos : 0 < D n := zero_lt_one.trans hnD
  let m := ⌊T * D n⌋₊ + 1
  let I := Finset.range m
  let A := heightTrunkLaw μ n
  let C := rayleighHeightTrunkLaw μ hc B n
  let P := uniformTrunkLaw μ n
  let Q := rayleighTrunkLaw μ hc B n
  let P' := ∑ h ∈ I, A h
  let Q' := ∑ h ∈ I, C h
  have : IsProbabilityMeasure P := isProbabilityMeasure_uniformTrunkLaw μ (Common.admissible_pos had)
  have : IsProbabilityMeasure Q := isProbabilityMeasure_rayleighTrunkLaw μ hc B n
  have hA : Measure.sum A = P := (uniformTrunkLaw_eq_sum_heightTrunkLaw μ n).symm
  have hC : Measure.sum C = Q := rfl
  have hP' : P' ≤ P := hA ▸ finiteSum_le_measureSum A I
  have hQ' : Q' ≤ Q := hC ▸ finiteSum_le_measureSum C I
  let (h : ℕ) : IsFiniteMeasure (A h) := isFiniteMeasure_of_le P (hA ▸ Measure.le_sum A h)
  let (h : ℕ) : IsFiniteMeasure (C h) := isFiniteMeasure_of_le Q (hC ▸ Measure.le_sum C h)
  have hm : 0 < m := Nat.zero_lt_succ _
  have hm_upper : (m : ℝ) ≤ T * D n + 1 := by
    rw [show (m : ℝ) = (⌊T * D n⌋₊ : ℝ) + 1 by simp [m]]
    exact add_le_add_left (Nat.floor_le (mul_nonneg hT.le hDpos.le)) _
  have hm_lower : T ≤ (m : ℝ) / D n := (le_div_iff₀ hDpos).mpr (by
    simpa only [m, Nat.cast_add_one] using (Nat.lt_floor_add_one (T * D n)).le)
  have htail' : 1 - Q'.real univ ≤ ε / 8 := by
    rw [show Q' = (∑ h ∈ Finset.range m, rayleighHeightTrunkLaw μ hc B n h) from rfl,
      rayleighHeightTrunkLaw_partial_tail μ hc hDpos hm]
    exact (Real.exp_le_exp.mpr
      (neg_le_neg (pow_le_pow_left₀ hT.le hm_lower 2))).trans htail.le
  have hpartial (E : Set PlaneTree) (_hE : MeasurableSet E) :
      |P'.real E - Q'.real E| ≤ ε / 8 := by
    change |(∑ h ∈ I, A h).real E - (∑ h ∈ I, C h).real E| ≤ _
    rw [finiteSum_real_apply, finiteSum_real_apply, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hcell (h : ℕ) (hh : h ∈ I) : |(A h).real E - (C h).real E| ≤ (2 * η) / D n := by
      have hh' : h ≤ ⌊T * D n⌋₊ := by
        have hmem : h < ⌊T * D n⌋₊ + 1 := Finset.mem_range.mp hh
        omega
      have hht : (h : ℝ) ≤ T * D n :=
        (Nat.cast_le.mpr hh').trans (Nat.floor_le (mul_nonneg hT.le hDpos.le))
      let R := sizeBiasedTrunkLaw μ hc h
      let f := rayleighDensity ((h : ℝ) / D n)
      let w := rayleighLaw.real {x | spineHeight B n x = h}
      have : IsProbabilityMeasure R := isProbabilityMeasure_sizeBiasedTrunkLaw μ hc h
      have ha' := hn h hht E
      have hr' := hR h hht
      change |D n * (A h).real E - f * R.real E| ≤ η at ha'
      change |D n * w - f| ≤ η at hr'
      have hCe : (C h).real E = w * R.real E := by
        simp only [C, rayleighHeightTrunkLaw, measureReal_def, Measure.smul_apply, smul_eq_mul,
          ENNReal.toReal_mul, w, R]
      apply (le_div_iff₀ hDpos).mpr
      rw [mul_comm _ (D n), ← abs_of_pos hDpos, ← abs_mul, hCe,
        show D n * ((A h).real E - w * R.real E) =
          (D n * (A h).real E - f * R.real E) + (f - D n * w) * R.real E by ring]
      have hprod : |(f - D n * w) * R.real E| ≤ η := by
        rw [abs_mul, abs_sub_comm f (D n * w), abs_of_nonneg measureReal_nonneg]
        exact (mul_le_of_le_one_right (abs_nonneg _) measureReal_le_one).trans hr'
      exact (abs_add_le _ _).trans (by linarith only [ha', hprod])
    calc
      _ ≤ ∑ h ∈ I, (2 * η) / D n := Finset.sum_le_sum hcell
      _ = (m : ℝ) * ((2 * η) / D n) := by simp [I, nsmul_eq_mul]
      _ ≤ (T * D n + 1) * ((2 * η) / D n) :=
        mul_le_mul_of_nonneg_right hm_upper (by positivity)
      _ = (T + 1 / D n) * (2 * η) := by field_simp
      _ ≤ (T + 1) * (2 * η) := by
        have hInv : 1 / D n ≤ 1 := (div_le_one hDpos).mpr hnD.le
        exact mul_le_mul_of_nonneg_right (add_le_add_right hInv T) (by positivity)
      _ ≤ ε / 8 := by
        have he : (T + 1) * (2 * η) = ε / 16 := by
          dsimp [η]
          field_simp
          ring
        rw [he]
        linarith
  have hv := BGW.Probability.TotalVariation.tvDist_le_of_forall_set_prob P Q (ε / 2)
    (fun E hE => (probMeasure_close_of_partial hP' hQ' htail' hpartial E hE).trans (by ring_nf; rfl))
  change dist (tvDist P Q / 2) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg tvDist_nonneg (by norm_num))]
  linarith

end PlanarMapBoundaryLooptrees
