module

public import PlanarMapBoundaryLooptrees.Proofs.Maps.Analytic.InverseParameter
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The inverse parameter gives a layer integral for the marked partition. -/

@[expose] public section

noncomputable section

open BGW MeasureTheory Set
open scoped ENNReal NNReal

namespace PlanarMapBoundaryLooptrees.Maps.Coefficients

open Analytic

variable {q : ℕ → ℝ≥0}

private theorem measurable_marked_degree (q : ℕ → ℝ≥0) (j : ℕ) :
    Measurable (fun u : ℝ => leafMarkedWeight q (ENNReal.ofReal u) j) := by
  cases j with
  | zero => exact ENNReal.measurable_ofReal
  | succ j => exact measurable_const

private theorem measurable_marked_degree_product (q : ℕ → ℝ≥0) (ds : List ℕ) :
    Measurable (fun u : ℝ => (ds.map (leafMarkedWeight q (ENNReal.ofReal u))).prod) := by
  induction ds with
  | nil => exact measurable_const
  | cons d ds ih => exact (measurable_marked_degree q d).mul ih

/-- The nonnegative leaf-marked partition is measurable in the real marker. -/
theorem measurable_leafMarkedPartition_ofReal (q : ℕ → ℝ≥0) :
    Measurable (fun u : ℝ => leafMarkedPartition q (ENNReal.ofReal u)) := by
  exact Measurable.tsum (fun t => measurable_marked_degree_product q t.degrees)

/-- The real leaf-marked partition is measurable. -/
theorem measurable_leafMarkedPartitionReal (q : ℕ → ℝ≥0) :
    Measurable (leafMarkedPartitionReal q) :=
  ENNReal.measurable_toReal.comp (measurable_leafMarkedPartition_ofReal q)

/-- The powers of the real leaf-marked partition are integrable on the unit interval. -/
theorem integrableOn_leafMarkedPartitionReal_pow (hq : IsAdmissible q) (k : ℕ) :
    IntegrableOn (fun u => leafMarkedPartitionReal q u ^ k) (Ioc 0 1) := by
  apply IntegrableOn.of_bound (C := (zq q : ℝ) ^ k) (by simp [Real.volume_Ioc])
    ((measurable_leafMarkedPartitionReal q).pow_const k).aestronglyMeasurable
  apply (ae_restrict_iff' measurableSet_Ioc).mpr
  refine Filter.Eventually.of_forall fun u hu => ?_
  have h := mapsTo_leafMarkedPartitionReal hq (Ioc_subset_Icc_self hu)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h.1 _)]
  exact pow_le_pow_left₀ h.1 h.2 k

/-- Conversion of the nonnegative marker integral to an ordinary interval integral. -/
theorem lintegral_leafMarkedPartition_pow_eq (hq : IsAdmissible q) (k : ℕ) :
    (∫⁻ u in Ioc (0 : ℝ) 1, leafMarkedPartition q (ENNReal.ofReal u) ^ k) =
      ENNReal.ofReal (∫ u in (0 : ℝ)..1, leafMarkedPartitionReal q u ^ k) := by
  rw [intervalIntegral.integral_of_le zero_le_one,
    ofReal_integral_eq_lintegral_ofReal (integrableOn_leafMarkedPartitionReal_pow hq k)
      (Filter.Eventually.of_forall fun _ => pow_nonneg ENNReal.toReal_nonneg _)]
  apply lintegral_congr_ae
  apply (ae_restrict_iff' measurableSet_Ioc).mpr
  refine Filter.Eventually.of_forall fun u hu => ?_
  dsimp only [leafMarkedPartitionReal]
  rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal]
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top
    (leafMarkedPartition_le_zq hq (ENNReal.ofReal_le_one.mpr hu.2))

private theorem measure_layer (hq : IsAdmissible q) (x : ℝ) (hx : x ∈ Ioc 0 (zq q : ℝ)) :
    volume.restrict (Ioc (0 : ℝ) 1) {u | x < leafMarkedPartitionReal q u} =
      ENNReal.ofReal (1 - inverseLeafParameter q x) := by
  have hY := mapsTo_inverseLeafParameter hq (Ioc_subset_Icc_self hx)
  rw [Measure.restrict_apply ((measurableSet_lt measurable_const (measurable_leafMarkedPartitionReal q)))]
  have he : {u | x < leafMarkedPartitionReal q u} ∩ Ioc 0 1 =
      Ioc (inverseLeafParameter q x) 1 := by
    ext u
    constructor
    · rintro ⟨hu, h01⟩
      have hU := mapsTo_leafMarkedPartitionReal hq (Ioc_subset_Icc_self h01)
      have := strictMonoOn_inverseLeafParameter hq (Ioc_subset_Icc_self hx) hU hu
      rw [inverseLeafParameter_leafMarkedPartitionReal hq (Ioc_subset_Icc_self h01)] at this
      exact ⟨this, h01.2⟩
    · intro hu
      have h01 : u ∈ Ioc (0 : ℝ) 1 := ⟨hY.1.trans_lt hu.1, hu.2⟩
      have hU := mapsTo_leafMarkedPartitionReal hq (Ioc_subset_Icc_self h01)
      refine ⟨?_, h01⟩
      change x < leafMarkedPartitionReal q u
      apply lt_of_not_ge
      intro h
      have hh := (strictMonoOn_inverseLeafParameter hq).monotoneOn hU (Ioc_subset_Icc_self hx) h
      rw [inverseLeafParameter_leafMarkedPartitionReal hq (Ioc_subset_Icc_self h01)] at hh
      exact (not_le_of_gt hu.1) hh
  rw [he, Real.volume_Ioc]

private theorem measure_layer_eq_zero (hq : IsAdmissible q) {x : ℝ} (hx : (zq q : ℝ) ≤ x) :
    volume.restrict (Ioc (0 : ℝ) 1) {u | x < leafMarkedPartitionReal q u} = 0 := by
  rw [Measure.restrict_apply (measurableSet_lt measurable_const (measurable_leafMarkedPartitionReal q))]
  have he : {u | x < leafMarkedPartitionReal q u} ∩ Ioc 0 1 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro u ⟨hu, h01⟩
    exact (not_lt_of_ge ((mapsTo_leafMarkedPartitionReal hq (Ioc_subset_Icc_self h01)).2.trans hx)) hu
  rw [he, measure_empty]

/-- M16. Layer integration expresses each positive power integral through the inverse parameter. -/
theorem integral_leafMarkedPartitionReal_pow_succ (hq : IsAdmissible q) (k : ℕ) :
    (∫ u in (0 : ℝ)..1, leafMarkedPartitionReal q u ^ (k + 1)) =
      ∫ x in (0 : ℝ)..(zq q : ℝ), ((k : ℝ) + 1) * x ^ k * (1 - inverseLeafParameter q x) := by
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  let g : ℝ → ℝ := fun x => ((k : ℝ) + 1) * x ^ k
  let f := leafMarkedPartitionReal q
  have hg : Continuous g := continuous_const.mul (continuous_id.pow k)
  have hg0 : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ g x := by
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    exact Filter.Eventually.of_forall fun x hx => mul_nonneg (by positivity) (pow_nonneg hx.le _)
  have hpow (u : ℝ) : (∫ x in (0 : ℝ)..f u, g x) = f u ^ (k + 1) := by
    unfold g
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero,
      mul_div_cancel₀ _ (by positivity)]
  have h := lintegral_comp_eq_lintegral_meas_lt_mul (f := f) (g := g) μ
    (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
    (measurable_leafMarkedPartitionReal q).aemeasurable
    (fun x _ => hg.intervalIntegrable (μ := volume) 0 x) hg0
  simp_rw [hpow] at h
  have hr : (∫⁻ x in Ioi (0 : ℝ), μ {u | x < f u} * ENNReal.ofReal (g x)) =
      ∫⁻ x in Ioc (0 : ℝ) (zq q : ℝ), ENNReal.ofReal (g x * (1 - inverseLeafParameter q x)) := by
    have hrestr : (volume.restrict (Ioi (0 : ℝ))).restrict (Ioc 0 (zq q : ℝ)) =
        volume.restrict (Ioc 0 (zq q : ℝ)) :=
      Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self
    rw [← hrestr, ← lintegral_indicator measurableSet_Ioc]
    apply lintegral_congr_ae
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    refine Filter.Eventually.of_forall fun x hx => ?_
    dsimp only
    by_cases hz : x ≤ (zq q : ℝ)
    · have hmem : x ∈ Ioc (0 : ℝ) (zq q : ℝ) := ⟨hx, hz⟩
      rw [Set.indicator_of_mem hmem, show μ {u | x < f u} =
        ENNReal.ofReal (1 - inverseLeafParameter q x) from measure_layer hq x hmem,
        ENNReal.ofReal_mul (show 0 ≤ g x from mul_nonneg (by positivity) (pow_nonneg hx.le _)),
        mul_comm]
    · have hmem : x ∉ Ioc (0 : ℝ) (zq q : ℝ) := fun hmem => hz hmem.2
      rw [Set.indicator_of_notMem hmem, show μ {u | x < f u} = 0 from
        measure_layer_eq_zero hq (le_of_not_ge hz), zero_mul]
  rw [hr] at h
  have hj : ContinuousOn (fun x => g x * (1 - inverseLeafParameter q x)) (Icc 0 (zq q : ℝ)) :=
    hg.continuousOn.mul (continuousOn_const.sub (continuousOn_inverseLeafParameter hq))
  have hz : (0 : ℝ) ≤ (zq q : ℝ) := NNReal.coe_nonneg _
  have hi := (hj.intervalIntegrable_of_Icc (μ := volume) hz).1
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) (zq q : ℝ))]
      fun x => g x * (1 - inverseLeafParameter q x) := by
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    refine Filter.Eventually.of_forall fun x hx => mul_nonneg ?_
      (sub_nonneg.mpr (mapsTo_inverseLeafParameter hq (Ioc_subset_Icc_self hx)).2)
    exact mul_nonneg (by positivity) (pow_nonneg hx.1.le _)
  have hl := ofReal_integral_eq_lintegral_ofReal (integrableOn_leafMarkedPartitionReal_pow hq (k + 1))
    (Filter.Eventually.of_forall fun _ => pow_nonneg ENNReal.toReal_nonneg _)
  rw [← hl, ← ofReal_integral_eq_lintegral_ofReal hi hn] at h
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hz]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae
    (Filter.Eventually.of_forall fun _ => pow_nonneg ENNReal.toReal_nonneg _))
    (integral_nonneg_of_ae hn)).mp h

end PlanarMapBoundaryLooptrees.Maps.Coefficients
