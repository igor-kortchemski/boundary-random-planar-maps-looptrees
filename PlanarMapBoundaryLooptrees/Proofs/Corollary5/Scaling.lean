module

public import PlanarMapBoundaryLooptrees.Defs.Geometry
public import PlanarMapBoundaryLooptrees.Defs.Offspring
import PlanarMapBoundaryLooptrees.Proofs.Contracted.Limit
import PlanarMapBoundaryLooptrees.Proofs.Common.GHScaling
import PlanarMapBoundaryLooptrees.Proofs.Common.WeakConvergence

/-! The finite-variance contracted looptree limit at perimeter scale. -/

@[expose] public section

open BGW BGW.Looptrees BGW.MetricMeasure BGW.StableTrees Filter GromovHausdorff MeasureTheory Set
open BGW.Looptrees.BrownianLooptreeGluing
open scoped ENNReal Topology

namespace PlanarMapBoundaryLooptrees.Corollary5

open Common

attribute [local instance] _root_.planeTreeMeasurableSpace

private theorem scaleGH_one (p : GHSpace) :
    scaleGH (⟨1, one_pos⟩ : Ioi (0 : ℝ)) p = p := by
  rw [scaleGH_rep]
  conv_rhs => rw [← p.toGHSpace_rep]
  apply toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr
  let c : Ioi (0 : ℝ) := ⟨1, one_pos⟩
  refine ⟨⟨(ScaledMetric.equiv c p.Rep).symm, Isometry.of_dist_eq fun x y => ?_⟩⟩
  change dist (ScaledMetric.ofScaled c x) (ScaledMetric.ofScaled c y) = 1 * _
  exact (one_mul _).symm

private theorem scaleGH_loopBarGH (c : Ioi (0 : ℝ)) {a : ℝ} (ha : 0 < a) (τ : PlaneTree) :
    scaleGH c (loopBarGH a τ) = loopBarGH ((c : ℝ) * a) τ := by
  have h := scaleGH_scaleGH c ⟨a, ha⟩ (toGHSpace (ContractedLoopPoint τ))
  rw [scaleGH_toGHSpace, scaleGH_toGHSpace, scaleGH_toGHSpace] at h
  rw [loopBarGH, dite_eq_left ha, loopBarGH, dite_eq_left (mul_pos c.2 ha), scaleGH_toGHSpace]
  exact h

private noncomputable def perimeterScaleRatio (k : ℕ) : Ioi (0 : ℝ) :=
  ⟨Real.sqrt (1 + (2 * (k : ℝ))⁻¹), Real.sqrt_pos.mpr (by positivity)⟩

private theorem tendsto_perimeterScaleRatio :
    Tendsto perimeterScaleRatio atTop (𝓝 (⟨1, one_pos⟩ : Ioi (0 : ℝ))) := by
  apply tendsto_subtype_rng.mpr
  have h : Tendsto (fun k : ℕ => 2 * (k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
  have hadd : Tendsto (fun k : ℕ => 1 + (2 * (k : ℝ))⁻¹) atTop (𝓝 1) := by
    simpa only [add_zero, Function.comp_apply] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.comp h)
  simpa only [perimeterScaleRatio, Real.sqrt_one] using hadd.sqrt

private theorem perimeterScaleRatio_mul (k : ℕ) (hk : 0 < k) :
    (perimeterScaleRatio k : ℝ) * (1 / Real.sqrt ((2 * k + 1 : ℕ) : ℝ)) =
      1 / Real.sqrt (2 * (k : ℝ)) := by
  have h : 0 < 2 * (k : ℝ) := by positivity
  push_cast
  change Real.sqrt (1 + (2 * (k : ℝ))⁻¹) * (1 / Real.sqrt (2 * (k : ℝ) + 1)) = _
  rw [show (1 : ℝ) + (2 * (k : ℝ))⁻¹ = (2 * (k : ℝ) + 1) / (2 * (k : ℝ)) by
    field_simp, Real.sqrt_div (by positivity)]
  have hs : Real.sqrt (2 * (k : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp

/-- R5f. For a critical finite-variance offspring law whose odd sizes are admissible, the
contracted looptrees conditioned at size 2*k+1 have a CRT limit at scale 1/√(2*k). -/
theorem contracted_crt_perimeter_scale {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hv : 0 < offspringVariance μ ∧ offspringVariance μ < ⊤)
    (ha : ∀ k : ℕ, Admissible μ (2 * k + 1)) :
    Tendsto (fun k => (exactPlaneTreeLaw μ (2 * k + 1)).map
      (loopBarGH (1 / Real.sqrt (2 * (k : ℝ))))) atTop
      (𝓝 (scaledBrownianCRTLaw
        (2 / Real.sqrt (offspringVariance μ).toReal *
          (1 / 4 * ((offspringVariance μ).toReal + μ.toMeasure.real {j | Even j}))))) := by
  have htop : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop := by
    apply tendsto_atTop_mono (fun k => show k ≤ 2 * k + 1 by omega) tendsto_id
  have ht := tendsto_map_with_parameter (contracted_crt_subseq hc hne hv htop ha)
    tendsto_perimeterScaleRatio continuous_scaleGH_prod
  have hlim (P : ProbabilityMeasure GHSpace) :
      P.map (fun x => scaleGH (⟨1, one_pos⟩ : Ioi (0 : ℝ)) x) = P := by
    have hid : (fun x => scaleGH (⟨1, one_pos⟩ : Ioi (0 : ℝ)) x) = id := funext scaleGH_one
    rw [hid]
    exact ProbabilityMeasure.toMeasure_injective Measure.map_id
  rw [hlim] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  rw [probability_map_comp _ measurable_from_top (continuous_scaleGH (perimeterScaleRatio k)).measurable]
  congr 1
  funext τ
  have ha' : 0 < 1 / Real.sqrt ((2 * k + 1 : ℕ) : ℝ) := by positivity
  rw [Function.comp_apply, scaleGH_loopBarGH _ ha', perimeterScaleRatio_mul k hk]

end PlanarMapBoundaryLooptrees.Corollary5
