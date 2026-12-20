module

public import BGW.Looptrees.BrownianLooptreeAuxScaling

@[expose] public section

open BGW.MetricMeasure BGW.Looptrees.BrownianLooptreeGluing
open GromovHausdorff Set Filter
open scoped Topology

namespace PlanarMapBoundaryLooptrees.Common

/-- Scaling a GH representative gives a representative of the scaled class. -/
theorem scaleGH_rep (c : Ioi (0 : ℝ)) (p : GHSpace) :
    scaleGH c p = toGHSpace (ScaledMetric c p.Rep) := by
  conv_lhs => rw [← p.toGHSpace_rep, scaleGH_toGHSpace]

/-- Positive GH scaling is continuous jointly in the space and the scaling factor. -/
theorem continuous_scaleGH_prod :
    Continuous (fun p : GHSpace × Ioi (0 : ℝ) => scaleGH p.2 p.1) := by
  rw [continuous_iff_continuousAt]
  intro p
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hd : Tendsto (fun q : GHSpace × Ioi (0 : ℝ) => dist q.1 p.1) (𝓝 p) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp continuous_fst.continuousAt
  have hc : Tendsto (fun q : GHSpace × Ioi (0 : ℝ) => (q.2 : ℝ)) (𝓝 p) (𝓝 (p.2 : ℝ)) :=
    (continuous_subtype_val.comp continuous_snd).continuousAt
  have he := ((hc.mul hd).add ((hc.sub (tendsto_const_nhds (x := (p.2 : ℝ)))).abs.mul_const
    (Metric.diam (univ : Set p.1.Rep))))
  rw [mul_zero, sub_self, abs_zero, zero_mul, add_zero] at he
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => ?_) he
  calc
    _ ≤ dist (scaleGH q.2 q.1) (scaleGH q.2 p.1) +
        dist (scaleGH q.2 p.1) (scaleGH p.2 p.1) := dist_triangle _ _ _
    _ ≤ (q.2 : ℝ) * dist q.1 p.1 + |(q.2 : ℝ) - p.2| * Metric.diam (univ : Set p.1.Rep) := by
      apply add_le_add
      · rw [scaleGH_rep q.2 q.1, scaleGH_rep q.2 p.1, dist_ghDist q.1 p.1]
        exact ghDist_scaled_le q.2
      · rw [scaleGH_rep q.2 p.1, scaleGH_rep p.2 p.1]
        exact ghDist_scaledMetric_scaledMetric_le q.2 p.2

/-- Two positive scalings compose by multiplying the scaling factors. -/
theorem scaleGH_scaleGH (c d : Ioi (0 : ℝ)) (p : GHSpace) :
    scaleGH c (scaleGH d p) =
      scaleGH (⟨(c : ℝ) * d, mul_pos c.2 d.2⟩ : Ioi (0 : ℝ)) p := by
  rw [scaleGH_rep d p, scaleGH_toGHSpace, scaleGH_rep]
  apply toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr
  let cd : Ioi (0 : ℝ) := ⟨(c : ℝ) * d, mul_pos c.2 d.2⟩
  let e := (ScaledMetric.equiv c (ScaledMetric d p.Rep)).symm.trans
    ((ScaledMetric.equiv d p.Rep).symm.trans (ScaledMetric.equiv cd p.Rep))
  refine ⟨⟨e, Isometry.of_dist_eq fun x y => ?_⟩⟩
  change dist (ScaledMetric.toScaled cd (ScaledMetric.ofScaled d (ScaledMetric.ofScaled c x)))
    (ScaledMetric.toScaled cd (ScaledMetric.ofScaled d (ScaledMetric.ofScaled c y))) = _
  rw [ScaledMetric.dist_toScaled]
  change ((c : ℝ) * d) * dist _ _ = (c : ℝ) * ((d : ℝ) * dist _ _)
  exact mul_assoc _ _ _

end PlanarMapBoundaryLooptrees.Common
