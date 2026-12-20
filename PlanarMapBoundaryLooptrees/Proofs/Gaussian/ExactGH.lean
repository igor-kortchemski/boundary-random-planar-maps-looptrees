module

public import PlanarMapBoundaryLooptrees.Defs.Geometry
public import PlanarMapBoundaryLooptrees.Proofs.Common.Norming
import PlanarMapBoundaryLooptrees.Proofs.Common.GHScaling
import PlanarMapBoundaryLooptrees.Proofs.Common.WeakConvergence
import BGW.Looptrees.GaussianCRT
import BGW.StableTrees.BrownianPair

@[expose] public section

open BGW BGW.StableTrees BGW.Looptrees Filter
open scoped Topology

namespace PlanarMapBoundaryLooptrees

attribute [local instance] _root_.planeTreeMeasurableSpace

namespace Theorem2

open MeasureTheory Set GromovHausdorff BGW.MetricMeasure BGW.ContinuumTrees
open BrownianLooptreeGluing Common

private theorem scaleGH_one (p : GHSpace) :
    scaleGH (⟨1, one_pos⟩ : Ioi (0 : ℝ)) p = p := by
  rw [scaleGH_rep]
  conv_rhs => rw [← p.toGHSpace_rep]
  apply toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr
  let c : Ioi (0 : ℝ) := ⟨1, one_pos⟩
  refine ⟨⟨(ScaledMetric.equiv c p.Rep).symm, Isometry.of_dist_eq fun x y => ?_⟩⟩
  change dist (ScaledMetric.ofScaled c x) (ScaledMetric.ofScaled c y) = 1 * _
  exact (one_mul _).symm

private theorem loopGH_positive (τ : PlaneTree) (a : ℝ) (ha : 0 < a) :
    loopGH a τ = toGHSpace (ScaledMetric (⟨a, ha⟩ : Ioi (0 : ℝ)) (LoopPrimePoint τ)) :=
  dite_eq_left ha

private theorem brownian_limit (k : ℝ) :
    (excLaw 2).map (fun p => toGHSpace (Coding.Space (k • p.2))) =
      scaledBrownianCRTLaw (k * Real.sqrt 2) := by
  let f : C(unitInterval, ℝ) → GHSpace := fun g => toGHSpace (Coding.Space (k • g))
  have hf : Continuous f :=
    Coding.lipschitzWith_two_toGHSpace.continuous.comp (continuous_id.const_smul k)
  change (excLaw 2).map (f ∘ Prod.snd) = _
  have hm : Measurable (fun e : C(unitInterval, ℝ) => Real.sqrt 2 • e) :=
    (continuous_id.const_smul (Real.sqrt 2)).measurable
  rw [← probability_map_comp _ measurable_snd hf.measurable,
    BrownianIdentification.excLaw_two_map_snd,
    probability_map_comp _ hm hf.measurable]
  unfold scaledBrownianCRTLaw
  congr 1
  funext e
  exact congrArg (fun g : C(unitInterval, ℝ) => toGHSpace (Coding.Space g)) (smul_smul k (Real.sqrt 2) e)

private theorem tendsto_loopGH_domain {μ : PMF ℕ} {a : ℕ → ℝ} (ha : StableDomain μ 2 a)
    {q : ℕ → ℕ} (htop : Tendsto q atTop atTop) (hq : ∀ k, Admissible μ (q k)) :
    Tendsto (fun k => (exactPlaneTreeLaw μ (q k)).map (loopGH (1 / a (q k)))) atTop
      (𝓝 (scaledBrownianCRTLaw (kappa μ * Real.sqrt 2))) := by
  let P := fun k => exactPlaneTreeLaw μ (q k)
  let c := fun k => (⟨a (q k), norming_pos_of_admissible ha (hq k)⟩ : Ioi (0 : ℝ))
  let F := fun k => loopGH (1 / a (q k))
  let G := fun k τ => scaledLoopGH (τ, c k)
  have hF (k : ℕ) : Measurable (F k) := measurable_from_top
  have hG (k : ℕ) : Measurable (G k) := measurable_from_top
  have hlim := tendsto_exactLoop_gh_crt_of_scale ha htop hq ((tendsto_div_domain_sq ha).comp htop)
  have hs : (1 / 2 + (1 - evenMass μ / 4) *
      (2 * ((offspringVariance μ)⁻¹).toReal)) = kappa μ :=
    (kappa_eq_scale ha.critical ha.nondegenerate).symm
  rw [hs, brownian_limit] at hlim
  have heq (k : ℕ) : (P k).map (G k) =
      (DiscreteForest.exactTreeLaw μ (q k)).map (G k ∘ finiteTreeOrLeaf) :=
    probability_map_comp _ measurable_finiteTreeOrLeaf (hG k)
  have hlim' : Tendsto (fun k => (P k).map (G k)) atTop
      (𝓝 (scaledBrownianCRTLaw (kappa μ * Real.sqrt 2))) := by
    exact hlim.congr (fun k => (heq k).symm)
  refine tendsto_probabilityMap_of_error_probability P hF hG ?_ hlim'
  intro ε hε
  have hzero : Tendsto (fun k => 1 / a (q k)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop ((Survival.tendsto_B_atTop ha).comp htop)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hzero.eventually_lt_const hε] with k hk
  have hbound (τ : PlaneTree) : dist (F k τ) (G k τ) ≤ 1 / a (q k) := by
    rw [show F k τ = loopGH (1 / a (q k)) τ from rfl, loopGH_positive _
      _ (one_div_pos.mpr (c k).2)]
    exact ghDist_loopPrime_loop_le τ (reciprocalScale (c k) (c k).2)
  have hset : {τ | ε < dist (F k τ) (G k τ)} = ∅ := by
    ext τ
    simp [not_lt_of_ge ((hbound τ).trans hk.le)]
  rw [hset, measureReal_empty]

/-- Theorem 2 (thm:CRT) along any sequence of admissible sizes tending to infinity. -/
theorem tendsto_loopGH_subseq {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    {B : ℕ → ℝ} (hB : GaussianNorming μ B)
    {q : ℕ → ℕ} (htop : Tendsto q atTop atTop) (hq : ∀ k, Admissible μ (q k)) :
    Tendsto (fun k => (exactPlaneTreeLaw μ (q k)).map (loopGH (1 / B (q k)))) atTop
      (𝓝 (scaledBrownianCRTLaw (kappa μ * Real.sqrt 2))) := by
  obtain ⟨a, ha, hr⟩ := exists_domain_ratio hc hne hB
  let b : ℕ → Ioi (0 : ℝ) := fun k =>
    if h : 0 < B (q k) then ⟨a (q k) / B (q k), div_pos (norming_pos_of_admissible ha (hq k)) h⟩
    else ⟨1, one_pos⟩
  let one : Ioi (0 : ℝ) := ⟨1, one_pos⟩
  have hb : Tendsto b atTop (𝓝 one) := by
    apply tendsto_subtype_rng.mpr
    have hinv := (hr.comp htop).inv₀ one_ne_zero
    simp only [Function.comp_apply, inv_div, inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [htop.eventually hB.pos] with k hk
    simp [b, hk]
  have ht := tendsto_map_with_parameter (tendsto_loopGH_domain ha htop hq)
    hb continuous_scaleGH_prod
  have hlim (P : ProbabilityMeasure GHSpace) : P.map (fun x => scaleGH one x) = P := by
    have hid : (fun x => scaleGH one x) = id := funext scaleGH_one
    rw [hid]
    exact ProbabilityMeasure.toMeasure_injective Measure.map_id
  rw [hlim] at ht
  refine ht.congr' ?_
  filter_upwards [htop.eventually hB.pos] with k hk
  rw [probability_map_comp _ measurable_from_top
    (continuous_scaleGH (b k)).measurable]
  congr 1
  funext τ
  have hak := norming_pos_of_admissible ha (hq k)
  rw [Function.comp_apply, loopGH_positive _ _ (one_div_pos.mpr hak), scaleGH_toGHSpace,
    loopGH_positive _ _ (one_div_pos.mpr hk)]
  have he := scaleGH_scaleGH (b k) (⟨1 / a (q k), one_div_pos.mpr hak⟩ : Ioi (0 : ℝ))
    (toGHSpace (LoopPrimePoint τ))
  rw [scaleGH_toGHSpace, scaleGH_toGHSpace, scaleGH_toGHSpace] at he
  rw [he]
  have hsc : (⟨(b k : ℝ) * (1 / a (q k)), mul_pos (b k).2 (one_div_pos.mpr hak)⟩ :
      Ioi (0 : ℝ)) = ⟨1 / B (q k), one_div_pos.mpr hk⟩ := by
    apply Subtype.ext
    simp only [b, dite_eq_left hk]
    field_simp [hk.ne', hak.ne']
  rw [hsc]

end Theorem2
end PlanarMapBoundaryLooptrees
