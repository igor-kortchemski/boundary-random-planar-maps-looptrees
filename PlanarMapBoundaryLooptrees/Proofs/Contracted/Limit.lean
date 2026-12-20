module

public import PlanarMapBoundaryLooptrees.Proofs.Contracted.HeightComparison
public import PlanarMapBoundaryLooptrees.Proofs.Contracted.Comparison
import PlanarMapBoundaryLooptrees.Proofs.Gaussian.ExactGH
import PlanarMapBoundaryLooptrees.Proofs.Common.GHScaling
import PlanarMapBoundaryLooptrees.Proofs.Common.ExactTreeLaw
import PlanarMapBoundaryLooptrees.Proofs.Common.WeakConvergence
import BGW.ContinuumTrees.CodingScaling
import BGW.StableTrees.RealAttractionInteger

/-! # The finite-variance CRT limit for contracted looptrees -/

@[expose] public section

open BGW BGW.StableTrees BGW.Looptrees Filter MeasureTheory
open scoped ENNReal Topology

namespace PlanarMapBoundaryLooptrees

attribute [local instance] _root_.planeTreeMeasurableSpace

namespace Contracted

open Common Set GromovHausdorff BGW.MetricMeasure BGW.ContinuumTrees BrownianLooptreeGluing

/-- At square-root size scale, contraction agrees in GH distance with a
deterministic rescaling of the original looptree, up to a vanishing error. -/
theorem tendsto_loopBarGH_error {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hv : 0 < offspringVariance μ ∧ offspringVariance μ < ⊤)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, Admissible μ (q k))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (exactPlaneTreeLaw μ (q k) : Measure PlaneTree).real
      {τ | ε < dist (loopBarGH (1 / Real.sqrt (q k)) τ)
        (loopGH ((1 / Real.sqrt (q k)) * (barCoefficient μ / loopCoefficient μ)) τ)})
      atTop (𝓝 0) := by
  let d := barCoefficient μ / loopCoefficient μ
  have hd : 0 < d := div_pos (barCoefficient_pos hv) (loopCoefficient_pos μ)
  let δ := ε / (5 + d)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδε : (5 + d) * δ = ε := by dsimp [δ]; field_simp
  let g := normingFactor μ
  have hg := normingFactor_pos hv
  have hdegree := tendsto_exactMaxDegree_div_norming (stableDomain_finiteNorming hc hne hv.2)
    hqtop hq (div_pos hδ hg)
  let A (k : ℕ) : Set PlaneTree := {τ | δ * Real.sqrt (q k) < (τ.maxDegree : ℝ)}
  have hA : Tendsto (fun k => (exactPlaneTreeLaw μ (q k) : Measure PlaneTree).real (A k)) atTop (𝓝 0) := by
    refine hdegree.congr (fun k => ?_)
    have he : δ / normingFactor μ * finiteNorming μ (q k) = δ * Real.sqrt (q k) := by
      change δ / g * (g * Real.sqrt (q k)) = _
      rw [← mul_assoc, div_mul_cancel₀ _ (show g ≠ 0 from hg.ne')]
    simp only [he, A]
  let B (k : ℕ) : Set PlaneTree := {τ | ∃ i : Fin τ.size, δ * Real.sqrt (q k) <
    |(barHeight τ (τ.dfsEquiv i).1 : ℝ) - d * loopHeight τ i|}
  have hB := tendsto_barHeight_comparison hc hne hv hqtop hq hδ
  change Tendsto (fun k => (exactPlaneTreeLaw μ (q k) : Measure PlaneTree).real (B k)) atTop _ at hB
  have h := hA.add hB
  rw [add_zero] at h
  apply squeeze_zero (fun _ => measureReal_nonneg) _ h
  intro k
  refine (measureReal_mono (s₂ := A k ∪ B k) ?_).trans (measureReal_union_le _ _)
  intro τ hτ
  by_contra hb
  let x := Real.sqrt (q k)
  have hn : (0 : ℝ) < q k := by exact_mod_cast admissible_pos (hq k)
  have hx : 0 < x := Real.sqrt_pos.mpr hn
  have hmax : (τ.maxDegree : ℝ) ≤ δ * x := le_of_not_gt (fun hm => hb (Or.inl hm))
  have herror (i : Fin τ.size) : |(barHeight τ (τ.dfsEquiv i).1 : ℝ) - d * loopHeight τ i| ≤ δ * x :=
    le_of_not_gt (fun hi => hb (Or.inr ⟨i, hi⟩))
  change ε < dist (loopBarGH (1 / x) τ) (loopGH ((1 / x) * d) τ) at hτ
  apply (not_lt_of_ge _) hτ
  calc
    _ ≤ 1 / x * ((1 + d) * (τ.maxDegree : ℝ) + 4 * (δ * x)) :=
      dist_loopBarGH_loopGH_le τ (one_div_pos.mpr hx) hd herror
    _ ≤ 1 / x * ((1 + d) * (δ * x) + 4 * (δ * x)) := by gcongr
    _ = (1 / x * x) * ((5 + d) * δ) := by ring
    _ = ε := by rw [hδε, div_mul_cancel₀ _ hx.ne', one_mul]

private theorem scaleGH_loopGH (c : Ioi (0 : ℝ)) {a : ℝ} (ha : 0 < a) (τ : PlaneTree) :
    scaleGH c (loopGH a τ) = loopGH ((c : ℝ) * a) τ := by
  have h := scaleGH_scaleGH c ⟨a, ha⟩ (toGHSpace (LoopPrimePoint τ))
  rw [scaleGH_toGHSpace, scaleGH_toGHSpace, scaleGH_toGHSpace] at h
  rw [loopGH, dite_eq_left ha, loopGH, dite_eq_left (mul_pos c.2 ha), scaleGH_toGHSpace]
  exact h

private theorem map_scaleGH_scaledBrownianCRTLaw (c : Ioi (0 : ℝ)) (a : ℝ) :
    (scaledBrownianCRTLaw a).map (scaleGH c) = scaledBrownianCRTLaw ((c : ℝ) * a) := by
  unfold scaledBrownianCRTLaw
  have hf : Measurable (fun e : C(unitInterval, ℝ) => toGHSpace (Coding.Space (a • e))) :=
    (Coding.lipschitzWith_two_toGHSpace.continuous.comp (continuous_id.const_smul a)).measurable
  rw [probability_map_comp _ hf (continuous_scaleGH c).measurable]
  congr 1
  funext e
  rw [Function.comp_apply, scaleGH_toGHSpace]
  calc
    _ = toGHSpace (Coding.Space ((c : ℝ) • (a • e))) :=
      toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr ⟨Coding.scalingIsometry (a • e) c c.2⟩
    _ = _ := congrArg (fun f : C(unitInterval, ℝ) => toGHSpace (Coding.Space f))
      (smul_smul (c : ℝ) a e)

private theorem tendsto_rescaled_loopGH {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hv : 0 < offspringVariance μ ∧ offspringVariance μ < ⊤)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, Admissible μ (q k)) :
    Tendsto (fun k => (exactPlaneTreeLaw μ (q k)).map
      (loopGH ((1 / Real.sqrt (q k)) * (barCoefficient μ / loopCoefficient μ)))) atTop
      (𝓝 (scaledBrownianCRTLaw
        (2 / Real.sqrt (offspringVariance μ).toReal * barCoefficient μ))) := by
  let g := normingFactor μ
  let d := barCoefficient μ / loopCoefficient μ
  have hg := normingFactor_pos hv
  have hd : 0 < d := div_pos (barCoefficient_pos hv) (loopCoefficient_pos μ)
  let r : Ioi (0 : ℝ) := ⟨g * d, mul_pos hg hd⟩
  have ht := Theorem2.tendsto_loopGH_subseq hc hne
    (stableDomain_finiteNorming hc hne hv.2).isRealStableAttracted hqtop hq
  have hs := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht (continuous_scaleGH r)
  rw [map_scaleGH_scaledBrownianCRTLaw] at hs
  have hscale : (r : ℝ) * (kappa μ * Real.sqrt 2) =
      2 / Real.sqrt (offspringVariance μ).toReal * barCoefficient μ := by
    let v := (offspringVariance μ).toReal
    have hv0 : 0 < v := ENNReal.toReal_pos hv.1.ne' hv.2.ne
    have hc0 := loopCoefficient_pos μ
    have hh := loopCoefficient_eq_kappa_mul_sq hv
    rw [normingFactor_sq] at hh
    have hk : kappa μ = 2 * loopCoefficient μ / v := by
      apply (eq_div_iff hv0.ne').mpr
      linarith
    have hσ : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv0
    have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
    change (Real.sqrt v / Real.sqrt 2 * d) * (kappa μ * Real.sqrt 2) =
      2 / Real.sqrt v * barCoefficient μ
    rw [hk]
    dsimp [d]
    field_simp [hc0.ne', hσ.ne', h2.ne', hv0.ne']
    nlinarith [congrArg (fun t : ℝ => t * barCoefficient μ) (Real.sq_sqrt hv0.le)]
  rw [hscale] at hs
  refine hs.congr (fun k => ?_)
  rw [probability_map_comp _ measurable_from_top (continuous_scaleGH r).measurable]
  congr 1
  funext τ
  let x := Real.sqrt (q k)
  have hn : (0 : ℝ) < q k := by exact_mod_cast admissible_pos (hq k)
  have hx : 0 < x := Real.sqrt_pos.mpr hn
  change scaleGH r (loopGH (1 / (g * x)) τ) = loopGH ((1 / x) * d) τ
  rw [scaleGH_loopGH r (one_div_pos.mpr (mul_pos hg hx))]
  have hscaled : (r : ℝ) * (1 / (g * x)) = (1 / x) * d := by
    change (g * d) * (1 / (g * x)) = (1 / x) * d
    field_simp [show g ≠ 0 from hg.ne', hx.ne']
  rw [hscaled]

end Contracted

open Contracted

/-- Theorem 18 (thm:CRT2) along every sequence of admissible sizes tending to infinity. -/
theorem contracted_crt_subseq {μ : PMF ℕ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hv : 0 < offspringVariance μ ∧ offspringVariance μ < ⊤)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, Admissible μ (q k)) :
    Tendsto (fun k => (exactPlaneTreeLaw μ (q k)).map
      (loopBarGH (1 / Real.sqrt (q k)))) atTop
      (𝓝 (scaledBrownianCRTLaw
        (2 / Real.sqrt (offspringVariance μ).toReal *
         (1 / 4 * ((offspringVariance μ).toReal +
           μ.toMeasure.real {k | Even k}))))) :=
  BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability
    (fun k => exactPlaneTreeLaw μ (q k))
    (fun _ => measurable_from_top) (fun _ => measurable_from_top)
    (fun _ hε => tendsto_loopBarGH_error hc hne hv hqtop hq hε)
    (tendsto_rescaled_loopGH hc hne hv hqtop hq)

end PlanarMapBoundaryLooptrees
