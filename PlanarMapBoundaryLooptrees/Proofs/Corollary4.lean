module

public import PlanarMapBoundaryLooptrees.Defs.Maps
public import PlanarMapBoundaryLooptrees.Defs.Offspring
public import PlanarMapBoundaryLooptrees.Defs.Coding
public import PlanarMapBoundaryLooptrees.Defs.NegativeDrift
public import PlanarMapBoundaryLooptrees.Defs.Skorokhod
public import PlanarMapBoundaryLooptrees.Defs.Trunk
public import PlanarMapBoundaryLooptrees.Defs.Geometry
public import PlanarMapBoundaryLooptrees.Proofs.Maps.Scoop.Offspring

import PlanarMapBoundaryLooptrees.Proofs.Corollary4.CriticalProgeny
import PlanarMapBoundaryLooptrees.Proofs.Corollary4.ContractedCircle
import PlanarMapBoundaryLooptrees.Proofs.Maps.Scoop.CriticalLaws
import PlanarMapBoundaryLooptrees.Proofs.Maps.Scoop.ContractedLaws
import PlanarMapBoundaryLooptrees.Proofs.Common.GHScaling
import PlanarMapBoundaryLooptrees.Proofs.Common.WeakConvergence

/-! Proof of Corollary 4 (`cor:ScalingDilute`). -/

@[expose] public section

open BGW BGW.RandomMaps BGW.Looptrees MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PlanarMapBoundaryLooptrees

open BGW.LocallyFinite BGW.StableTrees BGW.StableTrees.DiscreteForest
open BGW.Probability.RandomWalk BGW.Analysis.RegularVariation
open BGW.Looptrees.BrownianLooptreeGluing BGW.MetricMeasure
open Filter GromovHausdorff Set
open scoped Topology

namespace Corollary4

open Common Maps.Scoop

attribute [local instance] _root_.planeTreeMeasurableSpace

private theorem scaleGH_one (X : GHSpace) :
    scaleGH (⟨1, one_pos⟩ : Ioi (0 : ℝ)) X = X := by
  rw [scaleGH_rep]
  conv_rhs => rw [← X.toGHSpace_rep]
  apply toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr
  let c : Ioi (0 : ℝ) := ⟨1, one_pos⟩
  refine ⟨⟨(ScaledMetric.equiv c X.Rep).symm, Isometry.of_dist_eq fun x y => ?_⟩⟩
  change dist (ScaledMetric.ofScaled c x) (ScaledMetric.ofScaled c y) = 1 * _
  exact (one_mul _).symm

private theorem scaledBoundaryLaw_eq (q : ℕ → ℝ≥0) (hq : IsAdmissible q) (k : ℕ)
    (s : Ioi (0 : ℝ)) :
    scaledBoundaryLaw (atLeastPerimeterLaw q k) s =
      ((tailPlaneTreeLaw (reducedOffspring hq) (2 * k + 1)).map (loopBarGH s) : Measure GHSpace) := by
  have hmass : bienaymeLaw (reducedOffspring hq).toMeasure
      (Attraction.sizeGeEvent (2 * k + 1)) ≠ 0 :=
    ((bienaymeLaw_reducedOffspring_sizeEvent_pos hq k).trans_le
      (measure_mono (fun _ hx => Or.inr hx.2.ge))).ne'
  have hs : 0 < (s : ℝ) := s.2
  simp only [scaledBoundaryLaw, ghScale, dite_eq_left hs, ← scaleGH_rep s]
  change (atLeastPerimeterLaw q k).map (scaleGH s ∘ scoopGH) = _
  rw [← Measure.map_map (continuous_scaleGH s).measurable measurable_scoopGH,
    atLeastPerimeterLaw_map_scoopGH hq, loopBarAtLeastLaw, ProbabilityMeasure.toMeasure_map,
    tailPlaneTreeLaw, ProbabilityMeasure.toMeasure_map, tailTreeLaw_toMeasure _ _ hmass,
    Measure.map_map measurable_from_top measurable_finiteTreeOrLeaf,
    Measure.map_map (continuous_scaleGH s).measurable measurable_contractedGH_finiteTreeOrLeaf]
  congr 1
  funext T
  simp only [Function.comp_apply, contractedGH_eq_toGHSpace, scaleGH_toGHSpace, loopBarGH,
    dite_eq_left hs]

private theorem scaleGH_loopBarGH (c d : Ioi (0 : ℝ)) (τ : PlaneTree) :
    scaleGH c (loopBarGH d τ) = loopBarGH ((c : ℝ) * (d : ℝ)) τ := by
  have h := scaleGH_scaleGH c d (toGHSpace (ContractedLoopPoint τ))
  rw [scaleGH_toGHSpace d, scaleGH_toGHSpace (⟨_, mul_pos c.2 d.2⟩ : Ioi (0 : ℝ))] at h
  have hd : 0 < (d : ℝ) := d.2
  simpa only [loopBarGH, dite_eq_left hd, dite_eq_left (mul_pos c.2 hd)] using h

/-- The conditioned boundary inherits the contracted circle limit with perimeter normalization. -/
theorem converges_scaledBoundaryLaw {q : ℕ → ℝ≥0} (hq : IsAdmissible q) {β : ℝ}
    (hβ : 1 < β) (hm : offspringMean (reducedOffspring hq).toMeasure < 1)
    (htail : IsRegVaryAtTop (rightTail (stepLaw (reducedOffspring hq))) (-β)) :
    ConvergesInDistribution
      (fun k => scaledBoundaryLaw (atLeastPerimeterLaw q k) (1 / (2 * k)))
      ((paretoJumpLaw (zero_lt_one.trans hβ) (one_sub_toReal_offspringMean_pos hm) :
        Measure ℝ).map circleGH) := by
  let N (k : ℕ) := 2 * k + 1
  let P (k : ℕ) := (tailPlaneTreeLaw (reducedOffspring hq) (N k)).map
    (loopBarGH (1 / (N k : ℝ)))
  let J := paretoJumpLaw (zero_lt_one.trans hβ) (one_sub_toReal_offspringMean_pos hm)
  let Q := J.map circleGH
  have hN : Tendsto N atTop atTop := tendsto_atTop_mono (fun k => by dsimp [N]; omega) tendsto_id
  have hP : Tendsto P atTop (𝓝 Q) :=
    (tendsto_tailPlaneTreeLaw_loopBarGH _ hβ hm htail).comp hN
  let b (k : ℕ) : Ioi (0 : ℝ) := ⟨1 + 1 / max (2 * (k : ℝ)) 1,
    by show 0 < 1 + 1 / max (2 * (k : ℝ)) 1; positivity⟩
  let one : Ioi (0 : ℝ) := ⟨1, one_pos⟩
  have hb : Tendsto b atTop (𝓝 one) := by
    apply tendsto_subtype_rng.mpr
    have hh : Tendsto (fun k : ℕ => max (2 * (k : ℝ)) 1) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_max_left _ _)
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    simpa only [b, one, add_zero, one_div, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp hh).const_add (1 : ℝ)
  have hscaled := tendsto_map_with_parameter hP hb continuous_scaleGH_prod
  have hQ : Q.map (fun x => scaleGH one x) = Q := by
    rw [show (fun x => scaleGH one x) = id from funext scaleGH_one]
    exact ProbabilityMeasure.toMeasure_injective Measure.map_id
  rw [hQ] at hscaled
  intro f
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hscaled f).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  let s : Ioi (0 : ℝ) := ⟨1 / (2 * k), by show 0 < 1 / (2 * (k : ℝ)); positivity⟩
  let d : Ioi (0 : ℝ) := ⟨1 / (N k : ℝ), by show 0 < 1 / (N k : ℝ); dsimp [N]; positivity⟩
  have hbd : (b k : ℝ) * (d : ℝ) = s := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    dsimp [b, d, s, N]
    push_cast
    rw [max_eq_left (by linarith only [hk'])]
    field_simp
  change (∫ x, f x ∂((P k).map (scaleGH (b k)) : Measure GHSpace)) =
    ∫ x, f x ∂scaledBoundaryLaw (atLeastPerimeterLaw q k) s
  rw [scaledBoundaryLaw_eq q hq k s]
  congr 1
  change (((tailPlaneTreeLaw (reducedOffspring hq) (N k)).map (loopBarGH d)).map
    (scaleGH (b k)) : Measure GHSpace) = _
  rw [probability_map_comp _ measurable_from_top (continuous_scaleGH (b k)).measurable]
  congr 2
  funext τ
  rw [Function.comp_apply, scaleGH_loopBarGH, hbd]

private theorem pareto_nonDirac {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (c : ℝ) :
    (paretoJumpLaw hβ hγ : Measure ℝ) ≠ Measure.dirac c := by
  have ht := paretoJumpLaw_real_Ici hβ hγ (show γ ≤ 2 * γ by linarith)
  have hratio : 0 < γ / (2 * γ) := by positivity
  have hlt : γ / (2 * γ) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hp := Real.rpow_pos_of_pos hratio β
  have hh := Real.rpow_lt_one hratio.le hlt hβ
  intro he
  rw [he, measureReal_def, Measure.dirac_apply' _ measurableSet_Ici] at ht
  by_cases hc : c ∈ Ici (2 * γ)
  · simp only [indicator_of_mem hc, Pi.one_apply, ENNReal.toReal_one] at ht
    exact hh.ne ht.symm
  · simp only [indicator_of_notMem hc, ENNReal.toReal_zero] at ht
    exact hp.ne' ht.symm

private theorem pareto_nonpos_null {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    (paretoJumpLaw hβ hγ : Measure ℝ) (Iic 0) = 0 := by
  let J : Measure ℝ := paretoJumpLaw hβ hγ
  have hJ : IsProbabilityMeasure J := (paretoJumpLaw hβ hγ).prop
  have ht : J.real (Ici γ) = 1 := by
    simpa only [div_self hγ.ne', Real.one_rpow] using paretoJumpLaw_real_Ici hβ hγ le_rfl
  have hn : J.real ((Ici γ)ᶜ) = 0 := by
    rw [measureReal_compl measurableSet_Ici, ht, measureReal_def, measure_univ,
      ENNReal.toReal_one, sub_self]
  apply measure_mono_null (t := (Ici γ)ᶜ) (fun x hx hy => hγ.not_ge (hy.trans hx))
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hn

private theorem reducedOffspring_circle_parameters {q : ℕ → ℝ≥0}
    (hq : IsGenericCritical q ∨ ∃ α : ℝ, 3 / 2 < α ∧ α < 2 ∧ IsNonGenericCritical q α) :
    ∃ (hadm : IsAdmissible q) (β : ℝ), 1 < β ∧
      offspringMean (reducedOffspring hadm).toMeasure < 1 ∧
      IsRegVaryAtTop (rightTail (stepLaw (reducedOffspring hadm))) (-β) := by
  have convertTail {ν : PMF ℕ} {β : ℝ}
      (h : ∃ L : ℝ → ℝ, Measurable L ∧ (∀ x > 0, 0 < L x) ∧ SlowlyVarying L ∧
        ∀ i : ℕ, 1 ≤ i → ν.toMeasure.real (Ici i) = L i / (i : ℝ) ^ β) :
      IsRegVaryAtTop (rightTail (stepLaw ν)) (-β) := by
    obtain ⟨L, hmeas, hpos, hslow, htail⟩ := h
    apply isRegVaryAtTop_rightTail_stepLaw hmeas (fun x hx => (hpos x hx).le) hslow
    intro j hj
    rw [← measureReal_def, htail j hj, Real.rpow_neg (Nat.cast_nonneg j), div_eq_inv_mul]
  rcases hq with hg | ⟨α, hα, hα2, hd⟩
  · obtain ⟨hm, ht⟩ := reducedOffspring_tail_of_genericCritical hg
    exact ⟨hg.1.1, 3 / 2, by norm_num, hm, convertTail ht⟩
  · obtain ⟨hN, hT⟩ := dilute_progeny_tail_and_mean hd hα
    have hβ : 1 < α - 1 / 2 := by linarith
    obtain ⟨hm, ht⟩ := reducedOffspring_tail_of_progeny_tail hd.1.1 hN hβ (by linarith) hT
    exact ⟨hd.1.1, α - 1 / 2, hβ, hm, convertTail ht⟩

end Corollary4

/-- In both critical regimes the large-perimeter boundary converges to a circle whose
circumference has the Pareto jump law of the reduced offspring distribution. -/
theorem corollary4_proof (q : ℕ → ℝ≥0)
    (_hq : IsGenericCritical q ∨ ∃ α : ℝ, 3 / 2 < α ∧ α < 2 ∧ IsNonGenericCritical q α) :
    ∃ J : ProbabilityMeasure ℝ, (∀ c : ℝ, (J : Measure ℝ) ≠ Measure.dirac c) ∧
      (J : Measure ℝ) (Set.Iic 0) = 0 ∧
      ConvergesInDistribution
        (fun k => scaledBoundaryLaw (atLeastPerimeterLaw q k) (1 / (2 * k)))
        ((J : Measure ℝ).map circleGH) := by
  obtain ⟨hadm, β, hβ, hm, htail⟩ := Corollary4.reducedOffspring_circle_parameters _hq
  have hβ0 := zero_lt_one.trans hβ
  have hγ := one_sub_toReal_offspringMean_pos hm
  exact ⟨paretoJumpLaw hβ0 hγ, Corollary4.pareto_nonDirac hβ0 hγ,
    Corollary4.pareto_nonpos_null hβ0 hγ, Corollary4.converges_scaledBoundaryLaw hadm hβ hm htail⟩

end PlanarMapBoundaryLooptrees
