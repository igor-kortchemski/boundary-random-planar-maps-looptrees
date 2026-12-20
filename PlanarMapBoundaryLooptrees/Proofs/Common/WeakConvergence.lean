module

public import BGW.Probability.WeakConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace PlanarMapBoundaryLooptrees.Common

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Successive pushforwards of probability laws compose for measurable observations. -/
theorem probability_map_comp (P : ProbabilityMeasure X) {f : X → Y} {g : Y → Z}
    (hf : Measurable f) (hg : Measurable g) :
    (P.map f).map g = P.map (g ∘ f) :=
  ProbabilityMeasure.toMeasure_injective (Measure.map_map hg hf)

/-- Almost surely equal observations have the same probability law. -/
theorem probability_map_congr (P : ProbabilityMeasure X) {f g : X → Y}
    (h : f =ᵐ[(P : Measure X)] g) : P.map f = P.map g :=
  ProbabilityMeasure.toMeasure_injective (Measure.map_congr h)

/-- Continuous transformations with a convergent deterministic parameter preserve convergence
in distribution, even when the underlying probability laws vary. -/
theorem tendsto_map_with_parameter
    [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X]
    [PseudoMetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    [TopologicalSpace Z] [BorelSpace Z]
    {P : ℕ → ProbabilityMeasure X} {Q : ProbabilityMeasure X}
    (hP : Tendsto P atTop (𝓝 Q)) {b : ℕ → Y} {c : Y} (hb : Tendsto b atTop (𝓝 c))
    {F : X × Y → Z} (hF : Continuous F) :
    Tendsto (fun n => (P n).map (fun x => F (x, b n))) atTop
      (𝓝 (Q.map (fun x => F (x, c)))) := by
  have hPid (n : ℕ) : (P n).map id = P n :=
    ProbabilityMeasure.toMeasure_injective Measure.map_id
  have hp := BGW.Probability.tendsto_map_prodMk_of_tendsto_of_error P
    (X := fun _ => id) (Y := fun n _ => b n)
    (fun _ => measurable_id) (fun _ => measurable_const) (by simpa only [hPid] using hP) (c := c) (by
      intro ε hε
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Metric.tendsto_nhds.mp hb ε hε] with n hn
      have hset : {x : X | ε < dist (b n) c} = ∅ := by
        ext x
        simp [not_lt_of_ge hn.le]
      simp [hset])
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hp hF
  have hm (ν : ProbabilityMeasure X) (d : Y) :
      (ν.map (fun x => (x, d))).map F = ν.map (fun x => F (x, d)) :=
    probability_map_comp ν (measurable_id.prodMk measurable_const) hF.measurable
  rw [hm] at ht
  exact ht.congr (fun n => hm (P n) (b n))

/-- A closed set that is null under the weak limit has vanishing probabilities. -/
theorem tendsto_measureReal_closed_null
    [PseudoMetricSpace X] [BorelSpace X]
    {P : ℕ → ProbabilityMeasure X} {Q : ProbabilityMeasure X}
    (hP : Tendsto P atTop (𝓝 Q)) {A : Set X} (hA : IsClosed A) (hn : (Q : Measure X) A = 0) :
    Tendsto (fun n => (P n : Measure X).real A) atTop (𝓝 0) := by
  have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hP hA
  rw [hn] at h
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_lt_of_limsup_lt (h.trans_lt (ENNReal.ofReal_pos.mpr hε))] with n hn'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact ((ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hn').trans_eq
    (ENNReal.toReal_ofReal hε.le)

end PlanarMapBoundaryLooptrees.Common
