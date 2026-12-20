module

public import PlanarMapBoundaryLooptrees.Proofs.Spine.GaussianDensity
import PlanarMapBoundaryLooptrees.Proofs.Spine.CompactLeafLimit

@[expose] public section

open BGW BGW.Spine BGW.StableTrees Filter MeasureTheory Set
open scoped ENNReal Topology

namespace PlanarMapBoundaryLooptrees.Spine

attribute [local instance] _root_.planeTreeMeasurableSpace

/-- At positive height scale, the left endpoint of the floor cell maps back to its height. -/
theorem spineHeight_div_heightScale {B : ℕ → ℝ} {n : ℕ} (hD : 0 < (n : ℝ) / B n)
    (h : ℕ) : spineHeight B n ((h : ℝ) / ((n : ℝ) / B n)) = h := by
  rw [spineHeight, div_mul_cancel₀ _ hD.ne', Nat.floor_natCast]

private theorem integrable_bounded {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Measurable f) {c : ℝ} (hb : ∀ s, |f s| ≤ c) :
    Integrable f P :=
  (integrable_const c).mono' hf.aestronglyMeasurable (ae_of_all _ fun s => by
    simpa only [Real.norm_eq_abs] using hb s)

/-- In every compact height window the detached forest densities converge in mean,
uniformly in the prescribed height. -/
theorem eventually_scaledTrunkDensity_L1 {μ : PMF ℕ} (hc : IsCritical μ)
    (hμ : OffspringAssumptions μ) {B : ℕ → ℝ} (hB : GaussianNorming μ B)
    {T ε : ℝ} (hT : 0 ≤ T) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, (h : ℝ) ≤ T * ((n : ℝ) / B n) →
      ∫ s, |scaledTrunkDensity μ B n h (trunkLeaves (List.ofFn s)) -
        rayleighDensity ((h : ℝ) / ((n : ℝ) / B n))| ∂criticalTrunkStarLaw μ hc h ≤ ε := by
  have hne := Common.offspring_ne_one hμ
  obtain ⟨a, ha, hBa⟩ := Common.exists_domain_ratio hc hne hB
  obtain ⟨K, hK, hb⟩ := eventually_scaledTrunkDensity_bounded ha hμ.aperiodic hB hBa hT
  obtain ⟨δ, hδ, hclose⟩ := eventually_scaledTrunkDensity_close ha hμ.aperiodic hB hBa
    hT (half_pos hε)
  let C := K + 2 * T
  have hC : 0 < C := by dsimp [C]; linarith
  have hlim := tendsto_measure_uniform_normalizedSpineLeaves hc hB hne hT hδ
  have hprob := hlim.eventually (gt_mem_nhds (show 0 < ε / (2 * C) by positivity))
  filter_upwards [hb, hclose, hprob, (tendsto_heightScale ha hBa).eventually_gt_atTop 0]
    with n hn hnc hnp hD h hh
  let t := (h : ℝ) / ((n : ℝ) / B n)
  have ht : t ∈ Icc 0 T := ⟨div_nonneg (Nat.cast_nonneg _) hD.le, (div_le_iff₀ hD).mpr hh⟩
  let P := criticalTrunkStarLaw μ hc h
  have : IsProbabilityMeasure P := isProbabilityMeasure_criticalTrunkStarLaw μ hc h
  let A := {s : Fin h → SpineStep | δ < |(trunkLeaves (List.ofFn s) : ℝ) / B n - 2 * t|}
  have hA : MeasurableSet A := (Set.to_countable _).measurableSet
  have : IsProbabilityMeasure (infiniteSpineLaw μ hc) := by
    rw [infiniteSpineLaw_eq_infinitePi]
    infer_instance
  have hPA : P.real A < ε / (2 * C) := by
    have hm : P.real A = (infiniteSpineLaw μ hc).real ((fun (s : ℕ → SpineStep) (i : Fin h) =>
        s i) ⁻¹' A) := by
      unfold P
      rw [← map_spinePrefix_eq_criticalTrunkStarLaw, measureReal_def, measureReal_def,
        Measure.map_apply (Measurable.of_eval
          (f := fun (s : ℕ → SpineStep) (i : Fin h) => s i)
          fun i => measurable_pi_apply (i : ℕ)) hA]
    have hsub : (fun (s : ℕ → SpineStep) (i : Fin h) => s i) ⁻¹' A ⊆
        {s | ∃ t ∈ Icc 0 T, δ < |normalizedSpineLeaves B n t s - 2 * t|} := by
      intro s hs
      refine ⟨t, ht, ?_⟩
      rwa [normalizedSpineLeaves, show spineHeight B n t = h from spineHeight_div_heightScale hD h]
    rw [hm]
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans_lt hnp
  let f (s : Fin h → SpineStep) :=
    |scaledTrunkDensity μ B n h (trunkLeaves (List.ofFn s)) - rayleighDensity t|
  have hf (s : Fin h → SpineStep) : f s ≤ C := by
    have hj := hn h _ hh (one_le_trunkLeaves (List.ofFn s))
    dsimp only [f, C]
    rw [abs_le]
    constructor
    · linarith only [(rayleighDensity_le ht).2, hj.1, hK]
    · linarith only [(rayleighDensity_le ht).1, hj.2, hT]
  have hfi : Integrable f P := integrable_bounded (measurable_of_countable _) fun s =>
    (abs_of_nonneg (abs_nonneg _)).trans_le (hf s)
  let g (s : Fin h → SpineStep) := A.indicator (fun _ => C) s
  have hgi : Integrable g P := (integrable_const _).indicator hA
  have hfg (s : Fin h → SpineStep) : f s ≤ ε / 2 + g s := by
    by_cases hs : s ∈ A
    · exact (hf s).trans (by dsimp only [g]; rw [indicator_of_mem hs]; linarith)
    · have hsmall := hnc h (trunkLeaves (List.ofFn s)) hh (not_lt.mp hs)
      simpa only [g, indicator_of_notMem hs, add_zero] using hsmall
  change ∫ s, f s ∂P ≤ ε
  calc
    _ ≤ ∫ s, ε / 2 + g s ∂P := integral_mono hfi ((integrable_const _).add hgi) hfg
    _ = ε / 2 + P.real A * C := by
      rw [integral_add (integrable_const _) hgi, integral_indicator_const _ hA]
      simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    _ ≤ ε := by
      have hh := mul_le_mul_of_nonneg_right hPA.le hC.le
      rw [show ε / (2 * C) * C = ε / 2 by field_simp] at hh
      linarith

/-- The height-restricted trunk law has Rayleigh-scaled probabilities uniformly over trunk
events and over heights in a bounded window. -/
theorem eventually_scaled_heightTrunkLaw_close {μ : PMF ℕ} (hc : IsCritical μ)
    (hμ : OffspringAssumptions μ) {B : ℕ → ℝ} (hB : GaussianNorming μ B)
    {T ε : ℝ} (hT : 0 ≤ T) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, (h : ℝ) ≤ T * ((n : ℝ) / B n) → ∀ E : Set PlaneTree,
      |((n : ℝ) / B n) * (heightTrunkLaw μ n h).real E -
        rayleighDensity ((h : ℝ) / ((n : ℝ) / B n)) * (sizeBiasedTrunkLaw μ hc h).real E| ≤ ε := by
  obtain ⟨a, ha, hBa⟩ := Common.exists_domain_ratio hc (Common.offspring_ne_one hμ) hB
  obtain ⟨K, _, hb⟩ := eventually_scaledTrunkDensity_bounded ha hμ.aperiodic hB hBa hT
  filter_upwards [eventually_scaledTrunkDensity_L1 hc hμ hB hT hε, hb,
    Common.eventually_admissible ha hμ.aperiodic] with n hn hbound had h hh E
  let P := criticalTrunkStarLaw μ hc h
  have : IsProbabilityMeasure P := isProbabilityMeasure_criticalTrunkStarLaw μ hc h
  let t := (h : ℝ) / ((n : ℝ) / B n)
  let U := (fun s : Fin h → SpineStep => trunkTree (List.ofFn s)) ⁻¹' E
  let f (s : Fin h → SpineStep) := scaledTrunkDensity μ B n h (trunkLeaves (List.ofFn s))
  have hfi : Integrable f P := integrable_bounded (measurable_of_countable _) fun s => by
    have h := hbound h _ hh (one_le_trunkLeaves (List.ofFn s))
    exact (abs_of_nonneg h.1).trans_le h.2
  have hdiff : Integrable (fun s => f s - rayleighDensity t) P := hfi.sub (integrable_const _)
  rw [scaled_heightTrunkLaw_real hc had, sizeBiasedTrunkLaw, measureReal_def,
    Measure.map_apply (measurable_of_countable _) (Set.to_countable _).measurableSet]
  change |(∫ s in U, f s ∂P) - rayleighDensity t * P.real U| ≤ _
  rw [← show (∫ _ in U, rayleighDensity t ∂P) = rayleighDensity t * P.real U from by
    rw [setIntegral_const, smul_eq_mul, mul_comm],
    ← integral_sub hfi.integrableOn (integrable_const _)]
  exact (abs_integral_le_integral_abs).trans
    ((setIntegral_le_integral hdiff.abs (ae_of_all _ fun _ => abs_nonneg _)).trans (hn h hh))

end PlanarMapBoundaryLooptrees.Spine
