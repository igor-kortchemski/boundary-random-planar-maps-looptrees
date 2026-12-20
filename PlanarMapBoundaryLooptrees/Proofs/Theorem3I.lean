module

public import PlanarMapBoundaryLooptrees.Defs.Offspring
public import PlanarMapBoundaryLooptrees.Defs.Trunk
import PlanarMapBoundaryLooptrees.Proofs.Spine.HeightComparison
import BGW.Probability.TotalVariation.Bounds

@[expose] public section

open BGW BGW.StableTrees Filter MeasureTheory
open scoped Topology

namespace PlanarMapBoundaryLooptrees

open Spine Set

attribute [local instance] _root_.planeTreeMeasurableSpace

/-- Proof of Theorem 3(i) (`thm:trunk2`) for a uniform mark conditioned by its height. -/
theorem theorem3_i_proof (μ : PMF ℕ) (hμ : OffspringAssumptions μ) (hc : IsCritical μ)
    (B : ℕ → ℝ) (hB : GaussianNorming μ B) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun n =>
      tvDist (conditionalTrunkLaw μ n (spineHeight B n t))
        (sizeBiasedTrunkLaw μ hc (spineHeight B n t)) / 2) atTop (𝓝 0) := by
  obtain ⟨a, ha, hBa⟩ := Common.exists_domain_ratio hc (Common.offspring_ne_one hμ) hB
  let D (n : ℕ) := (n : ℝ) / B n
  let h (n : ℕ) := spineHeight B n t
  let c := rayleighDensity t
  have hc0 : 0 < c := mul_pos (by positivity) (Real.exp_pos _)
  have hD : Tendsto D atTop atTop := tendsto_heightScale ha hBa
  have htlim : Tendsto (fun n => (h n : ℝ) / D n) atTop (𝓝 t) :=
    (tendsto_nat_floor_mul_div_atTop ht.le).comp hD
  have hflim := (continuous_rayleighDensity.tendsto t).comp htlim
  have hlower := hflim.eventually (lt_mem_nhds (show 3 * c / 4 < c by linarith))
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := min (c / 4) (ε * c / 16)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηc : η ≤ c / 4 := min_le_left _ _
  have hηε : η ≤ ε * c / 16 := min_le_right _ _
  filter_upwards [eventually_scaled_heightTrunkLaw_close hc hμ hB ht.le hη,
    hlower, hD.eventually_gt_atTop 0, Common.eventually_admissible ha hμ.aperiodic]
    with n hn hfn hnD had
  have hnheight : (h n : ℝ) ≤ t * D n := Nat.floor_le (mul_nonneg ht.le hnD.le)
  let P := heightTrunkLaw μ n (h n)
  let Q := sizeBiasedTrunkLaw μ hc (h n)
  let c' := rayleighDensity ((h n : ℝ) / D n)
  let p := D n * P.real univ
  have : IsProbabilityMeasure Q := isProbabilityMeasure_sizeBiasedTrunkLaw μ hc _
  have hmass := hn (h n) hnheight univ
  change |p - c' * Q.real univ| ≤ η at hmass
  rw [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] at hmass
  have hp : c / 2 < p := by
    change 3 * c / 4 < c' at hfn
    linarith [(abs_le.mp hmass).1]
  have hp0 : 0 < p := (half_pos hc0).trans hp
  have hP0 : P univ ≠ 0 := by
    intro he
    have hz : p = 0 := by simp [p, measureReal_def, he]
    exact hp0.ne' hz
  have hPtop : P univ ≠ ⊤ := by
    have := Common.isProbabilityMeasure_uniformMarkedTreeLaw μ (Common.admissible_pos had)
    rw [show P univ = _ from heightTrunkLaw_univ μ n (h n)]
    exact measure_ne_top _ _
  have : IsProbabilityMeasure (conditionalTrunkLaw μ n (h n)) := by
    constructor
    rw [conditionalTrunkLaw_eq_smul, Measure.smul_apply, smul_eq_mul,
      ENNReal.inv_mul_cancel hP0 hPtop]
  have hset (E : Set PlaneTree) (_hE : MeasurableSet E) :
      |(conditionalTrunkLaw μ n (h n)).real E - Q.real E| ≤ ε / 2 := by
    have hev := hn (h n) hnheight E
    change |D n * P.real E - c' * Q.real E| ≤ η at hev
    have hQ : 0 ≤ Q.real E := measureReal_nonneg
    have hQ1 : Q.real E ≤ 1 := measureReal_le_one
    have he : (conditionalTrunkLaw μ n (h n)).real E = (D n * P.real E) / p := by
      rw [conditionalTrunkLaw_eq_smul]
      change ((P univ)⁻¹ • P).real E = _
      simp only [measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_inv]
      rw [show p = D n * (P univ).toReal from rfl, mul_div_mul_left _ _ hnD.ne',
        div_eq_inv_mul]
    rw [he, div_sub' hp0.ne', abs_div, abs_of_pos hp0]
    apply (div_le_iff₀ hp0).mpr
    rw [show D n * P.real E - p * Q.real E =
      (D n * P.real E - c' * Q.real E) + (c' - p) * Q.real E by ring]
    have hprod : |(c' - p) * Q.real E| ≤ η := by
      rw [abs_mul, abs_sub_comm c' p, abs_of_nonneg hQ]
      exact (mul_le_of_le_one_right (abs_nonneg _) hQ1).trans hmass
    refine (abs_add_le _ _).trans ((add_le_add hev hprod).trans ?_)
    have hpε := mul_le_mul_of_nonneg_left hp.le hε.le
    have hcε := mul_nonneg hε.le hc0.le
    nlinarith only [hηε, hpε, hcε]
  have hv := BGW.Probability.TotalVariation.tvDist_le_of_forall_set_prob
    (conditionalTrunkLaw μ n (h n)) Q (ε / 2) hset
  change dist (tvDist (conditionalTrunkLaw μ n (h n)) Q / 2) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg tvDist_nonneg (by norm_num))]
  linarith

end PlanarMapBoundaryLooptrees
