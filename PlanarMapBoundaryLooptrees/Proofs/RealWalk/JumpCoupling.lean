module

public import PlanarMapBoundaryLooptrees.Proofs.RealWalk.Tail
import BGW.Probability.RandomWalk.NegativeDriftHittingTailAux
public import BGW.Probability.SkorokhodRepresentationReal

/-!
# A coupled Pareto limit for the large real increment
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open BGW.Probability.RandomWalk BGW.Probability.RealCoupling BGW.Analysis.RegularVariation
open scoped ENNReal Topology

namespace PlanarMapBoundaryLooptrees.RealWalk

/-- The selected tail step divided by the walk length. -/
@[expose] noncomputable def normalizedJumpMeasure (ν : ProbabilityMeasure ℝ) (γ : ℝ)
    (n : ℕ) : Measure ℝ :=
  ((ν : Measure ℝ)[| Ici (γ * n)]).map (fun x => x / (n : ℝ))

/-- The normalized tail-step law is a probability measure. -/
theorem normalizedJumpMeasure_isProbabilityMeasure {ν : ProbabilityMeasure ℝ} {β : ℝ}
    (hreg : IsRegVaryAtTop (stepRightTail ν) (-β)) (γ : ℝ) (n : ℕ) :
    IsProbabilityMeasure (normalizedJumpMeasure ν γ n) := by
  let := cond_isProbabilityMeasure (measure_Ici_ne_zero hreg (γ * n))
  rw [normalizedJumpMeasure, Measure.isProbabilityMeasure_map_iff (by fun_prop)]
  infer_instance

private theorem tendsto_normalizedJumpMeasure_real_Ici (ν : ProbabilityMeasure ℝ)
    {β γ : ℝ} (hγ : 0 < γ) (hreg : IsRegVaryAtTop (stepRightTail ν) (-β))
    (Q : ProbabilityMeasure ℝ)
    (hQtail : ∀ x ≥ γ, Q.toMeasure.real (Ici x) = (γ / x) ^ β)
    (x : ℝ) :
    Tendsto (fun n : ℕ => (normalizedJumpMeasure ν γ n).real (Ici x))
      atTop (𝓝 (Q.toMeasure.real (Ici x))) := by
  let (n : ℕ) := normalizedJumpMeasure_isProbabilityMeasure hreg γ n
  have hformula (y : ℝ) (hy : γ ≤ y) (n : ℕ) (hn : 0 < n) :
      (normalizedJumpMeasure ν γ n).real (Ici y) =
        stepRightTail ν (y * (n : ℝ)) / stepRightTail ν (γ * (n : ℝ)) := by
    have hm : Measurable (fun z : ℝ => z / (n : ℝ)) := by fun_prop
    rw [normalizedJumpMeasure, map_measureReal_apply hm
      measurableSet_Ici]
    have he : (fun z : ℝ => z / (n : ℝ)) ⁻¹' Ici y = Ici (y * n) := by
      ext z
      exact le_div_iff₀ (Nat.cast_pos.mpr hn)
    rw [he]
    exact cond_Ici_real_Ici ν
      (mul_le_mul_of_nonneg_right hy (Nat.cast_nonneg n))
  by_cases hx : γ ≤ x
  · rw [hQtail x hx]
    have hlim := tendsto_regVary_linear_ratio hreg hγ (hγ.trans_le hx)
    have he : (x / γ) ^ (-β) = (γ / x) ^ β := by
      rw [Real.rpow_neg (div_nonneg (hγ.trans_le hx).le hγ.le),
        ← Real.inv_rpow (div_nonneg (hγ.trans_le hx).le hγ.le), inv_div]
    rw [← he]
    exact hlim.congr' ((eventually_gt_atTop 0).mono fun n hn => (hformula x hx n hn).symm)
  · have hs : Ici γ ⊆ Ici x := Ici_subset_Ici.mpr (le_of_not_ge hx)
    have hQ : Q.toMeasure.real (Ici γ) = 1 := by
      rw [hQtail γ le_rfl, div_self hγ.ne', Real.one_rpow]
    rw [le_antisymm measureReal_le_one (hQ ▸ measureReal_mono hs :
      1 ≤ Q.toMeasure.real (Ici x))]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have he := hformula γ le_rfl n hn
    have hnz : stepRightTail ν (γ * (n : ℝ)) ≠ 0 := ENNReal.toReal_ne_zero.mpr
      ⟨measure_Ici_ne_zero hreg _, measure_ne_top (ν : Measure ℝ) _⟩
    rw [div_self hnz] at he
    exact (le_antisymm measureReal_le_one (he ▸ measureReal_mono hs :
      1 ≤ (normalizedJumpMeasure ν γ n).real (Ici x))).symm

private theorem tendsto_normalizedJumpMeasure_cdf (ν : ProbabilityMeasure ℝ)
    {β γ : ℝ} (hγ : 0 < γ) (hreg : IsRegVaryAtTop (stepRightTail ν) (-β))
    (Q : ProbabilityMeasure ℝ)
    (hQtail : ∀ x ≥ γ, Q.toMeasure.real (Ici x) = (γ / x) ^ β)
    (hQAtom : ∀ x : ℝ, Q.toMeasure {x} = 0) (x : ℝ) :
    Tendsto (fun n : ℕ => cdf (normalizedJumpMeasure ν γ n) x)
      atTop (𝓝 (cdf Q.toMeasure x)) := by
  let P (n : ℕ) := normalizedJumpMeasure ν γ n
  let μ := Q.toMeasure
  let (n : ℕ) : IsProbabilityMeasure (P n) := normalizedJumpMeasure_isProbabilityMeasure hreg γ n
  have hlim (y : ℝ) : Tendsto (fun n => (P n).real (Iio y)) atTop (𝓝 (μ.real (Iio y))) := by
    have hc (μ : Measure ℝ) [IsProbabilityMeasure μ] :
        μ.real (Iio y) = 1 - μ.real (Ici y) := by
      rw [← compl_Ici, measureReal_compl measurableSet_Ici]
      simp [measureReal_def]
    simpa only [hc] using
      tendsto_const_nhds (x := (1 : ℝ)) |>.sub
        (tendsto_normalizedJumpMeasure_real_Ici ν hγ hreg Q hQtail y)
  have hnull : ∀ᵐ y ∂μ, y ≠ x := ae_iff.mpr (by simpa using hQAtom x)
  have hQ : μ.real (Iio x) = cdf μ x := by
    rw [cdf_eq_real, measureReal_def, measureReal_def]
    congr 1
    apply measure_congr
    apply hnull.mono
    intro y hy
    have hne : y ≠ x := hy
    simp only [mem_Iio, mem_Iic]
    exact propext (lt_iff_le_and_ne.trans (and_iff_left hne))
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · rw [← hQ] at ha
    filter_upwards [(hlim x).eventually_const_lt ha] with n hn
    exact hn.trans_le (by rw [cdf_eq_real]; exact measureReal_mono Iio_subset_Iic_self)
  · have hright : Tendsto (cdf μ) (𝓝[>] x) (𝓝 (cdf μ x)) :=
      ((cdf μ).right_continuous x).mono Ioi_subset_Ici_self
    obtain ⟨y, hy, hxy⟩ := ((hright.eventually (Iio_mem_nhds hb)).and
      self_mem_nhdsWithin).exists
    have hby : μ.real (Iio y) < b := (measureReal_mono Iio_subset_Iic_self).trans_lt
      (by rwa [← cdf_eq_real])
    filter_upwards [(hlim y).eventually_lt_const hby] with n hn
    exact lt_of_le_of_lt (by rw [cdf_eq_real]; exact measureReal_mono (Iic_subset_Iio.mpr hxy)) hn

/-- Couple the real tail jumps so their rescalings converge almost surely to a Pareto jump. -/
theorem exists_realTailJump_coupling {ν : ProbabilityMeasure ℝ} {β γ : ℝ}
    (hν : NegativeDriftTail ν γ β) :
    ∃ X : ℕ → ℝ → ℝ, ∃ J : ℝ → ℝ,
      (∀ n, Measurable (X n)) ∧ Measurable J ∧
      (∀ n : ℕ, 0 < n → unitProbability.map (X n) = (ν : Measure ℝ)[| Ici (γ * (n : ℝ))]) ∧
      unitProbability.map J = (paretoJumpLaw (zero_lt_one.trans hν.beta_gt_one) hν.drift_pos :
        Measure ℝ) ∧
      ∀ᵐ u ∂unitProbability, γ < J u ∧
        Tendsto (fun n : ℕ => X n u / (n : ℝ)) atTop (𝓝 (J u)) := by
  let hβ := zero_lt_one.trans hν.beta_gt_one
  let Q := paretoJumpLaw hβ hν.drift_pos
  have htail (y : ℝ) (hy : γ ≤ y) : Q.toMeasure.real (Ici y) = (γ / y) ^ β :=
    paretoJumpLaw_real_Ici hβ hν.drift_pos hy
  have hatom (y : ℝ) : Q.toMeasure {y} = 0 := by
    change paretoMeasure γ β {y} = 0
    rw [paretoMeasure, withDensity_apply _ (measurableSet_singleton y)]
    simp
  let (n : ℕ) := normalizedJumpMeasure_isProbabilityMeasure hν.right_tail γ n
  obtain ⟨Y, J, hY, hJ, hJlaw, hconv⟩ :=
    exists_measurable_real_coupling (normalizedJumpMeasure ν γ) Q.toMeasure
      (D := univ) dense_univ (fun x _ =>
        tendsto_normalizedJumpMeasure_cdf ν hν.drift_pos hν.right_tail Q htail hatom x)
  let f (n : ℕ) (y : ℝ) := y * (n : ℝ)
  let g (n : ℕ) (x : ℝ) := x / (n : ℝ)
  have hf (n : ℕ) : Measurable (f n) := by dsimp [f]; fun_prop
  have hg (n : ℕ) : Measurable (g n) := by dsimp [g]; fun_prop
  let X (n : ℕ) := f n ∘ Y n
  have hfg {n : ℕ} (hn : 0 < n) : f n ∘ g n = id := by
    funext x
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')
  refine ⟨X, J, fun n => (hf n).comp (hY n).1, hJ, ?_, hJlaw, ?_⟩
  · intro n hn
    change unitProbability.map (f n ∘ Y n) = _
    rw [← Measure.map_map (hf n) (hY n).1, (hY n).2, normalizedJumpMeasure,
      Measure.map_map (hf n) (hg n), hfg hn, Measure.map_id]
  · have hJae : ∀ᵐ u ∂unitProbability, J u ∈ Ici γ := by
      rw [← ae_map_iff hJ.aemeasurable (p := fun y => y ∈ Ici γ) measurableSet_Ici, hJlaw]
      apply ae_iff.mpr
      have hp : Q.toMeasure (Ici γ) = 1 := by
        apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top).mp
        rw [← measureReal_def, htail γ le_rfl, div_self hν.drift_pos.ne', Real.one_rpow,
          ENNReal.toReal_one]
      change Q.toMeasure (Ici γ)ᶜ = 0
      rw [measure_compl measurableSet_Ici (measure_ne_top _ _), hp, measure_univ, tsub_self]
    have hJne : ∀ᵐ u ∂unitProbability, J u ∈ ({γ}ᶜ : Set ℝ) := by
      rw [← ae_map_iff hJ.aemeasurable (p := fun y => y ∈ ({γ}ᶜ : Set ℝ))
        (measurableSet_singleton γ).compl, hJlaw]
      apply ae_iff.mpr
      change Q.toMeasure (({γ} : Set ℝ)ᶜ)ᶜ = 0
      simpa only [compl_compl] using hatom γ
    filter_upwards [hJae, hJne, hconv] with u hu hne hlim
    refine ⟨lt_of_le_of_ne (mem_Ici.mp hu) (Ne.symm (show J u ≠ γ from hne)), hlim.congr' ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hn.ne')).symm

end PlanarMapBoundaryLooptrees.RealWalk
