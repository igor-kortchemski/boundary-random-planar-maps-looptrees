module

public import PlanarMapBoundaryLooptrees.Proofs.Contracted.Height
public import PlanarMapBoundaryLooptrees.Proofs.Spine.Prefix
import BGW.StableTrees.Scalar.FiniteVariance
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! # Mean and concentration of the lost spinal length -/

@[expose] public section

open BGW BGW.Looptrees BGW.StableTrees BGW.Spine MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PlanarMapBoundaryLooptrees.Contracted

open PlanarMapBoundaryLooptrees.Spine

private def stepEquiv : SpineStep ≃ Σ k : ℕ, Fin k where
  toFun p := ⟨p.1.1, ⟨p.1.2 - 1, by omega⟩⟩
  invFun p := ⟨(p.1, p.2.1 + 1), by omega⟩
  left_inv p := Subtype.ext (Prod.ext rfl (Nat.sub_add_cancel p.2.1))
  right_inv := by
    rintro ⟨k, j⟩
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.add_sub_cancel j.1 1)))

private def degreeLoss (k : ℕ) : ℕ :=
  ∑ j : Fin k, if 2 * (j.1 + 1) > k then 1 else 0

private theorem degreeLoss_eq (k : ℕ) :
    degreeLoss k = (k + 1) / 2 := by
  induction k using Nat.twoStepInduction with
  | zero => simp [degreeLoss]
  | one => simp [degreeLoss]
  | more k ih _ =>
    unfold degreeLoss
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last]
    have hfirst : ¬ k + 2 < 2 := by omega
    have hlast : k + 2 < 2 * (k + 1 + 1) := by omega
    have hmid : (∑ j : Fin k, if k + 2 < 2 * (j.1 + 1 + 1) then 1 else 0) = degreeLoss k := by
      unfold degreeLoss
      apply Finset.sum_congr rfl
      intro j _
      have hiff : k + 2 < 2 * (j.1 + 1 + 1) ↔ k < 2 * (j.1 + 1) := by omega
      simp only [hiff]
    simp only [Nat.mul_one, ite_eq_right hfirst, ite_eq_left hlast,
      hmid, ih, zero_add]
    omega

private theorem loss_mem_Icc (st : SpineStep) : (lossStep st : ℝ) ∈ Icc 0 1 := by
  unfold lossStep
  split <;> simp

/-- Under the critical spinal law, the probability of losing one unit is
one minus half the mass of even offspring counts, including degree zero. -/
theorem integral_lossStep (μ : PMF ℕ) (hc : IsCritical μ) :
    ∫ st, (lossStep st : ℝ) ∂(criticalSpineStepLaw μ hc).toMeasure = 1 - evenMass μ / 2 := by
  classical
  let ν := criticalSpineStepLaw μ hc
  have hatom (st : SpineStep) : ν st = μ st.1.1 := by
    simp [ν, criticalSpineStepLaw, spineStepLaw_apply,
      (isCritical_iff_offspringMean_eq_one μ).mp hc, PMF.toMeasure_apply_singleton]
  let g (st : SpineStep) : ℝ := (ν st).toReal * lossStep st
  have hint : Integrable (fun st => (lossStep st : ℝ)) ν.toMeasure :=
    Integrable.of_mem_Icc 0 1 (measurable_of_countable _).aemeasurable
      (ae_of_all _ loss_mem_Icc)
  have hg : Summable g := by
    apply Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun st => mul_le_of_le_one_right ENNReal.toReal_nonneg (loss_mem_Icc st).2)
    apply ENNReal.summable_toReal
    rw [PMF.tsum_coe]
    exact ENNReal.one_ne_top
  let O : Set ℕ := {k | ¬ Even k}
  let F (k : ℕ) : ℝ := (1 / 2 : ℝ) * k + O.indicator (fun _ => (1 / 2 : ℝ)) k
  have hF (k : ℕ) : (degreeLoss k : ℝ) = F k := by
    rw [degreeLoss_eq]
    by_cases h : Even k
    · obtain ⟨m, hm⟩ := h
      rw [show (k + 1) / 2 = m by omega, hm]
      have h' : m + m ∉ O := by exact fun h => h ⟨m, rfl⟩
      dsimp only [F]
      rw [indicator_of_notMem h']
      push_cast
      ring
    · let m := k / 2
      have hm : k = m + m + 1 := by
        have hmod : k % 2 ≠ 0 := by simpa [Nat.even_iff] using h
        dsimp [m]
        omega
      dsimp only [F]
      rw [indicator_of_mem (show k ∈ O from h), show (k + 1) / 2 = m + 1 by omega, hm]
      push_cast
      ring
  calc
    _ = ∑' st, g st := by
      rw [PMF.integral_eq_tsum ν _ hint]
      rfl
    _ = ∑' kj : Σ k : ℕ, Fin k, g (stepEquiv.symm kj) := (stepEquiv.symm.tsum_eq g).symm
    _ = ∑' k : ℕ, ∑' j : Fin k, g (stepEquiv.symm ⟨k, j⟩) :=
      (stepEquiv.symm.summable_iff.mpr hg).tsum_sigma
    _ = ∑' k : ℕ, (μ k).toReal * F k := by
      apply tsum_congr
      intro k
      simp only [tsum_fintype, g, hatom, show ∀ j : Fin k,
        (stepEquiv.symm ⟨k, j⟩ : SpineStep).1.1 = k from fun _ => rfl, ← Finset.mul_sum]
      congr 1
      rw [← hF, degreeLoss, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro j _
      rfl
    _ = ∫ k, F k ∂μ.toMeasure := by
      have hi := (Attraction.integrable_offspring hc).const_mul (1 / 2 : ℝ)
      have hi' := (integrable_const (1 / 2 : ℝ) (μ := μ.toMeasure)).indicator
        ((Set.to_countable O).measurableSet)
      rw [PMF.integral_eq_tsum μ F (hi.add hi')]
      rfl
    _ = _ := by
      have hi := (Attraction.integrable_offspring hc).const_mul (1 / 2 : ℝ)
      have hm := (Set.to_countable O).measurableSet
      have hi' := (integrable_const (1 / 2 : ℝ) (μ := μ.toMeasure)).indicator hm
      unfold F
      rw [integral_add hi hi', integral_const_mul, Scalar.offspring_integral_eq_one hc,
        integral_indicator_const _ hm, smul_eq_mul]
      have hO : O = {k | Even k}ᶜ := rfl
      rw [hO, probReal_compl_eq_one_sub (Set.to_countable {k : ℕ | Even k}).measurableSet]
      unfold evenMass
      ring


/-- The probability of a loss deviation on an independent critical spine has a
two-sided Hoeffding bound. -/
theorem criticalTrunkStarLaw_loss_deviation_le (μ : PMF ℕ) (hc : IsCritical μ)
    (h : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (criticalTrunkStarLaw μ hc h).real
      {s | t < |(∑ i : Fin h, (lossStep (s i) : ℝ)) - (1 - evenMass μ / 2) * h|} ≤
      2 * Real.exp (-2 * t ^ 2 / h) := by
  let ν := (criticalSpineStepLaw μ hc).toMeasure
  let P := Measure.pi (fun _ : Fin h => ν)
  have heq : criticalTrunkStarLaw μ hc h = P := by
    rw [← map_spinePrefix_eq_criticalTrunkStarLaw, infiniteSpineLaw_eq_infinitePi,
      Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]
  rw [heq]
  let m := 1 - evenMass μ / 2
  let X (s : SpineStep) : ℝ := (lossStep s : ℝ) - m
  have hm (i : Fin h) : (∫ s : Fin h → SpineStep, (lossStep (s i) : ℝ) ∂P) = m := by
    have hi : MeasurePreserving (fun s : Fin h → SpineStep => s i) P ν :=
      measurePreserving_eval (fun _ : Fin h => ν) i
    calc
      _ = ∫ s : SpineStep, (lossStep s : ℝ) ∂(P.map fun x : Fin h → SpineStep => x i) :=
        (integral_map hi.measurable.aemeasurable
          (measurable_of_countable (fun s : SpineStep => (lossStep s : ℝ))).aestronglyMeasurable).symm
      _ = m := hi.map_eq ▸ integral_lossStep μ hc
  let c : ℝ≥0 := (‖(1 : ℝ) - 0‖₊ / 2) ^ 2
  have hsub (i : Fin h) : HasSubgaussianMGF (fun s => X (s i)) c P := by
    have H := hasSubgaussianMGF_of_mem_Icc (μ := P) (X := fun s => (lossStep (s i) : ℝ))
      (measurable_of_countable _).aemeasurable (ae_of_all _ fun s => loss_mem_Icc (s i))
    rwa [hm i] at H
  have hplus := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    (μ := P) (c := fun _ => c) (s := Finset.univ)
    (iIndepFun_pi (X := fun _ : Fin h => X) fun _ => (measurable_of_countable _).aemeasurable)
    (fun i _ => hsub i) ht
  have hminus := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    (μ := P) (c := fun _ => c) (s := Finset.univ)
    (iIndepFun_pi (X := fun _ : Fin h => -X) fun _ => (measurable_of_countable _).aemeasurable)
    (fun i _ => (hsub i).neg) ht
  have hexp : Real.exp (-t ^ 2 / (2 * ∑ _i : Fin h, (c : ℝ))) =
      Real.exp (-2 * t ^ 2 / h) := by
    congr 1
    simp [c, nsmul_eq_mul]
    ring
  simp only [NNReal.coe_sum, hexp] at hplus hminus
  have hsubset :
      {s : Fin h → SpineStep | t < |(∑ i : Fin h, (lossStep (s i) : ℝ)) - m * h|} ⊆
        {s | t ≤ ∑ i : Fin h, X (s i)} ∪ {s | t ≤ ∑ i : Fin h, (-X) (s i)} := by
    intro s hs
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hs ⊢
    have hsum : (∑ i : Fin h, X (s i)) = (∑ i : Fin h, (lossStep (s i) : ℝ)) - m * h := by
      simp only [X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_comm (h : ℝ)]
    rw [← hsum, abs_eq_max_neg] at hs
    simp only [Pi.neg_apply, Finset.sum_neg_distrib]
    rcases lt_max_iff.mp hs with hh | hh
    · exact Or.inl hh.le
    · exact Or.inr hh.le
  refine (measureReal_mono hsubset).trans ((measureReal_union_le _ _).trans ?_)
  linarith

end PlanarMapBoundaryLooptrees.Contracted
