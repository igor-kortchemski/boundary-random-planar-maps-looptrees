module

public import PlanarMapBoundaryLooptrees.Proofs.RealWalk.JumpCoupling
public import PlanarMapBoundaryLooptrees.Proofs.RealWalk.SpliceLimits
public import PlanarMapBoundaryLooptrees.Proofs.RealWalk.TotalVariation
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# The joint compact-path and passage-time limit for real increments
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open BGW.Skorokhod BGW.Probability.RealWalk BGW.Probability.RandomWalk
open BGW.Probability.RealCoupling
open scoped ENNReal NNReal Topology

namespace PlanarMapBoundaryLooptrees.RealWalk

/-- The probability law of the joint observation under a fixed splice component. -/
@[expose] noncomputable def jointSpliceLaw {ν : ProbabilityMeasure ℝ} {β γ : ℝ}
    (hν : NegativeDriftTail ν γ β) (T : ℝ≥0) (n k : ℕ) : ProbabilityMeasure (D T ℝ × ℝ) :=
  ProbabilityMeasure.map (⟨spliceLaw ν k (γ * n), spliceLaw_isProbabilityMeasure hν.right_tail k (γ * n)⟩ :
    ProbabilityMeasure (ℕ → ℝ)) (jointRealObservation T n)

/-- The probability law of the joint observation under the complete comparison mixture. -/
@[expose] noncomputable def jointOneBigJumpLaw {ν : ProbabilityMeasure ℝ} {β γ : ℝ}
    (hν : NegativeDriftTail ν γ β) (T : ℝ≥0) (n : ℕ) : ProbabilityMeasure (D T ℝ × ℝ) :=
  ProbabilityMeasure.map (⟨oneBigJumpIncrements ν γ n, oneBigJumpIncrements_isProbabilityMeasure hν n⟩ :
    ProbabilityMeasure (ℕ → ℝ)) (jointRealObservation T n)

/-- Each splice component has the joint Pareto path and passage-time limit. -/
theorem tendsto_jointSpliceLaw {ν : ProbabilityMeasure ℝ} {β γ : ℝ}
    (hν : NegativeDriftTail ν γ β) (T : ℝ≥0) (hT : 1 < (T : ℝ)) (k : ℕ) :
    Tendsto (fun n => jointSpliceLaw hν T n k) atTop
      (𝓝 (jointShiftedParetoPathLaw T (zero_lt_one.trans hν.beta_gt_one) hν.drift_pos)) := by
  let Q := paretoJumpLaw (zero_lt_one.trans hν.beta_gt_one) hν.drift_pos
  let qlim := jointShiftedParetoPathLaw T (zero_lt_one.trans hν.beta_gt_one) hν.drift_pos
  obtain ⟨X, J, hX, hJ, hXlaw, hJlaw, hconv⟩ := exists_realTailJump_coupling hν
  let W := ℕ → ℝ
  let U : ProbabilityMeasure ℝ := ⟨unitProbability, inferInstance⟩
  let B := iidLaw ν
  let A : ProbabilityMeasure W := ⟨conditionedIncrements ν (k + 1),
    conditionedIncrements_isProbabilityMeasure hν.right_tail (k + 1)⟩
  let M := A.prod (U.prod B)
  let G (j : ℝ) := (shiftedParetoPath T γ j, j / γ)
  let H (n : ℕ) (q : W × ℝ × W) :=
    jointRealObservation T n (insertJump k q.1 (X n q.2.1) q.2.2)
  let L (q : W × ℝ × W) := G (J q.2.1)
  have hG : Measurable G := measurable_jointShiftedParetoPath T γ
  have hH (n : ℕ) : Measurable (H n) := (measurable_jointRealObservation T n).comp <|
    (measurable_insertJump k).comp (measurable_fst.prodMk
      (((hX n).comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd)))
  have hL : Measurable L := hG.comp (hJ.comp (measurable_fst.comp measurable_snd))
  have h1 : MeasurePreserving Prod.fst M.toMeasure A.toMeasure := measurePreserving_fst
  have h2 : MeasurePreserving (fun q : W × ℝ × W => q.2.1) M.toMeasure U.toMeasure :=
    (measurePreserving_fst (μ := U.toMeasure) (ν := B.toMeasure)).comp
      (measurePreserving_snd (μ := A.toMeasure))
  have h3 : MeasurePreserving (fun q : W × ℝ × W => q.2.2) M.toMeasure B.toMeasure :=
    (measurePreserving_snd (μ := U.toMeasure) (ν := B.toMeasure)).comp
      (measurePreserving_snd (μ := A.toMeasure))
  have hJconv : ∀ᵐ q ∂M.toMeasure, Tendsto (fun n => H n q) atTop (𝓝 (L q)) := by
    have hA : ∀ᵐ a ∂A.toMeasure, a ∈ survivesUntil (k + 1) :=
      ae_mem_survivesUntil_conditioned ν (k + 1)
    have hB : ∀ᵐ b ∂B.toMeasure,
        Tendsto (fun i : ℕ => partialSum b i / i) atTop (𝓝 (-γ)) := by
      simpa only [iidIncrements_eq, hν.mean, B] using ae_partialSum_div_tendsto ν hν.integrable
    filter_upwards [h1.quasiMeasurePreserving.ae hA, h2.quasiMeasurePreserving.ae hconv,
      h3.quasiMeasurePreserving.ae hB] with q qa qj qb
    exact (tendsto_restrict_shiftedRealWalk_splice hν.drift_pos T hT k q.1 q.2.2
      (fun n => X n q.2.1) qj.2 qb).prodMk_nhds
        (tendsto_scaledFirstNegativeTime_splice hν.drift_pos (hν.drift_pos.trans qj.1) k qa
          (fun n => X n q.2.1) qj.2 qb)
  have hlim : Tendsto (fun n => M.map (H n)) atTop (𝓝 (M.map L)) :=
    (tendstoInDistribution_of_ae_tendsto (fun n => (hH n).aemeasurable)
      hL.aemeasurable hJconv).tendsto
  have hLlaw : M.map L = qlim := by
    apply ProbabilityMeasure.toMeasure_injective
    change M.toMeasure.map L = (jointShiftedParetoPathLaw T
      (zero_lt_one.trans hν.beta_gt_one) hν.drift_pos).toMeasure
    rw [jointShiftedParetoPathLaw_toMeasure]
    change M.toMeasure.map (G ∘ J ∘ (fun q : W × ℝ × W => q.2.1)) = Q.toMeasure.map G
    rw [← Measure.map_map hG (hJ.comp h2.measurable),
      ← Measure.map_map hJ h2.measurable, h2.map_eq]
    exact congrArg (Measure.map G) hJlaw
  rw [hLlaw] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  apply ProbabilityMeasure.toMeasure_injective
  change M.toMeasure.map (H n) = (spliceLaw ν k (γ * n)).map (jointRealObservation T n)
  have hsplit : M.toMeasure.map (Prod.map id (Prod.map (X n) id)) =
      A.toMeasure.prod (((ν : Measure ℝ)[| Ici (γ * (n : ℝ))]).prod B.toMeasure) := by
    simp only [M, ProbabilityMeasure.toMeasure_prod]
    rw [← Measure.map_prod_map _ _ measurable_id ((hX n).prodMap measurable_id),
      ← Measure.map_prod_map _ _ (hX n) measurable_id]
    simp only [Measure.map_id]
    rw [show U.toMeasure.map (X n) = _ from hXlaw n hn]
  rw [spliceLaw]
  change M.toMeasure.map (H n) =
    ((A.toMeasure.prod (((ν : Measure ℝ)[| Ici (γ * (n : ℝ))]).prod B.toMeasure)).map
      (fun q => insertJump k q.1 q.2.1 q.2.2)).map (jointRealObservation T n)
  rw [← hsplit, Measure.map_map (measurable_insertJump k) (by fun_prop),
    Measure.map_map (measurable_jointRealObservation T n)
      ((measurable_insertJump k).comp (by fun_prop))]
  rfl

/-- The joint limit is preserved by mixing the fixed jump indices with the survival weights. -/
theorem tendsto_jointOneBigJumpLaw {ν : ProbabilityMeasure ℝ} {β γ : ℝ}
    (hν : NegativeDriftTail ν γ β) (T : ℝ≥0) (hT : 1 < (T : ℝ)) :
    Tendsto (jointOneBigJumpLaw hν T) atTop
      (𝓝 (jointShiftedParetoPathLaw T (zero_lt_one.trans hν.beta_gt_one) hν.drift_pos)) := by
  let Q := jointShiftedParetoPathLaw T (zero_lt_one.trans hν.beta_gt_one) hν.drift_pos
  let P (n k : ℕ) := jointSpliceLaw hν T n k
  let w (k : ℕ) := (jumpWeight ν k).toReal
  have hE := survivalSum_ne_top ν hν.integrable (hν.mean ▸ neg_lt_zero.mpr hν.drift_pos)
  have hE0 := ne_of_gt (zero_lt_one.trans_le (one_le_survivalSum ν))
  have hwt (k : ℕ) : jumpWeight ν k ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_ne_top (μ := (iidLaw ν : Measure (ℕ → ℝ))) _)
      (ENNReal.inv_ne_top.mpr hE0)
  have hw (k : ℕ) : 0 ≤ w k := ENNReal.toReal_nonneg
  have hsum : ∑' k, w k = 1 := by
    rw [← ENNReal.tsum_toReal_eq hwt, tsum_jumpWeight hE, ENNReal.toReal_one]
  have hs : Summable w := ENNReal.summable_toReal (tsum_jumpWeight hE ▸ ENNReal.one_ne_top)
  have hmixture (n : ℕ) : (jointOneBigJumpLaw hν T n).toMeasure =
      Measure.sum fun k => jumpWeight ν k • (P n k).toMeasure := by
    change (oneBigJumpIncrements ν γ n).map (jointRealObservation T n) = _
    rw [oneBigJumpIncrements_eq_sum, Measure.map_sum (measurable_jointRealObservation T n).aemeasurable]
    simp only [Measure.map_smul _ (measurable_jointRealObservation T n).aemeasurable]
    rfl
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro φ
  have ht := tendsto_tsum_of_dominated_convergence (hs.mul_right ‖φ‖)
    (f := fun n k => w k * ∫ y, φ y ∂(P n k).toMeasure)
    (g := fun k => w k * ∫ y, φ y ∂Q.toMeasure)
    (fun k => ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      (tendsto_jointSpliceLaw hν T hT k)) φ).const_mul (w k))
    (Eventually.of_forall fun n k => by
      rw [norm_mul, Real.norm_of_nonneg (hw k)]
      apply mul_le_mul_of_nonneg_left _ (hw k)
      simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
        norm_integral_le_of_norm_le_const (μ := (P n k).toMeasure)
          (Eventually.of_forall fun y => φ.norm_coe_le_norm y))
  rw [tsum_mul_right, hsum, one_mul] at ht
  apply ht.congr
  intro n
  have hInt := φ.integrable (jointOneBigJumpLaw hν T n).toMeasure
  rw [hmixture] at hInt ⊢
  rw [integral_sum_measure hInt]
  simp only [integral_smul_measure, smul_eq_mul, w]

end PlanarMapBoundaryLooptrees.RealWalk
