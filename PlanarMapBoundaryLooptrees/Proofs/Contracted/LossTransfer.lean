module

public import PlanarMapBoundaryLooptrees.Proofs.Contracted.SpinalLoss
public import PlanarMapBoundaryLooptrees.Proofs.Contracted.Scaling
import PlanarMapBoundaryLooptrees.Proofs.Spine.HeightTrunkLaw
import PlanarMapBoundaryLooptrees.Proofs.Common.Norming
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Transfer of spinal loss concentration to the whole tree -/

@[expose] public section

open BGW BGW.PlaneTree BGW.Spine BGW.StableTrees BGW.LocallyFinite BGW.Looptrees
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace PlanarMapBoundaryLooptrees.Contracted

open PlanarMapBoundaryLooptrees.Spine Common

attribute [local instance] _root_.planeTreeMeasurableSpace
local instance : MeasurableSpace (List SpineStep) := ⊤
local instance : MeasurableSingletonClass (List SpineStep) := ⟨fun _ => trivial⟩

private noncomputable def trunkLossError (μ : PMF ℕ) (s : List SpineStep) : ℝ :=
  |((s.map lossStep).sum : ℝ) - (1 - evenMass μ / 2) * s.length|

private theorem trunkLossError_ofFn (μ : PMF ℕ) {h : ℕ} (s : Fin h → SpineStep) :
    trunkLossError μ (List.ofFn s) =
      |(∑ i : Fin h, (lossStep (s i) : ℝ)) - (1 - evenMass μ / 2) * h| := by
  simp [trunkLossError, List.map_ofFn, List.sum_ofFn, Nat.cast_sum]

private theorem uniformRank_apply_singleton {i n : ℕ} (hi : i < n) :
    uniformOn (Iio n) {i} = (n : ℝ≥0∞)⁻¹ := by
  rw [uniformOn, cond_apply measurableSet_Iio,
    show Iio n ∩ {i} = ({i} : Set ℕ) from Set.inter_eq_right.mpr
      (Set.singleton_subset_iff.mpr hi), Measure.count_singleton,
    show (Iio n : Set ℕ) = (Finset.range n : Set ℕ) by ext; simp,
    Measure.count_apply_finset, Finset.card_range, mul_one]

private theorem exists_bad_mark_le (μ : PMF ℕ) {n : ℕ} (hn : Admissible μ n)
    (A : Set (PlaneTree × ℕ)) (E : Set PlaneTree)
    (hE : ∀ τ ∈ E, τ.size = n → ∃ i < n, (τ, i) ∈ A) :
    (exactPlaneTreeLaw μ n : Measure PlaneTree).real E ≤
      (n : ℝ) * (uniformMarkedTreeLaw μ n).real A := by
  let P : Measure PlaneTree := exactPlaneTreeLaw μ n
  have hnR : (n : ℝ) > 0 := by exact_mod_cast admissible_pos hn
  have h : (n : ℝ≥0∞)⁻¹ * P E ≤ uniformMarkedTreeLaw μ n A := by
    rw [uniformMarkedTreeLaw, Measure.prod_apply (Set.to_countable _).measurableSet,
      ← lintegral_indicator_const (Set.to_countable E).measurableSet]
    apply lintegral_mono_ae
    filter_upwards [ae_exactPlaneTreeLaw_size hn] with τ hτ
    by_cases hmem : τ ∈ E
    · obtain ⟨i, hi, hAi⟩ := hE τ hmem hτ
      rw [indicator_of_mem hmem, ← uniformRank_apply_singleton hi]
      exact measure_mono (Set.singleton_subset_iff.mpr hAi)
    · rw [indicator_of_notMem hmem]
      exact bot_le
  let := isProbabilityMeasure_uniformMarkedTreeLaw μ (admissible_pos hn)
  have ht := ENNReal.toReal_mono (measure_ne_top (uniformMarkedTreeLaw μ n) A) h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← measureReal_def] at ht
  change P.real E ≤ _
  rw [mul_comm (n : ℝ), ← div_le_iff₀ hnR, div_eq_inv_mul]
  exact ht

private theorem marked_loss_tail_le (μ : PMF ℕ) (hc : IsCritical μ)
    {n : ℕ} (hn : Admissible μ n) (h : ℕ) (t : ℝ) :
    (uniformMarkedTreeLaw μ n).real
      (markAtHeight h ∩ {q | t < trunkLossError μ (markedTrunkSteps q)}) ≤
      (criticalTrunkStarLaw μ hc h).real {s | t < trunkLossError μ (List.ofFn s)} /
      ((n : ℝ) * (bienaymeLaw μ.toMeasure).real (sizeEvent n)) := by
  let D : Set (List SpineStep) := {s | t < trunkLossError μ s}
  let T : Set (Fin h → SpineStep) := List.ofFn ⁻¹' D
  let p := bienaymeLaw μ.toMeasure (sizeEvent n)
  let d := ((n : ℝ≥0∞) * p)⁻¹
  have hd : d ≠ ⊤ := by
    apply ENNReal.inv_ne_top.mpr
    exact mul_ne_zero (by exact_mod_cast (admissible_pos hn).ne') hn
  have hlhs : (∫⁻ q, (markAtHeight h).indicator
      (fun q => D.indicator (fun _ => (1 : ℝ≥0∞)) (markedTrunkSteps q)) q
      ∂uniformMarkedTreeLaw μ n) =
      uniformMarkedTreeLaw μ n (markAtHeight h ∩ {q | t < trunkLossError μ (markedTrunkSteps q)}) := by
    rw [← lintegral_indicator_one (Set.to_countable _).measurableSet]
    apply lintegral_congr
    intro q
    change _ = (markAtHeight h ∩ {q | markedTrunkSteps q ∈ D}).indicator _ q
    by_cases ha : q ∈ markAtHeight h <;> by_cases hb : markedTrunkSteps q ∈ D <;>
      simp [indicator, ha, hb]
  have hle : uniformMarkedTreeLaw μ n (markAtHeight h ∩
        {q | t < trunkLossError μ (markedTrunkSteps q)}) ≤
      d * criticalTrunkStarLaw μ hc h T := by
    rw [← hlhs, lintegral_markedTrunkSteps hc hn,
      ← lintegral_indicator_const (Set.to_countable T).measurableSet]
    apply lintegral_mono
    intro s
    change D.indicator _ (List.ofFn s) * trunkForestDensity μ n h (trunkLeaves (List.ofFn s)) ≤
      T.indicator _ s
    by_cases hs : List.ofFn s ∈ D
    · have hTs : s ∈ T := hs
      rw [indicator_of_mem hs, indicator_of_mem hTs, one_mul, trunkForestDensity, div_eq_mul_inv]
      exact mul_le_of_le_one_left bot_le (Scalar.forestWeight_le_one _ _ _)
    · have hTs : s ∉ T := hs
      rw [indicator_of_notMem hs, indicator_of_notMem hTs, zero_mul]
  let := isProbabilityMeasure_criticalTrunkStarLaw μ hc h
  have hReal := ENNReal.toReal_mono (ENNReal.mul_ne_top hd (measure_ne_top _ _)) hle
  change _ ≤ (criticalTrunkStarLaw μ hc h).real T / _
  simpa only [d, p, measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, div_eq_mul_inv, mul_comm] using hReal

/-- Uniform loss bound below a height cutoff. The size conditioning costs the
inverse probability of the size and the height union costs at most K + 1. -/
theorem loss_tail_at_bounded_height (μ : PMF ℕ) (hc : IsCritical μ) {n : ℕ}
    (hn : Admissible μ n) {K : ℕ} {t H : ℝ} (ht : 0 < t)
    (hK : (K : ℝ) ≤ H) :
    (exactPlaneTreeLaw μ n : Measure PlaneTree).real
      {τ | ∃ i : Fin τ.size, τ.height i ≤ K ∧
        t < |(lossHeight τ (τ.dfsEquiv i).1 : ℝ) - (1 - evenMass μ / 2) * τ.height i|} ≤
      (K + 1 : ℝ) * (2 * Real.exp (-2 * t ^ 2 / H)) /
        (bienaymeLaw μ.toMeasure).real (sizeEvent n) := by
  let A (h : Fin (K + 1)) := markAtHeight h ∩
    {q | t < trunkLossError μ (markedTrunkSteps q)}
  let E : Set PlaneTree := {τ | ∃ i : Fin τ.size, τ.height i ≤ K ∧
    t < |(lossHeight τ (τ.dfsEquiv i).1 : ℝ) - (1 - evenMass μ / 2) * τ.height i|}
  let p := (bienaymeLaw μ.toMeasure).real (sizeEvent n)
  have hp : 0 < p :=
    ENNReal.toReal_pos (show bienaymeLaw μ.toMeasure (sizeEvent n) ≠ 0 from hn) (measure_ne_top _ _)
  have hnR : (n : ℝ) > 0 := by exact_mod_cast admissible_pos hn
  let := isProbabilityMeasure_uniformMarkedTreeLaw μ (admissible_pos hn)
  have hstar (h : Fin (K + 1)) :
      (criticalTrunkStarLaw μ hc h).real {s | t < trunkLossError μ (List.ofFn s)} ≤
        2 * Real.exp (-2 * t ^ 2 / H) := by
    by_cases hz : (h : ℕ) = 0
    · have he : {s : Fin (h : ℕ) → SpineStep | t < trunkLossError μ (List.ofFn s)} = ∅ := by
        ext s
        simp [hz, trunkLossError, ht.le]
      rw [he, measureReal_empty]
      positivity
    · simp only [trunkLossError_ofFn]
      refine (criticalTrunkStarLaw_loss_deviation_le μ hc h ht.le).trans ?_
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
      have hh : (0 : ℝ) < h.val := by exact_mod_cast Nat.pos_of_ne_zero hz
      have hhH : (h.val : ℝ) ≤ H := (by exact_mod_cast Nat.le_of_lt_succ h.isLt :
        (h.val : ℝ) ≤ K).trans hK
      simp only [neg_mul, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (by positivity) hh hhH
  calc
    _ ≤ (n : ℝ) * (uniformMarkedTreeLaw μ n).real (⋃ h, A h) := by
      apply exists_bad_mark_le μ hn _ E
      intro τ hτ hsize
      obtain ⟨i, hi, hbad⟩ := hτ
      have hlen := height_eq_length_trunkSteps τ i
      refine ⟨i, hsize ▸ i.isLt, Set.mem_iUnion.mpr ⟨⟨τ.height i, by omega⟩, ?_⟩⟩
      change ((τ, (i : ℕ)) ∈ markAtHeight (τ.height i)) ∧ _
      simp only [markAtHeight, Set.mem_ofPred_eq, markedTrunkSteps, dite_eq_left i.isLt, ← hlen,
        true_and, trunkLossError, lossHeight] at *
      exact hbad
    _ ≤ (n : ℝ) * ∑ h : Fin (K + 1), (uniformMarkedTreeLaw μ n).real (A h) :=
      mul_le_mul_of_nonneg_left (measureReal_iUnion_fintype_le _) hnR.le
    _ ≤ (n : ℝ) * ∑ _h : Fin (K + 1), (2 * Real.exp (-2 * t ^ 2 / H)) / ((n : ℝ) * p) := by
      apply mul_le_mul_of_nonneg_left _ hnR.le
      apply Finset.sum_le_sum
      intro h _
      exact (marked_loss_tail_le μ hc hn h t).trans
        (div_le_div_of_nonneg_right (hstar h) (mul_nonneg hnR.le hp.le))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one, p]
      field_simp [hnR.ne']

private theorem tendsto_bounded_loss {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hv : 0 < offspringVariance μ ∧ offspringVariance μ < ⊤)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, Admissible μ (q k))
    {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M) :
    Tendsto (fun k => (exactPlaneTreeLaw μ (q k) : Measure PlaneTree).real
      {τ | ∃ i : Fin τ.size, (τ.height i : ℝ) ≤ M * Real.sqrt (q k) ∧
        ε * Real.sqrt (q k) <
          |(lossHeight τ (τ.dfsEquiv i).1 : ℝ) - (1 - evenMass μ / 2) * τ.height i|})
      atTop (𝓝 0) := by
  obtain ⟨c, _, hc0, _, hprob⟩ := Scalar.tree_size_asymp (stableDomain_finiteNorming hc hne hv.2)
  let γ := 2 * ε ^ 2 / M
  have hγ : 0 < γ := by dsimp [γ]; positivity
  let C := (M + 1) * 2 * normingFactor μ / c
  have hxTop : Tendsto (fun k => Real.sqrt (q k)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hqtop)
  have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 γ hγ).comp hxTop).const_mul C
  simp only [Function.comp_apply, mul_zero] at ht
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _ ht
  filter_upwards [hxTop.eventually_ge_atTop 1] with k hk
  let x := Real.sqrt (q k)
  let H := M * x
  let K := ⌊H⌋₊
  let p := (bienaymeLaw μ.toMeasure).real (sizeEvent (q k))
  have hx : 0 < x := by linarith
  have hH : 0 ≤ H := mul_nonneg hM.le hx.le
  have hK : (K : ℝ) ≤ H := Nat.floor_le hH
  have hE : {τ : PlaneTree | ∃ i : Fin τ.size, (τ.height i : ℝ) ≤ H ∧
      ε * x < |(lossHeight τ (τ.dfsEquiv i).1 : ℝ) - (1 - evenMass μ / 2) * τ.height i|} =
      {τ : PlaneTree | ∃ i : Fin τ.size, τ.height i ≤ K ∧
      ε * x < |(lossHeight τ (τ.dfsEquiv i).1 : ℝ) - (1 - evenMass μ / 2) * τ.height i|} := by
    ext τ
    simp only [Set.mem_ofPred_eq, K, Nat.le_floor_iff hH]
  have hC : (K + 1 : ℝ) ≤ (M + 1) * x := by
    change 1 ≤ x at hk
    dsimp [H] at hK
    linarith
  have hpx : c / ((q k : ℝ) * finiteNorming μ (q k)) ≤ p :=
    (hprob _ (admissible_pos (hq k)) (hq k)).1
  have hnn : (q k : ℝ) = x ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
  have hfac := normingFactor_pos hv
  have hpx' : c / (normingFactor μ * x ^ 3) ≤ p := by
    have he : (q k : ℝ) * finiteNorming μ (q k) = normingFactor μ * x ^ 3 := by
      change (q k : ℝ) * (normingFactor μ * x) = _
      rw [hnn]
      ring
    rwa [he] at hpx
  have hnum : -2 * (ε * x) ^ 2 / H = -γ * x := by
    dsimp [H, γ]
    field_simp [hM.ne', hx.ne']
  change _ ≤ C * (x ^ (4 : ℝ) * Real.exp (-γ * x))
  rw [Real.rpow_ofNat x 4]
  rw [hE]
  refine (loss_tail_at_bounded_height μ hc (hq k) (mul_pos hε hx) hK).trans ?_
  rw [hnum]
  change ((K : ℝ) + 1) * (2 * Real.exp (-γ * x)) / p ≤ _
  calc
    _ ≤ ((M + 1) * x) * (2 * Real.exp (-γ * x)) /
        (c / (normingFactor μ * x ^ 3)) := by
      have hp0 : 0 < p := (show 0 < c / (normingFactor μ * x ^ 3) by positivity).trans_le hpx'
      exact (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC (by positivity)) hp0.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hpx')
    _ = _ := by
      dsimp [C]
      field_simp [hc0.ne', hfac.ne', hx.ne']

/-- Uniform loss fluctuations on an admissible finite-variance conditioned tree
are negligible at the square-root size scale. -/
theorem tendsto_uniform_loss_error {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hv : 0 < offspringVariance μ ∧ offspringVariance μ < ⊤)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, Admissible μ (q k))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (exactPlaneTreeLaw μ (q k) : Measure PlaneTree).real
      {τ | ∃ i : Fin τ.size, ε * Real.sqrt (q k) <
        |(lossHeight τ (τ.dfsEquiv i).1 : ℝ) - (1 - evenMass μ / 2) * τ.height i|})
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ρ hρ
  obtain ⟨L, hL, htight⟩ := exactTree_normalized_height_tight
    (stableDomain_finiteNorming hc hne hv.2) hqtop hq (ρ / 2) (half_pos hρ)
  let M := L / normingFactor μ
  have hfac := normingFactor_pos hv
  have hM : 0 < M := div_pos hL hfac
  have hsmall := tendsto_bounded_loss hc hne hv hqtop hq hε hM
  filter_upwards [htight, hsmall.eventually_lt_const (half_pos hρ)] with k htk hsk
  let x := Real.sqrt (q k)
  have hn : (0 : ℝ) < q k := by exact_mod_cast admissible_pos (hq k)
  have hx : 0 < x := Real.sqrt_pos.mpr hn
  let E : Set PlaneTree := {τ | M * x < (τ.treeHeight : ℝ)}
  have hlarge : (exactPlaneTreeLaw μ (q k) : Measure PlaneTree).real E < ρ / 2 := by
    change ((DiscreteForest.exactTreeLaw μ (q k) : Measure LocallyFinite.Tree).map finiteTreeOrLeaf).real E < _
    rw [map_measureReal_apply measurable_finiteTreeOrLeaf (Set.to_countable E).measurableSet]
    have he : finiteTreeOrLeaf ⁻¹' E = {τ : LocallyFinite.Tree |
        L < finiteNorming μ (q k) * ((finiteTreeOrLeaf τ).treeHeight : ℝ) / (q k : ℝ)} := by
      ext τ
      change L / normingFactor μ * x < (finiteTreeOrLeaf τ).treeHeight ↔ _
      change _ ↔ L < (normingFactor μ * x) * (finiteTreeOrLeaf τ).treeHeight / (q k : ℝ)
      rw [lt_div_iff₀ hn, div_mul_eq_mul_div, div_lt_iff₀ hfac]
      have hnx : (q k : ℝ) = x ^ 2 := (Real.sq_sqrt hn.le).symm
      rw [hnx]
      constructor <;> intro H <;> nlinarith [mul_lt_mul_of_pos_right H hx,
        mul_lt_mul_of_pos_left hx hfac]
    rw [he]
    exact htk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  let E' : Set PlaneTree := {τ | ∃ i : Fin τ.size, (τ.height i : ℝ) ≤ M * x ∧
    ε * x < |(lossHeight τ (τ.dfsEquiv i).1 : ℝ) - (1 - evenMass μ / 2) * τ.height i|}
  refine lt_of_le_of_lt (measureReal_mono (s₂ := E ∪ E') ?_) ?_
  · rintro τ ⟨i, hi⟩
    by_cases hcut : (τ.height i : ℝ) ≤ M * x
    · exact Or.inr ⟨i, hcut, hi⟩
    · have hheight : (τ.height i : ℝ) ≤ τ.treeHeight := by
        exact_mod_cast (Finset.le_sup (f := τ.height) (Finset.mem_univ i))
      exact Or.inl ((lt_of_not_ge hcut).trans_le hheight)
  · exact (measureReal_union_le _ _).trans_lt (by linarith)

end PlanarMapBoundaryLooptrees.Contracted
