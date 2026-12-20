module

public import PlanarMapBoundaryLooptrees.Proofs.Maps.Scoop.CriticalCoefficients
public import PlanarMapBoundaryLooptrees.Proofs.Maps.Scoop.GeneratingFunctionMoments
public import PlanarMapBoundaryLooptrees.Proofs.Maps.Scoop.TailVariation
import BGW.Analysis.RegularVariation.Bridges
import all BGW.StableTrees.LeafConditioning.StableAnalysis.SizeTail
import Mathlib.Analysis.PSeries

/-! The integer law of total progeny and its generic critical tail. -/

@[expose] public section

noncomputable section

open BGW BGW.LocallyFinite BGW.Analysis.RegularVariation Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Classical

namespace PlanarMapBoundaryLooptrees.Maps.Scoop

variable {q : ℕ → ℝ≥0}

/-- The reduced total progeny law, regarded as a measure on the integers. -/
def progenyIntegerLaw (hq : IsAdmissible q) : Measure ℤ :=
  (reducedProgenyPMF hq).toMeasure.map fun n : ℕ => (n : ℤ)

/-- The integer total progeny law is a probability measure. -/
theorem progenyIntegerLaw_isProbabilityMeasure (hq : IsAdmissible q) :
    IsProbabilityMeasure (progenyIntegerLaw hq) := by
  rw [progenyIntegerLaw, Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable]
  infer_instance

private theorem tsum_odd_eq (f : ℕ → ℝ≥0∞) (hf : ∀ k : ℕ, f (2 * k) = 0) :
    (∑' n, f n) = ∑' k, f (2 * k + 1) := by
  rw [← (Nat.divModEquiv 2).symm.tsum_eq f, ENNReal.tsum_prod']
  apply tsum_congr fun k => ?_
  rw [tsum_fintype, Fin.sum_univ_two]
  change f (k * 2 + 0) + f (k * 2 + 1) = _
  rw [Nat.mul_comm k 2, add_zero, hf, zero_add]

private theorem natMeasure_apply (μ : PMF ℕ) (s : Set ℕ) :
    μ.toMeasure s = ∑' j, if j ∈ s then μ j else 0 := by
  classical
  simpa only [Set.indicator] using PMF.toMeasure_apply_eq_tsum μ s

/-- On the strict tail beyond a positive real threshold, the odd progeny masses
sum from the first eligible half-perimeter. -/
theorem progenyIntegerLaw_real_tail_eq (hq : IsAdmissible q) {x : ℝ} (hx : 1 ≤ x) :
    (progenyIntegerLaw hq).real {n : ℤ | x < (n : ℝ)} =
      ∑' k : ℕ, (reducedProgenyPMF hq (2 * (⌊(x - 1) / 2⌋₊ + 1 + k) + 1)).toReal := by
  classical
  let p := reducedProgenyPMF hq
  let N := ⌊(x - 1) / 2⌋₊ + 1
  rw [measureReal_def, progenyIntegerLaw, Measure.map_apply (measurable_of_countable _) (by
    exact MeasurableSet.of_discrete), natMeasure_apply]
  rw [tsum_odd_eq]
  · have htest (j : ℕ) : (j : ℕ) ∈ (fun n : ℕ => (n : ℤ)) ⁻¹' {n : ℤ | x < (n : ℝ)} ↔
        x < (j : ℝ) := by simp
    have hcut (j : ℕ) : x < ((2 * j + 1 : ℕ) : ℝ) ↔ N ≤ j := by
      have hh : 0 ≤ (x - 1) / 2 := by linarith
      rw [show N = ⌊(x - 1) / 2⌋₊ + 1 from rfl, Nat.succ_le_iff, Nat.floor_lt hh]
      push_cast
      constructor <;> intro h <;> linarith
    simp_rw [htest, hcut]
    have he : (∑' j, if N ≤ j then p (2 * j + 1) else 0) = ∑' k, p (2 * (N + k) + 1) := by
      let e : ℕ ≃ Set.Ici N :=
        { toFun := fun k => ⟨N + k, Nat.le_add_right _ _⟩
          invFun := fun k => k.1 - N
          left_inv := fun k => Nat.add_sub_cancel_left N k
          right_inv := fun k => Subtype.ext (Nat.add_sub_of_le k.2) }
      have he := e.tsum_eq (fun k => p (2 * k.1 + 1))
      have ht := tsum_subtype (Set.Ici N) (fun j => p (2 * j + 1))
      simp only [Set.indicator, Set.mem_Ici] at ht
      exact ht.symm.trans he.symm
    rw [he, ENNReal.tsum_toReal_eq (fun _ => p.apply_ne_top _)]
  · intro j
    simp [reducedProgenyPMF_apply, bienaymeLaw_reducedOffspring_sizeEvent_even hq (even_two_mul j)]

/-- Power sequences are regularly varying at positive powers. -/
theorem regularlyVaryingSeq_nat_rpow (β : ℝ) : RegularlyVaryingSeq β (fun n : ℕ => (n : ℝ) ^ β) := by
  intro c hc
  have h := (Real.continuousAt_rpow_const c β (Or.inl hc.ne')).tendsto.comp
    ((tendsto_nat_floor_mul_div_atTop (R := ℝ) hc.le).comp tendsto_natCast_atTop_atTop)
  refine h.congr ?_
  intro n
  exact Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _) β

/-- Generic critical map weights give a finite mean total progeny. -/
theorem genericCritical_progenyMean_ne_top (hq : IsGenericCritical q) :
    offspringMean (reducedProgenyPMF hq.1.1).toMeasure ≠ ∞ := by
  let p := reducedProgenyPMF hq.1.1
  rw [offspringMean_toMeasure, tsum_odd_eq _ (fun k => by
    simp [reducedProgenyPMF_apply, bienaymeLaw_reducedOffspring_sizeEvent_even hq.1.1 (even_two_mul k)])]
  let g (j : ℕ) := ((2 * j + 1 : ℕ) : ℝ≥0∞) * p (2 * j + 1)
  change (∑' j, g j) ≠ ∞
  have hg (j : ℕ) : g j ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (p.apply_ne_top _)
  rw [show (∑' j, g j) = ∑' j, ((g j).toNNReal : ℝ≥0∞) from
    tsum_congr fun j => (ENNReal.coe_toNNReal (hg j)).symm]
  apply ENNReal.tsum_coe_ne_top_iff_summable_coe.mpr
  simp only [ENNReal.coe_toNNReal_eq_toReal, g, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  obtain ⟨C, hC, hlim⟩ := genericCritical_progenyCoefficients hq
  have hsum : Summable (fun k : ℕ => (3 * (C + 1)) * (k : ℝ) ^ (-3 / 2 : ℝ)) :=
    ((Real.summable_nat_rpow.mpr (by norm_num)).mul_left (3 * (C + 1)))
  apply Summable.of_norm_bounded_eventually hsum
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hlim.eventually (gt_mem_nhds (lt_add_one C)), eventually_ge_atTop (1 : ℕ)]
    with k hk hk1
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk1' : 1 ≤ (k : ℝ) := by exact_mod_cast hk1
  have hle : (p (2 * k + 1)).toReal ≤ (C + 1) / (k : ℝ) ^ (5 / 2 : ℝ) := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact hk.le
  push_cast
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (3 * (k : ℝ)) * ((C + 1) / (k : ℝ) ^ (5 / 2 : ℝ)) :=
      mul_le_mul (by linarith only [hk1']) hle ENNReal.toReal_nonneg (by positivity)
    _ = _ := by
      rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add hk0, Real.rpow_one,
        show (-3 / 2 : ℝ) = -(3 / 2) by ring, Real.rpow_neg hk0.le]
      field_simp

/-- In the generic critical regime, the strict real tail of the integer progeny law
has a positive power-law asymptotic constant. -/
theorem genericCritical_progenyTail_asymptotic (hq : IsGenericCritical q) :
    ∃ C : ℝ, 0 < C ∧ Tendsto
      (fun x : ℝ => x ^ (3 / 2 : ℝ) *
        (progenyIntegerLaw hq.1.1).real {n : ℤ | x < (n : ℝ)}) atTop (𝓝 C) := by
  let p (k : ℕ) := (reducedProgenyPMF hq.1.1 (2 * k + 1)).toReal
  let a (k : ℕ) := (k : ℝ) ^ (3 / 2 : ℝ)
  let N (x : ℝ) := ⌊(x - 1) / 2⌋₊ + 1
  obtain ⟨C, hC, hlimit⟩ := genericCritical_progenyCoefficients hq
  have hpoint : Tendsto (fun k : ℕ => (k : ℝ) * a k * p k) atTop (𝓝 C) := by
    refine hlimit.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    have hr : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
    rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add hr, Real.rpow_one]
  have hp : Summable p := by
    let P := reducedProgenyPMF hq.1.1
    have hP : Summable (fun n => (P n).toReal) :=
      ENNReal.summable_toReal (f := P) (P.tsum_coe ▸ ENNReal.one_ne_top)
    apply hP.comp_injective (i := fun n : ℕ => 2 * n + 1)
    intro i j h
    change 2 * i + 1 = 2 * j + 1 at h
    omega
  have ht := BGW.StableTrees.LeafConditioning.StableAnalysis.SizeTail.weighted_tail_tendsto
    (by norm_num : (0 : ℝ) < 3 / 2) (regularlyVaryingSeq_nat_rpow (3 / 2))
    (fun m n h => Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h) (by norm_num))
    (fun k hk => Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < k by omega)) _) hp hpoint
  have hN0 : Tendsto (fun x : ℝ => (x - 1) / 2) atTop atTop :=
    (Tendsto.atTop_div_const (by norm_num) (tendsto_atTop_add_const_right _ (-1 : ℝ) tendsto_id))
  have hN : Tendsto N atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (tendsto_nat_floor_atTop.comp hN0)
  have hr : Tendsto (fun x : ℝ => (N x : ℝ) / x) atTop (𝓝 (1 / 2)) := by
    have h1 := (tendsto_nat_floor_div_atTop (R := ℝ)).comp hN0
    have hinv : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).div_const 2
    have h := (h1.mul h2).add hinv
    simp only [sub_zero, one_mul, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    dsimp only [Function.comp_def, N]
    push_cast
    field_simp
  have hratio : Tendsto (fun x : ℝ => x ^ (3 / 2 : ℝ) / a (N x)) atTop (𝓝 ((2 : ℝ) ^ (3 / 2 : ℝ))) := by
    have h := ((Real.continuousAt_rpow_const (1 / 2) (3 / 2)
      (Or.inl (by norm_num))).tendsto.comp hr).inv₀ (by positivity)
    rw [Real.div_rpow zero_le_one (by norm_num : (0 : ℝ) ≤ 2), Real.one_rpow, one_div, inv_inv] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    dsimp only [Function.comp_def, a]
    rw [Real.div_rpow (Nat.cast_nonneg _) (zero_le_one.trans hx), inv_div]
  refine ⟨(2 : ℝ) ^ (3 / 2 : ℝ) * (C * (1 / (3 / 2))), by positivity, ?_⟩
  refine (hratio.mul (ht.comp hN)).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  dsimp only [Function.comp_def]
  rw [progenyIntegerLaw_real_tail_eq hq.1.1 hx]
  change x ^ (3 / 2 : ℝ) / a (N x) * (a (N x) * ∑' k, p (N x + k)) =
    x ^ (3 / 2 : ℝ) * ∑' k, p (N x + k)
  rw [← mul_assoc, div_mul_cancel₀ _ (by dsimp [a, N]; positivity)]

/-- A monotone regular-variation scale for the odd progeny masses determines the tail index
and gives finite mean progeny when the tail index exceeds one. -/
theorem progeny_tail_of_coefficient_scale (hq : IsAdmissible q)
    {A : ℝ → ℝ} {β C : ℝ} (hβ : 1 < β) (hC : 0 < C) (hA : IsRegVaryAtTop A β)
    (hmono : Monotone A) (hn : ∀ x, 0 ≤ A x) (hpos : ∀ x > 0, 0 < A x)
    (hpoint : Tendsto (fun k : ℕ => (k : ℝ) * A k *
      (reducedProgenyPMF hq (2 * k + 1)).toReal) atTop (𝓝 C)) :
    offspringMean (reducedProgenyPMF hq).toMeasure ≠ ∞ ∧
      IsRegVaryAtTop (fun x : ℝ => (progenyIntegerLaw hq).real {n : ℤ | x < (n : ℝ)}) (-β) := by
  let P := reducedProgenyPMF hq
  let p (k : ℕ) := (P (2 * k + 1)).toReal
  let N (x : ℝ) := ⌊(x - 1) / 2⌋₊ + 1
  let T (x : ℝ) := (progenyIntegerLaw hq).real {n : ℤ | x < (n : ℝ)}
  have hseq := hA.regularlyVaryingSeq hpos (Or.inl (hmono.monotoneOn (Ioi 0)))
  have hkn (k : ℕ) (hk : 1 ≤ k) : 0 < A k := hpos _ (Nat.cast_pos.mpr hk)
  constructor
  · rw [offspringMean_toMeasure, tsum_odd_eq _ (fun k => by
      simp [reducedProgenyPMF_apply, bienaymeLaw_reducedOffspring_sizeEvent_even hq (even_two_mul k)])]
    let g (j : ℕ) := ((2 * j + 1 : ℕ) : ℝ≥0∞) * P (2 * j + 1)
    change (∑' j, g j) ≠ ∞
    have hg (j : ℕ) : g j ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (P.apply_ne_top _)
    rw [show (∑' j, g j) = ∑' j, ((g j).toNNReal : ℝ≥0∞) from
      tsum_congr fun j => (ENNReal.coe_toNNReal (hg j)).symm]
    apply ENNReal.tsum_coe_ne_top_iff_summable_coe.mpr
    simp only [ENNReal.coe_toNNReal_eq_toReal, g, ENNReal.toReal_mul, ENNReal.toReal_natCast]
    let δ := (β - 1) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hβδ : 1 < β - δ := by dsimp [δ]; linarith
    have hsum : Summable (fun k : ℕ => 3 * (C + 1) * (k : ℝ) ^ (-(β - δ))) :=
      (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
    apply Summable.of_norm_bounded_eventually hsum
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hpoint.eventually (gt_mem_nhds (lt_add_one C)), eventually_ge_atTop (1 : ℕ),
      hseq.eventually_rpow_le_le (fun _ _ h => hmono (by exact_mod_cast h)) hkn
        (zero_lt_one.trans hβ).le hδ] with k hk hk1 ha
    have hk0 : 0 < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hk1' : 1 ≤ (k : ℝ) := by exact_mod_cast hk1
    have hle : (k : ℝ) * p k ≤ (C + 1) / (k : ℝ) ^ (β - δ) := by
      apply (le_div_iff₀ (by positivity)).mpr
      calc
        _ ≤ ((k : ℝ) * p k) * A k := mul_le_mul_of_nonneg_left ha.1
          (mul_nonneg hk0.le ENNReal.toReal_nonneg)
        _ ≤ _ := by convert hk.le using 1; ring
    push_cast
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      _ ≤ (3 * (k : ℝ)) * p k :=
        mul_le_mul_of_nonneg_right (by linarith only [hk1']) ENNReal.toReal_nonneg
      _ ≤ _ := by
        rw [mul_assoc, Real.rpow_neg hk0.le, mul_assoc, ← div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hle (by norm_num)
  · have hp : Summable p := by
      have hP : Summable (fun n => (P n).toReal) :=
        ENNReal.summable_toReal (f := P) (P.tsum_coe ▸ ENNReal.one_ne_top)
      apply hP.comp_injective (i := fun n : ℕ => 2 * n + 1)
      intro i j h
      change 2 * i + 1 = 2 * j + 1 at h
      omega
    have ht := BGW.StableTrees.LeafConditioning.StableAnalysis.SizeTail.weighted_tail_tendsto
      (zero_lt_one.trans hβ) hseq (fun _ _ h => hmono (by exact_mod_cast h)) hkn hp hpoint
    have hN0 : Tendsto (fun x : ℝ => (x - 1) / 2) atTop atTop :=
      Tendsto.atTop_div_const (by norm_num) (tendsto_atTop_add_const_right _ (-1 : ℝ) tendsto_id)
    have hN : Tendsto N atTop atTop :=
      (tendsto_add_atTop_nat 1).comp (tendsto_nat_floor_atTop.comp hN0)
    have hr : Tendsto (fun x : ℝ => (N x : ℝ) / x) atTop (𝓝 (1 / 2)) := by
      have h1 := (tendsto_nat_floor_div_atTop (R := ℝ)).comp hN0
      have hinv : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).div_const 2
      have h := (h1.mul h2).add hinv
      simp only [sub_zero, one_mul, add_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      dsimp only [Function.comp_def, N]
      push_cast
      field_simp
    have ht' : Tendsto (fun x : ℝ => A (N x) * T x) atTop (𝓝 (C * (1 / β))) := by
      refine (ht.comp hN).congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      dsimp only [Function.comp_def, T]
      rw [progenyIntegerLaw_real_tail_eq hq hx]
    intro c hc
    have harg : Tendsto (fun x : ℝ => c * x) atTop atTop := tendsto_id.const_mul_atTop hc
    have hNreal := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hN
    have hr' : Tendsto (fun x : ℝ => (N (c * x) : ℝ) / (N x : ℝ)) atTop (𝓝 c) := by
      have h := (((hr.comp harg).mul_const c).div hr (by norm_num))
      have he : (1 / 2 : ℝ) * c / (1 / 2) = c := by ring
      rw [he] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      simp only [Pi.div_apply, Function.comp_def]
      have hNx : (0 : ℝ) < N x := by dsimp [N]; positivity
      field_simp
    have ha := tendsto_regVary_ratio hA (eventually_pos_of_regVary hA hn)
      (Or.inl hmono) hc hNreal hr'
    have hCt : 0 < C * (1 / β) := by positivity
    have hh := ((ht'.comp harg).div ht' hCt.ne').div ha (Real.rpow_pos_of_pos hc _).ne'
    rw [div_self hCt.ne', one_div, ← Real.rpow_neg hc.le] at hh
    refine hh.congr' ?_
    filter_upwards [ht'.eventually (lt_mem_nhds hCt)] with x hx
    have hTx : T x ≠ 0 := by
      intro h
      rw [h, mul_zero] at hx
      exact (lt_irrefl _ hx)
    have hNx (y : ℝ) : 0 < (N y : ℝ) := by dsimp [N]; positivity
    simp only [Pi.div_apply, Function.comp_def]
    change (A (N (c * x)) * T (c * x) / (A (N x) * T x)) /
      (A (N (c * x)) / A (N x)) = T (c * x) / T x
    field_simp [(hpos _ (hNx x)).ne', (hpos _ (hNx (c * x))).ne', hTx]

end PlanarMapBoundaryLooptrees.Maps.Scoop
