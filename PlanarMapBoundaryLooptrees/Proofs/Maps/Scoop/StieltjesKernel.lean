module

public import PlanarMapBoundaryLooptrees.Proofs.Maps.Scoop.TailVariation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A dominated-convergence estimate for the factorial truncation's Stieltjes kernel. -/

@[expose] public section

noncomputable section

open BGW.Analysis.RegularVariation MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace PlanarMapBoundaryLooptrees.Maps.Scoop

private theorem dyadic_growth_bound {V : ℝ → ℝ} {δ γ : ℝ}
    (hm : Monotone V) (hn : ∀ x, 0 ≤ V x) (hV : IsRegVaryAtTop V δ)
    (hδ : 0 ≤ δ) (hγ : δ < γ) :
    ∃ X : ℝ, 0 < X ∧ ∀ x ≥ X, 0 < V x ∧ ∀ y ≥ 1,
      V (x * y) / V x ≤ (2 : ℝ) ^ γ * y ^ γ := by
  have hp := eventually_pos_of_regVary hV hn
  have hlt : (2 : ℝ) ^ δ < (2 : ℝ) ^ γ :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hγ
  have hlim := (hV 2 (by norm_num)).eventually (ge_mem_nhds hlt)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (hp.and hlim)
  let X := max 1 X₀
  have hX : 0 < X := zero_lt_one.trans_le (le_max_left _ _)
  have hpos (x : ℝ) (hx : X ≤ x) : 0 < V x := (hX₀ x ((le_max_right _ _).trans hx)).1
  have hstep (x : ℝ) (hx : X ≤ x) : V (2 * x) ≤ (2 : ℝ) ^ γ * V x :=
    (div_le_iff₀ (hpos x hx)).mp (hX₀ x ((le_max_right _ _).trans hx)).2
  have hiter (n : ℕ) {x : ℝ} (hx : X ≤ x) : V ((2 : ℝ) ^ n * x) ≤ ((2 : ℝ) ^ γ) ^ n * V x := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      have hxn : x ≤ (2 : ℝ) ^ n * x := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hn (hX.le.trans hx)
      rw [pow_succ' (2 : ℝ) n, mul_assoc]
      exact (hstep _ (hx.trans hxn)).trans (by rw [pow_succ', mul_assoc]; gcongr)
  refine ⟨X, hX, fun x hx => ⟨hpos x hx, fun y hy => ?_⟩⟩
  obtain ⟨n, hny0, hny⟩ := exists_nat_pow_near hy (by norm_num : (1 : ℝ) < 2)
  apply (div_le_iff₀ (hpos x hx)).mpr
  calc
    _ ≤ V ((2 : ℝ) ^ (n + 1) * x) := by
      apply hm
      rw [mul_comm x y]
      exact mul_le_mul_of_nonneg_right hny.le (hX.le.trans hx)
    _ ≤ ((2 : ℝ) ^ γ) ^ (n + 1) * V x := hiter _ hx
    _ = (2 : ℝ) ^ γ * (((2 : ℝ) ^ n) ^ γ) * V x := by
      rw [pow_succ', ← Real.rpow_natCast ((2 : ℝ) ^ γ) n,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm γ]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hny0 (hδ.trans hγ.le)) (by positivity))
      (hn x)

private theorem integrableOn_majorant (C γ : ℝ) (hγ : γ < 1) :
    IntegrableOn (fun y : ℝ => if y ≤ 1 then C else C * y ^ (γ - 2)) (Ioi 0) := by
  have hset : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    ext y
    simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro hy
      by_cases hh : y ≤ 1
      · exact Or.inl ⟨hy, hh⟩
      · exact Or.inr (lt_of_not_ge hh)
    · exact fun h => h.elim And.left (zero_lt_one.trans ·)
  rw [hset]
  apply IntegrableOn.union
  · exact (integrableOn_congr_fun (fun y hy => ite_eq_left hy.2) measurableSet_Ioc).mpr
      (integrableOn_const (by simp [Real.volume_Ioc]))
  · exact (integrableOn_congr_fun (fun y hy => ite_eq_right (not_le_of_gt hy)) measurableSet_Ioi).mpr
      ((integrableOn_Ioi_rpow_of_lt (by linarith : γ - 2 < -1) zero_lt_one).const_mul C)

private theorem kernel_bound {f : ℝ} {y C γ : ℝ} (hy : 0 < y) (hC : 1 ≤ C)
    (hf : 0 ≤ f) (hsmall : y ≤ 1 → f ≤ 1) (hlarge : 1 < y → f ≤ C * y ^ γ) :
    ‖f / (1 + y) ^ 2‖ ≤ if y ≤ 1 then C else C * y ^ (γ - 2) := by
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hf (sq_nonneg _))]
  by_cases h : y ≤ 1
  · rw [ite_eq_left h]
    apply le_trans _ hC
    apply (div_le_one (by positivity)).mpr
    exact (hsmall h).trans (by nlinarith only [hy])
  · rw [ite_eq_right h, Real.rpow_sub hy, Real.rpow_two, ← mul_div_assoc]
    have h1 := (hlarge (lt_of_not_ge h))
    exact (div_le_div_of_nonneg_right h1 (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hy)
        (by nlinarith only [hy]))

/-- R4g. A nonnegative monotone regularly varying truncation with index below one
gives a finite strictly positive limit for its rescaled Stieltjes integral. -/
theorem tendsto_integral_stieltjesKernel {V : ℝ → ℝ} {δ : ℝ}
    (hm : Monotone V) (hn : ∀ x, 0 ≤ V x) (hV : IsRegVaryAtTop V δ)
    (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 < C ∧ Tendsto (fun x : ℝ =>
      ∫ y in Ioi (0 : ℝ), (V (x * y) / V x) / (1 + y) ^ 2) atTop (𝓝 C) := by
  let γ := (δ + 1) / 2
  have hγ : δ < γ := by dsimp [γ]; linarith
  have hγ1 : γ < 1 := by dsimp [γ]; linarith
  let A := (2 : ℝ) ^ γ
  have hA : 1 ≤ A := Real.one_le_rpow (by norm_num) (hδ.trans hγ.le)
  obtain ⟨X, hX, hbound⟩ := dyadic_growth_bound hm hn hV hδ hγ
  let g (y : ℝ) := y ^ δ / (1 + y) ^ 2
  let bound (y : ℝ) := if y ≤ 1 then A else A * y ^ (γ - 2)
  have hbd : IntegrableOn bound (Ioi 0) := integrableOn_majorant A γ hγ1
  have hg (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) : ‖g y‖ ≤ bound y :=
    kernel_bound hy hA (Real.rpow_nonneg hy.le _) (fun h => Real.rpow_le_one hy.le h hδ)
      (fun h => (Real.rpow_le_rpow_of_exponent_le h.le hγ.le).trans (le_mul_of_one_le_left
        (Real.rpow_nonneg hy.le _) hA))
  have hgint : IntegrableOn g (Ioi 0) :=
    hbd.mono' ((measurable_id.pow_const δ).div ((measurable_const.add measurable_id).pow_const 2)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hg))
  have hgpos : 0 < ∫ y in Ioi (0 : ℝ), g y := by
    rw [integral_pos_iff_support_of_nonneg_ae _ hgint]
    · have hsub : Ioc (0 : ℝ) 1 ⊆ Function.support g ∩ Ioi 0 := by
        intro y hy
        refine ⟨?_, hy.1⟩
        change g y ≠ 0
        exact (div_pos (Real.rpow_pos_of_pos hy.1 _) (pow_pos (add_pos one_pos hy.1) _)).ne' 
      rw [Measure.restrict_apply' measurableSet_Ioi]
      apply lt_of_lt_of_le _ (measure_mono hsub)
      simp [Real.volume_Ioc]
    · apply (ae_restrict_iff' measurableSet_Ioi).mpr
      exact Eventually.of_forall (fun y hy => div_nonneg (Real.rpow_nonneg hy.le _) (sq_nonneg _))
  refine ⟨_, hgpos, ?_⟩
  refine tendsto_integral_filter_of_dominated_convergence (f := g) bound ?_ ?_ hbd ?_
  · exact Eventually.of_forall fun x =>
      (((hm.measurable.comp (measurable_const.mul measurable_id)).div measurable_const).div
        ((measurable_const.add measurable_id).pow_const 2)).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop X] with x hx
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    refine Eventually.of_forall fun y hy => kernel_bound hy hA
      (div_nonneg (hn _) (hn _)) (fun hy' => ?_) (fun hy' => (hbound x hx).2 y hy'.le)
    exact (div_le_one (hbound x hx).1).mpr
      (hm (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hy' (hX.le.trans hx)))
  · apply (ae_restrict_iff' measurableSet_Ioi).mpr
    exact Eventually.of_forall fun y hy => by
      simpa only [mul_comm _ y, g] using (hV y hy).div_const ((1 + y) ^ 2)

end PlanarMapBoundaryLooptrees.Maps.Scoop
