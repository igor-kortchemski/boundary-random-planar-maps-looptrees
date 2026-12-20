module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.SpecificLimits.Basic

/-! Central binomial estimates for the map perimeter coefficients. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace PlanarMapBoundaryLooptrees.Maps.Analytic

/-- The normalized central binomial coefficient `d_k = (2k).choose k / 4^k`. -/
def centralBinomialRatio (k : ℕ) : ℝ := (Nat.centralBinom k : ℝ) / 4 ^ k

private theorem ratio_pos (k : ℕ) : 0 < centralBinomialRatio k :=
  div_pos (by exact_mod_cast Nat.centralBinom_pos k) (by positivity)

private theorem ratio_succ (k : ℕ) :
    centralBinomialRatio (k + 1) = ((2 * (k : ℝ) + 1) / (2 * ((k : ℝ) + 1))) *
      centralBinomialRatio k := by
  have he : ((k : ℝ) + 1) * (Nat.centralBinom (k + 1) : ℝ) =
      2 * (2 * (k : ℝ) + 1) * (Nat.centralBinom k : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  unfold centralBinomialRatio
  rw [pow_succ]
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  field_simp
  nlinarith only [he]

/-- M18. The lower central binomial sequence strictly increases. -/
theorem strictMono_sqrt_mul_centralBinomialRatio :
    StrictMono (fun k : ℕ => Real.sqrt k * centralBinomialRatio k) := by
  apply strictMono_nat_of_lt_succ
  intro k
  simp only [Nat.cast_succ, ratio_succ, ← mul_assoc]
  apply mul_lt_mul_of_pos_right _ (ratio_pos k)
  have hk : (0 : ℝ) ≤ k := by positivity
  have hden : 0 < 2 * ((k : ℝ) + 1) := by positivity
  rw [← mul_div_assoc, lt_div_iff₀ hden, ← sq_lt_sq₀ (by positivity) (by positivity)]
  simp only [mul_pow, Real.sq_sqrt hk, Real.sq_sqrt (by positivity : 0 ≤ (k : ℝ) + 1)]
  nlinarith only [hk]

/-- M18. The upper central binomial sequence strictly decreases. -/
theorem strictAnti_sqrt_succ_mul_centralBinomialRatio :
    StrictAnti (fun k : ℕ => Real.sqrt ((k : ℝ) + 1) * centralBinomialRatio k) := by
  apply strictAnti_nat_of_succ_lt
  intro k
  simp only [Nat.cast_succ, ratio_succ, ← mul_assoc]
  apply mul_lt_mul_of_pos_right _ (ratio_pos k)
  have hk : (0 : ℝ) ≤ k := by positivity
  have hden : 0 < 2 * ((k : ℝ) + 1) := by positivity
  rw [← mul_div_assoc, div_lt_iff₀ hden, ← sq_lt_sq₀ (by positivity) (by positivity), mul_pow,
    mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (k : ℝ) + 1 + 1),
    Real.sq_sqrt (by positivity : 0 ≤ (k : ℝ) + 1)]
  nlinarith only [hk]

private theorem lower_le_upper (k : ℕ) :
    Real.sqrt k * centralBinomialRatio k ≤ Real.sqrt ((k : ℝ) + 1) * centralBinomialRatio k :=
  mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (ratio_pos k).le

private theorem upper_le_one (k : ℕ) :
    Real.sqrt ((k : ℝ) + 1) * centralBinomialRatio k ≤ 1 := by
  have h := strictAnti_sqrt_succ_mul_centralBinomialRatio.antitone (Nat.zero_le k)
  simpa [centralBinomialRatio] using h

/-- M18. Global bounds with explicit constants for the normalized central binomial coefficient. -/
theorem centralBinomialRatio_bounds (k : ℕ) :
    (1 / 2) / Real.sqrt ((k : ℝ) + 1) ≤ centralBinomialRatio k ∧
      centralBinomialRatio k ≤ 1 / Real.sqrt ((k : ℝ) + 1) := by
  have hs : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  refine ⟨(div_le_iff₀ hs).mpr ?_, (le_div_iff₀ hs).mpr ?_⟩
  · rw [mul_comm]
    cases k with
    | zero => norm_num [centralBinomialRatio]
    | succ k =>
      refine le_trans ?_ (lower_le_upper (k + 1))
      have h := strictMono_sqrt_mul_centralBinomialRatio.monotone (Nat.succ_le_succ (Nat.zero_le k))
      have hc : Nat.centralBinom 1 = 2 := rfl
      norm_num [centralBinomialRatio, hc] at h ⊢
      exact h
  · simpa only [mul_comm (centralBinomialRatio k)] using upper_le_one k

/-- M18. The two central binomial sequences have a common strictly positive real limit. -/
theorem exists_tendsto_centralBinomialRatio :
    ∃ L : ℝ, 0 < L ∧
      Tendsto (fun k : ℕ => Real.sqrt k * centralBinomialRatio k) atTop (𝓝 L) ∧
      Tendsto (fun k : ℕ => Real.sqrt ((k : ℝ) + 1) * centralBinomialRatio k) atTop (𝓝 L) := by
  let a := fun k : ℕ => Real.sqrt k * centralBinomialRatio k
  let L := ⨆ k, a k
  have hbd : BddAbove (range a) := ⟨1, fun _ ⟨k, hk⟩ => hk ▸ (lower_le_upper k).trans (upper_le_one k)⟩
  have ha : Tendsto a atTop (𝓝 L) :=
    tendsto_atTop_ciSup strictMono_sqrt_mul_centralBinomialRatio.monotone hbd
  refine ⟨L, lt_of_lt_of_le (mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < (1 : ℕ)))
    (ratio_pos 1)) (le_ciSup hbd 1), ha, ?_⟩
  have hd : Tendsto centralBinomialRatio atTop (𝓝 0) := by
    apply squeeze_zero (fun k => (ratio_pos k).le) (fun k => (centralBinomialRatio_bounds k).2)
    simp only [one_div]
    have hn : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
    exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hn)
  have hg (k : ℕ) : Real.sqrt ((k : ℝ) + 1) - Real.sqrt k ≤ 1 := by
    apply sub_le_iff_le_add.mpr
    rw [← sq_le_sq₀ (by positivity) (by positivity), Real.sq_sqrt (by positivity)]
    have h := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ k)
    nlinarith only [h, Real.sqrt_nonneg (k : ℝ)]
  have hgap : Tendsto (fun k : ℕ =>
      (Real.sqrt ((k : ℝ) + 1) - Real.sqrt k) * centralBinomialRatio k) atTop (𝓝 0) :=
    squeeze_zero
      (fun k => mul_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))) (ratio_pos k).le)
      (fun k => by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hg k) (ratio_pos k).le) hd
  simpa only [a, ← add_mul, add_sub_cancel, add_zero] using ha.add hgap

end PlanarMapBoundaryLooptrees.Maps.Analytic
