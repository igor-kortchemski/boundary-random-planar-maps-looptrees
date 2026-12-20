module

public import PlanarMapBoundaryLooptrees.Proofs.Maps.Scoop.DiluteCoefficients
import PlanarMapBoundaryLooptrees.Proofs.Corollary4.DiluteVariation

/-! Regular variation of the reduced progeny law in the dilute regime. -/

@[expose] public section

open BGW.LocallyFinite BGW.Analysis.RegularVariation Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace PlanarMapBoundaryLooptrees.Corollary4

open Maps.Scoop

variable {q : ℕ → ℝ≥0}

private theorem diluteProgenyScale_pos {α : ℝ} (hq : IsNonGenericCritical q α)
    {x : ℝ} (hx : 0 < x) : 0 < diluteProgenyScale hq.1.1 x := by
  rw [diluteProgenyScale, ite_eq_right hx.not_ge]
  exact div_pos (Real.sqrt_pos.mpr hx) (dilute_perimeterMomentReal_pos hq hx)

private theorem diluteProgenyScale_nonneg {α : ℝ} (hq : IsNonGenericCritical q α) (x : ℝ) :
    0 ≤ diluteProgenyScale hq.1.1 x := by
  rcases le_or_gt x 0 with hx | hx
  · simp [diluteProgenyScale, hx]
  · exact (diluteProgenyScale_pos hq hx).le

private theorem monotone_diluteProgenyScale {α : ℝ} (hq : IsNonGenericCritical q α) :
    Monotone (diluteProgenyScale hq.1.1) := by
  intro x y hxy
  rcases le_or_gt x 0 with hx | hx
  · simpa only [diluteProgenyScale, ite_eq_left hx] using diluteProgenyScale_nonneg hq y
  · have hy := hx.trans_le hxy
    rw [diluteProgenyScale, ite_eq_right hx.not_ge, diluteProgenyScale, ite_eq_right hy.not_ge]
    calc
      _ ≤ Real.sqrt y / perimeterMomentReal hq.1.1 x :=
        div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hxy) (dilute_perimeterMomentReal_pos hq hx).le
      _ ≤ _ := div_le_div_of_nonneg_left (Real.sqrt_nonneg y) (dilute_perimeterMomentReal_pos hq hy)
        (antitoneOn_perimeterMomentReal hq.1.1 hx hy hxy)

/-- The coefficient normalization in the dilute regime varies with index `α - 1/2`. -/
theorem diluteProgenyScale_isRegVaryAtTop {α : ℝ} (hq : IsNonGenericCritical q α) :
    IsRegVaryAtTop (diluteProgenyScale hq.1.1) (α - 1 / 2) := by
  have hmoment {x : ℝ} (hx : 0 < x) :
      perimeterMomentReal hq.1.1 x = R4f.momentTransform hq.1.1 x := by
    rw [perimeterMomentReal_eq_tsum _ hx]
    rfl
  have heq {x : ℝ} (hx : 0 < x) :
      diluteProgenyScale hq.1.1 x = x ^ (1 / 2 : ℝ) / R4f.momentTransform hq.1.1 x := by
    rw [diluteProgenyScale, ite_eq_right hx.not_ge, Real.sqrt_eq_rpow, hmoment hx]
  have hpos {x : ℝ} (hx : 0 < x) : 0 < R4f.momentTransform hq.1.1 x :=
    hmoment hx ▸ dilute_perimeterMomentReal_pos hq hx
  intro c hc
  have hM := R4g.momentTransform_isRegVaryAtTop hq c hc
  have h := (tendsto_const_nhds (x := c ^ (1 / 2 : ℝ))).div hM (Real.rpow_pos_of_pos hc _).ne'
  rw [← Real.rpow_sub hc, show 1 / 2 - (1 - α) = α - 1 / 2 by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [heq hx, heq (mul_pos hc hx), Real.mul_rpow hc.le hx.le]
  simp only [Pi.div_apply]
  field_simp [(hpos hx).ne', (hpos (mul_pos hc hx)).ne',
    (Real.rpow_pos_of_pos hx (1 / 2)).ne']

/-- The odd progeny masses have index `-(α + 1/2)` in the dilute regime. By the
exact size identity, these are the tilted perimeter coefficients divided by the free partition. -/
theorem dilute_oddProgeny_regularlyVarying {α : ℝ} (hq : IsNonGenericCritical q α) :
    RegularlyVaryingSeq (-(α + 1 / 2))
      (fun k : ℕ => (reducedProgenyPMF hq.1.1 (2 * k + 1)).toReal) := by
  let A := diluteProgenyScale hq.1.1
  let p (k : ℕ) := (reducedProgenyPMF hq.1.1 (2 * k + 1)).toReal
  let G (k : ℕ) := (k : ℝ) * A k * p k
  obtain ⟨C, hC, hlim⟩ := dilute_progenyCoefficients hq
  change Tendsto G atTop (𝓝 C) at hlim
  have hA := (diluteProgenyScale_isRegVaryAtTop hq).regularlyVaryingSeq
    (fun _ hx => diluteProgenyScale_pos hq hx)
    (Or.inl ((monotone_diluteProgenyScale hq).monotoneOn _))
  intro c hc
  let j (k : ℕ) := ⌊c * (k : ℝ)⌋₊
  have hj : Tendsto j atTop atTop := tendsto_nat_floor_mul_atTop c hc
  have hn := (tendsto_nat_floor_mul_div_atTop hc.le).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := ((hlim.comp hj).div hlim hC.ne').div (hn.mul (hA c hc))
    (mul_ne_zero hc.ne' (Real.rpow_pos_of_pos hc _).ne')
  have hexp : 1 / (c * c ^ (α - 1 / 2)) = c ^ (-(α + 1 / 2)) := by
    calc
      _ = 1 / (c ^ (1 : ℝ) * c ^ (α - 1 / 2)) := by rw [Real.rpow_one]
      _ = _ := by
        rw [← Real.rpow_add hc, one_div, ← Real.rpow_neg hc.le,
          show -(1 + (α - 1 / 2)) = -(α + 1 / 2) by ring]
  rw [div_self hC.ne', hexp] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ), hj.eventually (eventually_gt_atTop (0 : ℕ))]
    with k hk hjk
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hjk' : (0 : ℝ) < j k := Nat.cast_pos.mpr hjk
  have hAk : 0 < A k := diluteProgenyScale_pos hq hk'
  have hAj : 0 < A (j k) := diluteProgenyScale_pos hq hjk'
  have hp : 0 < p k := ENNReal.toReal_pos
    (by rw [reducedProgenyPMF_apply]; exact (bienaymeLaw_reducedOffspring_sizeEvent_pos hq.1.1 k).ne')
    ((reducedProgenyPMF hq.1.1).apply_ne_top _)
  change (G (j k) / G k) / (((j k : ℕ) : ℝ) / k * (A (j k) / A k)) = p (j k) / p k
  dsimp only [G]
  field_simp [hk'.ne', hjk'.ne', hAk.ne', hAj.ne', hp.ne']

/-- In the dilute range, the reduced progeny law has finite mean and a regularly varying
strict tail of index `-(α - 1/2)`. -/
theorem dilute_progeny_tail_and_mean {α : ℝ} (hq : IsNonGenericCritical q α) (hα : 3 / 2 < α) :
    offspringMean (reducedProgenyPMF hq.1.1).toMeasure ≠ ∞ ∧
      IsRegVaryAtTop (fun x : ℝ => (progenyIntegerLaw hq.1.1).real {n : ℤ | x < (n : ℝ)})
        (-(α - 1 / 2)) := by
  obtain ⟨C, hC, hlim⟩ := dilute_progenyCoefficients hq
  exact progeny_tail_of_coefficient_scale hq.1.1 (by linarith) hC
    (diluteProgenyScale_isRegVaryAtTop hq) (monotone_diluteProgenyScale hq)
    (diluteProgenyScale_nonneg hq) (fun _ hx => diluteProgenyScale_pos hq hx) hlim

end PlanarMapBoundaryLooptrees.Corollary4
