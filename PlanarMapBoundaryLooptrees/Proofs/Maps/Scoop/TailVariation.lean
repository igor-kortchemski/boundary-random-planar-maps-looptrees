module

public import BGW.Analysis.RegularVariation.Bridges
import BGW.StableTrees.Attraction.QuantileInversion

/-! Regular variation under changes of argument and conversion to a slowly varying factor. -/

@[expose] public section

noncomputable section

open BGW.Analysis.RegularVariation MeasureTheory Filter Set
open scoped Topology

namespace PlanarMapBoundaryLooptrees.Maps.Scoop

/-- A nonnegative regularly varying function is eventually strictly positive. -/
theorem eventually_pos_of_regVary {U : ℝ → ℝ} {β : ℝ}
    (hU : IsRegVaryAtTop U β) (hn : ∀ x, 0 ≤ U x) :
    ∀ᶠ x in atTop, 0 < U x := by
  have he := (hU 1 one_pos).eventually (lt_mem_nhds (show (0 : ℝ) < 1 ^ β by simp))
  filter_upwards [he] with x hx
  by_contra! h
  have heq : U x = 0 := le_antisymm h (hn x)
  simp [heq] at hx

/-- Monotone functions with regularly varying ratios admit varying positive multipliers. -/
theorem tendsto_regVary_ratio {ι : Type*} {l : Filter ι} {U : ℝ → ℝ} {β : ℝ}
    (hU : IsRegVaryAtTop U β) (hp : ∀ᶠ x in atTop, 0 < U x)
    (hm : Monotone U ∨ Antitone U) {r s : ι → ℝ} {c : ℝ}
    (hc : 0 < c) (hs : Tendsto s l atTop)
    (hr : Tendsto (fun n => r n / s n) l (𝓝 c)) :
    Tendsto (fun n => U (r n) / U (s n)) l (𝓝 (c ^ β)) := by
  have hC := (Real.continuousAt_rpow_const c β (Or.inl hc.ne')).tendsto
  have hbelow (b : ℝ) (hb : b < c ^ β) :
      ∃ d e : ℝ, 0 < d ∧ d < c ∧ c < e ∧ b < d ^ β ∧ b < e ^ β := by
    have hd : ∀ᶠ x in 𝓝[<] c, b < x ^ β := nhdsWithin_le_nhds (hC.eventually (lt_mem_nhds hb))
    have he : ∀ᶠ x in 𝓝[>] c, b < x ^ β := nhdsWithin_le_nhds (hC.eventually (lt_mem_nhds hb))
    obtain ⟨d, hd, hdc⟩ := (hd.and (Ioo_mem_nhdsLT hc)).exists
    obtain ⟨e, he, hec⟩ := (he.and (self_mem_nhdsWithin : Ioi c ∈ 𝓝[>] c)).exists
    exact ⟨d, e, hdc.1, hdc.2, hec, hd, he⟩
  have habove (b : ℝ) (hb : c ^ β < b) :
      ∃ d e : ℝ, 0 < d ∧ d < c ∧ c < e ∧ d ^ β < b ∧ e ^ β < b := by
    have hd : ∀ᶠ x in 𝓝[<] c, x ^ β < b := nhdsWithin_le_nhds (hC.eventually (gt_mem_nhds hb))
    have he : ∀ᶠ x in 𝓝[>] c, x ^ β < b := nhdsWithin_le_nhds (hC.eventually (gt_mem_nhds hb))
    obtain ⟨d, hd, hdc⟩ := (hd.and (Ioo_mem_nhdsLT hc)).exists
    obtain ⟨e, he, hec⟩ := (he.and (self_mem_nhdsWithin : Ioi c ∈ 𝓝[>] c)).exists
    exact ⟨d, e, hdc.1, hdc.2, hec, hd, he⟩
  rw [tendsto_order]
  constructor
  · intro b hb
    obtain ⟨d, e, hdp, hdc, hce, hd, he⟩ := hbelow b hb
    filter_upwards [((hU d hdp).comp hs).eventually (lt_mem_nhds hd),
      ((hU e (hc.trans hce)).comp hs).eventually (lt_mem_nhds he), hr.eventually (lt_mem_nhds hdc),
      hr.eventually (gt_mem_nhds hce), hs.eventually (eventually_gt_atTop (0 : ℝ)),
      hs.eventually hp] with n hbd hbe hdr hre hsp hf
    rcases hm with hm | hm
    · exact hbd.trans_le (div_le_div_of_nonneg_right (hm ((lt_div_iff₀ hsp).mp hdr).le) hf.le)
    · exact hbe.trans_le (div_le_div_of_nonneg_right (hm ((div_lt_iff₀ hsp).mp hre).le) hf.le)
  · intro b hb
    obtain ⟨d, e, hdp, hdc, hce, hd, he⟩ := habove b hb
    filter_upwards [((hU d hdp).comp hs).eventually (gt_mem_nhds hd),
      ((hU e (hc.trans hce)).comp hs).eventually (gt_mem_nhds he), hr.eventually (lt_mem_nhds hdc),
      hr.eventually (gt_mem_nhds hce), hs.eventually (eventually_gt_atTop (0 : ℝ)),
      hs.eventually hp] with n hbd hbe hdr hre hsp hf
    rcases hm with hm | hm
    · exact (div_le_div_of_nonneg_right (hm ((div_lt_iff₀ hsp).mp hre).le) hf.le).trans_lt hbe
    · exact (div_le_div_of_nonneg_right (hm ((lt_div_iff₀ hsp).mp hdr).le) hf.le).trans_lt hbd

/-- A shift of the argument preserves the index of a monotone regularly varying function. -/
theorem isRegVaryAtTop_add_const {U : ℝ → ℝ} {β : ℝ} (hU : IsRegVaryAtTop U β)
    (hn : ∀ x, 0 ≤ U x) (hm : Monotone U ∨ Antitone U) (d : ℝ) :
    IsRegVaryAtTop (fun x => U (x + d)) β := by
  intro c hc
  refine tendsto_regVary_ratio hU (eventually_pos_of_regVary hU hn) hm hc
    (tendsto_atTop_add_const_right _ d tendsto_id) ?_
  have hinv := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ d tendsto_id)
  have hh := (tendsto_const_nhds (x := c)).add (hinv.const_mul ((1 - c) * d))
  have h : Tendsto (fun x : ℝ => c + ((1 - c) * d) / (x + d)) atTop (𝓝 c) := by
    simpa only [mul_zero, add_zero, div_eq_mul_inv, Function.comp_def, id_eq] using hh
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (-d)] with x hx
  have hd : 0 < x + d := by linarith
  field_simp
  ring

/-- A positive asymptotic power-law constant implies regular variation. -/
theorem isRegVaryAtTop_of_tendsto_mul_rpow {U : ℝ → ℝ} {b L : ℝ} (hL : 0 < L)
    (h : Tendsto (fun x : ℝ => x ^ b * U x) atTop (𝓝 L)) :
    IsRegVaryAtTop U (-b) := by
  intro c hc
  have harg : Tendsto (fun x : ℝ => c * x) atTop atTop := tendsto_id.const_mul_atTop hc
  have hratio := (h.comp harg).div h hL.ne'
  rw [div_self hL.ne'] at hratio
  have hlim := hratio.mul_const (c ^ (-b))
  rw [one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), h.eventually (lt_mem_nhds hL)] with x hx hU
  have hU' : U x ≠ 0 := by
    intro he
    simp [he] at hU
  simp only [Pi.div_apply, Function.comp_def, Real.mul_rpow hc.le hx.le, Real.rpow_neg hc.le]
  field_simp [Real.rpow_pos_of_pos hx _, Real.rpow_pos_of_pos hc _]

/-- An everywhere positive, measurable tail has a positive measurable slowly varying factor
with exact factorization on positive arguments. -/
theorem exists_slowlyVarying_factor {T : ℝ → ℝ} {β : ℝ}
    (h : IsRegVaryAtTop T (-β)) (hT : ∀ x > 0, 0 < T x) (hmeas : Measurable T) :
    ∃ L : ℝ → ℝ, Measurable L ∧ (∀ x > 0, 0 < L x) ∧ SlowlyVarying L ∧
      ∀ x > 0, T x = L x / x ^ β := by
  let L (x : ℝ) := T x * x ^ β
  refine ⟨L, hmeas.mul (measurable_id.pow_const β),
    fun x hx => mul_pos (hT x hx) (Real.rpow_pos_of_pos hx _), ?_, fun x hx => ?_⟩
  · intro c hc
    have hh := (h c hc).mul_const (c ^ β)
    rw [← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [L]
    rw [Real.mul_rpow hc.le hx.le]
    field_simp [Real.rpow_pos_of_pos hx _, hT x hx]
  · exact (mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hx _).ne').symm

end PlanarMapBoundaryLooptrees.Maps.Scoop
