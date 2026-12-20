module

public import PlanarMapBoundaryLooptrees.Proofs.RealWalk.Observations
import BGW.Probability.RandomWalk.NegativeDriftPathTimeChangeAux

/-!
# Deterministic limits for the shifted spliced walk
-/

public section

open Filter Set
open BGW.Skorokhod BGW.Probability.RealWalk BGW.Probability.RandomWalk
open scoped ENNReal NNReal Topology

namespace PlanarMapBoundaryLooptrees.RealWalk

/-- The strong-law error is uniformly sublinear on each linearly growing index range. -/
theorem eventually_partialSum_error_on_compact {b : ℕ → ℝ} {γ : ℝ}
    (hb : Tendsto (fun i : ℕ => partialSum b i / (i : ℝ)) atTop (𝓝 (-γ)))
    (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, (i : ℝ) ≤ M * n →
      |partialSum b i + γ * i| ≤ ε * n := by
  let δ := ε / (2 * (max M 0 + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδM : δ * M ≤ ε / 2 := by
    dsimp [δ]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * (max M 0 + 1))]
    have hm := mul_le_mul_of_nonneg_left (le_max_left M 0) hε.le
    linarith
  obtain ⟨C, _, hC⟩ := partialSum_error_bound hδ hb
  have hgrow := tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hε)
  filter_upwards [hgrow.eventually_ge_atTop C] with n hn i hi
  have h1 := mul_le_mul_of_nonneg_left hi hδ.le
  have h2 := mul_le_mul_of_nonneg_right hδM (Nat.cast_nonneg (α := ℝ) n)
  exact (hC i).trans (by linarith [show δ * (M * n) = δ * M * n by ring])

/-- The compact shifted walk converges after aligning its inserted jump with time one. -/
theorem tendsto_restrict_shiftedRealWalk_splice {γ J : ℝ} (hγ : 0 < γ)
    (T : ℝ≥0) (h : 1 < (T : ℝ)) (k : ℕ) (a b : ℕ → ℝ) (x : ℕ → ℝ)
    (hx : Tendsto (fun n : ℕ => x n / (n : ℝ)) atTop (𝓝 J))
    (hb : Tendsto (fun i : ℕ => partialSum b i / (i : ℝ)) atTop (𝓝 (-γ))) :
    Tendsto (fun n : ℕ => DLoc.restrict T (shiftedRealWalk n (insertJump k a (x n) b)))
      atTop (𝓝 (shiftedParetoPath T γ J)) := by
  let r (n : ℕ) := 1 + ((k : ℝ) + 1) / (n : ℝ)
  have hr : Tendsto r atTop (𝓝 1) := by
    simpa [r] using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat ((k : ℝ) + 1))
  let σ (n : ℕ) : TimeChange T :=
    if hn : 0 < r n ∧ r n < (T : ℝ) then
      (exists_align_timeChange h hn.1 hn.2).choose
    else OrderIso.refl _
  have hσ : ∀ᶠ n in atTop,
      (∀ t : Icc (0 : ℝ) (T : ℝ), 1 ≤ (t : ℝ) ↔ r n ≤ (σ n t : ℝ)) ∧
      ∀ t : Icc (0 : ℝ) (T : ℝ), |(σ n t : ℝ) - t| ≤ |r n - 1| := by
    filter_upwards [hr.eventually_const_lt zero_lt_one, hr.eventually_lt_const h] with n h₀ h₁
    simpa only [σ, dite_eq_left (show 0 < r n ∧ r n < (T : ℝ) from ⟨h₀, h₁⟩)] using
      (exists_align_timeChange h h₀ h₁).choose_spec
  have hr0 : Tendsto (fun n => |r n - 1|) atTop (𝓝 0) := by
    simpa using (hr.sub_const 1).abs
  have : Nonempty (Icc (0 : ℝ) (T : ℝ)) := ⟨⟨0, le_rfl, T.2⟩⟩
  apply tendsto_iff_exists_timeChange.mpr
  refine ⟨σ, ?_, ?_⟩
  · apply squeeze_zero' (Eventually.of_forall fun n => Real.iSup_nonneg fun _ => abs_nonneg _)
      (hσ.mono fun _ hn => ciSup_le hn.2) hr0
  have htime : Tendsto (fun n : ℕ => γ * (((k : ℝ) + 2) / (n : ℝ) + |r n - 1|))
      atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using
      ((tendsto_const_div_atTop_nhds_zero_nat ((k : ℝ) + 2)).add hr0).const_mul γ
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε₅ : 0 < ε / 5 := by positivity
  have hpre : ∀ᶠ n : ℕ in atTop, ∀ m ≤ k, |partialSum a m / n| < ε / 5 := by
    have hf (m : ℕ) : Tendsto (fun n : ℕ => |partialSum a m / n|) atTop (𝓝 0) := by
      simpa only [abs_zero] using (tendsto_const_div_atTop_nhds_zero_nat
        (partialSum a m)).abs
    have hsmall : ∀ᶠ n : ℕ in atTop, ∀ m ∈ Finset.range (k + 1),
        |partialSum a m / n| < ε / 5 := by
      rw [Finset.eventually_all]
      exact fun m _ => (hf m).eventually_lt_const hε₅
    simpa only [Finset.mem_range, Nat.lt_succ_iff] using hsmall
  filter_upwards [hσ, eventually_gt_atTop (0 : ℕ), hpre, htime.eventually_lt_const hε₅,
    eventually_partialSum_error_on_compact hb T hε₅, (Metric.tendsto_nhds.mp hx _ hε₅)]
    with n hσn hn hpren htimeN herror hxN
  let w := insertJump k a (x n) b
  have hnu : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnonneg : 0 ≤ ⨆ t : Icc (0 : ℝ) (T : ℝ),
      dist ((DLoc.restrict T (shiftedRealWalk n w)) (σ n t)) (shiftedParetoPath T γ J t) :=
    Real.iSup_nonneg fun _ => dist_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  refine lt_of_le_of_lt (ciSup_le fun t => ?_) (show 4 * (ε / 5) < ε by linarith)
  let s := σ n t
  let m := ⌊(n : ℝ) * ((s : ℝ) - 1)⌋₊
  have hcut : k + 1 ≤ m ↔ r n ≤ (s : ℝ) := by
    rw [Nat.le_floor_iff' (by omega : k + 1 ≠ 0)]
    push_cast
    change (k : ℝ) + 1 ≤ (n : ℝ) * ((s : ℝ) - 1) ↔ _
    have hrEq : r n ≤ (s : ℝ) ↔ ((k : ℝ) + 1) / (n : ℝ) ≤ (s : ℝ) - 1 := by
      change (1 + ((k : ℝ) + 1) / (n : ℝ) ≤ (s : ℝ)) ↔ _
      rw [add_comm (1 : ℝ), le_sub_iff_add_le]
    rw [hrEq, div_le_iff₀ hnu]
    rw [mul_comm ((s : ℝ) - 1)]
  change dist ((DLoc.restrict T (shiftedRealWalk n w)) s) (shiftedParetoPath T γ J t) ≤ _
  by_cases ht : 1 ≤ (t : ℝ)
  · have hs : r n ≤ (s : ℝ) := (hσn.1 t).mp ht
    have hr₁ : 1 ≤ r n := le_add_of_nonneg_right (div_nonneg (by positivity) hnu.le)
    have hs' : 1 ≤ (s : ℝ) := hr₁.trans hs
    have hm := hcut.mpr hs
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hm
    have hm1 : (m : ℝ) ≤ (n : ℝ) * ((s : ℝ) - 1) :=
      Nat.floor_le (mul_nonneg hnu.le (sub_nonneg.mpr hs'))
    have hm2 : (n : ℝ) * ((s : ℝ) - 1) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hi1 : (i : ℝ) ≤ T * (n : ℝ) := by
      have hle : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show i ≤ m by omega)
      have hle' := mul_le_mul_of_nonneg_left (show (s : ℝ) - 1 ≤ T by linarith [s.2.2]) hnu.le
      linarith [mul_comm (T : ℝ) (n : ℝ)]
    have hi2 : |(i : ℝ) / (n : ℝ) - ((s : ℝ) - 1)| ≤ ((k : ℝ) + 2) / (n : ℝ) := by
      have hi' : (m : ℝ) = (k : ℝ) + 1 + i := by exact_mod_cast hi
      have hup : (i : ℝ) / n ≤ (s : ℝ) - 1 := (div_le_iff₀ hnu).mpr (by linarith)
      have hlower : (s : ℝ) - 1 ≤ ((i : ℝ) + ((k : ℝ) + 2)) / n :=
        (le_div_iff₀ hnu).mpr (by linarith [mul_comm ((s : ℝ) - 1) (n : ℝ)])
      rw [add_div] at hlower
      rw [abs_of_nonpos (sub_nonpos.mpr hup)]
      linarith
    have hdiff : γ * |(i : ℝ) / (n : ℝ) - ((t : ℝ) - 1)| < ε / 5 := by
      have he : (i : ℝ) / n - ((t : ℝ) - 1) =
          ((i : ℝ) / n - ((s : ℝ) - 1)) + ((s : ℝ) - t) := by ring
      rw [he]
      exact (mul_le_mul_of_nonneg_left
        ((abs_add_le _ _).trans (add_le_add hi2 (hσn.2 t))) hγ.le).trans_lt htimeN
    have herr : |(partialSum b i + γ * i) / (n : ℝ)| ≤ ε / 5 := by
      rw [abs_div, abs_of_pos hnu, div_le_iff₀ hnu]
      exact herror i hi1
    have hval : partialSum w m / (n : ℝ) - (J - γ * ((t : ℝ) - 1)) =
        partialSum a k / n + (x n / n - J) +
        (partialSum b i + γ * i) / n - γ * ((i : ℝ) / n - ((t : ℝ) - 1)) := by
      rw [hi, partialSum_insertJump_after]
      ring
    rw [restrict_shiftedRealWalk_apply, shiftedParetoPath_apply, ite_eq_left hs', ite_eq_left ht,
      Real.dist_eq, hval]
    rw [Real.dist_eq] at hxN
    let A := partialSum a k / n
    let B := (x n : ℝ) / n - J
    let C := (partialSum b i + γ * i) / n
    let E := γ * ((i : ℝ) / n - ((t : ℝ) - 1))
    change |A + B + C - E| ≤ _
    calc
      _ ≤ |A + B + C| + |E| := abs_sub _ _
      _ ≤ |A| + |B| + |C| + |E| := add_le_add
        ((abs_add_le (A + B) C).trans (add_le_add (abs_add_le A B) le_rfl)) le_rfl
      _ ≤ _ := by
        dsimp [A, B, C, E]
        rw [abs_mul, abs_of_pos hγ]
        linarith [hpren k le_rfl]
  · rw [shiftedParetoPath_apply, ite_eq_right ht, Real.dist_eq, sub_zero, restrict_shiftedRealWalk_apply]
    by_cases hs : 1 ≤ (s : ℝ)
    · rw [ite_eq_left hs]
      have hm : m ≤ k := by
        have hr' : ¬r n ≤ (s : ℝ) := fun h => ht ((hσn.1 t).mpr h)
        have hh : ¬k + 1 ≤ m := fun h => hr' (hcut.mp h)
        omega
      rw [partialSum_insertJump_before hm]
      linarith [hpren m hm]
    · rw [ite_eq_right hs, abs_zero]
      positivity

/-- The scaled passage time converges to the jump size divided by the drift magnitude. -/
theorem tendsto_scaledFirstNegativeTime_splice {γ J : ℝ} (hγ : 0 < γ) (hJ : 0 < J)
    (k : ℕ) {a b : ℕ → ℝ} (ha : a ∈ survivesUntil (k + 1)) (x : ℕ → ℝ)
    (hx : Tendsto (fun n : ℕ => x n / (n : ℝ)) atTop (𝓝 J))
    (hb : Tendsto (fun i : ℕ => partialSum b i / (i : ℝ)) atTop (𝓝 (-γ))) :
    Tendsto (fun n : ℕ => scaledFirstNegativeTime n (insertJump k a (x n) b))
      atTop (𝓝 (J / γ)) := by
  let z (n : ℕ) : ℝ := partialSum a k + x n
  have hz : Tendsto (fun n : ℕ => z n / (n : ℝ)) atTop (𝓝 J) := by
    simpa only [z, add_div, zero_add] using
      (tendsto_const_div_atTop_nhds_zero_nat (partialSum a k)).add hx
  have hbounds {δ : ℝ} (hδ : 0 < δ) (hδγ : δ < γ) :
      ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
        (z n / (n : ℝ) - C / (n : ℝ)) / (γ + δ) <
          scaledFirstNegativeTime n (insertJump k a (x n) b) ∧
        scaledFirstNegativeTime n (insertJump k a (x n) b) ≤
          (z n / (n : ℝ) + C / (n : ℝ)) / (γ - δ) + (k + 2 : ℝ) / (n : ℝ) := by
    obtain ⟨C, _, hC⟩ := partialSum_error_bound hδ hb
    refine ⟨C, ?_⟩
    filter_upwards [hz.eventually_const_lt hJ, eventually_gt_atTop (0 : ℕ)] with n hzn hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hzn' : 0 < z n := (by simpa using (lt_div_iff₀ hn').mp hzn)
    let w := insertJump k a (x n) b
    have hval (i : ℕ) : partialSum w (k + 1 + i) = z n + partialSum b i := by
      simp only [w, partialSum_insertJump_after, z]
    obtain ⟨m, hm⟩ := exists_nat_gt ((z n + C) / (γ - δ))
    have hm' := (div_lt_iff₀ (sub_pos.mpr hδγ)).mp hm
    have hneg : partialSum w (k + 1 + m) < 0 := by
      rw [hval]
      linarith [(abs_le.mp (hC m)).2]
    have hfin : firstNegativeTime w < ⊤ :=
      (firstNegativeTime_le_of_partialSum_neg (by omega) hneg).trans_lt (ENat.natCast_lt_top _)
    obtain ⟨H, hH⟩ := ENat.ne_top_iff_exists.mp hfin.ne
    have hHspec := firstNegativeTime_eq_iff.mp hH.symm
    have hHneg := hHspec.1.2
    have hsurv (i : ℕ) (hi : i ≤ k + 1) : 0 ≤ partialSum w i := by
      by_cases hik : i ≤ k
      · rw [partialSum_insertJump_before hik]
        exact ha i (by omega)
      · have he : i = k + 1 + 0 := by omega
        rw [he]
        rw [hval]
        simpa [partialSum] using hzn'.le
    have hpos : k + 1 < H := lt_of_not_ge fun h => hHneg.not_ge (hsurv H h)
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (show k + 2 ≤ H by omega)
    have hHprev : (k + 1 + i : ℕ) < H := by omega
    have hprev : 0 ≤ partialSum w (k + 1 + i) := hHspec.2 _ hHprev
    have hlast : partialSum w (k + 1 + (i + 1)) < 0 := by
      have he : k + 1 + (i + 1) = H := by omega
      rw [he]
      exact hHneg
    rw [hval] at hprev hlast
    have hlow : z n - C < (γ + δ) * (H : ℝ) := by
      have hle : ((i + 1 : ℕ) : ℝ) ≤ H := by exact_mod_cast (show i + 1 ≤ H by omega)
      have hh := mul_le_mul_of_nonneg_left hle (by linarith : 0 ≤ γ + δ)
      linarith [(abs_le.mp (hC (i + 1))).1]
    have hu' : (γ - δ) * (i : ℝ) ≤ z n + C := by
      linarith [(abs_le.mp (hC i)).2]
    have hscaled : scaledFirstNegativeTime n w = (H : ℝ) / n := by
      rw [scaledFirstNegativeTime, ← hH]
      simp
    rw [hscaled]
    change _ < (H : ℝ) / n ∧ (H : ℝ) / n ≤ _
    refine ⟨?_, ?_⟩
    · rw [← sub_div, div_right_comm, div_lt_div_iff_of_pos_right hn',
        div_lt_iff₀ (by linarith)]
      linarith
    · rw [← add_div, div_right_comm (z n + C), ← add_div, div_le_div_iff_of_pos_right hn']
      have hi' : (H : ℝ) = (k : ℝ) + 2 + (i : ℝ) := by exact_mod_cast hi
      have hdiv : (i : ℝ) ≤ (z n + C) / (γ - δ) :=
        (le_div_iff₀ (sub_pos.mpr hδγ)).mpr (by linarith)
      linarith
  have hcont {u : ℝ} (hu : u ≠ 0) :
      ContinuousAt (fun t : ℝ => J / t) u := continuousAt_const.div continuousAt_id hu
  rw [tendsto_order]
  refine ⟨fun l hl => ?_, fun u hu => ?_⟩
  · have hlim : Tendsto (fun δ : ℝ => J / (γ + δ)) (𝓝[>] 0) (𝓝 (J / γ)) := by
      exact (hcont hγ.ne').tendsto.comp
        (by
          have hf : Continuous (fun t : ℝ => γ + t) := by fun_prop
          simpa using (hf.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)).tendsto)
    have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < γ :=
      nhdsWithin_le_nhds (Iio_mem_nhds hγ)
    obtain ⟨δ, ⟨hδl, hδγ⟩, hδ⟩ :=
      (((hlim.eventually_const_lt hl).and hsmall).and self_mem_nhdsWithin).exists
    obtain ⟨C, hC⟩ := hbounds hδ hδγ
    have h := (hz.sub (tendsto_const_div_atTop_nhds_zero_nat C)).div_const (γ + δ)
    rw [sub_zero] at h
    filter_upwards [h.eventually_const_lt hδl, hC] with n hn hn'
    exact hn.trans hn'.1
  · have hlim : Tendsto (fun δ : ℝ => J / (γ - δ)) (𝓝[>] 0) (𝓝 (J / γ)) := by
      exact (hcont hγ.ne').tendsto.comp
        (by
          have hf : Continuous (fun t : ℝ => γ - t) := by fun_prop
          simpa using (hf.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)).tendsto)
    have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < γ :=
      nhdsWithin_le_nhds (Iio_mem_nhds hγ)
    obtain ⟨δ, ⟨hδu, hδγ⟩, hδ⟩ :=
      (((hlim.eventually_lt_const hu).and hsmall).and self_mem_nhdsWithin).exists
    obtain ⟨C, hC⟩ := hbounds hδ hδγ
    have h := ((hz.add (tendsto_const_div_atTop_nhds_zero_nat C)).div_const (γ - δ)).add
      (tendsto_const_div_atTop_nhds_zero_nat ((k : ℝ) + 2))
    rw [add_zero, add_zero] at h
    filter_upwards [h.eventually_lt_const hδu, hC] with n hn hn'
    exact hn'.2.trans_lt hn

end PlanarMapBoundaryLooptrees.RealWalk
