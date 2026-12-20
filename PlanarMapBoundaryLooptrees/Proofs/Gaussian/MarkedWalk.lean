module

public import PlanarMapBoundaryLooptrees.Proofs.Common.MarkedTreeLaw
public import PlanarMapBoundaryLooptrees.Defs.Offspring
import PlanarMapBoundaryLooptrees.Proofs.Gaussian.WalkHeightContour
import PlanarMapBoundaryLooptrees.Proofs.Common.PathScaling
import PlanarMapBoundaryLooptrees.Proofs.Common.WeakConvergence
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Portmanteau
import BGW.StableTrees.BrownianPair

@[expose] public section

open BGW BGW.Looptrees BGW.StableTrees BGW.ContinuumTrees BGW.Skorokhod Filter MeasureTheory Set
open scoped ENNReal Topology

namespace PlanarMapBoundaryLooptrees.Lemma17

attribute [local instance] _root_.planeTreeMeasurableSpace

open Common
local notation "Path" => C(unitInterval, ℝ)

private noncomputable def uniformTime : ProbabilityMeasure unitInterval :=
  ⟨volume, inferInstance⟩

private noncomputable def meshTime (n : ℕ) (s : unitInterval) : unitInterval :=
  LeafMeasure.idxTime n (LeafMeasure.rank n s)

private theorem measurable_meshTime (n : ℕ) : Measurable (meshTime n) :=
  (measurable_of_countable (LeafMeasure.idxTime n)).comp (LeafMeasure.measurable_rank n)

private theorem tendsto_meshTimeLaw {q : ℕ → ℕ} (htop : Tendsto q atTop atTop)
    (hq : ∀ k, 0 < q k) :
    Tendsto (fun k => uniformTime.map (meshTime (q k))) atTop (𝓝 uniformTime) := by
  apply BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability (fun _ => uniformTime)
    (G := fun _ => id) (fun _ => measurable_meshTime _) (fun _ => measurable_id)
  · intro ε hε
    have hlim : Tendsto (fun k => 1 / (q k : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.comp htop
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hlim.eventually_lt_const hε] with k hk
    have he (s : unitInterval) : dist (meshTime (q k) s) s ≤ 1 / (q k : ℝ) := by
      change dist (LeafMeasure.idxTime (q k) (LeafMeasure.rank (q k) s) : ℝ) (s : ℝ) ≤ _
      let i : Fin (q k) := ⟨LeafMeasure.rank (q k) s, LeafMeasure.rank_lt _ (hq k) s⟩
      rw [Real.dist_eq]
      have hcoe : (LeafMeasure.idxTime (q k) (LeafMeasure.rank (q k) s) : ℝ) =
          (LeafMeasure.rank (q k) s : ℝ) / q k := by
        have h0 : (0 : ℝ) ≤ (i : ℕ) / (q k : ℝ) := by positivity
        have h1 : (i : ℕ) / (q k : ℝ) ≤ 1 :=
          (div_le_one (by exact_mod_cast hq k)).mpr (by exact_mod_cast i.isLt.le)
        change (LeafMeasure.idxTime (q k) (i : ℕ) : ℝ) = (i : ℕ) / (q k : ℝ)
        simp only [LeafMeasure.idxTime, Set.coe_projIcc, min_eq_right h1, max_eq_right h0]
      rw [hcoe]
      exact LeafMeasure.abs_rank_div_sub_time_le _ (hq k) s
    have hset : {ω : unitInterval | ε < dist (meshTime (q k) ω) (id ω)} = ∅ := by
      ext s
      simp only [mem_ofPred_eq, id_eq, mem_empty_iff_false, iff_false]
      exact not_lt_of_ge ((he s).trans hk.le)
    rw [hset, measureReal_empty]
  · have hid : uniformTime.map id = uniformTime :=
      ProbabilityMeasure.toMeasure_injective Measure.map_id
    simpa only [hid] using (tendsto_const_nhds (x := uniformTime))

/-- The probability law of the exact-size Łukasiewicz path evaluated at the independent mark. -/
noncomputable def markedWalkLaw (μ : PMF ℕ) (B : ℕ → ℝ) (n : ℕ) (hn : 0 < n) :
    ProbabilityMeasure ℝ :=
  ProbabilityMeasure.map
    (⟨uniformMarkedTreeLaw μ n, isProbabilityMeasure_uniformMarkedTreeLaw μ hn⟩ :
      ProbabilityMeasure (PlaneTree × ℕ)) (fun p => (p.1.lukasiewicz p.2 : ℝ) / B n)

private def evalPath (p : Path × unitInterval) : ℝ := p.1 p.2

private theorem continuous_evalPath : Continuous evalPath := continuous_eval

private noncomputable def limitWalkLaw : ProbabilityMeasure ℝ :=
  (((excLaw 2).map Prod.snd).prod uniformTime).map evalPath

private theorem markedWalkLaw_eq {μ : PMF ℕ} (B : ℕ → ℝ) {n : ℕ} (hn : Admissible μ n) :
    markedWalkLaw μ B n (admissible_pos hn) =
      (((exactPlaneTreeLaw μ n).map (lukasiewiczPath B n)).prod
        (uniformTime.map (meshTime n))).map evalPath := by
  let P := (exactPlaneTreeLaw μ n).prod uniformTime
  let r : PlaneTree × unitInterval → PlaneTree × ℕ := fun p => (p.1, LeafMeasure.rank n p.2)
  let F : PlaneTree × ℕ → ℝ := fun p => (p.1.lukasiewicz p.2 : ℝ) / B n
  let f := lukasiewiczPath B n
  have hr : Measurable r := measurable_fst.prodMk ((LeafMeasure.measurable_rank n).comp measurable_snd)
  have hF : Measurable F := measurable_of_countable _
  have hf : Measurable f := measurable_from_top
  have hU : (⟨uniformMarkedTreeLaw μ n, isProbabilityMeasure_uniformMarkedTreeLaw μ
      (admissible_pos hn)⟩ : ProbabilityMeasure (PlaneTree × ℕ)) = P.map r :=
    ProbabilityMeasure.toMeasure_injective (map_rank_eq_uniformMarkedTreeLaw μ (admissible_pos hn)).symm
  unfold markedWalkLaw
  rw [hU, probability_map_comp _ hr hF, ProbabilityMeasure.map_prod_map _ _ hf (measurable_meshTime n),
    probability_map_comp _ (hf.prodMap (measurable_meshTime n)) continuous_evalPath.measurable]
  apply probability_map_congr
  have hs : ∀ᵐ p ∂(P : Measure (PlaneTree × unitInterval)), p.1.size = n := by
    apply (Measure.ae_prod_iff_ae_ae
      (measurable_fst (Set.to_countable {t : PlaneTree | t.size = n}).measurableSet)).mpr
    filter_upwards [ae_exactPlaneTreeLaw_size hn] with τ hτ
    exact ae_of_all _ fun _ => hτ
  filter_upwards [hs] with p hp
  let i : Fin p.1.size := ⟨LeafMeasure.rank n p.2, hp ▸ LeafMeasure.rank_lt n (admissible_pos hn) p.2⟩
  have hi := Proposition14.lukasiewiczPath_idxTime B p.1 i
  have hj : (i : ℕ) = LeafMeasure.rank n p.2 := rfl
  rw [hj, hp] at hi
  exact hi.symm

private theorem tendsto_markedWalkLaw {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    {B : ℕ → ℝ} (hB : GaussianNorming μ B)
    {q : ℕ → ℕ} (htop : Tendsto q atTop atTop) (hq : ∀ k, Admissible μ (q k)) :
    Tendsto (fun k => markedWalkLaw μ B (q k) (admissible_pos (hq k))) atTop (𝓝 limitWalkLaw) := by
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (Proposition14.walkHeightContour_subseq hc hne hB htop hq) continuous_fst
  have he (k : ℕ) : (walkHeightContourLaw μ B (q k)).map Prod.fst =
      (exactPlaneTreeLaw μ (q k)).map (lukasiewiczPath B (q k)) := by
    unfold walkHeightContourLaw exactPlaneTreeLaw
    let n := q k
    have hf : Measurable (fun τ : LocallyFinite.Tree => (lukasiewiczPath B n (finiteTreeOrLeaf τ),
        TailPair.treeHeightPath B n 1 τ, ExactContour.treeContourPath B n 1 τ)) :=
      ((measurable_from_top : Measurable (lukasiewiczPath B n)).comp measurable_finiteTreeOrLeaf).prodMk
        ((TailPair.measurable_treeHeightPath B n 1).prodMk (ExactContour.measurable_treeContourPath B n 1))
    erw [probability_map_comp _ hf measurable_fst,
      probability_map_comp _ measurable_finiteTreeOrLeaf measurable_from_top]
    rfl
  have hQ : (excursionTripleLaw (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2)).map Prod.fst =
      (excLaw 2).map Prod.snd := by
    unfold excursionTripleLaw
    have cm : Continuous (fun e : Path => Real.sqrt 2 • e) := continuous_const_smul (Real.sqrt 2)
    rw [probability_map_comp _ (cm.measurable.prodMk (cm.measurable.prodMk cm.measurable))
      measurable_fst, BrownianIdentification.excLaw_two_map_snd]
    rfl
  rw [hQ] at ht
  have hprod := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    ((ht.congr he).prodMk_nhds (tendsto_meshTimeLaw htop (fun k => admissible_pos (hq k))))
  have hlim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hprod continuous_evalPath
  exact hlim.congr (fun k => (markedWalkLaw_eq B (hq k)).symm)

private theorem ae_limitWalkLaw_pos : ∀ᵐ x ∂(limitWalkLaw : Measure ℝ), 0 < x := by
  let e : (D 1 ℝ × Path) × unitInterval → ℝ := fun p => p.1.2 p.2
  have hm : Measurable e := continuous_evalPath.measurable.comp
    (measurable_fst.snd.prodMk measurable_snd)
  have he : limitWalkLaw = ((excLaw 2).prod uniformTime).map e := by
    unfold limitWalkLaw
    have hi : uniformTime.map id = uniformTime :=
      ProbabilityMeasure.toMeasure_injective Measure.map_id
    conv_lhs => rw [← hi]
    rw [ProbabilityMeasure.map_prod_map _ _ measurable_snd measurable_id,
      probability_map_comp _ (measurable_snd.prodMap measurable_id) continuous_evalPath.measurable]
    rfl
  rw [he, ProbabilityMeasure.toMeasure_map, ae_map_iff hm.aemeasurable measurableSet_Ioi]
  refine (Measure.ae_prod_iff_ae_ae (hm measurableSet_Ioi)).mpr ?_
  filter_upwards [excLaw_height_endpoints_pos (θ := 2) (by norm_num)] with z hz
  have h0 : ∀ᵐ t ∂(volume : Measure unitInterval), t ∉ ({0} : Set unitInterval) :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton 0)
  have h1 : ∀ᵐ t ∂(volume : Measure unitInterval), t ∉ ({1} : Set unitInterval) :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton 1)
  change ∀ᵐ t ∂(volume : Measure unitInterval), 0 < e (z, t)
  filter_upwards [h0, h1] with t ht0 ht1
  apply hz.2.2 t
  · exact lt_of_le_of_ne t.2.1 (fun h => ht0 (Subtype.ext h.symm))
  · exact lt_of_le_of_ne t.2.2 (fun h => ht1 (Subtype.ext h))

/-- The normalized Łukasiewicz value at the uniform mark is bounded away from zero in probability. -/
theorem eventually_markedWalk_small {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    {B : ℕ → ℝ} (hB : GaussianNorming μ B)
    {q : ℕ → ℕ} (htop : Tendsto q atTop atTop) (hq : ∀ k, Admissible μ (q k))
    {η : ℝ} (hη : 0 < η) :
    ∃ c > (0 : ℝ), ∀ᶠ k in atTop, (uniformMarkedTreeLaw μ (q k)).real
      {p | (p.1.lukasiewicz p.2 : ℝ) / B (q k) ≤ c} < η := by
  let A : ℕ → Set ℝ := fun m => Iic (1 / ((m : ℝ) + 1))
  let Q : Measure ℝ := limitWalkLaw
  have hz : Q (⋂ m, A m) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ae_limitWalkLaw_pos] with x hx
    have ht : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) := by
      have h : Tendsto (fun m : ℕ => 1 / (m : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      refine (h.comp (tendsto_add_atTop_nat 1)).congr (fun m => ?_)
      change 1 / (((m + 1 : ℕ) : ℝ)) = _
      rw [Nat.cast_add, Nat.cast_one]
    obtain ⟨m, hm⟩ := (ht.eventually_lt_const hx).exists
    exact fun h => not_le_of_gt hm (mem_iInter.mp h m)
  have hanti : Antitone A := by
    intro m k hmk x hx
    exact hx.trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmk 1))
  have ht := tendsto_measure_iInter_atTop (μ := Q)
    (s := A) (fun _ => measurableSet_Iic.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [hz] at ht
  obtain ⟨m, hm⟩ := (ht.eventually_lt_const (ENNReal.ofReal_pos.mpr hη)).exists
  let c : ℝ := 1 / ((m : ℝ) + 1)
  refine ⟨c, by dsimp [c]; positivity, ?_⟩
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    (tendsto_markedWalkLaw hc hne hB htop hq) (isClosed_Iic (a := c))
  filter_upwards [eventually_lt_of_limsup_lt (hlim.trans_lt hm)] with k hk
  have hreal := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hk
  rw [ENNReal.toReal_ofReal hη.le] at hreal
  change (Measure.map (fun p : PlaneTree × ℕ => (p.1.lukasiewicz p.2 : ℝ) / B (q k))
    (uniformMarkedTreeLaw μ (q k))).real (Iic c) < η at hreal
  rw [map_measureReal_apply (measurable_of_countable _ : Measurable
    (fun p : PlaneTree × ℕ => (p.1.lukasiewicz p.2 : ℝ) / B (q k))) measurableSet_Iic] at hreal
  exact hreal

end PlanarMapBoundaryLooptrees.Lemma17
