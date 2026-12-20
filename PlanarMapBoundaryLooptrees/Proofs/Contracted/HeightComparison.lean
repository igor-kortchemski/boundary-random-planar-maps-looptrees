module

public import PlanarMapBoundaryLooptrees.Proofs.Contracted.LossTransfer
import PlanarMapBoundaryLooptrees.Proofs.Common.WeakConvergence
import PlanarMapBoundaryLooptrees.Proofs.Common.ExactTreeLaw
import BGW.Looptrees.GaussianCRT
import BGW.ContinuumTrees.LeafMeasure

/-! # Uniform comparison of contracted and uncontracted heights -/

@[expose] public section

open BGW BGW.PlaneTree BGW.StableTrees BGW.Looptrees BGW.ContinuumTrees
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PlanarMapBoundaryLooptrees.Contracted

open Common
attribute [local instance] _root_.planeTreeMeasurableSpace

/-- The factor relating uncontracted loop height and tree height. -/
noncomputable def loopCoefficient (μ : PMF ℕ) : ℝ :=
  1 / 4 * ((offspringVariance μ).toReal + 4 - evenMass μ)

/-- The factor relating contracted loop height and tree height. -/
noncomputable def barCoefficient (μ : PMF ℕ) : ℝ :=
  1 / 4 * ((offspringVariance μ).toReal + evenMass μ)

/-- The expected spinal loss is the difference of the two height coefficients. -/
theorem loopCoefficient_sub_barCoefficient (μ : PMF ℕ) :
    loopCoefficient μ - barCoefficient μ = 1 - evenMass μ / 2 := by
  unfold loopCoefficient barCoefficient
  ring

/-- The uncontracted height coefficient is positive. -/
theorem loopCoefficient_pos (μ : PMF ℕ) : 0 < loopCoefficient μ := by
  have hp : evenMass μ ≤ 1 := measureReal_le_one
  unfold loopCoefficient
  linarith [ENNReal.toReal_nonneg (a := offspringVariance μ)]

/-- Nonzero finite variance gives a positive contracted height coefficient. -/
theorem barCoefficient_pos {μ : PMF ℕ}
    (hv : 0 < offspringVariance μ ∧ offspringVariance μ < ⊤) :
    0 < barCoefficient μ := by
  unfold barCoefficient
  have hp : 0 ≤ evenMass μ := measureReal_nonneg
  have hvar := ENNReal.toReal_pos hv.1.ne' hv.2.ne
  linarith

/-- The uncontracted height coefficient expressed through the Gaussian path scale. -/
theorem loopCoefficient_eq_kappa_mul_sq {μ : PMF ℕ}
    (hv : 0 < offspringVariance μ ∧ offspringVariance μ < ⊤) :
    loopCoefficient μ = kappa μ * normingFactor μ ^ 2 := by
  have hvar := ENNReal.toReal_pos hv.1.ne' hv.2.ne
  rw [normingFactor_sq, kappa, ite_eq_right hv.2.ne, loopCoefficient, evenMass]
  field_simp [hvar.ne']
  ring

private theorem coe_idxTime (τ : PlaneTree) (i : Fin τ.size) :
    (LeafMeasure.idxTime τ.size i : ℝ) = (i : ℝ) / τ.size := by
  have hn : (0 : ℝ) < τ.size := by exact_mod_cast τ.size_pos
  have h0 : 0 ≤ (i : ℝ) / τ.size := by positivity
  have h1 : (i : ℝ) / τ.size ≤ 1 :=
    (div_le_one hn).mpr (by exact_mod_cast i.isLt.le)
  simp only [LeafMeasure.idxTime, Set.coe_projIcc, min_eq_right h1, max_eq_right h0]

private theorem loopHeightPath_idxTime (B : ℕ → ℝ) (τ : PlaneTree) (i : Fin τ.size) :
    loopHeightPath B τ.size τ (LeafMeasure.idxTime τ.size i) =
      (1 / B τ.size) * loopHeight τ i := by
  have hn : (τ.size : ℝ) ≠ 0 := by exact_mod_cast τ.size_pos.ne'
  rw [loopHeightPath_apply, coe_idxTime,
    show (τ.size : ℝ) * ((i : ℝ) / τ.size) = i by field_simp [hn],
    loopHeightLin_natCast]

private theorem treeHeightPath_idxTime (B : ℕ → ℝ) (τ : PlaneTree) (i : Fin τ.size) :
    TailPair.treeHeightPath B τ.size 1 τ.toLocallyFinite (LeafMeasure.idxTime τ.size i) =
      (B τ.size / τ.size) * τ.height i := by
  have hn : (τ.size : ℝ) ≠ 0 := by exact_mod_cast τ.size_pos.ne'
  erw [TailPair.treeHeightPath_toLocallyFinite]
  change (B τ.size / τ.size) * τ.heightLin
    ((τ.size : ℝ) * (LeafMeasure.idxTime τ.size i : ℝ)) = _
  rw [coe_idxTime, show (τ.size : ℝ) * ((i : ℝ) / τ.size) = i by field_simp [hn],
    heightLin_natCast, heightSeq_of_lt _ i.isLt]

private theorem tendsto_loopHeight_error {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hv : 0 < offspringVariance μ ∧ offspringVariance μ < ⊤)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, Admissible μ (q k))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (exactPlaneTreeLaw μ (q k) : Measure PlaneTree).real
      {τ | ∃ i : Fin τ.size, ε * Real.sqrt (q k) <
        |(loopHeight τ i : ℝ) - loopCoefficient μ * τ.height i|}) atTop (𝓝 0) := by
  let a := finiteNorming μ
  let g := normingFactor μ
  let b := kappa μ
  let P (k : ℕ) := DiscreteForest.exactTreeLaw μ (q k)
  let F (k : ℕ) (τ : LocallyFinite.Tree) :=
    (ExactContour.treeContourPath a (q k) 1 τ, TailPair.treeHeightPath a (q k) 1 τ,
      loopHeightPath a (q k) (finiteTreeOrLeaf τ))
  have hg := normingFactor_pos hv
  let η := ε / g
  have hη : 0 < η := div_pos hε hg
  let D : Set (C(unitInterval, ℝ) × C(unitInterval, ℝ) × C(unitInterval, ℝ)) :=
    {p | η ≤ dist p.2.2 (b • p.2.1)}
  have hD : IsClosed D := isClosed_le continuous_const
    ((continuous_snd.comp continuous_snd).dist
      ((continuous_fst.comp continuous_snd).const_smul b))
  have hF (k : ℕ) : Measurable (F k) :=
    (ExactContour.measurable_treeContourPath a (q k) 1).prodMk
      ((TailPair.measurable_treeHeightPath a (q k) 1).prodMk
        ((measurable_from_top : Measurable (loopHeightPath a (q k))).comp measurable_finiteTreeOrLeaf))
  let da := stableDomain_finiteNorming hc hne hv.2
  have ht := tendsto_exactContourHeightLoopHeight_of_scale da hqtop hq
    ((tendsto_div_domain_sq da).comp hqtop)
  have he : (1 / 2 + (1 - evenMass μ / 4) * (2 * ((offspringVariance μ)⁻¹).toReal)) = b :=
    (kappa_eq_scale hc hne).symm
  rw [he] at ht
  change Tendsto (fun k => (P k).map (F k)) atTop _ at ht
  have hnull : (((excLaw 2).map (fun p => (p.2, p.2, b • p.2))) :
        Measure (C(unitInterval, ℝ) × C(unitInterval, ℝ) × C(unitInterval, ℝ))) D = 0 := by
    let G (p : BGW.Skorokhod.D 1 ℝ × C(unitInterval, ℝ)) := (p.2, p.2, b • p.2)
    have hG : Measurable G :=
      measurable_snd.prodMk (measurable_snd.prodMk (continuous_snd.const_smul b).measurable)
    change (↑((excLaw 2).map G) : Measure _) D = 0
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hG hD.measurableSet]
    have hpre : G ⁻¹' D = ∅ := by
      ext p
      simp [D, G, hη.not_ge]
    rw [hpre, measure_empty]
  have hlim := tendsto_measureReal_closed_null ht hD hnull
  apply squeeze_zero (fun _ => measureReal_nonneg) _ hlim
  intro k
  let E : Set PlaneTree := {τ | ∃ i : Fin τ.size, ε * Real.sqrt (q k) <
      |(loopHeight τ i : ℝ) - loopCoefficient μ * τ.height i|}
  change ((P k : Measure LocallyFinite.Tree).map finiteTreeOrLeaf).real E ≤ _
  rw [map_measureReal_apply measurable_finiteTreeOrLeaf (Set.to_countable E).measurableSet,
    ProbabilityMeasure.toMeasure_map, map_measureReal_apply (hF k) hD.measurableSet]
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [ae_exactTreeLaw_planeTree (hq k)] with τ hτ hE
  let t := finiteTreeOrLeaf τ
  obtain ⟨i, hi⟩ := hE
  have hsize : t.size = q k := hτ.2
  have htree : t.toLocallyFinite = τ := hτ.1
  let s := LeafMeasure.idxTime t.size i
  have htest := ContinuousMap.dist_apply_le_dist
    (f := loopHeightPath a (q k) t) (g := b • TailPair.treeHeightPath a (q k) 1 τ) s
  change η ≤ dist (loopHeightPath a (q k) t) (b • TailPair.treeHeightPath a (q k) 1 τ)
  apply le_trans _ htest
  rw [← hsize, ← htree, Real.dist_eq]
  change η ≤ |loopHeightPath a t.size t s - b * TailPair.treeHeightPath a t.size 1 t.toLocallyFinite s|
  rw [loopHeightPath_idxTime a t i, treeHeightPath_idxTime a t i]
  change η ≤ |(1 / a t.size) * loopHeight t i - b * (a t.size / t.size * t.height i)|
  have hts : (0 : ℝ) < t.size := by exact_mod_cast t.size_pos
  have hx : 0 < Real.sqrt (t.size : ℝ) := Real.sqrt_pos.mpr hts
  have ha : 0 < a t.size := mul_pos hg hx
  have hrew : (1 / a t.size) * (loopHeight t i : ℝ) - b * (a t.size / t.size * t.height i) =
      ((loopHeight t i : ℝ) - loopCoefficient μ * t.height i) / a t.size := by
    rw [loopCoefficient_eq_kappa_mul_sq hv]
    change _ = (_ - b * g ^ 2 * t.height i) / a t.size
    have hac : a t.size ^ 2 = g ^ 2 * t.size := by
      change (g * Real.sqrt t.size) ^ 2 = _
      rw [mul_pow, Real.sq_sqrt hts.le]
    field_simp [ha.ne', hts.ne']
    linear_combination (-b * (t.height i : ℝ)) * hac
  rw [hrew, abs_div, abs_of_pos ha, le_div_iff₀ ha]
  have hηa : η * a t.size = ε * Real.sqrt (q k) := by
    change ε / g * (g * Real.sqrt t.size) = _
    rw [hsize]
    rw [← mul_assoc, div_mul_cancel₀ _ (show g ≠ 0 from hg.ne')]
  rw [hηa]
  exact hi.le

/-- Uniformly over all vertices, the two loop heights agree after multiplying
the uncontracted height by the ratio of their limiting coefficients. -/
theorem tendsto_barHeight_comparison {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hv : 0 < offspringVariance μ ∧ offspringVariance μ < ⊤)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, Admissible μ (q k))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (exactPlaneTreeLaw μ (q k) : Measure PlaneTree).real
      {τ | ∃ i : Fin τ.size, ε * Real.sqrt (q k) <
        |(barHeight τ (τ.dfsEquiv i).1 : ℝ) - (barCoefficient μ / loopCoefficient μ) *
          loopHeight τ i|}) atTop (𝓝 0) := by
  let c := loopCoefficient μ
  let d := barCoefficient μ / c
  let m := 1 - evenMass μ / 2
  have hc0 := loopCoefficient_pos μ
  have hm : (1 - d) * c = m := by
    have h := loopCoefficient_sub_barCoefficient μ
    dsimp [d, c, m]
    field_simp [hc0.ne']
    linarith
  let δ := ε / (1 + |1 - d|)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδe : (1 + |1 - d|) * δ = ε := by
    dsimp [δ]
    field_simp
  let A (k : ℕ) : Set PlaneTree := {τ | ∃ i : Fin τ.size, δ * Real.sqrt (q k) <
    |(loopHeight τ i : ℝ) - c * τ.height i|}
  let B (k : ℕ) : Set PlaneTree := {τ | ∃ i : Fin τ.size, δ * Real.sqrt (q k) <
    |(lossHeight τ (τ.dfsEquiv i).1 : ℝ) - m * τ.height i|}
  have htA := tendsto_loopHeight_error hc hne hv hqtop hq hδ
  have htB := tendsto_uniform_loss_error hc hne hv hqtop hq hδ
  change Tendsto (fun k => (exactPlaneTreeLaw μ (q k) : Measure PlaneTree).real (A k)) atTop _ at htA
  change Tendsto (fun k => (exactPlaneTreeLaw μ (q k) : Measure PlaneTree).real (B k)) atTop _ at htB
  have ht := htA.add htB
  rw [add_zero] at ht
  apply squeeze_zero (fun _ => measureReal_nonneg) _ ht
  intro k
  refine (measureReal_mono (s₂ := A k ∪ B k) ?_).trans (measureReal_union_le _ _)
  rintro τ ⟨i, hi⟩
  by_contra hb
  have hA : |(loopHeight τ i : ℝ) - c * τ.height i| ≤ δ * Real.sqrt (q k) :=
    le_of_not_gt (fun h => hb (Or.inl ⟨i, h⟩))
  have hB : |(lossHeight τ (τ.dfsEquiv i).1 : ℝ) - m * τ.height i| ≤ δ * Real.sqrt (q k) :=
    le_of_not_gt (fun h => hb (Or.inr ⟨i, h⟩))
  have hsum : (loopHeight τ i : ℝ) =
      (barHeight τ (τ.dfsEquiv i).1 : ℝ) + lossHeight τ (τ.dfsEquiv i).1 := by
    exact_mod_cast loopHeight_eq_barHeight_add_lossHeight τ i
  have hrew : (barHeight τ (τ.dfsEquiv i).1 : ℝ) - d * loopHeight τ i =
      (1 - d) * ((loopHeight τ i : ℝ) - c * τ.height i) -
        ((lossHeight τ (τ.dfsEquiv i).1 : ℝ) - m * τ.height i) := by
    rw [← hm]
    linear_combination -hsum
  apply (not_lt_of_ge _) hi
  change |(barHeight τ (τ.dfsEquiv i).1 : ℝ) - d * loopHeight τ i| ≤ _
  rw [hrew]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  calc
    _ ≤ |1 - d| * (δ * Real.sqrt (q k)) + δ * Real.sqrt (q k) :=
      add_le_add (mul_le_mul_of_nonneg_left hA (abs_nonneg _)) hB
    _ = _ := by rw [← hδe]; ring

end PlanarMapBoundaryLooptrees.Contracted
