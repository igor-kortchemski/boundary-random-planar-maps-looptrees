module

public import PlanarMapBoundaryLooptrees.Defs.Offspring
public import PlanarMapBoundaryLooptrees.Defs.Trunk
public import BGW.Looptrees.GaussianIdentification
public import BGW.Looptrees.LoopHeight
import PlanarMapBoundaryLooptrees.Proofs.Gaussian.MarkedWalk
import PlanarMapBoundaryLooptrees.Proofs.Gaussian.MarkedResidual
import PlanarMapBoundaryLooptrees.Proofs.Common.Norming

@[expose] public section

open BGW BGW.StableTrees BGW.Looptrees Filter MeasureTheory
open scoped Topology

namespace PlanarMapBoundaryLooptrees

namespace Lemma17

attribute [local instance] _root_.planeTreeMeasurableSpace
open Common

private theorem ae_right_branching_eq_walk {μ : PMF ℕ} {n : ℕ} (hn : Admissible μ n) :
    ∀ᵐ p ∂uniformMarkedTreeLaw μ n,
      (((markedTrunkSteps p).map spineRight).sum : ℝ) = p.1.lukasiewicz p.2 := by
  filter_upwards [ae_uniformMarkedTreeLaw_size hn] with p hp
  have hi : p.2 < p.1.size := hp.1.symm ▸ hp.2
  rw [markedTrunkSteps, dite_eq_left hi]
  simpa only [Int.cast_natCast, Fin.val_mk] using
    (congrArg (fun z : ℤ => (z : ℝ)) (lukasiewicz_eq_sum_trunkSteps p.1 ⟨p.2, hi⟩)).symm

private theorem tendsto_spinal_ratio_subseq {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    {B : ℕ → ℝ} (hB : GaussianNorming μ B)
    {q : ℕ → ℕ} (htop : Tendsto q atTop atTop) (hq : ∀ k, Admissible μ (q k))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (uniformMarkedTreeLaw μ (q k)).real {p |
      ε < |(loopHeight p.1 p.2 : ℝ) / (((markedTrunkSteps p).map spineRight).sum : ℝ) - kappa μ|})
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨c, hc', hs⟩ := eventually_markedWalk_small hc hne hB htop hq (half_pos hη)
  have ht := Lemma15.tendsto_marked_residual_subseq hc hne hB htop hq (mul_pos hε hc')
  filter_upwards [hs, ht.eventually_lt_const (half_pos hη), htop.eventually hB.pos]
    with k hsk htk hBk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  let := isProbabilityMeasure_uniformMarkedTreeLaw μ (admissible_pos (hq k))
  let A := {p : PlaneTree × ℕ | (p.1.lukasiewicz p.2 : ℝ) / B (q k) ≤ c}
  let C := {p : PlaneTree × ℕ | ε * c <
    |(loopHeight p.1 p.2 : ℝ) - kappa μ * p.1.lukasiewicz p.2| / B (q k)}
  refine ((ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono_ae (t := A ∪ C) ?_)).trans (measureReal_union_le _ _)).trans_lt
    (by change _ + _ < η; exact (add_lt_add hsk htk).trans_eq (add_halves η))
  filter_upwards [ae_right_branching_eq_walk (hq k)] with p hp
  intro hbad
  by_contra hb
  have hW : c < (p.1.lukasiewicz p.2 : ℝ) / B (q k) :=
    lt_of_not_ge (fun h => hb (Or.inl h))
  have hR : |(loopHeight p.1 p.2 : ℝ) - kappa μ * p.1.lukasiewicz p.2| / B (q k) ≤ ε * c :=
    le_of_not_gt (fun h => hb (Or.inr h))
  have hpos : 0 < (p.1.lukasiewicz p.2 : ℝ) :=
    (div_pos_iff_of_pos_right hBk).mp (hc'.trans hW)
  change ε < |(loopHeight p.1 p.2 : ℝ) / _ - kappa μ| at hbad
  rw [hp, div_sub' hpos.ne', abs_div, abs_of_pos hpos] at hbad
  have hlarge := (lt_div_iff₀ hpos).mp hbad
  have hle := (div_le_iff₀ hBk).mp hR
  have hgt := (lt_div_iff₀ hBk).mp hW
  rw [mul_comm (p.1.lukasiewicz p.2 : ℝ) (kappa μ)] at hlarge
  have hgt' : ε * c * B (q k) < ε * (p.1.lukasiewicz p.2 : ℝ) := by
    rw [mul_assoc]
    exact mul_lt_mul_of_pos_left hgt hε
  exact (not_lt_of_ge hle) (hgt'.trans hlarge)

end Lemma17

/-- Proof of Lemma 17 (lem:SpinalDecomposition). -/
theorem lemma17_proof (μ : PMF ℕ) (_hμ : OffspringAssumptions μ) (_hc : IsCritical μ)
    (B : ℕ → ℝ) (_hB : GaussianNorming μ B) :
    ∀ ε > (0 : ℝ), Tendsto (fun n => (uniformMarkedTreeLaw μ n).real {q |
      ε < |(loopHeight q.1 q.2 : ℝ) /
        (((markedTrunkSteps q).map spineRight).sum : ℝ) - kappa μ|})
      atTop (𝓝 0) := by
  intro ε hε
  have hne := Common.offspring_ne_one _hμ
  obtain ⟨a, ha, _⟩ := Common.exists_domain_ratio _hc hne _hB
  exact Common.tendsto_of_admissible_subseq (Common.eventually_admissible ha _hμ.aperiodic)
    (fun _ htop hq => Lemma17.tendsto_spinal_ratio_subseq _hc hne _hB htop hq hε)

end PlanarMapBoundaryLooptrees
