module

public import PlanarMapBoundaryLooptrees.Defs.Trunk
public import PlanarMapBoundaryLooptrees.Proofs.Common.ExactTreeLaw
public import BGW.ContinuumTrees.LeafMeasure
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

@[expose] public section

open BGW BGW.StableTrees BGW.Looptrees BGW.ContinuumTrees
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace PlanarMapBoundaryLooptrees.Common

attribute [local instance] _root_.planeTreeMeasurableSpace

/-- At each positive size the law of the uniform DFS rank is a probability. -/
theorem isProbabilityMeasure_uniformRank {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (uniformOn (Iio n)) :=
  isProbabilityMeasure_uniformOn (finite_Iio n) ⟨0, hn⟩

/-- Exact-size marking is a probability law for positive sizes. -/
theorem isProbabilityMeasure_uniformMarkedTreeLaw (μ : PMF ℕ) {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (uniformMarkedTreeLaw μ n) := by
  let :=  isProbabilityMeasure_uniformRank hn
  unfold uniformMarkedTreeLaw
  infer_instance

/-- The uniform DFS rank is almost surely less than the sampled tree size. -/
theorem ae_uniformMarkedTreeLaw_size {μ : PMF ℕ} {n : ℕ} (hn : Admissible μ n) :
    ∀ᵐ q ∂uniformMarkedTreeLaw μ n, q.1.size = n ∧ q.2 < n := by
  unfold uniformMarkedTreeLaw
  apply (Measure.ae_prod_iff_ae_ae (Set.to_countable _).measurableSet).mpr
  filter_upwards [ae_exactPlaneTreeLaw_size hn] with τ hτ
  filter_upwards [ae_cond_mem (μ := Measure.count) (measurableSet_Iio (a := n))] with i hi
  exact ⟨hτ, hi⟩

/-- The quantile of a uniform continuous time is the uniform discrete rank. -/
theorem map_rank_eq_uniformOn {n : ℕ} (hn : 0 < n) :
    (volume : Measure unitInterval).map (LeafMeasure.rank n) = uniformOn (Iio n) := by
  classical
  rw [LeafMeasure.map_rank_volume_nat n hn, show (Iio n : Set ℕ) = (Finset.range n : Set ℕ)
    from by ext i; simp]
  apply Measure.ext_of_singleton
  intro i
  have hu := uniformOn_apply_finset (s := Finset.range n) (t := {i})
  rw [Finset.coe_singleton] at hu
  rw [hu]
  by_cases hi : i ∈ Finset.range n
  · have he : (Finset.range n ∩ {i}) = {i} := by
      ext j
      simp only [Finset.mem_inter, Finset.mem_singleton]
      exact ⟨And.right, fun h => ⟨h.symm ▸ hi, h⟩⟩
    simp [he, hi, Measure.dirac_apply', Pi.single_apply, eq_comm, one_div]
  · have he : (Finset.range n ∩ {i}) = ∅ := by
      ext j
      simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨hj, rfl⟩
      exact hi hj
    simp [he, hi, Measure.dirac_apply', Pi.single_apply, eq_comm]

/-- The uniform marked law is obtained by pushing forward an independent uniform time. -/
theorem map_rank_eq_uniformMarkedTreeLaw (μ : PMF ℕ) {n : ℕ} (hn : 0 < n) :
    ((exactPlaneTreeLaw μ n : Measure PlaneTree).prod (volume : Measure unitInterval)).map
      (fun p => (p.1, LeafMeasure.rank n p.2)) = uniformMarkedTreeLaw μ n := by
  unfold uniformMarkedTreeLaw
  rw [← map_rank_eq_uniformOn hn]
  have h := (Measure.map_prod_map (exactPlaneTreeLaw μ n : Measure PlaneTree)
    (volume : Measure unitInterval) measurable_id (LeafMeasure.measurable_rank n)).symm
  rw [Measure.map_id] at h
  exact h

/-- The probability of a tree-only event under uniform marking is its exact tree probability. -/
theorem uniformMarkedTreeLaw_real_fst (μ : PMF ℕ) {n : ℕ} (hn : 0 < n) (A : Set PlaneTree) :
    (uniformMarkedTreeLaw μ n).real (Prod.fst ⁻¹' A) =
      (exactPlaneTreeLaw μ n : Measure PlaneTree).real A := by
  let :=  isProbabilityMeasure_uniformRank hn
  rw [uniformMarkedTreeLaw, show Prod.fst ⁻¹' A = A ×ˢ (univ : Set ℕ) from by ext; simp,
    measureReal_prod_prod]
  simp [measureReal_def]

end PlanarMapBoundaryLooptrees.Common
