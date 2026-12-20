module

public import PlanarMapBoundaryLooptrees.Proofs.Corollary4.FaceLaw
public import BGW.StableTrees.RealAttractionInteger

/-! The integer form of centered stable attraction for the face degree law of Corollary 4. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open BGW.StableTrees BGW.StableTrees.Attraction
open BGW.Probability.RandomWalk BGW.Probability.RealWalk
open scoped NNReal Topology

namespace PlanarMapBoundaryLooptrees.Corollary4.R4c

variable {q : ℕ → ℝ≥0}

/-- The face law regarded as a law on the integers. -/
def faceIntegerLaw (q : ℕ → ℝ≥0) : Measure ℤ :=
  (faceDegreeLaw q).map fun j : ℕ => (j : ℤ)

/-- R4c. The integer face law is a probability. -/
theorem faceIntegerLaw_isProbability (hq : IsCriticalWeight q) :
    IsProbabilityMeasure (faceIntegerLaw q) := by
  let := R4a.faceDegreeLaw_isProbability hq
  constructor
  rw [faceIntegerLaw, Measure.map_apply (by fun_prop) MeasurableSet.univ]
  simp

/-- R4c. The integer face law has an integrable first moment. -/
theorem integrable_faceIntegerLaw (hq : IsCriticalWeight q) :
    Integrable (fun z : ℤ => (z : ℝ)) (faceIntegerLaw q) := by
  rw [faceIntegerLaw, integrable_map_measure (by fun_prop) (by fun_prop)]
  simpa only [Function.comp_def, Int.cast_natCast] using R4a.integrable_faceDegreeLaw hq

/-- The integer face law and the original face law have the same real first moment. -/
theorem mean_faceIntegerLaw :
    mean (faceIntegerLaw q) = ∫ j, (j : ℝ) ∂(faceDegreeLaw q) := by
  rw [mean, faceIntegerLaw, integral_map (by fun_prop) (by fun_prop)]
  simp only [Int.cast_natCast]

private theorem conv_map_add_const (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] (a b : ℝ) :
    (μ.map (fun x => x + a)) ∗ (ν.map (fun x => x + b)) =
      (μ ∗ ν).map (fun x => x + (a + b)) := by
  simp only [← Measure.conv_dirac]
  calc
    (μ ∗ Measure.dirac a) ∗ (ν ∗ Measure.dirac b) =
        ((μ ∗ Measure.dirac a) ∗ ν) ∗ Measure.dirac b :=
      (Measure.conv_assoc _ _ _).symm
    _ = (μ ∗ ν) ∗ (Measure.dirac a ∗ Measure.dirac b) := by
      rw [Measure.conv_assoc μ, Measure.conv_comm (Measure.dirac a) ν,
        ← Measure.conv_assoc μ, Measure.conv_assoc (μ ∗ ν)]
    _ = (μ ∗ ν) ∗ Measure.dirac (a + b) := by rw [Measure.dirac_conv_dirac]

private theorem centered_sumLaw (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (ρ : ProbabilityMeasure ℝ) (m : ℝ)
    (hρ : (ρ : Measure ℝ) = ν.map (fun z : ℤ => (z : ℝ) - m)) (n : ℕ) :
    (sumLaw ρ n : Measure ℝ) = (intWalk ν n).map (fun z : ℤ => (z : ℝ) - n * m) := by
  have shift (k : ℕ) :
      (intWalk ν k).map (fun z : ℤ => (z : ℝ) - k * m) =
        ((sumLaw (castLaw ν) k : Measure ℝ)).map (fun x => x + -(k * m)) := by
    rw [sumLaw_castLaw, Measure.map_map (by fun_prop) (by fun_prop)]
    simp only [Function.comp_def, sub_eq_add_neg]
  induction n with
  | zero =>
    rw [sumLaw_zero, intWalk, Measure.map_dirac' (by fun_prop)]
    simp
  | succ n ih =>
    have hstep : (ρ : Measure ℝ) = (castLaw ν : Measure ℝ).map (fun x => x + -m) := by
      rw [hρ]
      change _ = (ν.map (fun z : ℤ => (z : ℝ))).map (fun x => x + -m)
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      simp only [Function.comp_def, sub_eq_add_neg]
    rw [sumLaw_succ, ih, shift, hstep, conv_map_add_const, shift, sumLaw_succ]
    push_cast
    rw [add_mul, one_mul, neg_add]

/-- R4c. A centered real attraction witness for the face law gives an integer attraction
witness with the same norming and centering at the integer law's mean. -/
theorem faceIntegerLaw_isStableAttracted_of_real {α : ℝ} {B : ℕ → ℝ} (hc : IsCriticalWeight q)
    {hp : IsProbabilityMeasure ((faceDegreeLaw q).map fun j : ℕ =>
      (j : ℝ) - ∫ i, (i : ℝ) ∂(faceDegreeLaw q))}
    (hB : IsRealStableAttracted ⟨_, hp⟩ α B) :
    IsStableAttracted (faceIntegerLaw q) α (mean (faceIntegerLaw q)) B := by
  let := faceIntegerLaw_isProbability hc
  have hmap :
      ((faceDegreeLaw q).map fun j : ℕ => (j : ℝ) - ∫ i, (i : ℝ) ∂(faceDegreeLaw q)) =
        (faceIntegerLaw q).map (fun z : ℤ => (z : ℝ) - mean (faceIntegerLaw q)) := by
    rw [mean_faceIntegerLaw, faceIntegerLaw, Measure.map_map (by fun_prop) (by fun_prop)]
    simp only [Function.comp_def, Int.cast_natCast]
  refine ⟨hB.index_mem, eventually_atTop.mp hB.pos, stableLaw α, inferInstance,
    fun _ h => integral_exp_neg_mul_stableLaw hB.index_mem h.le, ?_⟩
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hB.converges
  intro f
  apply (ht f).congr
  intro n
  congr 1
  change Measure.map (fun x : ℝ => x / B n) (sumLaw ⟨_, hp⟩ n : Measure ℝ) = _
  rw [centered_sumLaw _ ⟨_, hp⟩ _ hmap, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- R4c. The non-generic critical hypothesis gives stable attraction of the integer face law
centered at its own mean. -/
theorem faceIntegerLaw_isStableAttracted {α : ℝ} (hq : IsNonGenericCritical q α) :
    ∃ B : ℕ → ℝ, IsStableAttracted (faceIntegerLaw q) α (mean (faceIntegerLaw q)) B := by
  obtain ⟨hc, -, -, _, B, hB⟩ := hq
  exact ⟨B, faceIntegerLaw_isStableAttracted_of_real hc hB⟩

end PlanarMapBoundaryLooptrees.Corollary4.R4c
