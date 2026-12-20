module

public import PlanarMapBoundaryLooptrees.Proofs.Contracted.Distance
public import PlanarMapBoundaryLooptrees.Defs.Geometry

/-! # Comparison of contracted and uncontracted metric spaces -/

@[expose] public section

open BGW BGW.PlaneTree BGW.Looptrees BGW.MetricMeasure GromovHausdorff Set

namespace PlanarMapBoundaryLooptrees.Contracted

/-- A bound on the height discrepancy at every rank gives a distortion bound
for the canonical quotient correspondence. -/
theorem abs_dist_toContracted_sub_mul_dist_le (τ : PlaneTree) {d e : ℝ} (hd : 0 ≤ d)
    (he : ∀ i : Fin τ.size, |(barHeight τ (τ.dfsEquiv i).1 : ℝ) - d * loopHeight τ i| ≤ e)
    (x y : LoopPrimePoint τ) :
    |dist (toContracted τ x) (toContracted τ y) - d * dist x y| ≤
      (1 + d) * τ.maxDegree + 4 * e := by
  let i := τ.dfsEquiv.symm x.val
  let j := τ.dfsEquiv.symm y.val
  let w : τ.Vertex := ⟨lca x.val.1 y.val.1, isVertex_lca x.val.2 y.val.2⟩
  let m := τ.dfsEquiv.symm w
  have hi : τ.dfsEquiv i = x.val := τ.dfsEquiv.apply_symm_apply _
  have hj : τ.dfsEquiv j = y.val := τ.dfsEquiv.apply_symm_apply _
  have hm : τ.dfsEquiv m = w := τ.dfsEquiv.apply_symm_apply _
  have hbar := abs_dist_toContracted_sub_barHeight_lca_le_maxDegree x y
  have hc := abs_dist_loopPrime_sub_loopHeight_lca_le_maxDegree τ i j m (by rw [hi, hj, hm])
  rw [hi, hj, ← dist_loopPrime_eq] at hc
  have hscaled := mul_le_mul_of_nonneg_left hc hd
  rw [← abs_of_nonneg hd, ← abs_mul, mul_sub, abs_of_nonneg hd] at hscaled
  have h₁ := abs_le.mp (he i)
  have h₂ := abs_le.mp (he j)
  have h₃ := abs_le.mp (he m)
  rw [hi] at h₁
  rw [hj] at h₂
  rw [hm] at h₃
  have hw : w.1 = lca x.val.1 y.val.1 := rfl
  rw [hw] at h₃
  obtain ⟨hbar₁, hbar₂⟩ := abs_le.mp hbar
  obtain ⟨hc₁, hc₂⟩ := abs_le.mp hscaled
  rw [abs_le]
  constructor <;> linarith

/-- A uniform height discrepancy controls the GH distance after scaling both
looptrees, with the factor d applied to the uncontracted metric. -/
theorem dist_loopBarGH_loopGH_le (τ : PlaneTree) {a d e : ℝ} (ha : 0 < a) (hd : 0 < d)
    (he : ∀ i : Fin τ.size, |(barHeight τ (τ.dfsEquiv i).1 : ℝ) - d * loopHeight τ i| ≤ e) :
    dist (loopBarGH a τ) (loopGH (a * d) τ) ≤ a * ((1 + d) * τ.maxDegree + 4 * e) := by
  let sc : Ioi (0 : ℝ) := ⟨a, ha⟩
  let sd : Ioi (0 : ℝ) := ⟨a * d, mul_pos ha hd⟩
  rw [loopBarGH, dite_eq_left ha, loopGH, dite_eq_left (mul_pos ha hd), dist_comm]
  change ghDist (ScaledMetric sd (LoopPrimePoint τ)) (ScaledMetric sc (ContractedLoopPoint τ)) ≤ _
  let f (x : ScaledMetric sd (LoopPrimePoint τ)) :
      ScaledMetric sc (ContractedLoopPoint τ) :=
    ScaledMetric.toScaled sc (toContracted τ (ScaledMetric.ofScaled sd x))
  have hs : Function.Surjective f :=
    (ScaledMetric.equiv sc _).surjective.comp
      ((toContracted_surjective τ).comp (ScaledMetric.equiv sd _).symm.surjective)
  let ε := a * ((1 + d) * (τ.maxDegree : ℝ) + 4 * e)
  have hε : 0 ≤ ε := by
    have := (abs_nonneg _).trans (he ⟨0, τ.size_pos⟩)
    dsimp [ε]
    positivity
  have hgh := ghDist_le_of_approx_subsets (s := Set.univ)
    (fun x : (Set.univ : Set (ScaledMetric sd (LoopPrimePoint τ))) => f x.1)
    (ε₁ := 0) (ε₂ := ε) (ε₃ := 0)
    (by intro x; exact ⟨x, Set.mem_univ _, by simp⟩)
    (by
      intro y
      obtain ⟨x, rfl⟩ := hs y
      exact ⟨⟨x, Set.mem_univ _⟩, by simp⟩)
    (by
      intro x y
      let u := ScaledMetric.ofScaled sd x.1
      let v := ScaledMetric.ofScaled sd y.1
      change |(a * d) * dist u v - a * dist (toContracted τ u) (toContracted τ v)| ≤ ε
      rw [mul_assoc, ← mul_sub, abs_mul, abs_of_pos ha, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left
        (abs_dist_toContracted_sub_mul_dist_le τ hd.le he u v) ha.le)
  change _ ≤ ε
  linarith

end PlanarMapBoundaryLooptrees.Contracted
