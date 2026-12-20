module

public import PlanarMapBoundaryLooptrees.Defs.Maps
public import PlanarMapBoundaryLooptrees.Defs.Offspring
public import PlanarMapBoundaryLooptrees.Defs.Coding
public import PlanarMapBoundaryLooptrees.Defs.NegativeDrift
public import PlanarMapBoundaryLooptrees.Defs.Skorokhod
public import PlanarMapBoundaryLooptrees.Defs.Trunk
public import PlanarMapBoundaryLooptrees.Defs.Geometry

/-!
# Proof of `exactPerimeterLaw_eq_cond`

Helper lemmas for the proof of `exactPerimeterLaw_eq_cond`, whose statement is in
`PlanarMapBoundaryLooptrees/Statements/Lemma19.lean`.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal PlanarMapBoundaryLooptrees

namespace PlanarMapBoundaryLooptrees

private theorem mapBoltzmannMeasure_restrict_perimeterEvent_zero (q : ℕ → ℝ≥0) :
    (mapBoltzmannMeasure q).restrict (perimeterEvent 0) =
      (ric17FreePerimeterMeasure q 1).restrict (perimeterEvent 0) := by
  ext s hs
  rw [Measure.restrict_apply hs, ScoopLaw.mapBoltzmannMeasure_apply_tsum _ _ (by trivial),
    Measure.restrict_apply hs, ScoopLaw.ric17FreePerimeterMeasure_apply_tsum _ _ _ (by trivial)]
  apply tsum_congr
  intro M
  cases M with
  | none => simp [ric17FreePerimeterWeight]
  | some M =>
      have hM : some M ∉ perimeterEvent 0 := by
        rw [perimeterEvent_zero]
        simp
      simp [hM]

private theorem mapBoltzmannMeasure_restrict_perimeterEvent_pos (q : ℕ → ℝ≥0) {k : ℕ}
    (hk : 0 < k) :
    (mapBoltzmannMeasure q).restrict (perimeterEvent k) =
      (q k : ℝ≥0∞) • (ric17FreePerimeterMeasure q 1).restrict (perimeterEvent k) := by
  ext s hs
  rw [Measure.restrict_apply hs, ScoopLaw.mapBoltzmannMeasure_apply_tsum _ _ (by trivial),
    Measure.smul_apply, Measure.restrict_apply hs,
    ScoopLaw.ric17FreePerimeterMeasure_apply_tsum _ _ _ (by trivial), smul_eq_mul,
    ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro M
  cases M with
  | none => simp [hk.ne']
  | some M =>
      by_cases hM : some M ∈ perimeterEvent k
      · have hp : M.2.perimeter = 2 * k := (some_mem_perimeterEvent k M).mp hM
        have hw : (boundaryMapWeight q M.2 : ℝ≥0∞) = (q k : ℝ≥0∞) * fillingWeight q M := by
          rw [← mapWeight_some, ScoopLaw.mapWeight_eq_rootFaceWeight_mul_fillingWeight,
            rootFaceWeight, hp, Nat.mul_div_cancel_left k two_pos]
          simp only [even_two_mul, ↓reduceIte]
          push_cast
          rfl
        simp [hM, ric17FreePerimeterWeight, hw]
      · simp [hM]

private theorem cond_eq_of_restrict_eq_smul {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) (s : Set α) {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ∞)
    (h : μ.restrict s = c • ν.restrict s) : μ[|s] = ν[|s] := by
  have hmass : μ s = c * ν s := by
    rw [← Measure.restrict_apply_univ, h, Measure.smul_apply, Measure.restrict_apply_univ,
      smul_eq_mul]
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, h, hmass, smul_smul]
  congr 1
  rw [ENNReal.mul_inv (Or.inl hc) (Or.inl hc'), mul_comm c⁻¹, mul_assoc,
    ENNReal.inv_mul_cancel hc hc', mul_one]

private theorem cond_eq_of_restrict_eq {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) (s : Set α) (h : μ.restrict s = ν.restrict s) : μ[|s] = ν[|s] := by
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, h, ← Measure.restrict_apply_univ,
    ← Measure.restrict_apply_univ (μ := ν), h]

/-- The root-face factor disappears when conditioning on an exact positive perimeter. -/
public theorem exactPerimeterLaw_eq_cond_proof (q : ℕ → ℝ≥0) (_hq : IsAdmissible q) (k : ℕ)
    (_hk : k = 0 ∨ 0 < q k) :
    exactPerimeterLaw q k = (mapBoltzmannMeasure q)[|perimeterEvent k] := by
  rw [exactPerimeterLaw]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact (cond_eq_of_restrict_eq _ _ _
      (mapBoltzmannMeasure_restrict_perimeterEvent_zero q)).symm
  · have hqk : 0 < q k := _hk.resolve_left hk.ne'
    exact (cond_eq_of_restrict_eq_smul _ _ _ (by exact_mod_cast hqk.ne') (by simp)
      (mapBoltzmannMeasure_restrict_perimeterEvent_pos q hk)).symm

end PlanarMapBoundaryLooptrees
