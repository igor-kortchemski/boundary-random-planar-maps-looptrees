module

public import PlanarMapBoundaryLooptrees.Proofs.Maps.Scoop.Fibres
public import PlanarMapBoundaryLooptrees.Proofs.Maps.Coefficients.Partition
public import BGW.OffspringCriticality
import BGW.LocallyFinite.Atoms
import BGW.LocallyFinite.Supercritical
import BGW.LocallyFinite.SizeConditioning
import all BGW.RandomMaps.ScoopLawAuxParity

/-! The normalized one-type offspring law associated with admissible map weights. -/

@[expose] public section

noncomputable section

open BGW BGW.PlaneTree BGW.RandomMaps BGW.Multitype.TwoType
open BGW.LocallyFinite MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal PlanarMapBoundaryLooptrees

namespace PlanarMapBoundaryLooptrees.Maps.Scoop

open Analytic Coefficients

variable {q : ℕ → ℝ≥0}

/-- The square-root perimeter tilt. -/
def scoopTilt (q : ℕ → ℝ≥0) : ℝ≥0 := NNReal.sqrt (rq q)

/-- The square of the scoop tilt is the perimeter tilt. -/
theorem scoopTilt_sq (q : ℕ → ℝ≥0) : scoopTilt q ^ 2 = rq q := NNReal.sq_sqrt _

/-- The scoop tilt is strictly positive. -/
theorem scoopTilt_pos (hq : IsAdmissible q) : 0 < scoopTilt q :=
  NNReal.sqrt_pos_of_pos (rq_pos hq)

/-- The free-perimeter normalizer at the admissible tilt. -/
def freePartition (q : ℕ → ℝ≥0) : ℝ≥0∞ := ric17FreePerimeterPartition q (rq q)

private theorem freePartition_pos (hq : IsAdmissible q) : 0 < freePartition q :=
  zero_lt_one.trans (one_lt_freePerimeterPartition hq)

private theorem freePartition_ne_top (hq : IsAdmissible q) : freePartition q ≠ ∞ :=
  freePerimeterPartition_ne_top hq

/-- The unbundled mass function of the reduced offspring law. -/
def reducedAtom (q : ℕ → ℝ≥0) (p : ℕ) : ℝ≥0∞ :=
  (freePartition q) ^ p * (freePartition q)⁻¹ * tiltedDegreeWeight q (scoopTilt q) p

/-- Q3. The reduced offspring PMF at the free-perimeter tilt, normalized by the partition. -/
def reducedOffspring (hq : IsAdmissible q) : PMF ℕ :=
  ⟨reducedAtom q, by
    refine ENNReal.summable.hasSum_iff.mpr ?_
    have hZ : treePartition (tiltedDegreeWeight q (scoopTilt q)) = freePartition q := by
      rw [treePartition_tiltedDegreeWeight, scoopTilt_sq, freePartition]
    have h := treePartition_eq_tsum (tiltedDegreeWeight q (scoopTilt q))
    rw [hZ] at h
    simp only [reducedAtom, mul_right_comm ((freePartition q) ^ _) (freePartition q)⁻¹,
      mul_comm ((freePartition q) ^ _) (tiltedDegreeWeight q (scoopTilt q) _),
      ENNReal.tsum_mul_right, ← h, ENNReal.mul_inv_cancel (freePartition_pos hq).ne'
        (freePartition_ne_top hq)]⟩

/-- Q3. The leaf atom is the reciprocal of the free-perimeter normalizer. -/
theorem reducedOffspring_zero (hq : IsAdmissible q) :
    reducedOffspring hq 0 = (freePartition q)⁻¹ := by
  change reducedAtom q 0 = _
  simp [reducedAtom, tiltedDegreeWeight, fillingDegreeWeight]

/-- The reduced offspring law gives positive mass to a leaf. -/
theorem reducedOffspring_zero_pos (hq : IsAdmissible q) : 0 < reducedOffspring hq 0 := by
  rw [reducedOffspring_zero]
  exact ENNReal.inv_pos.mpr (freePartition_ne_top hq)

/-- Q3. The atom at each positive degree is the tilted filling partition with its power of
the normalizer. -/
theorem reducedOffspring_succ (hq : IsAdmissible q) (j : ℕ) :
    reducedOffspring hq (j + 1) = freePartition q ^ j * tiltedDegreeWeight q (scoopTilt q) (j + 1) := by
  change reducedAtom q (j + 1) = _
  rw [reducedAtom, pow_succ, mul_assoc ((freePartition q) ^ j),
    ENNReal.mul_inv_cancel (freePartition_pos hq).ne' (freePartition_ne_top hq), mul_one]

/-- Q3. The reduced offspring law is supported on even degrees. -/
theorem reducedOffspring_odd (hq : IsAdmissible q) (j : ℕ) :
    reducedOffspring hq (2 * j + 1) = 0 := by
  rw [reducedOffspring_succ, tiltedDegreeWeight, fillingDegreeWeight,
    Analytic.fillingPartition_eq_zero_of_odd q _ (by simp)]
  simp

/-- The reduced offspring law has no unary vertices. -/
theorem reducedOffspring_one (hq : IsAdmissible q) : reducedOffspring hq 1 = 0 :=
  reducedOffspring_odd hq 0

/-- Q3. Each tilted degree weight is finite. -/
theorem tiltedDegreeWeight_ne_top (hq : IsAdmissible q) (j : ℕ) :
    tiltedDegreeWeight q (scoopTilt q) j ≠ ∞ := by
  cases j with
  | zero => simp [tiltedDegreeWeight, fillingDegreeWeight]
  | succ j =>
    intro h
    have hh := (reducedOffspring hq).apply_ne_top (j + 1)
    rw [reducedOffspring_succ, h, ENNReal.mul_top (pow_ne_zero _ (freePartition_pos hq).ne')] at hh
    exact hh rfl

/-- Q4. The offspring tilt telescopes to a common factor on every finite tree. -/
theorem weight_reducedOffspring (hq : IsAdmissible q) (t : PlaneTree) :
    t.weight (reducedOffspring hq) =
      (freePartition q)⁻¹ * t.weight (tiltedDegreeWeight q (scoopTilt q)) := by
  change (t.degrees.map (reducedAtom q)).prod = _
  rw [show (reducedAtom q) = fun p =>
    (freePartition q) ^ p * (freePartition q)⁻¹ * tiltedDegreeWeight q (scoopTilt q) p from rfl,
    prod_map_scaled, length_degrees, ← t.sum_degrees_add_one,
    pow_succ' ((freePartition q)⁻¹) t.degrees.sum,
    mul_left_comm ((freePartition q) ^ t.degrees.sum) (freePartition q)⁻¹,
    ← mul_pow,
    ENNReal.mul_inv_cancel (freePartition_pos hq).ne' (freePartition_ne_top hq),
    one_pow, mul_one, PlaneTree.weight]

/-- Q4. The unconditioned reduced BGW tree is almost surely finite. -/
theorem bienaymeLaw_reducedOffspring_finiteVertices (hq : IsAdmissible q) :
    bienaymeLaw (reducedOffspring hq).toMeasure {t | FiniteVertices t} = 1 := by
  rw [bienaymeLaw_finiteVertices]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp_rw [weight_reducedOffspring hq]
  rw [ENNReal.tsum_mul_left]
  change (freePartition q)⁻¹ * treePartition (tiltedDegreeWeight q (scoopTilt q)) = 1
  rw [treePartition_tiltedDegreeWeight, scoopTilt_sq, ← freePartition,
    ENNReal.inv_mul_cancel (freePartition_pos hq).ne' (freePartition_ne_top hq)]

/-- Q4. The exact odd-size mass is the tilted perimeter coefficient divided by the normalizer. -/
theorem bienaymeLaw_reducedOffspring_sizeEvent (hq : IsAdmissible q) (k : ℕ) :
    bienaymeLaw (reducedOffspring hq).toMeasure (sizeEvent (2 * k + 1)) =
      (freePartition q)⁻¹ * ((rq q : ℝ≥0∞) ^ k * perimeterCoefficient q k) := by
  rw [bienaymeLaw_sizeEvent]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp_rw [weight_reducedOffspring hq]
  have he (t : PlaneTree) : (if t.size = 2 * k + 1 then
      (freePartition q)⁻¹ * t.weight (tiltedDegreeWeight q (scoopTilt q)) else 0) =
      (freePartition q)⁻¹ * (if t.size = 2 * k + 1 then
        t.weight (tiltedDegreeWeight q (scoopTilt q)) else 0) := by
    split_ifs <;> simp
  simp_rw [he, ENNReal.tsum_mul_left, tsum_tiltedDegreeWeight_size, scoopTilt_sq,
    freePerimeterMeasure_perimeterEvent]

/-- Q4. Every odd size is admissible for the reduced offspring law. -/
theorem bienaymeLaw_reducedOffspring_sizeEvent_pos (hq : IsAdmissible q) (k : ℕ) :
    0 < bienaymeLaw (reducedOffspring hq).toMeasure (sizeEvent (2 * k + 1)) := by
  rw [bienaymeLaw_reducedOffspring_sizeEvent, ← freePerimeterMeasure_perimeterEvent]
  exact ENNReal.mul_pos (ENNReal.inv_pos.mpr (freePartition_ne_top hq)).ne'
    (freePerimeterMeasure_perimeterEvent_pos hq k).ne'

private theorem weight_reducedOffspring_zero_of_even_size (hq : IsAdmissible q) {t : PlaneTree}
    (ht : Even t.size) : t.weight (reducedOffspring hq) = 0 := by
  rw [PlaneTree.weight_eq_zero_iff]
  by_contra hn
  have he (d : ℕ) (hd : d ∈ t.degrees) : Even d := by
    by_contra hd'
    have ho : Odd d := Nat.not_even_iff_odd.mp hd'
    obtain ⟨j, rfl⟩ := ho
    exact hn ⟨_, hd, reducedOffspring_odd hq j⟩
  have even_sum (ds : List ℕ) (hds : ∀ d ∈ ds, Even d) : Even ds.sum := by
    induction ds with
    | nil => simp
    | cons d ds ih =>
      rw [List.sum_cons]
      exact (hds d (List.mem_cons_self ..)).add (ih (fun a ha => hds a (List.mem_cons_of_mem _ ha)))
  have hs := even_sum t.degrees he
  obtain ⟨a, ha⟩ := ht
  obtain ⟨b, hb⟩ := hs
  have := t.sum_degrees_add_one
  omega

/-- Q4. The reduced BGW law gives zero mass to every even finite size. -/
theorem bienaymeLaw_reducedOffspring_sizeEvent_even (hq : IsAdmissible q) {n : ℕ} (hn : Even n) :
    bienaymeLaw (reducedOffspring hq).toMeasure (sizeEvent n) = 0 := by
  rw [bienaymeLaw_sizeEvent]
  apply ENNReal.tsum_eq_zero.mpr
  intro t
  split_ifs with ht
  · simpa only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] using
      weight_reducedOffspring_zero_of_even_size hq (ht.symm ▸ hn)
  · rfl

/-- Q4. The event that the reduced BGW tree has finite even size is null. -/
theorem bienaymeLaw_reducedOffspring_even_size_null (hq : IsAdmissible q) :
    bienaymeLaw (reducedOffspring hq).toMeasure (⋃ k : ℕ, sizeEvent (2 * k)) = 0 :=
  measure_iUnion_null (fun k => bienaymeLaw_reducedOffspring_sizeEvent_even hq (even_two_mul k))

/-- Q4. The mean offspring count is at most one. -/
theorem reducedOffspring_mean_le_one (hq : IsAdmissible q) :
    offspringMean (reducedOffspring hq).toMeasure ≤ 1 :=
  ((bienaymeLaw_finiteVertices_eq_one_iff _).mp
    (bienaymeLaw_reducedOffspring_finiteVertices hq)).1

/-- Q5. The common Richier identification for all exact and tail conditionings. -/
def ric17Identification (hq : IsAdmissible q) : Ric17ScoopIdentification q where
  a := ((freePartition q)⁻¹).toNNReal
  b := 1
  μ j := (reducedOffspring hq (j + 1)).toNNReal
  ν := reducedOffspring hq
  ρ := scoopTilt q
  a_pos := by
    rw [ENNReal.toNNReal_pos_iff]
    exact ⟨ENNReal.inv_pos.mpr (freePartition_ne_top hq),
      (ENNReal.inv_ne_top.mpr (freePartition_pos hq).ne').lt_top⟩
  ρ_pos := scoopTilt_pos hq
  ν_zero := by
    rw [reducedOffspring_zero, ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr (freePartition_pos hq).ne')]
  offspring_eq p := by
    cases p with
    | zero =>
      rw [jsReducedOffspring, reducedOffspring_zero,
        ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr (freePartition_pos hq).ne')]
    | succ p =>
      rw [jsReducedOffspring, one_mul, ENNReal.coe_toNNReal ((reducedOffspring hq).apply_ne_top _)]
  degree_eq p hp := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
    rw [Nat.succ_sub_one, ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr (freePartition_pos hq).ne'),
      reducedOffspring_succ, ← mul_assoc, ← mul_pow,
      ENNReal.inv_mul_cancel (freePartition_pos hq).ne' (freePartition_ne_top hq), one_pow, one_mul]
    rfl
  finite_ae :=
    (mem_ae_iff_prob_eq_one measurableSet_finiteVertices).mpr (bienaymeLaw_reducedOffspring_finiteVertices hq)

/-- Q6. The free-perimeter measure at the admissible tilt is normalizable. -/
theorem freePerimeter_admissibility (hq : IsAdmissible q) :
    Ric17FreePerimeterAdmissibility q (rq q) :=
  ⟨freePartition_pos hq, freePartition_ne_top hq⟩

/-- Q6. The normalizer is the inverse of the identification's leaf parameter. -/
theorem freePartition_eq_inv (hq : IsAdmissible q) :
    freePartition q = ((ric17Identification hq).a : ℝ≥0∞)⁻¹ :=
  ric17FreePerimeterPartition_eq_inv q (rq q) (ric17Identification hq) (scoopTilt_sq q).symm

/-- Q6. Richier's normalized free-perimeter law is a probability measure. -/
theorem freePerimeterLaw_isProbabilityMeasure (hq : IsAdmissible q) :
    IsProbabilityMeasure (ric17FreePerimeterLaw q (rq q) (freePerimeter_admissibility hq)) :=
  ric17FreePerimeterLaw_isProbabilityMeasure q (rq q) (freePerimeter_admissibility hq)

/-- Q6. Exact normalized perimeter probabilities coincide with odd BGW size probabilities. -/
theorem freePerimeterLaw_perimeterEvent_eq_sizeEvent (hq : IsAdmissible q) (k : ℕ) :
    ric17FreePerimeterLaw q (rq q) (freePerimeter_admissibility hq) (perimeterEvent k) =
      bienaymeLaw (reducedOffspring hq).toMeasure (sizeEvent (2 * k + 1)) :=
  ric17FreePerimeterLaw_perimeterEvent_eq_bienaymeSize q (rq q) (freePerimeter_admissibility hq)
    (ric17Identification hq) (scoopTilt_sq q).symm k

end PlanarMapBoundaryLooptrees.Maps.Scoop
