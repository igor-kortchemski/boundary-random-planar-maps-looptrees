module

public import PlanarMapBoundaryLooptrees.Proofs.Contracted.Height
public import BGW.Looptrees.LoopCodingGH

/-! # Distance estimates for contracted looptrees -/

@[expose] public section

open BGW BGW.PlaneTree BGW.Looptrees

namespace PlanarMapBoundaryLooptrees.Contracted

variable {τ : PlaneTree}

private theorem child_valid {u : List ℕ} {j : ℕ} (h : τ.IsVertex (u ++ [j])) :
    j < childCount τ u :=
  (isVertex_child_iff h.prefix j).mp h

/-- A potential with unit edge oscillation and constant on contracted edges
has unit Lipschitz bound in the contracted metric. -/
theorem abs_potential_sub_le_dist (f : LoopPrimePoint τ → ℝ)
    (hzero : ∀ x y, lastChildRel τ x y → f x = f y)
    (hunit : ∀ x y, (loopPrimeGraph τ).Adj x y → |f x - f y| ≤ 1)
    (x y : LoopPrimePoint τ) :
    |f x - f y| ≤ dist (toContracted τ x) (toContracted τ y) := by
  let g := descendPotential τ f hzero
  have hedge (a b : ContractedLoopPoint τ) (hab : (contractedGraph τ).Adj a b) :
      |g a - g b| ≤ 1 := by
    obtain ⟨_, u, v, huv, rfl, rfl⟩ := (contractedGraph_adj_iff τ _ _).mp hab
    exact hunit u v huv
  rw [dist_contracted_eq]
  exact (contractedGraph_connected τ (toContracted τ x) (toContracted τ y)).abs_sub_le_dist hedge

private theorem barHeight_le_add_one_of_adj (x y : LoopPrimePoint τ)
    (h : (loopPrimeGraph τ).Adj x y) :
    barHeight τ x.val.1 ≤ barHeight τ y.val.1 + 1 ∧
      barHeight τ y.val.1 ≤ barHeight τ x.val.1 + 1 := by
  have direct (u v : LoopPrimePoint τ)
      (huv : (∃ p a, u.val.1 = p ++ [a] ∧ v.val.1 = p ++ [a + 1]) ∨
        v.val.1 = u.val.1 ++ [0] ∨ lastChildRel τ u v) :
      barHeight τ u.val.1 ≤ barHeight τ v.val.1 + 1 ∧
        barHeight τ v.val.1 ≤ barHeight τ u.val.1 + 1 := by
    rcases huv with ⟨p, a, hu, hv⟩ | hv | hv
    · have h₁ : τ.IsVertex (p ++ [a]) := hu ▸ u.val.2
      have h₂ : τ.IsVertex (p ++ [a + 1]) := hv ▸ v.val.2
      rw [hu, hv, barHeight_append_child h₁, barHeight_append_child h₂]
      omega
    · have h₁ : τ.IsVertex (u.val.1 ++ [0]) := hv ▸ v.val.2
      rw [hv, barHeight_append_child h₁]
      omega
    · rw [barHeight_eq_of_lastChildRel hv]
      omega
  rw [loopPrimeGraph, SimpleGraph.fromRel_adj] at h
  exact h.2.elim (direct x y) (fun hyx => (direct y x hyx).symm)

private theorem abs_barHeight_sub_le_one (x y : LoopPrimePoint τ)
    (h : (loopPrimeGraph τ).Adj x y) :
    |(barHeight τ x.val.1 : ℝ) - barHeight τ y.val.1| ≤ 1 := by
  obtain ⟨hxy, hyx⟩ := barHeight_le_add_one_of_adj x y h
  rw [abs_sub_le_iff]
  have hxyR : (barHeight τ x.val.1 : ℝ) ≤ (barHeight τ y.val.1 : ℝ) + 1 := by exact_mod_cast hxy
  have hyxR : (barHeight τ y.val.1 : ℝ) ≤ (barHeight τ x.val.1 : ℝ) + 1 := by exact_mod_cast hyx
  constructor <;> linarith

private theorem dist_toContracted_le_one_of_adj (x y : LoopPrimePoint τ)
    (h : (loopPrimeGraph τ).Adj x y) :
    dist (toContracted τ x) (toContracted τ y) ≤ 1 := by
  rw [← Nat.cast_one, dist_contracted_eq, Nat.cast_le]
  by_cases he : toContracted τ x = toContracted τ y
  · simp [he]
  · have ha := (contractedGraph_adj_iff τ _ _).mpr ⟨he, x, y, h, rfl, rfl⟩
    exact (SimpleGraph.dist_eq_one_iff_adj.mpr ha).le

private def childPoint (x : LoopPrimePoint τ) (j : ℕ) (hj : j < childCount τ x.val.1) :
    LoopPrimePoint τ :=
  ⟨⟨x.val.1 ++ [j], (isVertex_child_iff x.val.2 j).mpr hj⟩⟩

private theorem childPoint_first_adj (x : LoopPrimePoint τ) (h : 0 < childCount τ x.val.1) :
    (loopPrimeGraph τ).Adj x (childPoint x 0 h) := by
  rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
  refine ⟨?_, .inl (.inr (.inl rfl))⟩
  intro he
  have hh := congrArg (fun y : LoopPrimePoint τ => y.val.1.length) he
  simp [childPoint] at hh

private theorem childPoint_succ_adj (x : LoopPrimePoint τ) (j : ℕ)
    (h : j + 1 < childCount τ x.val.1) :
    (loopPrimeGraph τ).Adj (childPoint x j (by omega)) (childPoint x (j + 1) h) := by
  rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
  refine ⟨?_, .inl (.inl ⟨_, j, rfl, rfl⟩)⟩
  intro he
  have hh := congrArg (fun y : LoopPrimePoint τ => y.val.1) he
  simp [childPoint] at hh

private theorem dist_childPoint_le_left (x : LoopPrimePoint τ) (j : ℕ)
    (hj : j < childCount τ x.val.1) :
    dist (toContracted τ x) (toContracted τ (childPoint x j hj)) ≤ (j : ℝ) + 1 := by
  induction j with
  | zero =>
    simpa using dist_toContracted_le_one_of_adj x _ (childPoint_first_adj x hj)
  | succ j ih =>
    have h := ih (by omega)
    have hstep := dist_toContracted_le_one_of_adj _ _ (childPoint_succ_adj x j hj)
    have htri := dist_triangle (toContracted τ x)
      (toContracted τ (childPoint x j (by omega))) (toContracted τ (childPoint x (j + 1) hj))
    push_cast
    linarith

private theorem dist_childPoint_le_right (x : LoopPrimePoint τ) (j : ℕ)
    (hj : j < childCount τ x.val.1) :
    dist (toContracted τ x) (toContracted τ (childPoint x j hj)) ≤
      ((childCount τ x.val.1 - (j + 1) : ℕ) : ℝ) := by
  generalize he : childCount τ x.val.1 - (j + 1) = n
  induction n generalizing j with
  | zero =>
    have hlast : lastChildRel τ x (childPoint x j hj) := by
      refine ⟨by omega, ?_⟩
      change x.val.1 ++ [j] = x.val.1 ++ [childCount τ x.val.1 - 1]
      congr 2
      omega
    rw [(toContracted_eq_iff τ _ _).mpr (.rel _ _ hlast), dist_self, Nat.cast_zero]
  | succ n ih =>
    have hj' : j + 1 < childCount τ x.val.1 := by omega
    have h := ih (j + 1) hj' (by omega)
    have hstep := dist_toContracted_le_one_of_adj _ _ (childPoint_succ_adj x j hj')
    have htri := dist_triangle (toContracted τ x)
      (toContracted τ (childPoint x (j + 1) hj')) (toContracted τ (childPoint x j hj))
    rw [dist_comm (toContracted τ (childPoint x (j + 1) hj'))] at htri
    push_cast
    linarith

private theorem dist_toContracted_le_barHeight_sub_of_child (x y : LoopPrimePoint τ)
    {j : ℕ} (h : y.val.1 = x.val.1 ++ [j]) :
    dist (toContracted τ x) (toContracted τ y) ≤ (barHeight τ y.val.1 : ℝ) - barHeight τ x.val.1 := by
  have hv : τ.IsVertex (x.val.1 ++ [j]) := h ▸ y.val.2
  have hj := child_valid hv
  have he : y = childPoint x j hj := LoopPrimePoint.ext (Subtype.ext h)
  have hleft := dist_childPoint_le_left x j hj
  have hright := dist_childPoint_le_right x j hj
  rw [he] at h ⊢
  rw [h, barHeight_append_child hv, Nat.cast_add, add_sub_cancel_left, Nat.cast_min, Nat.cast_add,
    Nat.cast_one]
  exact le_min hleft hright

private theorem dist_toContracted_le_barHeight_sub_of_prefix (x y : LoopPrimePoint τ)
    (h : x.val.1 <+: y.val.1) :
    dist (toContracted τ x) (toContracted τ y) ≤ (barHeight τ y.val.1 : ℝ) - barHeight τ x.val.1 := by
  obtain ⟨s, hs⟩ := h
  induction s using List.reverseRecOn generalizing y with
  | nil =>
    have he : x = y := LoopPrimePoint.ext (Subtype.ext (by simpa using hs))
    subst y
    simp
  | append_singleton s j ih =>
    have hy : τ.IsVertex ((x.val.1 ++ s) ++ [j]) := by
      rw [List.append_assoc, hs]
      exact y.val.2
    let z : LoopPrimePoint τ := ⟨⟨x.val.1 ++ s, hy.prefix⟩⟩
    have hz := ih z rfl
    have hzy := dist_toContracted_le_barHeight_sub_of_child z y (by
      change y.val.1 = (x.val.1 ++ s) ++ [j]
      rw [List.append_assoc, hs])
    linarith [dist_triangle (toContracted τ x) (toContracted τ z) (toContracted τ y)]

/-- Contracted distance along an ancestor chain is the difference of the contracted heights. -/
theorem dist_toContracted_eq_barHeight_sub_of_prefix (x y : LoopPrimePoint τ)
    (h : x.val.1 <+: y.val.1) :
    dist (toContracted τ x) (toContracted τ y) = (barHeight τ y.val.1 : ℝ) - barHeight τ x.val.1 := by
  apply le_antisymm (dist_toContracted_le_barHeight_sub_of_prefix x y h)
  have hlip := abs_potential_sub_le_dist (fun z => (barHeight τ z.val.1 : ℝ))
    (fun _ _ hz => congrArg (fun n : ℕ => (n : ℝ)) (barHeight_eq_of_lastChildRel hz))
    abs_barHeight_sub_le_one x y
  exact (neg_le_abs _).trans hlip |>.trans_eq' (neg_sub _ _)

private theorem prefix_of_adj_of_strict_prefix (a : List ℕ) {x y : LoopPrimePoint τ}
    (h : (loopPrimeGraph τ).Adj x y) (hx : a <+: x.val.1) (hlt : a.length < x.val.1.length) :
    a <+: y.val.1 := by
  have ancestor {p : List ℕ} {j : ℕ} (hxp : x.val.1 = p ++ [j]) : a <+: p := by
    have hl : x.val.1.length = p.length + 1 := by simp [hxp]
    exact List.prefix_of_prefix_length_le hx (hxp ▸ List.prefix_append _ _) (by omega)
  rw [loopPrimeGraph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with (⟨p, j, hxp, hyp⟩ | hyp | ⟨_, hyp⟩) |
    (⟨p, j, hyp, hxp⟩ | hxp | ⟨_, hxp⟩)
  · rw [hyp]
    exact (ancestor hxp).trans (List.prefix_append _ _)
  · rw [hyp]
    exact hx.trans (List.prefix_append _ _)
  · rw [hyp]
    exact hx.trans (List.prefix_append _ _)
  · rw [hyp]
    exact (ancestor hxp).trans (List.prefix_append _ _)
  · exact ancestor hxp
  · exact ancestor hxp

private theorem eq_of_prefix_of_not_shorter {a b : List ℕ} (h : a <+: b)
    (hlen : ¬ a.length < b.length) : a = b :=
  h.eq_of_length_le (Nat.le_of_not_gt hlen)

private noncomputable def branchPotential (a b : List ℕ) (x : LoopPrimePoint τ) : ℝ := by
  classical
  exact if a <+: x.val.1 then (barHeight τ x.val.1 : ℝ) - barHeight τ a
    else if b <+: x.val.1 then (barHeight τ b : ℝ) - barHeight τ x.val.1 else 0

private theorem abs_branchPotential_sub_of_edge (a b : List ℕ)
    (hdisj : ∀ z, a <+: z → ¬ b <+: z) {x y : LoopPrimePoint τ}
    (h : (loopPrimeGraph τ).Adj x y) {d : ℝ} (hd : 0 ≤ d)
    (hheight : |(barHeight τ x.val.1 : ℝ) - barHeight τ y.val.1| ≤ d) :
    |branchPotential a b x - branchPotential a b y| ≤ d := by
  classical
  by_cases ha : ∃ z ∈ ({x, y} : Set (LoopPrimePoint τ)), a <+: z.val.1 ∧ a.length < z.val.1.length
  · obtain ⟨z, hz, hp, hl⟩ := ha
    have hab : a <+: x.val.1 ∧ a <+: y.val.1 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact ⟨hp, prefix_of_adj_of_strict_prefix a h hp hl⟩
      · exact ⟨prefix_of_adj_of_strict_prefix a h.symm hp hl, hp⟩
    simpa only [branchPotential, ite_eq_left hab.1, ite_eq_left hab.2, sub_sub_sub_cancel_right] using hheight
  by_cases hb : ∃ z ∈ ({x, y} : Set (LoopPrimePoint τ)), b <+: z.val.1 ∧ b.length < z.val.1.length
  · obtain ⟨z, hz, hp, hl⟩ := hb
    have hab : b <+: x.val.1 ∧ b <+: y.val.1 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact ⟨hp, prefix_of_adj_of_strict_prefix b h hp hl⟩
      · exact ⟨prefix_of_adj_of_strict_prefix b h.symm hp hl, hp⟩
    have hxa : ¬ a <+: x.val.1 := fun hh => hdisj _ hh hab.1
    have hya : ¬ a <+: y.val.1 := fun hh => hdisj _ hh hab.2
    simpa only [branchPotential, ite_eq_right hxa, ite_eq_right hya, ite_eq_left hab.1, ite_eq_left hab.2,
      sub_sub_sub_cancel_left, abs_sub_comm] using hheight
  have hzero (z : LoopPrimePoint τ) (hz : z ∈ ({x, y} : Set (LoopPrimePoint τ))) :
      branchPotential a b z = 0 := by
    unfold branchPotential
    split
    · rename_i hp
      have he := eq_of_prefix_of_not_shorter hp (fun hl => ha ⟨z, hz, hp, hl⟩)
      simp [he]
    · split
      · rename_i hp
        have he := eq_of_prefix_of_not_shorter hp (fun hl => hb ⟨z, hz, hp, hl⟩)
        simp [he]
      · rfl
  rw [hzero x (by simp), hzero y (by simp), sub_self, abs_zero]
  exact hd

private theorem branchPotential_eq_of_lastChildRel (a b : List ℕ)
    (hdisj : ∀ z, a <+: z → ¬ b <+: z) {x y : LoopPrimePoint τ} (h : lastChildRel τ x y) :
    branchPotential a b x = branchPotential a b y := by
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  exact abs_branchPotential_sub_of_edge a b hdisj (loopPrimeGraph_adj_of_lastChildRel h)
    le_rfl (by rw [barHeight_eq_of_lastChildRel h, sub_self, abs_zero])

private theorem childCount_le_maxDegree (x : LoopPrimePoint τ) :
    childCount τ x.val.1 ≤ τ.maxDegree := by
  obtain ⟨i, hi⟩ := τ.dfsEquiv.surjective x.val
  rw [← hi, childCount_dfsEquiv]
  exact Finset.le_sup (f := id) (List.mem_toFinset.mpr (List.getElem_mem _))

/-- The distance between two contracted vertices agrees with the LCA height formula
up to an error bounded by the maximum outdegree. -/
theorem abs_dist_toContracted_sub_barHeight_lca_le_maxDegree (x y : LoopPrimePoint τ) :
    |dist (toContracted τ x) (toContracted τ y) -
      ((barHeight τ x.val.1 : ℝ) + barHeight τ y.val.1 -
        2 * barHeight τ (lca x.val.1 y.val.1))| ≤ τ.maxDegree := by
  classical
  let w : LoopPrimePoint τ := ⟨⟨lca x.val.1 y.val.1, isVertex_lca x.val.2 y.val.2⟩⟩
  have hx : w.val.1 <+: x.val.1 := lca_prefix_left _ _
  have hy : w.val.1 <+: y.val.1 := lca_prefix_right _ _
  have hdx := dist_toContracted_eq_barHeight_sub_of_prefix w x hx
  have hdy := dist_toContracted_eq_barHeight_sub_of_prefix w y hy
  change |_ - ((barHeight τ x.val.1 : ℝ) + barHeight τ y.val.1 -
    2 * (barHeight τ w.val.1 : ℝ))| ≤ _
  rw [abs_sub_le_iff]
  constructor
  · rw [dist_comm (toContracted τ w) (toContracted τ x)] at hdx
    linarith [dist_triangle (toContracted τ x) (toContracted τ w) (toContracted τ y),
      Nat.cast_nonneg (α := ℝ) τ.maxDegree]
  · obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    cases s with
    | nil =>
      have he : w = x := LoopPrimePoint.ext (Subtype.ext (by simpa using hs))
      rw [he] at hdy ⊢
      linarith [Nat.cast_nonneg (α := ℝ) τ.maxDegree]
    | cons i s =>
      cases t with
      | nil =>
        have he : w = y := LoopPrimePoint.ext (Subtype.ext (by simpa using ht))
        rw [he, dist_comm (toContracted τ y)] at hdx
        rw [he]
        linarith [Nat.cast_nonneg (α := ℝ) τ.maxDegree]
      | cons j t =>
        let a := w.val.1 ++ [i]
        let b := w.val.1 ++ [j]
        have ha : a <+: x.val.1 := ⟨s, by simp only [a, List.append_assoc, List.singleton_append, hs]⟩
        have hb : b <+: y.val.1 := ⟨t, by simp only [b, List.append_assoc, List.singleton_append, ht]⟩
        have hij : i ≠ j := by
          intro he
          subst j
          have h := (prefix_lca_iff a x.val.1 y.val.1).mpr ⟨ha, hb⟩ |>.length_le
          change a.length ≤ w.val.1.length at h
          simp [a] at h
        have hdisj (z : List ℕ) (hza : a <+: z) (hzb : b <+: z) : False := by
          have he : a = b := (List.prefix_of_prefix_length_le hza hzb (by simp [a, b])).eq_of_length
            (by simp [a, b])
          exact hij (by simpa [a, b] using he)
        have hxb : ¬ b <+: x.val.1 := hdisj _ ha
        have hya : ¬ a <+: y.val.1 := fun hh => hdisj _ hh hb
        have hpot := abs_potential_sub_le_dist (branchPotential a b)
          (fun _ _ h => branchPotential_eq_of_lastChildRel a b hdisj h)
          (fun u v h => abs_branchPotential_sub_of_edge a b hdisj h zero_le_one
            (abs_barHeight_sub_le_one u v h)) x y
        simp only [branchPotential, ite_eq_left ha, ite_eq_right hya, ite_eq_left hb] at hpot
        have hav : τ.IsVertex a := by
          obtain ⟨s', h⟩ := ha
          exact (h ▸ x.val.2 : τ.IsVertex (a ++ s')).prefix
        have hbv : τ.IsVertex b := by
          obtain ⟨t', h⟩ := hb
          exact (h ▸ y.val.2 : τ.IsVertex (b ++ t')).prefix
        have hcost : barHeight τ a + barHeight τ b ≤
            2 * barHeight τ w.val.1 + τ.maxDegree := by
          have hk := childCount_le_maxDegree w
          rw [show a = w.val.1 ++ [i] from rfl, show b = w.val.1 ++ [j] from rfl,
            barHeight_append_child hav, barHeight_append_child hbv]
          omega
        have hcostR : (barHeight τ a : ℝ) + barHeight τ b ≤
            2 * barHeight τ w.val.1 + τ.maxDegree := by exact_mod_cast hcost
        linarith [(le_abs_self _).trans hpot]

end PlanarMapBoundaryLooptrees.Contracted
