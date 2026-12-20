module

public import BGW.RandomMaps.PlanarRotationComparison
public import BGW.RandomMaps.ScoopAuxEuler
import BGW.RandomMaps.Scoop
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Even-faced planar rotation systems

A Boolean lift of the two rotations gives the bipartite colouring of a planar rotation system
whose faces all have even degree.  The auxiliary cardinality formula identifies a finite
permutation orbit with the minimal period of any of its points.
-/

@[expose] public section

noncomputable section

namespace PlanarMapBoundaryLooptrees.Maps.Mobiles

open BGW BGW.RandomMaps

variable {D : Type*}

/-- The two-element Boolean involution. -/
def boolFlip : Equiv.Perm Bool where
  toFun b := !b
  invFun b := !b
  left_inv b := by cases b <;> rfl
  right_inv b := by cases b <;> rfl

/-- Lift an edge permutation by complementing the Boolean coordinate. -/
def boolLiftEdge (α : Equiv.Perm D) : Equiv.Perm (D × Bool) :=
  α.prodCongr boolFlip

/-- Lift a vertex permutation without changing the Boolean coordinate. -/
def boolLiftVertex (σ : Equiv.Perm D) : Equiv.Perm (D × Bool) :=
  σ.prodCongr (Equiv.refl Bool)

private lemma boolLiftVertex_zpow (σ : Equiv.Perm D) (z : ℤ) (x : D × Bool) :
    ((boolLiftVertex σ) ^ z) x = ((σ ^ z) x.1, x.2) := by
  induction z using Int.induction_on generalizing x with
  | zero => rfl
  | succ z ih =>
      rw [zpow_add_one, Equiv.Perm.mul_apply, zpow_add_one, Equiv.Perm.mul_apply]
      simpa [boolLiftVertex] using ih (boolLiftVertex σ x)
  | pred z ih =>
      rw [zpow_sub_one, Equiv.Perm.mul_apply, zpow_sub_one, Equiv.Perm.mul_apply]
      simpa [boolLiftVertex] using ih ((boolLiftVertex σ).symm x)

private lemma sameCycle_boolLiftVertex {σ : Equiv.Perm D} {d e : D} {b c : Bool}
    (h : (boolLiftVertex σ).SameCycle (d, b) (e, c)) : σ.SameCycle d e ∧ b = c := by
  obtain ⟨z, hz⟩ := h
  rw [boolLiftVertex_zpow] at hz
  exact ⟨⟨z, congrArg Prod.fst hz⟩, congrArg Prod.snd hz⟩

private lemma sameCycle_of_boolLiftVertex {σ : Equiv.Perm D} {d e : D} {b : Bool}
    (h : σ.SameCycle d e) : (boolLiftVertex σ).SameCycle (d, b) (e, b) := by
  obtain ⟨z, hz⟩ := h
  exact ⟨z, by rw [boolLiftVertex_zpow, hz]⟩

/-- Lifted vertex orbits are pairs consisting of a base vertex orbit and a Boolean label. -/
private def boolLiftVertexOrbitEquiv (σ : Equiv.Perm D) :
    OrbitClass (boolLiftVertex σ) ≃ OrbitClass σ × Bool := by
  let F : OrbitClass (boolLiftVertex σ) → OrbitClass σ × Bool :=
    Quotient.lift (fun x => (orbit σ x.1, x.2)) fun _ _ h => by
      obtain ⟨hc, hb⟩ := sameCycle_boolLiftVertex h
      exact Prod.ext (Quotient.sound hc) hb
  apply Equiv.ofBijective F
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | _ x =>
      rcases x with ⟨xd, xb⟩
      induction y using Quotient.inductionOn with
      | _ y =>
        rcases y with ⟨yd, yb⟩
        intro h
        change (orbit σ xd, xb) = (orbit σ yd, yb) at h
        have hb : xb = yb := congrArg Prod.snd h
        subst yb
        apply Quotient.sound
        exact sameCycle_of_boolLiftVertex (Quotient.exact (congrArg Prod.fst h))
  · rintro ⟨c, b⟩
    induction c using Quotient.inductionOn with
    | _ d => exact ⟨orbit (boolLiftVertex σ) (d, b), rfl⟩

/-- Lift a face permutation by complementing the Boolean coordinate. -/
def boolLiftFace (α σ : Equiv.Perm D) : Equiv.Perm (D × Bool) :=
  (boolLiftEdge α).trans (boolLiftVertex σ)

private lemma boolLiftFace_apply (α σ : Equiv.Perm D) (x : D × Bool) :
    boolLiftFace α σ x = ((α.trans σ) x.1, !x.2) := by
  rfl

private lemma boolLiftFace_pow [Finite D] (α σ : Equiv.Perm D) (n : ℕ) (x : D × Bool) :
    ((boolLiftFace α σ) ^ n) x =
      (((α.trans σ) ^ n) x.1, Bool.xor x.2 (n % 2 == 1)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, Equiv.Perm.mul_apply, ih, pow_succ, Equiv.Perm.mul_apply]
      by_cases hpar : n % 2 = 0
      · have hsucc : (n + 1) % 2 = 1 := by omega
        simp [boolLiftFace_apply, hpar, hsucc]
      · have hpar' : n % 2 = 1 := by omega
        have hsucc : (n + 1) % 2 = 0 := by omega
        simp [boolLiftFace_apply, hpar', hsucc]

private lemma sameCycle_boolLiftFace_base [Finite D] {α σ : Equiv.Perm D} {x y : D × Bool}
    (h : (boolLiftFace α σ).SameCycle x y) : Equiv.Perm.SameCycle (α.trans σ) x.1 y.1 := by
  obtain ⟨n, hn⟩ := (Equiv.Perm.SameCycle.exists_nat_pow_eq h)
  refine ⟨n, ?_⟩
  rw [boolLiftFace_pow] at hn
  exact congrArg Prod.fst hn

private lemma eq_of_sameCycle_boolLiftFace_sameBase [Finite D] {α σ : Equiv.Perm D}
    {d : D} {b c : Bool} (h : (boolLiftFace α σ).SameCycle (d, b) (d, c))
    (he : Even (Function.minimalPeriod (α.trans σ) d)) : b = c := by
  obtain ⟨n, hn⟩ := (Equiv.Perm.SameCycle.exists_nat_pow_eq h)
  rw [boolLiftFace_pow, Prod.mk.injEq] at hn
  have hperiod : Function.IsPeriodicPt (α.trans σ) n d := hn.1
  have hdvd : Function.minimalPeriod (α.trans σ) d ∣ n := hperiod.minimalPeriod_dvd
  have hnpar : Even n := even_iff_two_dvd.mpr (dvd_trans
    (Nat.dvd_of_mod_eq_zero (Nat.even_iff.mp he)) hdvd)
  have hmod : n % 2 = 0 := Nat.even_iff.mp hnpar
  simpa [hmod] using hn.2

/-- If every base face period is even, lifted face orbits are equivalent to base faces times
`Bool`. The Boolean coordinate uses the chosen representative of each base orbit. -/
private def boolLiftFaceOrbitEquiv [Finite D] (α σ : Equiv.Perm D)
    (he : ∀ d, Even (Function.minimalPeriod (α.trans σ) d)) :
    OrbitClass (α.trans σ) × Bool ≃ OrbitClass (boolLiftFace α σ) := by
  let G : OrbitClass (α.trans σ) × Bool → OrbitClass (boolLiftFace α σ) := fun x =>
    orbit (boolLiftFace α σ) (x.1.out, x.2)
  apply Equiv.ofBijective G
  constructor
  · rintro ⟨c, b⟩ ⟨f, c'⟩ h
    change orbit (boolLiftFace α σ) (c.out, b) = orbit (boolLiftFace α σ) (f.out, c') at h
    have hlift : (boolLiftFace α σ).SameCycle (c.out, b) (f.out, c') := Quotient.exact h
    have hbase : c = f := by
      rw [← Quotient.out_eq c, ← Quotient.out_eq f]
      exact Quotient.sound (sameCycle_boolLiftFace_base hlift)
    subst f
    exact Prod.ext rfl (eq_of_sameCycle_boolLiftFace_sameBase hlift (he c.out))
  · intro x
    induction x using Quotient.inductionOn with
    | _ x =>
      rcases x with ⟨e, b⟩
      let c : OrbitClass (α.trans σ) := orbit (α.trans σ) e
      have hde : Equiv.Perm.SameCycle (α.trans σ) c.out e := Quotient.exact (Quotient.out_eq c)
      obtain ⟨n, hn⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hde
      let a : Bool := Bool.xor b (n % 2 == 1)
      refine ⟨(c, a), ?_⟩
      change orbit (boolLiftFace α σ) (c.out, a) = orbit (boolLiftFace α σ) (e, b)
      apply Quotient.sound
      refine ⟨n, ?_⟩
      simp only [zpow_natCast, boolLiftFace_pow, Prod.mk.injEq]
      refine ⟨hn, ?_⟩
      cases b <;> cases hpar : (n % 2 == 1) <;> simp [a, hpar]

/-- The map from residues modulo the minimal period into the orbit of `d`. -/
private def orbitFin [Finite D] (f : Equiv.Perm D) (d : D) :
    Fin (Function.minimalPeriod f d) → {e // orbit f e = orbit f d} :=
  fun i => ⟨(f ^ (i : ℕ)) d, Quotient.sound
    (Equiv.Perm.sameCycle_pow_right.mpr (Equiv.Perm.SameCycle.refl f d)).symm⟩

private lemma orbitFin_surjective [Finite D] (f : Equiv.Perm D) (d : D) :
    Function.Surjective (orbitFin f d) := by
  classical
  rintro ⟨e, he⟩
  obtain ⟨n, hn⟩ := (Quotient.exact he.symm : f.SameCycle d e).exists_nat_pow_eq
  have hp : 0 < Function.minimalPeriod f d :=
    Function.minimalPeriod_pos_of_mem_periodicPts (f.injective.mem_periodicPts d)
  have hi : n % Function.minimalPeriod f d < Function.minimalPeriod f d := Nat.mod_lt _ hp
  refine ⟨⟨n % Function.minimalPeriod f d, hi⟩, Subtype.ext ?_⟩
  change (f ^ (n % Function.minimalPeriod f d)) d = e
  rw [← f.iterate_eq_pow, Function.iterate_mod_minimalPeriod_eq, f.iterate_eq_pow, hn]

private lemma orbitFin_injective [Finite D] (f : Equiv.Perm D) (d : D) :
    Function.Injective (orbitFin f d) := by
  have hp : 0 < Function.minimalPeriod f d :=
    Function.minimalPeriod_pos_of_mem_periodicPts (f.injective.mem_periodicPts d)
  have key (i j : Fin (Function.minimalPeriod f d))
      (heq : (f ^ (i : ℕ)) d = (f ^ (j : ℕ)) d) (hji : (j : ℕ) ≤ i) : i = j := by
    have hper : Function.IsPeriodicPt f ((i : ℕ) - j) d := by
      change (f ^ ((i : ℕ) - j)) d = d
      apply (f ^ (j : ℕ)).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hji, heq]
    have hdvd : Function.minimalPeriod f d ∣ (i : ℕ) - j := hper.minimalPeriod_dvd
    have hsum : (i : ℕ) - j < Function.minimalPeriod f d := by omega
    have hz : (i : ℕ) - j = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hsum
    apply Fin.ext
    omega
  intro i j hij
  have heq : (f ^ (i : ℕ)) d = (f ^ (j : ℕ)) d := congrArg Subtype.val hij
  rcases le_total (j : ℕ) i with hji | hij'
  · exact key i j heq hji
  · exact (key j i heq.symm hij').symm

/-- In a finite permutation, the cardinality of the orbit of `d` is its minimal period. -/
theorem natCard_orbit_eq_minimalPeriod [Finite D] (f : Equiv.Perm D) (d : D) :
    Nat.card {e // orbit f e = orbit f d} = Function.minimalPeriod f d := by
  classical
  calc
    Nat.card {e // orbit f e = orbit f d} =
        Nat.card (Fin (Function.minimalPeriod f d)) :=
      (Nat.card_congr (Equiv.ofBijective (orbitFin f d)
        ⟨orbitFin_injective f d, orbitFin_surjective f d⟩)).symm
    _ = Function.minimalPeriod f d := by simp

/-- Reachability by the two rotations and their inverses. -/
private def Reach (α σ : Equiv.Perm D) (d e : D) : Prop :=
  ∃ gs : List (Equiv.Perm D),
    (∀ g ∈ gs, g = α ∨ g = α.symm ∨ g = σ ∨ g = σ.symm) ∧
      gs.foldl (fun x g => g x) d = e

private lemma reach_refl (α σ : Equiv.Perm D) (d : D) : Reach α σ d d := by
  exact ⟨[], by simp, rfl⟩

private lemma reach_trans {α σ : Equiv.Perm D} {d e f : D}
    (hde : Reach α σ d e) (hef : Reach α σ e f) : Reach α σ d f := by
  obtain ⟨gs, hgs, rfl⟩ := hde
  obtain ⟨js, hjs, hj⟩ := hef
  refine ⟨gs ++ js, ?_, ?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact hgs g hg
    · exact hjs g hg
  · rw [List.foldl_append]
    exact hj

private lemma reach_symm {α σ : Equiv.Perm D} {d e : D}
    (h : Reach α σ d e) : Reach α σ e d := by
  obtain ⟨gs, hgs, hfold⟩ := h
  refine ⟨gs.reverse.map Equiv.symm, ?_, ?_⟩
  · intro g hg
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
    have ha' := hgs a (List.mem_reverse.mp ha)
    rcases ha' with rfl | rfl | rfl | rfl <;> simp
  · clear hgs
    induction gs generalizing d with
    | nil => simpa using hfold.symm
    | cons g gs ih =>
      simp only [List.foldl_cons] at hfold
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [ih hfold]
      simp

private noncomputable def boolLiftGen (α σ g : Equiv.Perm D) : Equiv.Perm (D × Bool) := by
  classical
  exact if g = α then boolLiftEdge α else if g = α.symm then (boolLiftEdge α).symm else
    if g = σ then boolLiftVertex σ else (boolLiftVertex σ).symm

private noncomputable def boolLiftPath (α σ : Equiv.Perm D) (gs : List (Equiv.Perm D)) :
    List (Equiv.Perm (D × Bool)) :=
  gs.map (boolLiftGen α σ)

private lemma boolLiftGen_first {α σ g : Equiv.Perm D}
    (hg : g = α ∨ g = α.symm ∨ g = σ ∨ g = σ.symm) (x : D × Bool) :
    (boolLiftGen α σ g x).1 = g x.1 := by
  by_cases hα : g = α
  · subst g; simp [boolLiftGen, boolLiftEdge]
  by_cases hα' : g = α.symm
  · subst g; simp [boolLiftGen, hα, boolLiftEdge]
  by_cases hσ : g = σ
  · subst g; simp [boolLiftGen, hα, hα', boolLiftVertex]
  have hg' : g = σ.symm := by tauto
  subst g
  simp [boolLiftGen, hα, hα', hσ, boolLiftVertex]

private lemma boolLiftGen_bool_injective {α σ g : Equiv.Perm D}
    (hg : g = α ∨ g = α.symm ∨ g = σ ∨ g = σ.symm) (d : D) :
    Function.Injective (fun b => (boolLiftGen α σ g (d, b)).2) := by
  intro b c hbc
  by_cases hα : g = α
  · subst g; simpa [boolLiftGen, boolLiftEdge, boolFlip] using hbc
  by_cases hα' : g = α.symm
  · subst g; simpa [boolLiftGen, hα, boolLiftEdge, boolFlip] using hbc
  by_cases hσ : g = σ
  · subst g; simpa [boolLiftGen, hα, hα', boolLiftVertex] using hbc
  have hg' : g = σ.symm := by tauto
  subst g
  simpa [boolLiftGen, hα, hα', hσ, boolLiftVertex] using hbc

private lemma boolLiftPath_allowed (α σ : Equiv.Perm D) (gs : List (Equiv.Perm D))
    (_hgs : ∀ g ∈ gs, g = α ∨ g = α.symm ∨ g = σ ∨ g = σ.symm) :
    ∀ g ∈ boolLiftPath α σ gs, g = boolLiftEdge α ∨ g = (boolLiftEdge α).symm ∨
      g = boolLiftVertex σ ∨ g = (boolLiftVertex σ).symm := by
  intro g hg
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
  by_cases hα : a = α
  · subst a; simp [boolLiftGen]
  by_cases hα' : a = α.symm
  · subst a; simp [boolLiftGen, hα]
  by_cases hσ : a = σ
  · subst a; simp [boolLiftGen, hα, hα']
  simp [boolLiftGen, hα, hα', hσ]

private lemma boolLiftPath_first (α σ : Equiv.Perm D) (gs : List (Equiv.Perm D))
    (hgs : ∀ g ∈ gs, g = α ∨ g = α.symm ∨ g = σ ∨ g = σ.symm) (x : D × Bool) :
    ((boolLiftPath α σ gs).foldl (fun y g => g y) x).1 =
      gs.foldl (fun y g => g y) x.1 := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
      have hg := hgs g (by simp)
      have htail : ∀ a ∈ gs, a = α ∨ a = α.symm ∨ a = σ ∨ a = σ.symm :=
        fun a ha => hgs a (by simp [ha])
      simp only [boolLiftPath, List.map_cons, List.foldl_cons]
      change ((boolLiftPath α σ gs).foldl (fun y g => g y) (boolLiftGen α σ g x)).1 = _
      rw [ih htail, boolLiftGen_first hg]

private lemma boolLiftPath_bool_injective (α σ : Equiv.Perm D) (gs : List (Equiv.Perm D))
    (hgs : ∀ g ∈ gs, g = α ∨ g = α.symm ∨ g = σ ∨ g = σ.symm) (d : D) :
    Function.Injective (fun b => ((boolLiftPath α σ gs).foldl (fun y g => g y) (d, b)).2) := by
  induction gs generalizing d with
  | nil => exact fun _ _ h => h
  | cons g gs ih =>
      have hg := hgs g (by simp)
      have htail : ∀ a ∈ gs, a = α ∨ a = α.symm ∨ a = σ ∨ a = σ.symm :=
        fun a ha => hgs a (by simp [ha])
      intro b c hbc
      apply boolLiftGen_bool_injective hg d
      apply ih htail (g d)
      change ((boolLiftPath α σ gs).foldl (fun y g => g y) (boolLiftGen α σ g (d, b))).2 =
        ((boolLiftPath α σ gs).foldl (fun y g => g y) (boolLiftGen α σ g (d, c))).2 at hbc
      rw [show boolLiftGen α σ g (d, b) = (g d, (boolLiftGen α σ g (d, b)).2) from
        Prod.ext (boolLiftGen_first hg (d, b)) rfl,
        show boolLiftGen α σ g (d, c) = (g d, (boolLiftGen α σ g (d, c)).2) from
        Prod.ext (boolLiftGen_first hg (d, c)) rfl] at hbc
      exact hbc

private lemma Reach.lift {α σ : Equiv.Perm D} {d e : D} (h : Reach α σ d e) (b : Bool) :
    ∃ c, Reach (boolLiftEdge α) (boolLiftVertex σ) (d, b) (e, c) := by
  obtain ⟨gs, hgs, hfold⟩ := h
  let c := ((boolLiftPath α σ gs).foldl (fun y g => g y) (d, b)).2
  refine ⟨c, boolLiftPath α σ gs, boolLiftPath_allowed α σ gs hgs, ?_⟩
  apply Prod.ext
  · exact (boolLiftPath_first α σ gs hgs (d, b)).trans hfold
  · rfl

private lemma connected_lift_of_fiber_both {α σ : Equiv.Perm D}
    (hc : RotationConnected α σ) {d : D}
    (h : Reach (boolLiftEdge α) (boolLiftVertex σ) (d, false) (d, true)) :
    RotationConnected (boolLiftEdge α) (boolLiftVertex σ) := by
  intro x y
  obtain ⟨eb, heb⟩ := Reach.lift ((rotationConnected_iff α σ).mpr hc x.1 d) x.2
  have hboth (u v : Bool) : Reach (boolLiftEdge α) (boolLiftVertex σ) (d, u) (d, v) := by
    cases u <;> cases v
    · exact reach_refl _ _ _
    · exact h
    · exact reach_symm h
    · exact reach_refl _ _ _
  let path := Classical.choose ((rotationConnected_iff α σ).mpr hc d y.1)
  have hpath := Classical.choose_spec ((rotationConnected_iff α σ).mpr hc d y.1)
  let output : Bool → Bool := fun u =>
    ((boolLiftPath α σ path).foldl (fun z g => g z) (d, u)).2
  have hi : Function.Injective output := boolLiftPath_bool_injective α σ path hpath.1 d
  have hs : Function.Surjective output := Finite.surjective_of_injective hi
  obtain ⟨u, hu⟩ := hs y.2
  exact reach_trans (reach_trans heb (hboth eb u))
    ⟨boolLiftPath α σ path, boolLiftPath_allowed α σ path hpath.1, by
      apply Prod.ext
      · exact (boolLiftPath_first α σ path hpath.1 (d, u)).trans hpath.2
      · exact hu⟩

/-- **M6, vertex orbit count.** A vertex rotation lifted trivially to `D × Bool` has twice as
many orbits as the base rotation. -/
theorem natCard_orbitClass_boolLiftVertex (σ : Equiv.Perm D) :
    Nat.card (OrbitClass (boolLiftVertex σ)) = 2 * Nat.card (OrbitClass σ) := by
  rw [Nat.card_congr (boolLiftVertexOrbitEquiv σ), Nat.card_prod]
  simp [mul_comm]

/-- **M6, face orbit count.** If every base face period is even, the lifted face rotation has
twice as many orbits as the base face rotation. -/
theorem natCard_orbitClass_boolLiftFace [Finite D] (α σ : Equiv.Perm D)
    (he : ∀ d, Even (Function.minimalPeriod (α.trans σ) d)) :
    Nat.card (OrbitClass (boolLiftFace α σ)) = 2 * Nat.card (OrbitClass (α.trans σ)) := by
  rw [← Nat.card_congr (boolLiftFaceOrbitEquiv α σ he), Nat.card_prod]
  simp [mul_comm]

private lemma not_rotationConnected_lift_of_even_faces {m : ℕ}
    (R : PlanarRotationSystem m) (h : ∀ f, Even (R.faceDegree f)) :
    ¬ RotationConnected (boolLiftEdge R.edge) (boolLiftVertex R.vertex) := by
  intro hc
  have he (d : Fin (2 * m)) : Even (Function.minimalPeriod (R.edge.trans R.vertex) d) := by
    rw [← natCard_orbit_eq_minimalPeriod]
    exact h (orbit R.facePerm d)
  have hineq := card_orbitClass_add_card_orbitClass_le
    (boolLiftEdge R.edge) (boolLiftVertex R.vertex) (by
      rintro ⟨d, b⟩
      simp [boolLiftEdge, boolFlip, R.edge_involutive]) (by
      rintro ⟨d, b⟩ heq
      have hb := congrArg Prod.snd heq
      cases b <;> simp [boolLiftEdge, boolFlip] at hb) hc
  have hv : Nat.card (OrbitClass (boolLiftVertex R.vertex)) =
      Nat.card (OrbitClass R.vertex) * 2 := by
    rw [Nat.card_congr (boolLiftVertexOrbitEquiv R.vertex), Nat.card_prod]
    simp
  have hface : (boolLiftEdge R.edge).trans (boolLiftVertex R.vertex) =
      boolLiftFace R.edge R.vertex := rfl
  rw [hface] at hineq
  have hf : Nat.card (OrbitClass (boolLiftFace R.edge R.vertex)) =
      Nat.card (OrbitClass (R.edge.trans R.vertex)) * 2 := by
    rw [← Nat.card_congr (boolLiftFaceOrbitEquiv R.edge R.vertex he), Nat.card_prod]
    simp
  have hd : Nat.card (Fin (2 * m) × Bool) = (2 * m) * 2 := by simp
  rw [hv, hf, hd] at hineq
  have hg := R.genus_zero
  change Nat.card (OrbitClass R.vertex) +
    Nat.card (OrbitClass (R.edge.trans R.vertex)) = m + 2 at hg
  omega

/-- **M6–M7.** A connected planar rotation system all of whose face degrees are even is
bipartite. The proof uses the two Boolean lifts of every vertex and face orbit and Euler's
inequality to make the lifted system disconnected. -/
theorem bipartite_of_even_faces {m : ℕ} (R : PlanarRotationSystem m)
    (h : ∀ f, Even (R.faceDegree f)) : R.IsBipartite := by
  classical
  unfold PlanarRotationSystem.IsBipartite
  cases isEmpty_or_nonempty (Fin (2 * m)) with
  | inl hempty =>
      let _ := hempty
      exact ⟨fun _ => false, (fun d => hempty.elim d), (fun d => hempty.elim d)⟩
  | inr hnonempty =>
      let _ := hnonempty
      let d₀ : Fin (2 * m) := Classical.choice hnonempty
      have hn := not_rotationConnected_lift_of_even_faces R h
      have hex (e : Fin (2 * m)) :
          ∃! b, Reach (boolLiftEdge R.edge) (boolLiftVertex R.vertex) (d₀, false) (e, b) := by
        obtain ⟨b, hb⟩ := Reach.lift
          ((rotationConnected_iff R.edge R.vertex).mpr R.connected d₀ e) false
        refine ⟨b, hb, fun c hc => ?_⟩
        have hbc : Reach (boolLiftEdge R.edge) (boolLiftVertex R.vertex) (e, b) (e, c) :=
          reach_trans (reach_symm hb) hc
        cases b <;> cases c
        · rfl
        · exact (hn (connected_lift_of_fiber_both R.connected hbc)).elim
        · exact (hn (connected_lift_of_fiber_both R.connected (reach_symm hbc))).elim
        · rfl
      let c : Fin (2 * m) → Bool := fun e => Classical.choose (hex e)
      have hc (e : Fin (2 * m)) :
          Reach (boolLiftEdge R.edge) (boolLiftVertex R.vertex) (d₀, false) (e, c e) :=
        (Classical.choose_spec (hex e)).1
      have hc_unique (e : Fin (2 * m)) (b : Bool)
          (hb : Reach (boolLiftEdge R.edge) (boolLiftVertex R.vertex) (d₀, false) (e, b)) :
          b = c e := (Classical.choose_spec (hex e)).2 b hb
      refine ⟨c, ?_, ?_⟩
      · intro e
        have hstep : Reach (boolLiftEdge R.edge) (boolLiftVertex R.vertex) (e, c e)
            (R.edge e, !c e) := by
          refine ⟨[boolLiftEdge R.edge], ?_, rfl⟩
          intro g hg
          simp only [List.mem_singleton] at hg
          subst g
          exact Or.inl rfl
        exact (hc_unique (R.edge e) (!c e) (reach_trans (hc e) hstep)).symm
      · intro e
        have hstep : Reach (boolLiftEdge R.edge) (boolLiftVertex R.vertex) (e, c e)
            (R.vertex e, c e) := by
          refine ⟨[boolLiftVertex R.vertex], ?_, rfl⟩
          intro g hg
          simp only [List.mem_singleton] at hg
          subst g
          exact Or.inr (Or.inr (Or.inl rfl))
        exact (hc_unique (R.vertex e) (c e) (reach_trans (hc e) hstep)).symm

end PlanarMapBoundaryLooptrees.Maps.Mobiles
