module

public import PaperLib.Algebra.Quandle.Composition
public import PaperLib.GroupTheory.Perm.FirstReturn.Basic
public import TauCeti.GroupTheory.Perm.Partition

/-!
# Quandle Translation Cycle Structures, Profiles, and Hayashi's Conjecture

Building on `PaperLib.Algebra.Quandle.Composition`,
`PaperLib.GroupTheory.Perm.FirstReturn.Basic`, and `TauCeti.GroupTheory.Perm.Partition`, this
module develops under standard Lean axioms:
1. Cycle-orbit cardinality and distinctness under repetition-free `fullCycleType`
   (`Equiv.Perm.nodup_fullCycleType_iff`), together with the `Equiv.Perm.HasRegularCycle`
   predicate characterizing permutations whose order is realized as a cycle length (equivalently,
   as the maximum cycle length).
2. Rack inner-translation conjugation (`Rack.permCongr_act'_of_equiv`, `Rack.permCongr_act'`),
   finite rack profiles `Rack.profile`, connectedness constancy
   `Rack.IsConnected.fullCycleType_act'_eq`, invariant connected profiles
   `Rack.connectedProfile`, and fixed-point counts for quandles and Latin quandles
   (`Shelf.IsLatin.existsUnique_fixedPt_act'`, `Shelf.IsLatin.count_one_fullCycleType_act'`).
3. The canonical `Prop` statement of Hayashi's conjecture (`Quandle.HayashiConjecture`), together
   with conditional profile corollaries, unconditional witnesses on odd dihedral quandles
   (`Dihedral 3`, `Dihedral 5`, and general odd `n ≥ 3`), the action-extension sum
   `Quandle.sumTrivial`, and a universe-polymorphic `7`-element disconnected quandle showing that
   connectedness cannot be dropped from Hayashi's conjecture.

## Main declarations
- `Equiv.Perm.card_permOrbit_eq_minimalPeriod`,
  `Equiv.Perm.mem_fullCycleType_iff_exists_minimalPeriod`,
  `Equiv.Perm.nodup_fullCycleType_iff`,
  `Equiv.Perm.sameCycle_of_fullCycleType_nodup_of_card_permOrbit_eq`, `Equiv.Perm.HasRegularCycle`,
  `Equiv.Perm.hasRegularCycle_def`, `Equiv.Perm.hasRegularCycle_iff`,
  `Equiv.Perm.hasRegularCycle_permCongr`,
  `Equiv.Perm.hasRegularCycle_iff_orderOf_mem_fullCycleType`,
  `Equiv.Perm.hasRegularCycle_iff_max_cycle`,
  `Equiv.Perm.hasRegularCycle_iff_exists_forall_minimalPeriod_dvd`: cycle-orbit cardinalities,
  repetition-free orbit distinctness, and regular-cycle characterizations.
- `Rack.permCongr_act'_of_equiv`, `Rack.permCongr_act'`, `Rack.profile`, `Rack.profile_def`,
  `Rack.card_profile`, `Rack.mem_profile_iff`, `Rack.profile_congr`,
  `Rack.IsConnected.fullCycleType_act'_eq`, `Rack.connectedProfile`, `Rack.connectedProfile_def`,
  `Rack.connectedProfile_eq_fullCycleType`, `Rack.profile_eq_replicate_of_isConnected`,
  `Rack.connectedProfile_congr`: rack translation conjugation, finite rack profiles, and connected
  profiles.
- `Quandle.one_mem_fullCycleType_act'`, `Shelf.IsLatin.existsUnique_fixedPt_act'`,
  `Shelf.IsLatin.fixedPoints_act'`, `Shelf.IsLatin.count_one_fullCycleType_act'`: quandle and
  Latin-quandle fixed-point cycle counts.
- `Quandle.HayashiConjecture`, `Quandle.hayashiConjecture_def`, `Quandle.hayashiConjecture_iff`,
  `Quandle.HayashiConjecture.hasRegularCycle`,
  `Quandle.HayashiConjecture.orderOf_mem_connectedProfile`,
  `Quandle.HayashiConjecture.sup_connectedProfile_eq_orderOf`,
  `Quandle.fullCycleType_act'_dihedral_of_odd`, `Quandle.orderOf_act'_dihedral`,
  `Quandle.hasRegularCycle_act'_dihedral_of_odd`, `Quandle.connectedProfile_dihedral_three`,
  `Quandle.connectedProfile_dihedral_five`, `Quandle.sumTrivial`,
  `Quandle.sumTrivial_act_inl_inl`, `Quandle.sumTrivial_act_inl_inr`, `Quandle.sumTrivial_act_inr`,
  `Quandle.sumTrivial_invAct_inl_inl`, `Quandle.sumTrivial_invAct_inl_inr`,
  `Quandle.sumTrivial_invAct_inr`, `Quandle.not_isConnected_sumTrivial`,
  `Quandle.fullCycleType_act'_sumTrivial_inl`, `Quandle.orderOf_act'_sumTrivial_inl`,
  `Quandle.not_forall_hasRegularCycle_act'_without_isConnected`: Hayashi's conjecture, dihedral
  witnesses, action-extension sums, and the universe-polymorphic `7`-element disconnected
  counterexample.

## References

* António Lages, Pedro Lopes, Petr Vojtěchovský, *A Sufficient Condition for a Quandle to be
  Latin*, arXiv:2104.10199 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Quandles

/-! ### Cycle-Orbit Cardinalities and Regular Cycles -/

namespace Equiv.Perm

section FiniteCycleOrbits

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The cardinality of the cycle orbit `σ.permOrbit x` equals `Function.minimalPeriod σ x`. -/
theorem card_permOrbit_eq_minimalPeriod (σ : Perm α) (x : α) :
    (σ.permOrbit x).card = Function.minimalPeriod σ x := by
  classical
  rw [← Fintype.card_coe (σ.permOrbit x), ← card_orbitSet_eq_minimalPeriod σ x]
  refine Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl α) fun y ↦ ?_)
  simp

/-- An integer `n : ℕ` appears in `σ.fullCycleType` iff it is the minimal period of some
`x : α`. -/
theorem mem_fullCycleType_iff_exists_minimalPeriod (σ : Perm α) {n : ℕ} :
    n ∈ σ.fullCycleType ↔ ∃ x : α, Function.minimalPeriod σ x = n := by
  classical
  let f : Quotient (SameCycle.setoid σ) → ℕ :=
    Quotient.lift (Function.minimalPeriod σ) fun _ _ h ↦ h.minimalPeriod_eq
  rw [fullCycleType_eq_map_univ σ (Equiv.refl _) (f := f) (fun _ ↦ rfl)]
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨Quotient.mk (SameCycle.setoid σ) x, rfl⟩

/-- `σ.fullCycleType` has no duplicate cycle lengths iff any two points with equal minimal
period lie in the same cycle of `σ`. -/
theorem nodup_fullCycleType_iff (σ : Perm α) :
    σ.fullCycleType.Nodup ↔
      ∀ x y : α, Function.minimalPeriod σ x = Function.minimalPeriod σ y → σ.SameCycle x y := by
  classical
  let f : Quotient (SameCycle.setoid σ) → ℕ :=
    Quotient.lift (Function.minimalPeriod σ) fun _ _ hxy ↦ hxy.minimalPeriod_eq
  rw [fullCycleType_eq_map_univ σ (Equiv.refl _) (f := f) (fun _ ↦ rfl),
    Fintype.nodup_map_univ_iff_injective]
  constructor
  · intro hinj x y hper
    exact Quotient.exact (hinj (by simpa [f] using hper))
  · intro hsame q₁ q₂ hfq
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
    exact Quotient.sound (hsame x y hfq)

/-- If `σ.fullCycleType` has no duplicate cycle lengths, then any two elements whose cycle orbits
have the same cardinality lie in the same cycle of `σ`. -/
theorem sameCycle_of_fullCycleType_nodup_of_card_permOrbit_eq {σ : Perm α}
    (h : σ.fullCycleType.Nodup) {x y : α}
    (hcard : (σ.permOrbit x).card = (σ.permOrbit y).card) :
    σ.SameCycle x y := by
  rw [card_permOrbit_eq_minimalPeriod, card_permOrbit_eq_minimalPeriod] at hcard
  exact (nodup_fullCycleType_iff σ).mp h x y hcard

end FiniteCycleOrbits

/-- A permutation `σ` has a regular cycle if `0 < orderOf σ` and some point `x` has minimal
period equal to `orderOf σ`. -/
@[expose] def HasRegularCycle {α : Type*} (σ : Perm α) : Prop :=
  0 < orderOf σ ∧ ∃ x : α, Function.minimalPeriod σ x = orderOf σ

/-- Definitional unfolding of `Equiv.Perm.HasRegularCycle`. -/
theorem hasRegularCycle_def {α : Type*} (σ : Perm α) :
    σ.HasRegularCycle = (0 < orderOf σ ∧ ∃ x : α, Function.minimalPeriod σ x = orderOf σ) :=
  rfl

/-- Equivalence characterization of `Equiv.Perm.HasRegularCycle`. -/
@[simp, grind =]
theorem hasRegularCycle_iff {α : Type*} (σ : Perm α) :
    σ.HasRegularCycle ↔ 0 < orderOf σ ∧ ∃ x : α, Function.minimalPeriod σ x = orderOf σ :=
  Iff.rfl

/-- Having a regular cycle is invariant under conjugation by any equivalence `e : α ≃ β`. -/
theorem hasRegularCycle_permCongr {α β : Type*} (e : α ≃ β) (σ : Perm α) :
    (e.permCongr σ).HasRegularCycle ↔ σ.HasRegularCycle := by
  have hord : orderOf (e.permCongr σ) = orderOf σ := by
    rw [← Equiv.permCongrHom_coe]
    exact orderOf_injective (Equiv.permCongrHom e).toMonoidHom
      (Equiv.permCongrHom e).injective σ
  have hper (x : α) :
      Function.minimalPeriod (e.permCongr σ) (e x) = Function.minimalPeriod σ x := by
    rw [Function.minimalPeriod_eq_minimalPeriod_iff]
    intro n
    have hpow : ((e.permCongr σ) ^ n) (e x) = e ((σ ^ n) x) := by
      rw [← Equiv.permCongrHom_coe, ← map_pow, Equiv.permCongrHom_coe, Equiv.permCongr_apply,
        Equiv.symm_apply_apply]
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← coe_pow, hpow,
      EmbeddingLike.apply_eq_iff_eq]
  simp only [hasRegularCycle_iff, hord]
  constructor
  · rintro ⟨hpos, y, hy⟩
    obtain ⟨x, rfl⟩ := e.surjective y
    exact ⟨hpos, x, (hper x).symm.trans hy⟩
  · rintro ⟨hpos, x, hx⟩
    exact ⟨hpos, e x, (hper x).trans hx⟩

private lemma sup_mem_of_ne_zero {s : Multiset ℕ} (hs : s ≠ 0) : s.sup ∈ s := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a t ih =>
    by_cases ht : t = 0
    · subst ht; simp
    · rw [Multiset.sup_cons]
      rcases le_total a t.sup with h | h
      · rw [sup_eq_right.mpr h]
        exact Multiset.mem_cons_of_mem (ih ht)
      · rw [sup_eq_left.mpr h]
        exact Multiset.mem_cons_self a t

/-- On a finite decidable type, `σ.HasRegularCycle` holds iff `orderOf σ` occurs as a cycle
length in `σ.fullCycleType`. -/
theorem hasRegularCycle_iff_orderOf_mem_fullCycleType {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Perm α) :
    σ.HasRegularCycle ↔ orderOf σ ∈ σ.fullCycleType := by
  rw [hasRegularCycle_iff, mem_fullCycleType_iff_exists_minimalPeriod]
  exact and_iff_right (orderOf_pos σ)

/-- On a finite decidable type, `σ.HasRegularCycle` holds iff the maximum cycle length
`σ.fullCycleType.sup` equals `orderOf σ`. -/
theorem hasRegularCycle_iff_max_cycle {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) :
    σ.HasRegularCycle ↔ σ.fullCycleType.sup = orderOf σ := by
  rw [hasRegularCycle_iff_orderOf_mem_fullCycleType]
  refine ⟨fun hmem ↦ le_antisymm ?_ (Multiset.le_sup hmem), fun hsup ↦ ?_⟩
  · refine Multiset.sup_le.mpr fun k hk ↦ ?_
    rw [fullCycleType_def] at hk
    exact Nat.le_of_dvd (orderOf_pos σ) (dvd_of_mem_parts_partition hk)
  · have hne : σ.fullCycleType ≠ 0 := by
      intro h0
      rw [h0, Multiset.sup_zero, bot_eq_zero'] at hsup
      exact (orderOf_pos σ).ne hsup
    rw [← hsup]
    exact sup_mem_of_ne_zero hne

/-- On a finite type, `σ.HasRegularCycle` holds iff some point's minimal period is divisible by
every point's minimal period. -/
theorem hasRegularCycle_iff_exists_forall_minimalPeriod_dvd {α : Type*} [Finite α] (σ : Perm α) :
    σ.HasRegularCycle ↔
      ∃ x : α, ∀ y : α, Function.minimalPeriod σ y ∣ Function.minimalPeriod σ x := by
  rw [hasRegularCycle_iff]
  constructor
  · rintro ⟨_, x, hx⟩
    refine ⟨x, fun y ↦ ?_⟩
    rw [hx, ← Function.isPeriodicPt_iff_minimalPeriod_dvd]
    simp [Function.IsPeriodicPt, Function.IsFixedPt, ← coe_pow, pow_orderOf_eq_one]
  · rintro ⟨x, hx⟩
    refine ⟨orderOf_pos σ, x, Nat.dvd_antisymm ?_ (orderOf_dvd_of_pow_eq_one ?_)⟩
    · rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd]
      simp [Function.IsPeriodicPt, Function.IsFixedPt, ← coe_pow, pow_orderOf_eq_one]
    · ext y
      rw [one_apply, coe_pow, ← Function.IsFixedPt, ← Function.IsPeriodicPt,
        Function.isPeriodicPt_iff_minimalPeriod_dvd]
      exact hx y

end Equiv.Perm

/-! ### Rack Profiles and Connected Profiles -/

namespace Rack

/-- Conjugating the left translation `Rack.act' x` by a shelf equivalence `e : R₁ ≃◃ R₂` yields
`Rack.act' (e x)`. -/
theorem permCongr_act'_of_equiv {R₁ R₂ : Type*} [Rack R₁] [Rack R₂] (e : R₁ ≃◃ R₂) (x : R₁) :
    e.toEquiv.permCongr (act' x) = act' (e x) := by
  ext y
  simp

/-- Conjugating `Rack.act' x` by an automorphism `α : R ≃◃ R` yields `Rack.act' (α x)`. -/
theorem permCongr_act' {R : Type*} [Rack R] (α : R ≃◃ R) (x : R) :
    α.toEquiv.permCongr (act' x) = act' (α x) :=
  permCongr_act'_of_equiv α x

/-- The profile of a finite rack `R`: the multiset of full cycle types
`Equiv.Perm.fullCycleType (Rack.act' x)` over all `x : R`. -/
@[expose] def profile (R : Type*) [Rack R] [Fintype R] [DecidableEq R] :
    Multiset (Multiset ℕ) :=
  Finset.univ.val.map fun x : R ↦ Equiv.Perm.fullCycleType (act' x)

/-- Definitional unfolding of `Rack.profile`. -/
theorem profile_def (R : Type*) [Rack R] [Fintype R] [DecidableEq R] :
    profile R = Finset.univ.val.map fun x : R ↦ Equiv.Perm.fullCycleType (act' x) := rfl

/-- The cardinality of `Rack.profile R` equals `Fintype.card R`. -/
@[simp]
theorem card_profile (R : Type*) [Rack R] [Fintype R] [DecidableEq R] :
    (profile R).card = Fintype.card R := by
  rw [profile_def, Multiset.card_map, Finset.card_val, Finset.card_univ]

/-- Membership characterization for `Rack.profile R`. -/
@[simp, grind =]
theorem mem_profile_iff {R : Type*} [Rack R] [Fintype R] [DecidableEq R] {p : Multiset ℕ} :
    p ∈ profile R ↔ ∃ x : R, Equiv.Perm.fullCycleType (act' x) = p := by
  simp [profile_def]

/-- `Rack.profile` is invariant under rack equivalence `e : R₁ ≃◃ R₂`. -/
theorem profile_congr {R₁ R₂ : Type*} [Rack R₁] [Rack R₂] [Fintype R₁] [DecidableEq R₁]
    [Fintype R₂] [DecidableEq R₂] (e : R₁ ≃◃ R₂) :
    profile R₁ = profile R₂ := by
  rw [profile_def, profile_def, ← Finset.map_univ_equiv e.toEquiv, Finset.map_val,
    Multiset.map_map]
  refine Multiset.map_congr rfl fun x _ ↦ ?_
  change Equiv.Perm.fullCycleType (act' x) = Equiv.Perm.fullCycleType (act' (e x))
  rw [← permCongr_act'_of_equiv e x, Equiv.Perm.fullCycleType_permCongr]

/-- In a finite connected rack `R`, all left translations `Rack.act' x` have the same
`fullCycleType`. -/
theorem IsConnected.fullCycleType_act'_eq {R : Type*} [Rack R] [Fintype R] [DecidableEq R]
    (hR : IsConnected R) (x y : R) :
    Equiv.Perm.fullCycleType (act' x) = Equiv.Perm.fullCycleType (act' y) := by
  obtain ⟨⟨α, _⟩, hα⟩ := (isConnected_iff.mp hR).2 x y
  have hα' : α x = y := hα
  rw [← hα', ← permCongr_act' α x, Equiv.Perm.fullCycleType_permCongr]

/-- The common full cycle type of all left translations in a finite connected rack `R`. -/
@[expose] noncomputable def connectedProfile {R : Type*} [Rack R] [Fintype R] [DecidableEq R]
    (hR : IsConnected R) : Multiset ℕ :=
  Equiv.Perm.fullCycleType (act' hR.1.some)

/-- Definitional unfolding of `Rack.connectedProfile`. -/
theorem connectedProfile_def {R : Type*} [Rack R] [Fintype R] [DecidableEq R]
    (hR : IsConnected R) :
    connectedProfile hR = Equiv.Perm.fullCycleType (act' hR.1.some) := rfl

/-- For any element `x` of a finite connected rack `R`, `connectedProfile hR` equals
`Equiv.Perm.fullCycleType (Rack.act' x)`. -/
theorem connectedProfile_eq_fullCycleType {R : Type*} [Rack R] [Fintype R] [DecidableEq R]
    (hR : IsConnected R) (x : R) :
    connectedProfile hR = Equiv.Perm.fullCycleType (act' x) :=
  hR.fullCycleType_act'_eq hR.1.some x

/-- The profile of a finite connected rack `R` is `Fintype.card R` copies of
`Rack.connectedProfile hR`. -/
theorem profile_eq_replicate_of_isConnected {R : Type*} [Rack R] [Fintype R] [DecidableEq R]
    (hR : IsConnected R) :
    profile R = Multiset.replicate (Fintype.card R) (connectedProfile hR) := by
  rw [profile_def]
  have hconst :
      (fun x : R ↦ Equiv.Perm.fullCycleType (act' x)) = fun _ ↦ connectedProfile hR :=
    funext fun x ↦ (connectedProfile_eq_fullCycleType hR x).symm
  rw [hconst, Multiset.map_const', Finset.card_val, Finset.card_univ]

/-- `Rack.connectedProfile` is invariant under rack equivalence `e : R₁ ≃◃ R₂`. -/
theorem connectedProfile_congr {R₁ R₂ : Type*} [Rack R₁] [Rack R₂] [Fintype R₁] [DecidableEq R₁]
    [Fintype R₂] [DecidableEq R₂] (e : R₁ ≃◃ R₂)
    (h₁ : IsConnected R₁) (h₂ : IsConnected R₂) :
    connectedProfile h₁ = connectedProfile h₂ := by
  let x := h₁.1.some
  rw [connectedProfile_eq_fullCycleType h₁ x, connectedProfile_eq_fullCycleType h₂ (e x),
    ← permCongr_act'_of_equiv e x, Equiv.Perm.fullCycleType_permCongr]

end Rack

/-! ### Fixed-Point Cycle Counts in Quandles and Latin Quandles -/

namespace Quandle

/-- In any finite quandle `Q`, every left translation `Rack.act' x` fixes `x`, so `1` belongs to
`Equiv.Perm.fullCycleType (Rack.act' x)`. -/
theorem one_mem_fullCycleType_act' {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q]
    (x : Q) :
    1 ∈ Equiv.Perm.fullCycleType (Rack.act' x) := by
  rw [Equiv.Perm.mem_fullCycleType_iff_exists_minimalPeriod]
  exact ⟨x, Function.minimalPeriod_eq_one_iff_isFixedPt.mpr Quandle.fix⟩

end Quandle

namespace Shelf

/-- In any Latin quandle `Q`, `i` is the unique fixed point of `Rack.act' i`. -/
theorem IsLatin.existsUnique_fixedPt_act' {Q : Type*} [Quandle Q] (hQ : IsLatin Q) (i : Q) :
    ∃! j : Q, Rack.act' i j = j :=
  ⟨i, Quandle.fix, fun j hj ↦ ((hQ j).injective (hj.trans Quandle.fix.symm)).symm⟩

/-- In any Latin quandle `Q`, the fixed-point locus `Function.fixedPoints (Rack.act' i)` is the
singleton `{i}`. -/
theorem IsLatin.fixedPoints_act' {Q : Type*} [Quandle Q] (hQ : IsLatin Q) (i : Q) :
    Function.fixedPoints (Rack.act' i) = {i} := by
  ext j
  exact ⟨fun hj ↦ (hQ.existsUnique_fixedPt_act' i).unique hj Quandle.fix,
    fun hj ↦ hj ▸ Quandle.fix⟩

/-- In any finite Latin quandle `Q`, the multiplicity of `1` in
`Equiv.Perm.fullCycleType (Rack.act' i)` equals `1`. -/
theorem IsLatin.count_one_fullCycleType_act' {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q]
    (hQ : IsLatin Q) (i : Q) :
    (Equiv.Perm.fullCycleType (Rack.act' i)).count 1 = 1 := by
  let σ : Equiv.Perm Q := Rack.act' i
  have hcard : σ.supportFinset.card + 1 = Fintype.card Q :=
    (TauCeti.card_support_add_one_eq_card_iff_existsUnique_fixedPoint σ).mpr
      (hQ.existsUnique_fixedPt_act' i)
  change σ.fullCycleType.count 1 = 1
  rw [Equiv.Perm.count_one_fullCycleType]
  omega

end Shelf

/-! ### Hayashi's Conjecture, Dihedral Witnesses, Action Extensions, and Sharpness -/

namespace Quandle

/-- **Hayashi's conjecture** (C. Hayashi, *Canonical forms for operation tables of finite
connected quandles*, Comm. Algebra 41(9) (2013), 3340--3349; open problem, strictly a `Prop`
definition): in every finite connected quandle `Q`, every left translation `Rack.act' x` has a
regular cycle (a cycle of length equal to `orderOf (Rack.act' x)`, equivalently its maximum cycle
length equals its order). -/
@[expose] def HayashiConjecture.{u} : Prop :=
  ∀ (Q : Type u) [Finite Q] [Quandle Q],
    Rack.IsConnected Q → ∀ x : Q, Equiv.Perm.HasRegularCycle (Rack.act' x)

/-- Definitional unfolding of `Quandle.HayashiConjecture`. -/
theorem hayashiConjecture_def.{u} :
    HayashiConjecture.{u} =
      ∀ (Q : Type u) [Finite Q] [Quandle Q],
        Rack.IsConnected Q → ∀ x : Q, Equiv.Perm.HasRegularCycle (Rack.act' x) := rfl

/-- Equivalence characterization of `Quandle.HayashiConjecture`. -/
@[simp, grind =]
theorem hayashiConjecture_iff.{u} :
    HayashiConjecture.{u} ↔
      ∀ (Q : Type u) [Finite Q] [Quandle Q],
        Rack.IsConnected Q → ∀ x : Q, Equiv.Perm.HasRegularCycle (Rack.act' x) := Iff.rfl

/-- Conditional specialization of `Quandle.HayashiConjecture` to a finite connected quandle `Q`. -/
theorem HayashiConjecture.hasRegularCycle.{u} {Q : Type u} [Finite Q] [Quandle Q]
    (hH : HayashiConjecture.{u}) (hQ : Rack.IsConnected Q) (x : Q) :
    Equiv.Perm.HasRegularCycle (Rack.act' x) :=
  hH Q hQ x

/-- Conditional consequence of `Quandle.HayashiConjecture`: `orderOf (Rack.act' x)` belongs to
`Rack.connectedProfile hQ`. -/
theorem HayashiConjecture.orderOf_mem_connectedProfile.{u} {Q : Type u} [Fintype Q] [DecidableEq Q]
    [Quandle Q] (hH : HayashiConjecture.{u}) (hQ : Rack.IsConnected Q) (x : Q) :
    orderOf (Rack.act' x : Equiv.Perm Q) ∈ Rack.connectedProfile hQ := by
  rw [Rack.connectedProfile_eq_fullCycleType hQ x,
    ← Equiv.Perm.hasRegularCycle_iff_orderOf_mem_fullCycleType]
  exact hH.hasRegularCycle hQ x

/-- Conditional consequence of `Quandle.HayashiConjecture`: the maximum cycle length
`(Rack.connectedProfile hQ).sup` equals `orderOf (Rack.act' x)`. -/
theorem HayashiConjecture.sup_connectedProfile_eq_orderOf.{u} {Q : Type u} [Fintype Q]
    [DecidableEq Q] [Quandle Q] (hH : HayashiConjecture.{u}) (hQ : Rack.IsConnected Q) (x : Q) :
    (Rack.connectedProfile hQ).sup = orderOf (Rack.act' x : Equiv.Perm Q) := by
  rw [Rack.connectedProfile_eq_fullCycleType hQ x, ← Equiv.Perm.hasRegularCycle_iff_max_cycle]
  exact hH.hasRegularCycle hQ x

/-- For every odd `n : ℕ`, the full cycle type of `Rack.act' x` on `Dihedral n` consists of one
`1`-cycle and `(n - 1) / 2` `2`-cycles. -/
theorem fullCycleType_act'_dihedral_of_odd {n : ℕ} (hn : Odd n) (x : Dihedral n) :
    let : NeZero n := ⟨hn.pos.ne'⟩
    Equiv.Perm.fullCycleType (Rack.act' x) = Multiset.replicate ((n - 1) / 2) 2 + {1} := by
  have hnz : NeZero n := ⟨hn.pos.ne'⟩
  let σ : Equiv.Perm (Dihedral n) := Rack.act' x
  have hsq : σ ^ 2 = 1 := by
    ext y
    simp [σ, sq, Rack.act'_apply, isInvolutory_dihedral n x y]
  have hprime2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hct : σ.cycleType = Multiset.replicate σ.cycleType.card 2 :=
    Equiv.Perm.cycleType_of_pow_prime_eq_one hsq
  have hl := isLatin_dihedral_of_odd hn
  have hcount : σ.fullCycleType.count 1 = 1 := hl.count_one_fullCycleType_act' x
  have hcard : σ.supportFinset.card + 1 = Fintype.card (Dihedral n) := by
    rw [Equiv.Perm.count_one_fullCycleType] at hcount
    have hle : σ.supportFinset.card ≤ Fintype.card (Dihedral n) := σ.supportFinset.card_le_univ
    omega
  have hcardZ : Fintype.card (Dihedral n) = n :=
    (Fintype.card_congr (Dihedral.equivZMod n)).trans (ZMod.card n)
  have hsum : σ.cycleType.card * 2 = n - 1 := by
    have hs := σ.sum_cycleType
    rw [hct, Multiset.sum_replicate, smul_eq_mul] at hs
    omega
  have hlen : σ.cycleType.card = (n - 1) / 2 := by omega
  change σ.fullCycleType = Multiset.replicate ((n - 1) / 2) 2 + {1}
  rw [Equiv.Perm.fullCycleType_def, Equiv.Perm.parts_partition, hct, hlen, hcardZ]
  have hsub : n - σ.supportFinset.card = 1 := by omega
  rw [hsub, Multiset.replicate_one]

/-- For every `n ≥ 3`, every left translation `Rack.act' x` on `Dihedral n` has order `2`. -/
theorem orderOf_act'_dihedral {n : ℕ} (hn : 3 ≤ n) (x : Dihedral n) :
    orderOf (Rack.act' x : Equiv.Perm (Dihedral n)) = 2 := by
  let σ : Equiv.Perm (Dihedral n) := Rack.act' x
  have hsq : σ ^ 2 = 1 := by
    ext y
    simp [σ, sq, Rack.act'_apply, isInvolutory_dihedral n x y]
  refine orderOf_eq_prime hsq fun h1 ↦ ?_
  have hy := congrArg Dihedral.toZMod
    (congrFun (congrArg DFunLike.coe h1) (Dihedral.ofZMod (Dihedral.toZMod x + 1)))
  simp only [Equiv.Perm.one_apply, Rack.act'_apply, Dihedral.toZMod_act,
    Dihedral.toZMod_ofZMod] at hy
  have h20 : (2 : ZMod n) = 0 := by
    calc (2 : ZMod n) =
          (Dihedral.toZMod x + 1) - (2 * Dihedral.toZMod x - (Dihedral.toZMod x + 1)) := by ring
      _ = 0 := by rw [hy, sub_self]
  have hnz : NeZero n := ⟨by omega⟩
  have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp (by simpa using h20)
  have hle : n ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- For every odd `n` with `3 ≤ n`, every left translation `Rack.act' x` on `Dihedral n` has a
regular cycle (of length `2 = orderOf (Rack.act' x)`). -/
theorem hasRegularCycle_act'_dihedral_of_odd {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n)
    (x : Dihedral n) :
    Equiv.Perm.HasRegularCycle (Rack.act' x) := by
  have hnz : NeZero n := ⟨hn.pos.ne'⟩
  rw [Equiv.Perm.hasRegularCycle_iff_orderOf_mem_fullCycleType,
    orderOf_act'_dihedral hn3 x, fullCycleType_act'_dihedral_of_odd hn x]
  refine Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨?_, rfl⟩))
  omega

/-- The connected profile of `Dihedral 3` is `{1, 2}`. -/
theorem connectedProfile_dihedral_three (h : Rack.IsConnected (Dihedral 3)) :
    Rack.connectedProfile h = {1, 2} := by
  rw [Rack.connectedProfile_eq_fullCycleType h (Dihedral.ofZMod 0),
    fullCycleType_act'_dihedral_of_odd ⟨1, rfl⟩ (Dihedral.ofZMod 0)]
  decide

/-- The connected profile of `Dihedral 5` is `{1, 2, 2}`. -/
theorem connectedProfile_dihedral_five (h : Rack.IsConnected (Dihedral 5)) :
    Rack.connectedProfile h = {1, 2, 2} := by
  rw [Rack.connectedProfile_eq_fullCycleType h (Dihedral.ofZMod 0),
    fullCycleType_act'_dihedral_of_odd ⟨2, rfl⟩ (Dihedral.ofZMod 0)]
  decide

/-- Action-extension disjoint-union quandle on `Q ⊕ X`, where `Q` acts on itself by its quandle
operation, `q : Q` acts on `X` via `ρ q`, and `X` acts trivially on `Q ⊕ X`. -/
@[expose, instance_reducible]
def sumTrivial {Q X : Type*} [Quandle Q] (ρ : Q →◃ Conj (Equiv.Perm X)) : Quandle (Q ⊕ X) where
  act
    | Sum.inl q₁, Sum.inl q₂ => Sum.inl (q₁ ◃ q₂)
    | Sum.inl q, Sum.inr x => Sum.inr (ρ q x)
    | Sum.inr _, z => z
  invAct
    | Sum.inl q₁, Sum.inl q₂ => Sum.inl (q₁ ◃⁻¹ q₂)
    | Sum.inl q, Sum.inr x => Sum.inr ((ρ q).symm x)
    | Sum.inr _, z => z
  self_distrib {u v w} := by
    rcases u with q₁ | x₁ <;> rcases v with q₂ | x₂ <;> rcases w with q₃ | x₃
    · exact congrArg Sum.inl Shelf.self_distrib
    · have hρ : ρ (q₁ ◃ q₂) = ρ q₁ * ρ q₂ * (ρ q₁)⁻¹ := ρ.map_act
      change Sum.inr (ρ q₁ (ρ q₂ x₃)) = Sum.inr (ρ (q₁ ◃ q₂) (ρ q₁ x₃))
      rw [hρ]
      simp [Equiv.Perm.mul_apply]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  left_inv u v := by
    rcases u with q₁ | x₁ <;> rcases v with q₂ | x₂
    · exact congrArg Sum.inl (Rack.left_inv q₁ q₂)
    · exact congrArg Sum.inr ((ρ q₁).symm_apply_apply x₂)
    · rfl
    · rfl
  right_inv u v := by
    rcases u with q₁ | x₁ <;> rcases v with q₂ | x₂
    · exact congrArg Sum.inl (Rack.right_inv q₁ q₂)
    · exact congrArg Sum.inr ((ρ q₁).apply_symm_apply x₂)
    · rfl
    · rfl
  fix {u} := by
    rcases u with q | x
    · exact congrArg Sum.inl Quandle.fix
    · rfl

/-- Evaluation of `(sumTrivial ρ).act` on two left summands. -/
@[simp]
theorem sumTrivial_act_inl_inl {Q X : Type*} [Quandle Q] (ρ : Q →◃ Conj (Equiv.Perm X))
    (q₁ q₂ : Q) :
    (sumTrivial ρ).act (Sum.inl q₁) (Sum.inl q₂) = Sum.inl (q₁ ◃ q₂) := rfl

/-- Evaluation of `(sumTrivial ρ).act` of a left summand on a right summand. -/
@[simp]
theorem sumTrivial_act_inl_inr {Q X : Type*} [Quandle Q] (ρ : Q →◃ Conj (Equiv.Perm X))
    (q : Q) (x : X) :
    (sumTrivial ρ).act (Sum.inl q) (Sum.inr x) = Sum.inr (ρ q x) := rfl

/-- Evaluation of `(sumTrivial ρ).act` of a right summand on any element. -/
@[simp]
theorem sumTrivial_act_inr {Q X : Type*} [Quandle Q] (ρ : Q →◃ Conj (Equiv.Perm X))
    (x : X) (z : Q ⊕ X) :
    (sumTrivial ρ).act (Sum.inr x) z = z := rfl

/-- Evaluation of `(sumTrivial ρ).invAct` on two left summands. -/
@[simp]
theorem sumTrivial_invAct_inl_inl {Q X : Type*} [Quandle Q] (ρ : Q →◃ Conj (Equiv.Perm X))
    (q₁ q₂ : Q) :
    (sumTrivial ρ).invAct (Sum.inl q₁) (Sum.inl q₂) = Sum.inl (q₁ ◃⁻¹ q₂) := rfl

/-- Evaluation of `(sumTrivial ρ).invAct` of a left summand on a right summand. -/
@[simp]
theorem sumTrivial_invAct_inl_inr {Q X : Type*} [Quandle Q] (ρ : Q →◃ Conj (Equiv.Perm X))
    (q : Q) (x : X) :
    (sumTrivial ρ).invAct (Sum.inl q) (Sum.inr x) = Sum.inr ((ρ q).symm x) := rfl

/-- Evaluation of `(sumTrivial ρ).invAct` of a right summand on any element. -/
@[simp]
theorem sumTrivial_invAct_inr {Q X : Type*} [Quandle Q] (ρ : Q →◃ Conj (Equiv.Perm X))
    (x : X) (z : Q ⊕ X) :
    (sumTrivial ρ).invAct (Sum.inr x) z = z := rfl

/-- When both `Q` and `X` are nonempty, the action-extension quandle `sumTrivial ρ` is not
connected. -/
theorem not_isConnected_sumTrivial {Q X : Type*} [Quandle Q] [Nonempty Q] [Nonempty X]
    (ρ : Q →◃ Conj (Equiv.Perm X)) :
    ¬ @Rack.IsConnected (Q ⊕ X) (sumTrivial ρ).toRack := by
  let _ : Quandle (Q ⊕ X) := sumTrivial ρ
  let f : (Q ⊕ X) →◃ Shelf.Trivial Bool :=
    { toFun := fun z ↦ Shelf.Trivial.ofVal z.isLeft
      map_act' := by
        intro u v
        rcases u with q₁ | x₁ <;> rcases v with q₂ | x₂ <;> rfl }
  have hsurj : Function.Surjective f := fun b ↦ by
    rcases b with ⟨_ | _⟩
    · exact ⟨Sum.inr (Classical.arbitrary X), rfl⟩
    · exact ⟨Sum.inl (Classical.arbitrary Q), rfl⟩
  intro hconn
  have hsub : Subsingleton Bool :=
    (Rack.isConnected_trivial_iff.mp (hconn.of_surjective f hsurj)).2
  exact not_subsingleton Bool hsub

/-- On `sumTrivial ρ`, the full cycle type of left translation by `Sum.inl q` is the multiset sum
of `Equiv.Perm.fullCycleType (Rack.act' q)` and `(ρ q).fullCycleType`. -/
theorem fullCycleType_act'_sumTrivial_inl {Q X : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q]
    [Fintype X] [DecidableEq X] (ρ : Q →◃ Conj (Equiv.Perm X)) (q : Q) :
    Equiv.Perm.fullCycleType (@Rack.act' (Q ⊕ X) (sumTrivial ρ).toRack (Sum.inl q)) =
      Equiv.Perm.fullCycleType (Rack.act' q) + (ρ q).fullCycleType := by
  let σ : Equiv.Perm (Q ⊕ X) := @Rack.act' (Q ⊕ X) (sumTrivial ρ).toRack (Sum.inl q)
  have hpres : ∀ z : Q ⊕ X, z.isLeft = true ↔ (σ z).isLeft = true := by
    intro z
    rcases z with q' | x <;> rfl
  have hsplit := Equiv.Perm.fullCycleType_eq_add_subtypePerm σ (fun z ↦ z.isLeft = true)
    (fun z ↦ (hpres z).symm)
  let eQ : {z : Q ⊕ X // z.isLeft = true} ≃ Q :=
    { toFun := fun z ↦ match z with | ⟨Sum.inl q', _⟩ => q'
      invFun := fun q' ↦ ⟨Sum.inl q', rfl⟩
      left_inv := fun z ↦ by
        rcases z with ⟨q' | x, h⟩
        · rfl
        · simp at h
      right_inv := fun _ ↦ rfl }
  let eX : {z : Q ⊕ X // ¬ (z.isLeft = true)} ≃ X :=
    { toFun := fun z ↦ match z with | ⟨Sum.inr x, _⟩ => x
      invFun := fun x ↦ ⟨Sum.inr x, by simp⟩
      left_inv := fun z ↦ by
        rcases z with ⟨q' | x, h⟩
        · simp at h
        · rfl
      right_inv := fun _ ↦ rfl }
  have hcQ : eQ.permCongr (σ.subtypePerm fun z ↦ (hpres z).symm) = Rack.act' q := by
    ext q'
    rfl
  have hcX : eX.permCongr (σ.subtypePerm fun z ↦ not_congr (hpres z).symm) = ρ q := by
    ext x
    rfl
  change σ.fullCycleType = Equiv.Perm.fullCycleType (Rack.act' q) + (ρ q).fullCycleType
  rw [hsplit, ← hcQ, ← hcX, Equiv.Perm.fullCycleType_permCongr,
    Equiv.Perm.fullCycleType_permCongr]

/-- On `sumTrivial ρ`, the order of left translation by `Sum.inl q` is
`Nat.lcm (orderOf (Rack.act' q)) (orderOf (ρ q))`. -/
theorem orderOf_act'_sumTrivial_inl {Q X : Type*} [Quandle Q] [Finite Q] [Finite X]
    (ρ : Q →◃ Conj (Equiv.Perm X)) (q : Q) :
    orderOf (@Rack.act' (Q ⊕ X) (sumTrivial ρ).toRack (Sum.inl q) : Equiv.Perm (Q ⊕ X)) =
      Nat.lcm (orderOf (Rack.act' q : Equiv.Perm Q)) (orderOf (ρ q)) := by
  classical
  have hfq := Fintype.ofFinite Q
  have hfx := Fintype.ofFinite X
  let σ : Equiv.Perm (Q ⊕ X) := @Rack.act' (Q ⊕ X) (sumTrivial ρ).toRack (Sum.inl q)
  have hq : (Equiv.Perm.fullCycleType (Rack.act' q : Equiv.Perm Q)).lcm =
      orderOf (Rack.act' q : Equiv.Perm Q) := by
    rw [Equiv.Perm.fullCycleType_def, Equiv.Perm.lcm_parts_partition]
  have hx : (ρ q).fullCycleType.lcm = orderOf (ρ q) := by
    rw [Equiv.Perm.fullCycleType_def, Equiv.Perm.lcm_parts_partition]
  change orderOf σ = Nat.lcm (orderOf (Rack.act' q : Equiv.Perm Q)) (orderOf (ρ q))
  rw [← Equiv.Perm.lcm_parts_partition σ, ← Equiv.Perm.fullCycleType_def,
    fullCycleType_act'_sumTrivial_inl, Multiset.lcm_add, hq, hx]
  rfl

private def phi3Perm : Equiv.Perm (ZMod 2 × ZMod 2) where
  toFun p := (p.2, p.1 + p.2)
  invFun p := (p.1 + p.2, p.1)
  left_inv p := by revert p; decide
  right_inv p := by revert p; decide

private lemma fullCycleType_phi3Perm : phi3Perm.fullCycleType = {1, 3} := by
  have hsup : phi3Perm.supportFinset.card = 3 := by decide
  have h3 : phi3Perm.cycleType = {3} := (card_supportFinset_eq_three_iff.mp hsup).cycleType
  rw [Equiv.Perm.fullCycleType_def, Equiv.Perm.parts_partition, h3]
  decide

private lemma orderOf_phi3Perm : orderOf phi3Perm = 3 := by
  rw [← Equiv.Perm.lcm_parts_partition, ← Equiv.Perm.fullCycleType_def, fullCycleType_phi3Perm]
  decide

@[instance_reducible]
private def uliftQuandle.{u} {Q : Type*} [Quandle Q] : Quandle (ULift.{u} Q) where
  act a b := ULift.up (a.down ◃ b.down)
  invAct a b := ULift.up (a.down ◃⁻¹ b.down)
  self_distrib {_ _ _} := congrArg ULift.up Shelf.self_distrib
  left_inv _ _ := congrArg ULift.up (Rack.left_inv _ _)
  right_inv _ _ := congrArg ULift.up (Rack.right_inv _ _)
  fix {_} := congrArg ULift.up Quandle.fix

/-- Counterexample showing connectedness cannot be omitted from `Quandle.HayashiConjecture`:
in every universe `u`, there exists a finite (`7`-element) disconnected quandle `Q : Type u`
(`ULift.{u}` of `Dihedral 3` acting by the order-`3` automorphism `(a, b) ↦ (b, a + b)` on a
trivial `ZMod 2 × ZMod 2` component) and an element `x : Q` such that `Rack.act' x` has cycle
lengths `{1, 1, 2, 3}` and order `6`, hence has no regular cycle. -/
theorem not_forall_hasRegularCycle_act'_without_isConnected.{u} :
    ∃ (Q : Type u) (_ : Finite Q) (_ : Quandle Q) (x : Q),
      ¬ Equiv.Perm.HasRegularCycle (Rack.act' x) := by
  let ρ : Dihedral 3 →◃ Conj (Equiv.Perm (ZMod 2 × ZMod 2)) :=
    { toFun := fun _ ↦ phi3Perm
      map_act' := by simp }
  let q7 : Quandle (Dihedral 3 ⊕ (ZMod 2 × ZMod 2)) := sumTrivial ρ
  let qU : Quandle (ULift.{u} (Dihedral 3 ⊕ (ZMod 2 × ZMod 2))) := @uliftQuandle _ q7
  let x0 : Dihedral 3 ⊕ (ZMod 2 × ZMod 2) := Sum.inl (Dihedral.ofZMod 0)
  refine ⟨ULift.{u} (Dihedral 3 ⊕ (ZMod 2 × ZMod 2)), inferInstance, qU, ULift.up x0, ?_⟩
  have hbase : ¬ Equiv.Perm.HasRegularCycle (@Rack.act' _ q7.toRack x0) := by
    rw [@Equiv.Perm.hasRegularCycle_iff_orderOf_mem_fullCycleType _ _ _
      (@Rack.act' _ q7.toRack x0)]
    have hρ0 : ρ (Dihedral.ofZMod 0) = phi3Perm := rfl
    have hct :
        Equiv.Perm.fullCycleType (@Rack.act' _ q7.toRack x0) = {1, 1, 2, 3} := by
      change Equiv.Perm.fullCycleType
          (@Rack.act' _ (sumTrivial ρ).toRack (Sum.inl (Dihedral.ofZMod 0))) = _
      rw [fullCycleType_act'_sumTrivial_inl,
        fullCycleType_act'_dihedral_of_odd ⟨1, rfl⟩ (Dihedral.ofZMod 0), hρ0,
        fullCycleType_phi3Perm]
      decide
    have hord :
        orderOf (@Rack.act' _ q7.toRack x0 : Equiv.Perm (Dihedral 3 ⊕ (ZMod 2 × ZMod 2))) = 6 := by
      change orderOf (@Rack.act' _ (sumTrivial ρ).toRack (Sum.inl (Dihedral.ofZMod 0)) :
        Equiv.Perm (Dihedral 3 ⊕ (ZMod 2 × ZMod 2))) = 6
      rw [orderOf_act'_sumTrivial_inl, orderOf_act'_dihedral (by decide), hρ0, orderOf_phi3Perm]
      decide
    rw [hct, hord]
    decide
  have hconj :
      Equiv.ulift.symm.permCongr (@Rack.act' _ q7.toRack x0) =
        @Rack.act' _ qU.toRack (ULift.up x0) := by
    ext ⟨z⟩
    rfl
  intro hreg
  rw [← hconj, Equiv.Perm.hasRegularCycle_permCongr] at hreg
  exact hbase hreg

end Quandle

end
