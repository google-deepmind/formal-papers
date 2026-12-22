module

public import TauCeti.Combinatorics.RibbonGraph.Contraction

import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# Edge Deletion–Contraction Calculus and Canonical Chord-Diagram Planarity

This module extends `TauCeti.Combinatorics.RibbonGraph.Contraction` and
`TauCeti.Combinatorics.ChordDiagram` with the algebraic deletion–contraction calculus on finite dart
sets and the canonical chord-diagram planarity theory for spanning-tree contractions:

* **Active edge count and dart Euler characteristic**: on `[Fintype X]`, `involutionEdgeCount α =
  Fintype.card X - orbitCount α` counts active edges (`2 * involutionEdgeCount α =
  Fintype.card {x // α x ≠ x}` for involutions), and `dartEulerChar ρ α = orbitCount ρ -
  involutionEdgeCount α + orbitCount (α * ρ)` gives `V - E + F`, which is universally even and at
  most twice the number of `<ρ, α>`-orbits (`≤ 2` under pretransitivity on nonempty `X`).
* **Single-edge contraction, deletion, and Poincaré duality**: `contractRot` and `deleteInvolution`
  preserve boundary faces under contraction
  (`deleteInvolution α x * contractRot ρ α x = α * ρ`), satisfy the four exact Euler characteristic
  step laws, and intertwine contraction with deletion under vertex–face Poincaré duality.
* **Spanning-tree contractions and canonical chord-diagram planarity**: every
  `c : SpanningTreeContraction ρ α` forces `Nonempty X`, conserves `dartEulerChar`, satisfies the
  first-Betti band-count identity `involutionEdgeCount c.matching + orbitCount ρ =
  involutionEdgeCount α + 1`, and characterizes ribbon trees by `c.matching = 1 ↔
  involutionEdgeCount α + 1 = orbitCount ρ`. Via `c.cyclicNumbering`, `c.chordMatching` defines
  `c.IsPlanarContraction`, equivalent to `dartEulerChar ρ α = 2` and hence independent of both the
  cyclic numbering and the spanning tree, separated by nested and crossing witnesses on `Fin 4`.

## Main declarations

* `TauCeti.involutionEdgeCount`, `TauCeti.two_mul_involutionEdgeCount`, `TauCeti.dartEulerChar`,
  `TauCeti.even_dartEulerChar`, `TauCeti.dartEulerChar_le_two_mul_orbits`,
  `TauCeti.dartEulerChar_le_two_of_isPretransitive`.
* `TauCeti.contractRot`, `TauCeti.deleteInvolution`,
  `TauCeti.dartEulerChar_contract_of_not_sameCycle`, `TauCeti.dartEulerChar_contract_of_sameCycle`,
  `TauCeti.dartEulerChar_delete_of_not_sameCycle_face`,
  `TauCeti.dartEulerChar_delete_of_sameCycle_face`, `TauCeti.contractRot_face_eq_delete_face`,
  `TauCeti.deleteInvolution_mul_contractRot_face`.
* `TauCeti.SpanningTreeContraction.dartEulerChar_eq`,
  `TauCeti.SpanningTreeContraction.involutionEdgeCount_matching_add`,
  `TauCeti.SpanningTreeContraction.matching_eq_one_iff`,
  `TauCeti.SpanningTreeContraction.cyclicNumbering`,
  `TauCeti.SpanningTreeContraction.chordMatching`,
  `TauCeti.SpanningTreeContraction.IsPlanarContraction`,
  `TauCeti.SpanningTreeContraction.isPlanarContraction_iff_dartEulerChar_eq_two`,
  `TauCeti.SpanningTreeContraction.isNoncrossingMatching_permCongr_iff_isPlanarContraction`,
  `TauCeti.SpanningTreeContraction.isPlanarContraction_iff_isPlanarContraction`.
* `TauCeti.planarFin4Contraction`, `TauCeti.crossingFin4Contraction`,
  `TauCeti.exists_nontrivial_isPlanarContraction_and_not`.

## References

* Markus Chimani, Ivo Hedtke, Tilo Wiedera, *Exact Algorithms for the Maximum Planar Subgraph
  Problem: New Models and Experiments*, arXiv:1804.07143 (2018) (source licensed under CC BY
  4.0).
-/

public section

open Equiv Equiv.Perm MulAction

namespace TauCeti

/-! ### 1. Active Edge Count and Dart Euler Characteristic -/

section DartEulerCharacteristic

variable {X Y : Type*}

/-- The **active edge count** of a permutation `α` on a finite set `X` of darts, defined as
`Fintype.card X - orbitCount α`. When `α` is an involution, fixed points cancel and each `2`-element
orbit `{x, α x}` contributes one active edge; in general this equals the reflection length of
`α`. -/
noncomputable def involutionEdgeCount [Fintype X] (α : Perm X) : ℕ :=
  Fintype.card X - orbitCount α

/-- Defining formula for `TauCeti.involutionEdgeCount`. -/
theorem involutionEdgeCount_def [Fintype X] (α : Perm X) :
    involutionEdgeCount α = Fintype.card X - orbitCount α := (rfl)

/-- Because every permutation has at most `Fintype.card X` orbits, the active edge count and the
orbit count sum to `Fintype.card X` without subtraction truncation. -/
theorem involutionEdgeCount_add_orbitCount [Fintype X] (α : Perm X) :
    involutionEdgeCount α + orbitCount α = Fintype.card X := by
  have hle : orbitCount α ≤ Fintype.card X := by
    simpa only [Nat.card_eq_fintype_card] using α.orbitCount_le_card
  rw [involutionEdgeCount_def]
  exact Nat.sub_add_cancel hle

/-- The identity permutation has zero active edges. -/
@[simp] theorem involutionEdgeCount_one [Fintype X] :
    involutionEdgeCount (1 : Perm X) = 0 := by
  rw [involutionEdgeCount_def, orbitCount_one, Nat.card_eq_fintype_card, Nat.sub_self]

/-- Transporting a permutation along an equivalence of finite types preserves its active edge
count. -/
theorem involutionEdgeCount_permCongr [Fintype X] [Fintype Y] (e : X ≃ Y) (α : Perm X) :
    involutionEdgeCount (e.permCongr α) = involutionEdgeCount α := by
  rw [involutionEdgeCount_def, involutionEdgeCount_def, Fintype.card_congr e.symm,
    Equiv.orbitCount_permCongr]

/-- Conjugating a permutation preserves its active edge count. -/
@[simp] theorem involutionEdgeCount_conj [Fintype X] (g α : Perm X) :
    involutionEdgeCount (g * α * g⁻¹) = involutionEdgeCount α := by
  rw [involutionEdgeCount_def, involutionEdgeCount_def, orbitCount_conj]

/-- Inverting a permutation preserves its active edge count. -/
@[simp] theorem involutionEdgeCount_inv [Fintype X] (α : Perm X) :
    involutionEdgeCount α⁻¹ = involutionEdgeCount α := by
  rw [involutionEdgeCount_def, involutionEdgeCount_def, orbitCount_inv]

/-- The active edge count never exceeds the number of darts. -/
theorem involutionEdgeCount_le_card [Fintype X] (α : Perm X) :
    involutionEdgeCount α ≤ Fintype.card X := by
  have h := involutionEdgeCount_add_orbitCount α
  omega

/-- A permutation on a finite type has zero active edges if and only if it is the identity. -/
@[simp] theorem involutionEdgeCount_eq_zero_iff [Fintype X] (α : Perm X) :
    involutionEdgeCount α = 0 ↔ α = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ involutionEdgeCount_one⟩
  have hcard : orbitCount α = Fintype.card X := by
    have hsum := involutionEdgeCount_add_orbitCount α
    omega
  classical
  let _ : Fintype (Quotient (SameCycle.setoid α)) := Fintype.ofFinite _
  have hqcard : Fintype.card X = Fintype.card (Quotient (SameCycle.setoid α)) := by
    rw [← hcard, orbitCount_def, Nat.card_eq_fintype_card]
  have hbij : Function.Bijective (Quotient.mk (SameCycle.setoid α)) :=
    (Fintype.bijective_iff_surjective_and_card _).mpr ⟨Quotient.mk_surjective, hqcard⟩
  ext x
  exact hbij.1 (Quotient.sound ⟨-1, by simp⟩)

/-- A permutation on a finite type has at least one active edge if and only if it is nontrivial. -/
theorem involutionEdgeCount_pos_iff [Fintype X] (α : Perm X) :
    0 < involutionEdgeCount α ↔ α ≠ 1 := by
  rw [Nat.pos_iff_ne_zero, not_iff_not, involutionEdgeCount_eq_zero_iff]

/-- A single transposition of two distinct darts has active edge count `1`. -/
theorem involutionEdgeCount_swap [Fintype X] [DecidableEq X] {x y : X} (hxy : x ≠ y) :
    involutionEdgeCount (Equiv.swap x y) = 1 := by
  have hswap := orbitCount_swap_add_one hxy
  rw [Nat.card_eq_fintype_card] at hswap
  have hsum := involutionEdgeCount_add_orbitCount (Equiv.swap x y)
  omega

/-- **Moved-dart pairing identity.** For an involution `α` on a finite type `X`, twice the active
edge count equals the number of moved darts `{x : X // α x ≠ x}`. -/
theorem two_mul_involutionEdgeCount [Fintype X] [DecidableEq X] {α : Perm X}
    (hα : Function.Involutive α) :
    2 * involutionEdgeCount α = Fintype.card {x : X // α x ≠ x} := by
  let αM : Perm {x : X // α x ≠ x} :=
    α.subtypePerm fun x ↦ by rw [hα x]; exact ne_comm
  have hpm : IsPerfectMatching αM := by
    rw [isPerfectMatching_iff]
    exact ⟨fun a ↦ Subtype.ext (hα a.val), fun a h ↦ a.property (congrArg Subtype.val h)⟩
  have htwo : 2 * orbitCount αM = Fintype.card {x : X // α x ≠ x} := by
    simpa only [Nat.card_eq_fintype_card] using hpm.two_mul_orbitCount
  have hcard : Fintype.card {x : X // α x = x} + Fintype.card {x : X // α x ≠ x} =
      Fintype.card X := by
    simp only [Fintype.card_subtype]
    simpa only [Finset.card_univ] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun x : X ↦ α x = x)
  have hscM (a b : {x : X // α x ≠ x}) : αM.SameCycle a b ↔ α.SameCycle a.val b.val := by
    rw [hpm.involutive.sameCycle_iff, hα.sameCycle_iff, Subtype.ext_iff, Subtype.ext_iff]
    rfl
  let φ : Quotient (SameCycle.setoid αM) ⊕ {x : X // α x = x} →
      Quotient (SameCycle.setoid α) :=
    Sum.elim (Quotient.map Subtype.val fun a b hab ↦ (hscM a b).mp hab)
      (fun x ↦ Quotient.mk (SameCycle.setoid α) x.val)
  have hinj : Function.Injective φ := by
    rintro (q₁ | x₁) (q₂ | x₂) h
    · induction q₁ using Quotient.inductionOn with | _ a =>
      induction q₂ using Quotient.inductionOn with | _ b =>
      exact congrArg Sum.inl (Quotient.sound ((hscM a b).mpr (Quotient.exact h)))
    · induction q₁ using Quotient.inductionOn with | _ a =>
      rcases (hα.sameCycle_iff a.val x₂.val).mp (Quotient.exact h) with hax | hax
      · exact (a.property (hax ▸ x₂.property)).elim
      · rw [x₂.property] at hax
        exact (a.property (hax ▸ x₂.property)).elim
    · induction q₂ using Quotient.inductionOn with | _ b =>
      rcases (hα.sameCycle_iff x₁.val b.val).mp (Quotient.exact h) with hxb | hxb
      · exact (b.property (hxb ▸ x₁.property)).elim
      · have hbx : b.val = x₁.val :=
        (by rw [hxb, hα b.val] : α x₁.val = b.val).symm.trans x₁.property
        exact (b.property (hbx ▸ x₁.property)).elim
    · rcases (hα.sameCycle_iff x₁.val x₂.val).mp (Quotient.exact h) with hxx | hxx
      · exact congrArg Sum.inr (Subtype.ext hxx)
      · rw [x₂.property] at hxx
        exact congrArg Sum.inr (Subtype.ext hxx)
  have hsurj : Function.Surjective φ := by
    intro c
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    by_cases hx : α x = x
    · exact ⟨Sum.inr ⟨x, hx⟩, rfl⟩
    · exact ⟨Sum.inl (Quotient.mk (SameCycle.setoid αM) ⟨x, hx⟩), rfl⟩
  have horb : orbitCount αM + Fintype.card {x : X // α x = x} = orbitCount α := by
    have heq := Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩)
    rwa [Nat.card_sum, ← orbitCount_def, ← orbitCount_def, Nat.card_eq_fintype_card] at heq
  have hedge := involutionEdgeCount_add_orbitCount α
  omega

/-- For a fixed-point-free involution (perfect matching), twice the active edge count equals the
total number of darts. -/
theorem two_mul_involutionEdgeCount_of_isPerfectMatching [Fintype X] {α : Perm X}
    (hα : IsPerfectMatching α) :
    2 * involutionEdgeCount α = Fintype.card X := by
  have htwo : 2 * orbitCount α = Fintype.card X := by
    simpa only [Nat.card_eq_fintype_card] using hα.two_mul_orbitCount
  have hsum := involutionEdgeCount_add_orbitCount α
  omega

/-- Every involution on a finite type moves an even number of elements. -/
theorem even_card_moved_of_involutive [Fintype X] [DecidableEq X] {α : Perm X}
    (hα : Function.Involutive α) :
    Even (Fintype.card {x : X // α x ≠ x}) :=
  ⟨involutionEdgeCount α, by rw [← two_mul_involutionEdgeCount hα, two_mul]⟩

/-- The sign of any permutation on a finite type is `(-1)` raised to its active edge count. -/
theorem sign_eq_neg_one_pow_involutionEdgeCount [Fintype X] [DecidableEq X] (α : Perm X) :
    Perm.sign α = (-1 : ℤˣ) ^ involutionEdgeCount α := by
  rw [involutionEdgeCount_def, Perm.sign_eq_neg_one_pow_card_sub_orbitCount]

/-- The **dart Euler characteristic** `V - E + F` of a pair of permutations `(ρ, α)` on a finite
type `X`, defined as `(orbitCount ρ : ℤ) - involutionEdgeCount α + orbitCount (α * ρ)`. -/
noncomputable def dartEulerChar [Fintype X] (ρ α : Perm X) : ℤ :=
  (orbitCount ρ : ℤ) - involutionEdgeCount α + orbitCount (α * ρ)

/-- Defining formula for `TauCeti.dartEulerChar`. -/
theorem dartEulerChar_def [Fintype X] (ρ α : Perm X) :
    dartEulerChar ρ α = (orbitCount ρ : ℤ) - involutionEdgeCount α + orbitCount (α * ρ) := (rfl)

/-- Symmetric three-orbit-count formula: `dartEulerChar ρ α` equals the sum of the orbit counts of
`ρ`, `α`, and `α * ρ` minus `Fintype.card X`. -/
theorem dartEulerChar_eq_sum_sub_card [Fintype X] (ρ α : Perm X) :
    dartEulerChar ρ α =
      (orbitCount ρ : ℤ) + orbitCount α + orbitCount (α * ρ) - Fintype.card X := by
  have h := involutionEdgeCount_add_orbitCount α
  rw [dartEulerChar_def]
  omega

/-- With no active edges (`α = 1`), each vertex orbit contributes a sphere of Euler characteristic
`2`. -/
@[simp] theorem dartEulerChar_one_right [Fintype X] (ρ : Perm X) :
    dartEulerChar ρ 1 = 2 * (orbitCount ρ : ℤ) := by
  rw [dartEulerChar_def, involutionEdgeCount_one, one_mul]
  ring

/-- With trivial vertex rotation (`ρ = 1`), the dart Euler characteristic is twice
`orbitCount α`. -/
@[simp] theorem dartEulerChar_one_left [Fintype X] (α : Perm X) :
    dartEulerChar 1 α = 2 * (orbitCount α : ℤ) := by
  rw [dartEulerChar_eq_sum_sub_card, orbitCount_one, Nat.card_eq_fintype_card, mul_one]
  ring

/-- Transporting both permutations along an equivalence of finite types preserves
`dartEulerChar`. -/
theorem dartEulerChar_permCongr [Fintype X] [Fintype Y] (e : X ≃ Y) (ρ α : Perm X) :
    dartEulerChar (e.permCongr ρ) (e.permCongr α) = dartEulerChar ρ α := by
  rw [dartEulerChar_def, dartEulerChar_def, involutionEdgeCount_permCongr,
    ← Equiv.permCongr_mul, Equiv.orbitCount_permCongr, Equiv.orbitCount_permCongr]

/-- Simultaneous conjugation of `ρ` and `α` preserves `dartEulerChar`. -/
@[simp] theorem dartEulerChar_conj [Fintype X] (g ρ α : Perm X) :
    dartEulerChar (g * ρ * g⁻¹) (g * α * g⁻¹) = dartEulerChar ρ α := by
  have hmul : (g * α * g⁻¹) * (g * ρ * g⁻¹) = g * (α * ρ) * g⁻¹ := by group
  rw [dartEulerChar_def, dartEulerChar_def, involutionEdgeCount_conj, orbitCount_conj, hmul,
    orbitCount_conj]

/-- **Poincaré vertex–face symmetry.** When `α` is an involution, replacing `ρ` by `α * ρ`
exchanges vertices and faces while preserving `dartEulerChar`. -/
theorem dartEulerChar_mul_left [Fintype X] {α : Perm X} (hα : Function.Involutive α)
    (ρ : Perm X) :
    dartEulerChar (α * ρ) α = dartEulerChar ρ α := by
  have hαα : α * α = 1 := Equiv.ext hα
  rw [dartEulerChar_def, dartEulerChar_def, ← mul_assoc, hαα, one_mul]
  ring

/-- **Universal parity.** For arbitrary permutations `ρ` and `α` on a finite type `X`,
`dartEulerChar ρ α` is an even integer. -/
theorem even_dartEulerChar [Fintype X] (ρ α : Perm X) :
    Even (dartEulerChar ρ α) := by
  classical
  have hsign : Perm.sign (α * ρ) * Perm.sign α * Perm.sign ρ = 1 := by
    rw [mul_assoc, ← Perm.sign_mul]
    exact Int.units_mul_self (Perm.sign (α * ρ))
  rw [Perm.sign_eq_neg_one_pow_card_sub_orbitCount, Perm.sign_eq_neg_one_pow_card_sub_orbitCount,
    Perm.sign_eq_neg_one_pow_card_sub_orbitCount, ← pow_add, ← pow_add] at hsign
  obtain ⟨k, hk⟩ := (neg_one_pow_eq_one_iff_even (R := ℤˣ) (by decide)).mp hsign
  have hρ : orbitCount ρ ≤ Fintype.card X := by
    simpa only [Nat.card_eq_fintype_card] using ρ.orbitCount_le_card
  have hα : orbitCount α ≤ Fintype.card X := by
    simpa only [Nat.card_eq_fintype_card] using α.orbitCount_le_card
  have hαρ : orbitCount (α * ρ) ≤ Fintype.card X := by
    simpa only [Nat.card_eq_fintype_card] using (α * ρ).orbitCount_le_card
  refine ⟨(Fintype.card X : ℤ) - k, ?_⟩
  rw [dartEulerChar_eq_sum_sub_card]
  omega

/-- Two divides `2 - dartEulerChar ρ α` for arbitrary permutations `ρ, α` on a finite type. -/
theorem two_dvd_two_sub_dartEulerChar [Fintype X] (ρ α : Perm X) :
    (2 : ℤ) ∣ 2 - dartEulerChar ρ α := by
  obtain ⟨k, hk⟩ := even_dartEulerChar ρ α
  exact ⟨1 - k, by omega⟩

/-- **Universal component bound.** For arbitrary permutations `ρ` and `α` on a finite type `X`,
`dartEulerChar ρ α` is at most twice the number of `<ρ, α>`-orbits. -/
theorem dartEulerChar_le_two_mul_orbits [Fintype X] (ρ α : Perm X) :
    dartEulerChar ρ α ≤
      2 * (Nat.card (orbitRel.Quotient (Subgroup.closure {ρ, α}) X) : ℤ) := by
  have hbound := ρ.orbitCount_add_orbitCount_add_orbitCount_mul_le α
  rw [Nat.card_eq_fintype_card] at hbound
  rw [dartEulerChar_eq_sum_sub_card]
  omega

/-- **Connected Euler bound.** When `Subgroup.closure {ρ, α}` acts pretransitively on a nonempty
finite type `X`, `dartEulerChar ρ α ≤ 2`. -/
theorem dartEulerChar_le_two_of_isPretransitive [Fintype X] [Nonempty X] {ρ α : Perm X}
    (hconn : IsPretransitive (Subgroup.closure {ρ, α}) X) :
    dartEulerChar ρ α ≤ 2 := by
  have horb : Nat.card (orbitRel.Quotient (Subgroup.closure {ρ, α}) X) = 1 :=
    @MulAction.card_orbitRelQuotient_eq_one (Subgroup.closure {ρ, α}) X _ _ _ hconn
  have hle := dartEulerChar_le_two_mul_orbits ρ α
  rw [horb] at hle
  omega

end DartEulerCharacteristic

/-! ### 2. Single-Edge Contraction, Single-Edge Deletion, and Deletion–Contraction Duality -/

section EdgeDeletionContraction

variable {X : Type*} [DecidableEq X]

/-- **Single-edge contracted rotation.** Contracting the edge `{x, α x}` replaces the vertex
rotation `ρ` by `Equiv.swap x (α x) * ρ`. -/
def contractRot (ρ α : Perm X) (x : X) : Perm X :=
  Equiv.swap x (α x) * ρ

/-- Defining formula for `TauCeti.contractRot`. -/
theorem contractRot_def (ρ α : Perm X) (x : X) :
    contractRot ρ α x = Equiv.swap x (α x) * ρ := (rfl)

/-- **Single-edge deleted involution.** Deleting the edge `{x, α x}` replaces `α` by
`Equiv.swap x (α x) * α`, turning `x` and `α x` into fixed points. -/
def deleteInvolution (α : Perm X) (x : X) : Perm X :=
  Equiv.swap x (α x) * α

/-- Defining formula for `TauCeti.deleteInvolution`. -/
theorem deleteInvolution_def (α : Perm X) (x : X) :
    deleteInvolution α x = Equiv.swap x (α x) * α := (rfl)

/-- At a fixed point `α x = x`, `contractRot` leaves `ρ` unchanged. -/
theorem contractRot_of_apply_eq_self {α : Perm X} {x : X} (hx : α x = x) (ρ : Perm X) :
    contractRot ρ α x = ρ := by
  rw [contractRot_def, hx, Equiv.swap_self, ← Perm.one_def, one_mul]

/-- At a fixed point `α x = x`, `deleteInvolution` leaves `α` unchanged. -/
theorem deleteInvolution_of_apply_eq_self {α : Perm X} {x : X} (hx : α x = x) :
    deleteInvolution α x = α := by
  rw [deleteInvolution_def, hx, Equiv.swap_self, ← Perm.one_def, one_mul]

/-- Contracting along `1` leaves `ρ` unchanged. -/
@[simp] theorem contractRot_one (ρ : Perm X) (x : X) :
    contractRot ρ 1 x = ρ :=
  contractRot_of_apply_eq_self (Perm.one_apply x) ρ

/-- Deleting from `1` gives `1`. -/
@[simp] theorem deleteInvolution_one (x : X) :
    deleteInvolution (1 : Perm X) x = 1 :=
  deleteInvolution_of_apply_eq_self (Perm.one_apply x)

/-- Contracting an edge of an involution `α` at `α x` is identical to contracting it at `x`. -/
theorem contractRot_partner {α : Perm X} (hα : Function.Involutive α) (ρ : Perm X) (x : X) :
    contractRot ρ α (α x) = contractRot ρ α x := by
  rw [contractRot_def, contractRot_def, hα x, Equiv.swap_comm]

/-- Deleting an edge of an involution `α` at `α x` is identical to deleting it at `x`. -/
theorem deleteInvolution_partner {α : Perm X} (hα : Function.Involutive α) (x : X) :
    deleteInvolution α (α x) = deleteInvolution α x := by
  rw [deleteInvolution_def, deleteInvolution_def, hα x, Equiv.swap_comm]

/-- Deleting an edge from an involution leaves an involution. -/
theorem involutive_deleteInvolution {α : Perm X} (hα : Function.Involutive α) (x : X) :
    Function.Involutive (deleteInvolution α x) := by
  rw [deleteInvolution_def]
  exact hα.swap_mul x

/-- Deleting the edge at `x` fixes `x`. -/
@[simp] theorem deleteInvolution_apply_self (α : Perm X) (x : X) :
    deleteInvolution α x x = x := by
  rw [deleteInvolution_def, Perm.mul_apply, Equiv.swap_apply_right]

/-- Deleting the edge `{x, α x}` of an involution `α` fixes its partner `α x`. -/
@[simp] theorem deleteInvolution_apply_partner {α : Perm X} (hα : Function.Involutive α) (x : X) :
    deleteInvolution α x (α x) = α x := by
  rw [deleteInvolution_def, Perm.mul_apply, hα x, Equiv.swap_apply_left]

/-- Away from `{x, α x}`, `deleteInvolution α x` agrees with `α`. -/
theorem deleteInvolution_apply_of_ne {α : Perm X} (hα : Function.Involutive α) {x y : X}
    (hyx : y ≠ x) (hyα : y ≠ α x) :
    deleteInvolution α x y = α y := by
  rw [deleteInvolution_def, Perm.mul_apply]
  refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
  · exact fun h ↦ hyα (by rw [← h, hα y])
  · exact fun h ↦ hyx (α.injective h)

/-- **Face conservation under contraction.** Contracting any dart `x` of an involution `α`
preserves the boundary face permutation `α * ρ` identically. -/
@[simp] theorem deleteInvolution_mul_contractRot {α : Perm X} (hα : Function.Involutive α)
    (ρ : Perm X) (x : X) :
    deleteInvolution α x * contractRot ρ α x = α * ρ := by
  rw [deleteInvolution_def, contractRot_def, ← mul_assoc, hα.swap_mul_mul_swap]

/-- **Deletion–contraction duality (rotation).** Contracting `x` in the Poincaré dual pair
`(α * ρ, α)` produces the face permutation `deleteInvolution α x * ρ` of edge deletion in
`(ρ, α)`. -/
theorem contractRot_face_eq_delete_face (ρ α : Perm X) (x : X) :
    contractRot (α * ρ) α x = deleteInvolution α x * ρ := by
  rw [contractRot_def, deleteInvolution_def, mul_assoc]

/-- **Deletion–contraction duality (faces).** When `α` is an involution, the boundary face
permutation of contracting `x` in `(α * ρ, α)` recovers the original vertex rotation `ρ`. -/
theorem deleteInvolution_mul_contractRot_face {α : Perm X} (hα : Function.Involutive α)
    (ρ : Perm X) (x : X) :
    deleteInvolution α x * contractRot (α * ρ) α x = ρ := by
  have hαα : α * α = 1 := Equiv.ext hα
  rw [deleteInvolution_mul_contractRot hα, ← mul_assoc, hαα, one_mul]

/-- Deleting a non-fixed dart `α x ≠ x` splits its cycle in `α`, increasing `orbitCount` by `1`. -/
theorem orbitCount_deleteInvolution [Finite X] {α : Perm X} {x : X} (hx : α x ≠ x) :
    orbitCount (deleteInvolution α x) = orbitCount α + 1 := by
  rw [deleteInvolution_def]
  exact orbitCount_swap_mul_of_sameCycle hx.symm ⟨1, rfl⟩

/-- Contracting an edge `{x, α x}` joining distinct vertices of a connected ribbon graph preserves
pretransitivity of the generated group. -/
theorem isPretransitive_closure_contractRot_deleteInvolution [Finite X] {ρ α : Perm X} {x : X}
    (hx : ¬ ρ.SameCycle x (α x)) (hconn : IsPretransitive (Subgroup.closure {ρ, α}) X) :
    IsPretransitive (Subgroup.closure {contractRot ρ α x, deleteInvolution α x}) X := by
  rw [contractRot_def, deleteInvolution_def]
  exact isPretransitive_closure_swap_mul_swap_mul hx hconn

section FintypeStepLaws

variable [Fintype X]

/-- Deleting an active dart `α x ≠ x` decreases `involutionEdgeCount` by `1`. -/
theorem involutionEdgeCount_deleteInvolution {α : Perm X} {x : X} (hx : α x ≠ x) :
    involutionEdgeCount (deleteInvolution α x) + 1 = involutionEdgeCount α := by
  have h1 := involutionEdgeCount_add_orbitCount (deleteInvolution α x)
  have h2 := involutionEdgeCount_add_orbitCount α
  have h3 := orbitCount_deleteInvolution hx
  omega

/-- **Non-loop contraction step law.** Contracting `{x, α x}` across distinct vertex cycles of `ρ`
preserves `dartEulerChar`. -/
theorem dartEulerChar_contract_of_not_sameCycle {ρ α : Perm X} (hα : Function.Involutive α)
    {x : X} (hx : ¬ ρ.SameCycle x (α x)) :
    dartEulerChar (contractRot ρ α x) (deleteInvolution α x) = dartEulerChar ρ α := by
  have hne : α x ≠ x := fun h ↦ hx (by rw [h])
  have hrot : orbitCount (contractRot ρ α x) + 1 = orbitCount ρ := by
    rw [contractRot_def]
    exact orbitCount_swap_mul_add_one_of_not_sameCycle hx
  have hedge := involutionEdgeCount_deleteInvolution hne
  rw [dartEulerChar_def, dartEulerChar_def, deleteInvolution_mul_contractRot hα]
  omega

/-- **Loop contraction step law.** Contracting a loop edge `{x, α x}` (`α x ≠ x` with `x` and
`α x` in the same vertex cycle of `ρ`) increases `dartEulerChar` by `2`. -/
theorem dartEulerChar_contract_of_sameCycle {ρ α : Perm X} (hα : Function.Involutive α)
    {x : X} (hne : α x ≠ x) (hx : ρ.SameCycle x (α x)) :
    dartEulerChar (contractRot ρ α x) (deleteInvolution α x) = dartEulerChar ρ α + 2 := by
  have hrot : orbitCount (contractRot ρ α x) = orbitCount ρ + 1 := by
    rw [contractRot_def]
    exact orbitCount_swap_mul_of_sameCycle hne.symm hx
  have hedge := involutionEdgeCount_deleteInvolution hne
  rw [dartEulerChar_def, dartEulerChar_def, deleteInvolution_mul_contractRot hα]
  omega

/-- **Face-merging edge deletion step law.** Deleting `{x, α x}` whose two sides lie in distinct
boundary face cycles of `α * ρ` preserves `dartEulerChar`. -/
theorem dartEulerChar_delete_of_not_sameCycle_face {ρ α : Perm X} {x : X}
    (hx : ¬ (α * ρ).SameCycle x (α x)) :
    dartEulerChar ρ (deleteInvolution α x) = dartEulerChar ρ α := by
  have hne : α x ≠ x := fun h ↦ hx (by rw [h])
  have hedge := involutionEdgeCount_deleteInvolution hne
  have hface : orbitCount (deleteInvolution α x * ρ) + 1 = orbitCount (α * ρ) := by
    rw [deleteInvolution_def, mul_assoc]
    exact orbitCount_swap_mul_add_one_of_not_sameCycle hx
  rw [dartEulerChar_def, dartEulerChar_def]
  omega

/-- **Face-splitting edge deletion step law.** Deleting an active edge `{x, α x}` (`α x ≠ x`) whose
two sides lie in the same boundary face cycle of `α * ρ` increases `dartEulerChar` by `2`. -/
theorem dartEulerChar_delete_of_sameCycle_face {ρ α : Perm X} {x : X} (hne : α x ≠ x)
    (hx : (α * ρ).SameCycle x (α x)) :
    dartEulerChar ρ (deleteInvolution α x) = dartEulerChar ρ α + 2 := by
  have hedge := involutionEdgeCount_deleteInvolution hne
  have hface : orbitCount (deleteInvolution α x * ρ) = orbitCount (α * ρ) + 1 := by
    rw [deleteInvolution_def, mul_assoc]
    exact orbitCount_swap_mul_of_sameCycle hne.symm hx
  rw [dartEulerChar_def, dartEulerChar_def]
  omega

end FintypeStepLaws

end EdgeDeletionContraction

/-! ### 3. Spanning-Tree Contraction Conservation Laws and Canonical Chord Planarity -/

/-- A one-vertex chord diagram on `Fin n` with chord permutation `σ` has at most
`involutionEdgeCount σ + 1` boundary cycles. -/
theorem orbitCount_finRotate_mul_le_involutionEdgeCount_add_one {n : ℕ} (σ : Perm (Fin n)) :
    orbitCount (finRotate n * σ) ≤ involutionEdgeCount σ + 1 := by
  have hle := σ.orbitCount_finRotate_mul_add_orbitCount_le
  have hsum := involutionEdgeCount_add_orbitCount σ
  rw [Fintype.card_fin] at hsum
  omega

/-- **Chord-diagram boundary-count criterion in active-edge form.** On a nonempty boundary circle
`Fin n`, an involution `σ` is a noncrossing matching if and only if `finRotate n * σ` has
`involutionEdgeCount σ + 1` cycles. -/
theorem isNoncrossingMatching_iff_orbitCount_finRotate_mul {n : ℕ} [NeZero n]
    {σ : Perm (Fin n)} (hσ : Function.Involutive σ) :
    σ.IsNoncrossingMatching ↔ orbitCount (finRotate n * σ) = involutionEdgeCount σ + 1 := by
  rw [← hσ.orbitCount_finRotate_mul_add_orbitCount_eq_iff]
  have hsum := involutionEdgeCount_add_orbitCount σ
  rw [Fintype.card_fin] at hsum
  omega

namespace SpanningTreeContraction

section General

variable {X : Type*} {ρ α : Perm X}

/-- The dart domain of a spanning-tree contraction is nonempty since `orbitCount c.rotation = 1`. -/
theorem nonempty_domain (c : SpanningTreeContraction ρ α) : Nonempty X := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hempty : IsEmpty (Quotient (SameCycle.setoid c.rotation)) :=
    ⟨fun q ↦ Quotient.inductionOn q isEmptyElim⟩
  have hzero : orbitCount c.rotation = 0 := by
    rw [orbitCount_def, Nat.card_of_isEmpty]
  exact zero_ne_one (hzero.symm.trans c.orbitCount_rotation)

/-- When all edges are contracted (`c.matching = 1`), `(ρ, α)` has a single boundary face. -/
theorem orbitCount_mul_of_matching_eq_one (c : SpanningTreeContraction ρ α)
    (hm : c.matching = 1) :
    orbitCount (α * ρ) = 1 := by
  rw [← c.matching_mul_rotation, hm, one_mul, c.orbitCount_rotation]

end General

section Fintype

variable {X : Type*} [Fintype X] {ρ α : Perm X}

/-- **Euler conservation.** Contracting a spanning tree preserves `dartEulerChar`. -/
theorem dartEulerChar_eq (c : SpanningTreeContraction ρ α) :
    dartEulerChar c.rotation c.matching = dartEulerChar ρ α := by
  have hm := c.orbitCount_matching
  rw [dartEulerChar_eq_sum_sub_card, dartEulerChar_eq_sum_sub_card, c.matching_mul_rotation,
    c.orbitCount_rotation]
  omega

/-- **First-Betti band-count identity.** The surviving band count `involutionEdgeCount c.matching`
plus `orbitCount ρ` equals `involutionEdgeCount α + 1`. -/
theorem involutionEdgeCount_matching_add (c : SpanningTreeContraction ρ α) :
    involutionEdgeCount c.matching + orbitCount ρ = involutionEdgeCount α + 1 := by
  have hm := c.orbitCount_matching
  have h1 := involutionEdgeCount_add_orbitCount c.matching
  have h2 := involutionEdgeCount_add_orbitCount α
  omega

/-- Every ribbon graph admitting a spanning-tree contraction satisfies `orbitCount ρ ≤
involutionEdgeCount α + 1`. -/
theorem orbitCount_le_involutionEdgeCount_add_one (c : SpanningTreeContraction ρ α) :
    orbitCount ρ ≤ involutionEdgeCount α + 1 := by
  have h := c.involutionEdgeCount_matching_add
  omega

/-- **Spanning-tree criterion.** `c.matching = 1` holds if and only if
`involutionEdgeCount α + 1 = orbitCount ρ`. -/
theorem matching_eq_one_iff (c : SpanningTreeContraction ρ α) :
    c.matching = 1 ↔ involutionEdgeCount α + 1 = orbitCount ρ := by
  rw [← involutionEdgeCount_eq_zero_iff]
  have h := c.involutionEdgeCount_matching_add
  omega

/-- A ribbon tree (`c.matching = 1`) has dart Euler characteristic `2`. -/
theorem dartEulerChar_of_matching_eq_one (c : SpanningTreeContraction ρ α)
    (hm : c.matching = 1) :
    dartEulerChar ρ α = 2 := by
  rw [← c.dartEulerChar_eq, dartEulerChar_def, hm, involutionEdgeCount_one, one_mul,
    c.orbitCount_rotation]
  norm_num

/-- **Canonical cyclic numbering** of the darts around the contracted vertex of `c`, conjugating
`c.rotation` to `finRotate (Fintype.card X)`. -/
noncomputable def cyclicNumbering (c : SpanningTreeContraction ρ α) :
    X ≃ Fin (Fintype.card X) :=
  (exists_equiv_permCongr_eq_finRotate c.orbitCount_rotation).choose

/-- `cyclicNumbering` conjugates `c.rotation` to `finRotate (Fintype.card X)`. -/
@[simp] theorem permCongr_cyclicNumbering_rotation (c : SpanningTreeContraction ρ α) :
    c.cyclicNumbering.permCongr c.rotation = finRotate (Fintype.card X) :=
  (exists_equiv_permCongr_eq_finRotate c.orbitCount_rotation).choose_spec

/-- The **canonical chord involution** on `Fin (Fintype.card X)` obtained by transporting
`c.matching` along `c.cyclicNumbering`. -/
noncomputable def chordMatching (c : SpanningTreeContraction ρ α) :
    Perm (Fin (Fintype.card X)) :=
  c.cyclicNumbering.permCongr c.matching

/-- Defining formula for `TauCeti.SpanningTreeContraction.chordMatching`. -/
theorem chordMatching_def (c : SpanningTreeContraction ρ α) :
    c.chordMatching = c.cyclicNumbering.permCongr c.matching := (rfl)

/-- `chordMatching` has the same orbit count as `c.matching`. -/
@[simp] theorem orbitCount_chordMatching (c : SpanningTreeContraction ρ α) :
    orbitCount c.chordMatching = orbitCount c.matching := by
  rw [chordMatching_def, Equiv.orbitCount_permCongr]

/-- `chordMatching` has the same active band count as `c.matching`. -/
@[simp] theorem involutionEdgeCount_chordMatching (c : SpanningTreeContraction ρ α) :
    involutionEdgeCount c.chordMatching = involutionEdgeCount c.matching := by
  rw [chordMatching_def, involutionEdgeCount_permCongr]

/-- The canonical chord matching is an involution of `Fin (Fintype.card X)`. -/
theorem involutive_chordMatching (c : SpanningTreeContraction ρ α) :
    Function.Involutive c.chordMatching := by
  intro x
  rw [chordMatching_def, Equiv.permCongr_apply, Equiv.permCongr_apply,
    Equiv.symm_apply_apply, c.involutive_matching, Equiv.apply_symm_apply]

/-- The boundary traversal `finRotate (Fintype.card X) * c.chordMatching` has `orbitCount (α * ρ)`
cycles. -/
theorem orbitCount_finRotate_mul_chordMatching (c : SpanningTreeContraction ρ α) :
    orbitCount (finRotate (Fintype.card X) * c.chordMatching) = orbitCount (α * ρ) := by
  rw [← c.permCongr_cyclicNumbering_rotation, chordMatching_def, ← Equiv.permCongr_mul,
    Equiv.orbitCount_permCongr, orbitCount_mul_comm, c.matching_mul_rotation]

/-- A spanning-tree contraction `c` is **planar** when `c.chordMatching` is a noncrossing matching
on `Fin (Fintype.card X)`. -/
def IsPlanarContraction (c : SpanningTreeContraction ρ α) : Prop :=
  c.chordMatching.IsNoncrossingMatching

/-- Defining condition of `TauCeti.SpanningTreeContraction.IsPlanarContraction`. -/
@[grind =] theorem isPlanarContraction_iff (c : SpanningTreeContraction ρ α) :
    c.IsPlanarContraction ↔ c.chordMatching.IsNoncrossingMatching := Iff.rfl

/-- **Intrinsic Euler characterization.** `c.IsPlanarContraction` holds if and only if
`dartEulerChar ρ α = 2`. -/
theorem isPlanarContraction_iff_dartEulerChar_eq_two (c : SpanningTreeContraction ρ α) :
    c.IsPlanarContraction ↔ dartEulerChar ρ α = 2 := by
  rw [isPlanarContraction_iff, chordMatching_def,
    c.isNoncrossingMatching_permCongr_matching_iff c.cyclicNumbering
      c.permCongr_cyclicNumbering_rotation,
    dartEulerChar_eq_sum_sub_card]
  omega

/-- Every ribbon tree (`c.matching = 1`) is a planar contraction. -/
theorem isPlanarContraction_of_matching_eq_one (c : SpanningTreeContraction ρ α)
    (hm : c.matching = 1) :
    c.IsPlanarContraction :=
  c.isPlanarContraction_iff_dartEulerChar_eq_two.mpr (c.dartEulerChar_of_matching_eq_one hm)

/-- **Cyclic-numbering independence.** For any `e : X ≃ Fin n` conjugating `c.rotation` to
`finRotate n`, `(e.permCongr c.matching).IsNoncrossingMatching ↔ c.IsPlanarContraction`. -/
theorem isNoncrossingMatching_permCongr_iff_isPlanarContraction
    (c : SpanningTreeContraction ρ α) {n : ℕ} (e : X ≃ Fin n)
    (he : e.permCongr c.rotation = finRotate n) :
    (e.permCongr c.matching).IsNoncrossingMatching ↔ c.IsPlanarContraction := by
  have hn : Fintype.card X = n := by simpa only [Fintype.card_fin] using Fintype.card_congr e
  rw [c.isNoncrossingMatching_permCongr_matching_iff e he,
    c.isPlanarContraction_iff_dartEulerChar_eq_two, dartEulerChar_eq_sum_sub_card, ← hn]
  omega

/-- **Spanning-tree independence.** Any two spanning-tree contractions `c₁, c₂` of `(ρ, α)` agree
on `IsPlanarContraction`. -/
theorem isPlanarContraction_iff_isPlanarContraction
    (c₁ c₂ : SpanningTreeContraction ρ α) :
    c₁.IsPlanarContraction ↔ c₂.IsPlanarContraction := by
  rw [c₁.isPlanarContraction_iff_dartEulerChar_eq_two,
    c₂.isPlanarContraction_iff_dartEulerChar_eq_two]

end Fintype

end SpanningTreeContraction

/-! ### 4. Concrete Planar and Non-Planar Contraction Witnesses on Four Darts -/

section Fin4Witnesses

private lemma involutive_planarFin4 :
    Function.Involutive (Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2 : Perm (Fin 4)) :=
  fun x ↦ by revert x; decide

private lemma involutive_crossingFin4 :
    Function.Involutive (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) :=
  fun x ↦ by revert x; decide

/-- Explicit planar one-vertex contraction on `Fin 4` with cyclic rotation `finRotate 4` and nested
two-band involution `(0 3)(1 2)`. -/
def planarFin4Contraction :
    SpanningTreeContraction (finRotate 4) (Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2) :=
  SpanningTreeContraction.ofOrbitCountEqOne involutive_planarFin4 (by simp)

/-- The contracted vertex rotation of `planarFin4Contraction` is `finRotate 4`. -/
@[simp] theorem planarFin4Contraction_rotation :
    planarFin4Contraction.rotation = finRotate 4 :=
  SpanningTreeContraction.ofOrbitCountEqOne_rotation _ _

/-- The surviving chord matching of `planarFin4Contraction` is `(0 3)(1 2)`. -/
@[simp] theorem planarFin4Contraction_matching :
    planarFin4Contraction.matching = Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2 :=
  SpanningTreeContraction.ofOrbitCountEqOne_matching _ _

/-- The nested two-chord matching `(0 3)(1 2)` on `Fin 4` yields a planar contraction. -/
theorem isPlanarContraction_planarFin4Contraction :
    planarFin4Contraction.IsPlanarContraction := by
  have hrot : (Equiv.refl (Fin 4)).permCongr planarFin4Contraction.rotation = finRotate 4 := by
    ext x; simp
  have hm : (Equiv.refl (Fin 4)).permCongr planarFin4Contraction.matching =
      Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2 := by
    ext x; simp
  rw [← planarFin4Contraction.isNoncrossingMatching_permCongr_iff_isPlanarContraction
    (Equiv.refl (Fin 4)) hrot, hm]
  decide

/-- The nested two-chord ribbon graph on `Fin 4` has dart Euler characteristic `2` (genus `0`). -/
theorem dartEulerChar_planarFin4 :
    dartEulerChar (finRotate 4) (Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2) = 2 :=
  planarFin4Contraction.isPlanarContraction_iff_dartEulerChar_eq_two.mp
    isPlanarContraction_planarFin4Contraction

/-- Explicit non-planar one-vertex contraction on `Fin 4` with cyclic rotation `finRotate 4` and
interleaved two-band involution `(0 2)(1 3)`. -/
def crossingFin4Contraction :
    SpanningTreeContraction (finRotate 4) (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3) :=
  SpanningTreeContraction.ofOrbitCountEqOne involutive_crossingFin4 (by simp)

/-- The contracted vertex rotation of `crossingFin4Contraction` is `finRotate 4`. -/
@[simp] theorem crossingFin4Contraction_rotation :
    crossingFin4Contraction.rotation = finRotate 4 :=
  SpanningTreeContraction.ofOrbitCountEqOne_rotation _ _

/-- The surviving chord matching of `crossingFin4Contraction` is `(0 2)(1 3)`. -/
@[simp] theorem crossingFin4Contraction_matching :
    crossingFin4Contraction.matching = Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 :=
  SpanningTreeContraction.ofOrbitCountEqOne_matching _ _

/-- The interleaved two-chord matching `(0 2)(1 3)` on `Fin 4` yields a non-planar contraction. -/
theorem not_isPlanarContraction_crossingFin4Contraction :
    ¬ crossingFin4Contraction.IsPlanarContraction := by
  have hrot : (Equiv.refl (Fin 4)).permCongr crossingFin4Contraction.rotation = finRotate 4 := by
    ext x; simp
  have hm : (Equiv.refl (Fin 4)).permCongr crossingFin4Contraction.matching =
      Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 := by
    ext x; simp
  rw [← crossingFin4Contraction.isNoncrossingMatching_permCongr_iff_isPlanarContraction
    (Equiv.refl (Fin 4)) hrot, hm]
  decide

/-- The interleaved two-chord ribbon graph on `Fin 4` has dart Euler characteristic `0` (torus). -/
theorem dartEulerChar_crossingFin4 :
    dartEulerChar (finRotate 4) (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3) = 0 := by
  set α : Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  have hpm : IsPerfectMatching α := by
    rw [isPerfectMatching_iff]
    exact ⟨involutive_crossingFin4, by decide⟩
  have htwo : 2 * orbitCount α = 4 := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using hpm.two_mul_orbitCount
  have hface : α * finRotate 4 = (finRotate 4)⁻¹ := by decide
  have hrot : orbitCount (finRotate 4) = 1 := by simp
  rw [dartEulerChar_eq_sum_sub_card, hface, orbitCount_inv, hrot, Fintype.card_fin]
  omega

/-- Nontrivial separation witness on `Fin 4`: there exist nontrivial fixed-point-free involutions
on `Fin 4` whose spanning-tree contractions along `finRotate 4` are respectively planar and
non-planar. -/
theorem exists_nontrivial_isPlanarContraction_and_not :
    Nontrivial (Fin 4) ∧
      (∃ (ρ α : Perm (Fin 4)) (c : SpanningTreeContraction ρ α),
        Function.Involutive α ∧ α ≠ 1 ∧ c.IsPlanarContraction) ∧
      (∃ (ρ α : Perm (Fin 4)) (c : SpanningTreeContraction ρ α),
        Function.Involutive α ∧ α ≠ 1 ∧ ¬ c.IsPlanarContraction) :=
  ⟨inferInstance,
    ⟨finRotate 4, Equiv.swap 0 3 * Equiv.swap 1 2, planarFin4Contraction,
      involutive_planarFin4, by decide, isPlanarContraction_planarFin4Contraction⟩,
    ⟨finRotate 4, Equiv.swap 0 2 * Equiv.swap 1 3, crossingFin4Contraction,
      involutive_crossingFin4, by decide, not_isPlanarContraction_crossingFin4Contraction⟩⟩

end Fin4Witnesses

end TauCeti
