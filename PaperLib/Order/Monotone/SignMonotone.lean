/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Multi-Dimensional Erdős–Szekeres Theorem

This module formalizes the multi-dimensional Erdős–Szekeres theorem on sign-monotone sequences in
`Fin s → α` (for any linear order `α`) together with its sharp base-`N` integer and real extremal
constructions, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Sign-monotone sequences and induced strict orders**: for a sign vector `τ : Fin s → Bool`
   (`true` for strictly increasing, `false` for strictly decreasing), `PaperLib.Order.SignLT τ x y`
   is the strict coordinatewise order induced by `τ`, and `PaperLib.Order.IsSignMonotone τ z`
   states that a finite sequence `z : Fin m → Fin s → α` is strictly monotone according to `τ`.
   Reversal maps `τ`-monotone sequences to `(!τ ·)`-monotone sequences, justifying the
   normalization `τ ⟨0, hs⟩ = true`.
2. **Coordinate distinctness**: `PaperLib.Order.HasDistinctCoords Z` states that all
   `Z.card * s` coordinates of points in `Z : Finset (Fin s → α)` are pairwise distinct.
3. **Mirsky-style antichain pigeonhole bound**: for any transitive relation `r` on a finite set
   `Z` whose chains have length at most `m`, there exists an `r`-antichain `Z' ⊆ Z` with
   `Z.card ≤ m * Z'.card`.
4. **Upper bound (`PaperLib.Order.card_le_prod_of_forall_isSignMonotone_le`)**: if
   `Z : Finset (Fin s → α)` (`0 < s`) has coordinatewise distinct points (in particular, if
   `PaperLib.Order.HasDistinctCoords Z`), and every `τ`-monotone sequence in `Z` has length at
   most `m τ` for each normalized sign vector `τ`, then `Z.card ≤ ∏ τ, m τ`.
5. **Sharpness constructions (`PaperLib.Order.exists_finset_int_card_eq_prod`,
   `PaperLib.Order.exists_finset_real_card_eq_prod`)**: for any bounds `m τ : ℕ`, the balanced
   base-`N` construction produces a finite set `Z` of cardinality `∏ τ, m τ` whose `Z.card * s`
   coordinates are pairwise distinct and in which every `τ`-monotone sequence has length at most
   `m τ`.
6. **Order-preserving transfer and concrete threshold**: strictly order-reflecting and injective
   coordinatewise maps (in particular, constant translations) preserve distinct coordinates and
   `τ`-monotonicity, and `PaperLib.Order.exists_signMonotone_of_card_seven` records the concrete
   `s = 2` threshold for `(2, 3)`.

## Main definitions

* `PaperLib.Order.SignLT`: strict coordinatewise order induced by a sign vector `τ : Fin s → Bool`.
* `PaperLib.Order.IsSignMonotone`: strict `τ`-monotonicity of a finite sequence
  `z : Fin m → Fin s → α`.
* `PaperLib.Order.HasDistinctCoords`: pairwise distinctness of all `Z.card * s` coordinates in a
  finite point set `Z : Finset (Fin s → α)`.

## Main results

* `PaperLib.Order.signLT_irrefl`, `PaperLib.Order.signLT_trans`, `PaperLib.Order.signLT_asymm`,
  `PaperLib.Order.signLT_not_iff`, `PaperLib.Order.isSignMonotone_rev_iff`,
  `PaperLib.Order.existsUnique_signLT_or_gt`, `PaperLib.Order.card_normalizedSigns`:
  order, reversal, and normalization properties of `SignLT` and `IsSignMonotone`.
* `PaperLib.Order.signLT_comp_iff`, `PaperLib.Order.isSignMonotone_comp_iff`,
  `PaperLib.Order.HasDistinctCoords.image_comp`, `PaperLib.Order.signLT_add_const_iff`,
  `PaperLib.Order.isSignMonotone_add_const_iff`,
  `PaperLib.Order.HasDistinctCoords.image_add_const`: order-transfer and translation invariance.
* `PaperLib.Order.exists_antichain_mul_ge_of_forall_chain_le`: Mirsky antichain pigeonhole bound.
* `PaperLib.Order.card_le_prod_of_forall_isSignMonotone_le`,
  `PaperLib.Order.card_le_prod_of_hasDistinctCoords`: multi-dimensional Erdős–Szekeres upper
  bounds.
* `PaperLib.Order.exists_finset_int_card_eq_prod`,
  `PaperLib.Order.exists_finset_real_card_eq_prod`,
  `PaperLib.Order.exists_finset_real_pos_card_eq_prod`: sharp balanced base-`N` extremal
  constructions in `ℤ`, `ℝ`, and `(0, ∞)^s`.
* `PaperLib.Order.exists_signMonotone_of_card_seven`: `s = 2` threshold theorem at `(2, 3)`.

## References

* H. Burkill and L. Mirsky, *Monotonicity*, Journal of Mathematical Analysis and Applications
  (1973), doi:10.1016/0022-247x(73)90214-x.
* L. Mirsky, *A Dual of Dilworth's Decomposition Theorem*, American Mathematical Monthly (1971),
  doi:10.1080/00029890.1971.11992886.
* P. C. Fishburn and R. L. Graham, *Lexicographic Ramsey theory*, Journal of Combinatorial Theory,
  Series A (1993), doi:10.1016/0097-3165(93)90049-e.
* A. M. Odlyzko, J. B. Shearer, and R. C. Siders, *Monotonic subsequences in dimensions higher
  than one*, The Electronic Journal of Combinatorics (1996), doi:10.37236/1329.
* Lisa Sauermann, Dmitrii Zakharov, *A Sharp Ramsey Theorem for Ordered Hypergraph Matchings*,
  arXiv:2309.04813 (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace PaperLib.Order

/-! ### Sign-induced strict coordinate orders and sign-monotone sequences -/

section SignDefs

variable {s : ℕ} {α : Type*}

/-- Strict coordinatewise order on `Fin s → α` induced by a sign vector `τ : Fin s → Bool`,
where `true` requires `x i < y i` and `false` requires `y i < x i`. -/
@[expose] def SignLT [LT α] (τ : Fin s → Bool) (x y : Fin s → α) : Prop :=
  ∀ i : Fin s, if τ i then x i < y i else y i < x i

/-- Characterization of `PaperLib.Order.SignLT` in terms of coordinatewise inequalities. -/
theorem signLT_iff [LT α] (τ : Fin s → Bool) (x y : Fin s → α) :
    SignLT τ x y ↔ ∀ i : Fin s, if τ i then x i < y i else y i < x i := Iff.rfl

/-- Extract the coordinate inequality `x i < y i` when `SignLT τ x y` holds and `τ i = true`. -/
theorem SignLT.lt_of_true [LT α] {τ : Fin s → Bool} {x y : Fin s → α} (h : SignLT τ x y)
    {i : Fin s} (hi : τ i = true) : x i < y i := by
  simpa [hi] using h i

/-- Extract the coordinate inequality `y i < x i` when `SignLT τ x y` holds and `τ i = false`. -/
theorem SignLT.lt_of_false [LT α] {τ : Fin s → Bool} {x y : Fin s → α} (h : SignLT τ x y)
    {i : Fin s} (hi : τ i = false) : y i < x i := by
  simpa [hi] using h i

/-- Every coordinate of two `SignLT`-related points in a preorder is distinct. -/
theorem SignLT.ne [Preorder α] {τ : Fin s → Bool} {x y : Fin s → α} (h : SignLT τ x y)
    (i : Fin s) : x i ≠ y i := by
  cases hτ : τ i
  · exact (h.lt_of_false hτ).ne'
  · exact (h.lt_of_true hτ).ne

/-- In positive dimension `0 < s`, `SignLT τ x y` implies `x ≠ y`. -/
theorem SignLT.ne_pts [Preorder α] (hs : 0 < s) {τ : Fin s → Bool} {x y : Fin s → α}
    (h : SignLT τ x y) : x ≠ y :=
  fun hxy ↦ h.ne ⟨0, hs⟩ (congr_fun hxy ⟨0, hs⟩)

/-- For the all-`true` sign vector, `SignLT` reduces to strict coordinatewise `<`. -/
theorem signLT_const_true_iff [LT α] (x y : Fin s → α) :
    SignLT (fun _ ↦ true) x y ↔ ∀ i : Fin s, x i < y i := by
  simp [signLT_iff]

/-- For the all-`false` sign vector, `SignLT` reduces to reversed strict coordinatewise `<`. -/
theorem signLT_const_false_iff [LT α] (x y : Fin s → α) :
    SignLT (fun _ ↦ false) x y ↔ ∀ i : Fin s, y i < x i := by
  simp [signLT_iff]

/-- In dimension `0`, `SignLT` holds vacuously. -/
@[simp] theorem signLT_zero_iff [LT α] (τ : Fin 0 → Bool) (x y : Fin 0 → α) :
    SignLT τ x y ↔ True :=
  ⟨fun _ ↦ trivial, fun _ i ↦ Fin.elim0 i⟩

/-- A finite sequence `z : Fin m → Fin s → α` is `τ`-monotone if `SignLT τ (z a) (z b)` for all
`a < b`. -/
@[expose] def IsSignMonotone [LT α] (τ : Fin s → Bool) {m : ℕ} (z : Fin m → Fin s → α) : Prop :=
  ∀ ⦃a b : Fin m⦄, a < b → SignLT τ (z a) (z b)

/-- Characterization of `PaperLib.Order.IsSignMonotone`. -/
theorem isSignMonotone_iff [LT α] (τ : Fin s → Bool) {m : ℕ} (z : Fin m → Fin s → α) :
    IsSignMonotone τ z ↔ ∀ ⦃a b : Fin m⦄, a < b → SignLT τ (z a) (z b) := Iff.rfl

/-- Extract `SignLT τ (z a) (z b)` from `IsSignMonotone τ z` and `a < b`. -/
theorem IsSignMonotone.signLT [LT α] {τ : Fin s → Bool} {m : ℕ} {z : Fin m → Fin s → α}
    (hz : IsSignMonotone τ z) {a b : Fin m} (hab : a < b) : SignLT τ (z a) (z b) :=
  hz hab

/-- Pulling back a `τ`-monotone sequence along a strictly increasing index map preserves
`IsSignMonotone`. -/
theorem IsSignMonotone.comp_strictMono [LT α] {τ : Fin s → Bool} {m k : ℕ}
    {z : Fin m → Fin s → α} (hz : IsSignMonotone τ z) {g : Fin k → Fin m} (hg : StrictMono g) :
    IsSignMonotone τ (z ∘ g) :=
  fun _ _ hab ↦ hz (hg hab)

/-- Every `τ`-monotone sequence in positive dimension `0 < s` over a preorder is injective. -/
theorem IsSignMonotone.injective [Preorder α] (hs : 0 < s) {τ : Fin s → Bool} {m : ℕ}
    {z : Fin m → Fin s → α} (hz : IsSignMonotone τ z) : Function.Injective z := by
  intro a b hab
  rcases lt_trichotomy a b with h | rfl | h
  · exact absurd hab ((hz.signLT h).ne_pts hs)
  · rfl
  · exact absurd hab.symm ((hz.signLT h).ne_pts hs)

/-- Any sequence of length at most `1` is vacuously `τ`-monotone. -/
@[simp] theorem isSignMonotone_of_subsingleton [LT α] (τ : Fin s → Bool) {m : ℕ}
    [Subsingleton (Fin m)] (z : Fin m → Fin s → α) : IsSignMonotone τ z :=
  fun a b hab ↦ absurd (Subsingleton.elim a b) hab.ne

/-- A finite set `Z : Finset (Fin s → α)` has pairwise distinct coordinates if all `Z.card * s`
coordinates appearing among its elements are pairwise distinct. -/
@[expose] def HasDistinctCoords (Z : Finset (Fin s → α)) : Prop :=
  ∀ x ∈ Z, ∀ y ∈ Z, ∀ i j : Fin s, x i = y j → x = y ∧ i = j

/-- Characterization of `PaperLib.Order.HasDistinctCoords`. -/
theorem hasDistinctCoords_iff (Z : Finset (Fin s → α)) :
    HasDistinctCoords Z ↔ ∀ x ∈ Z, ∀ y ∈ Z, ∀ i j : Fin s, x i = y j → x = y ∧ i = j := Iff.rfl

/-- Extract point and coordinate equality from `HasDistinctCoords`. -/
theorem HasDistinctCoords.eq_of_eq {Z : Finset (Fin s → α)} (hZ : HasDistinctCoords Z)
    {x y : Fin s → α} (hx : x ∈ Z) (hy : y ∈ Z) {i j : Fin s} (h : x i = y j) :
    x = y ∧ i = j :=
  hZ x hx y hy i j h

/-- Coordinatewise distinctness follows from global distinctness of all `Z.card * s` coordinates. -/
theorem HasDistinctCoords.ne_of_ne {Z : Finset (Fin s → α)} (hZ : HasDistinctCoords Z)
    {x y : Fin s → α} (hx : x ∈ Z) (hy : y ∈ Z) (hxy : x ≠ y) (i : Fin s) :
    x i ≠ y i :=
  fun h ↦ hxy (hZ.eq_of_eq hx hy h).1

/-- Subsets inherit `HasDistinctCoords`. -/
theorem HasDistinctCoords.subset {Z₁ Z₂ : Finset (Fin s → α)} (hZ₂ : HasDistinctCoords Z₂)
    (hsub : Z₁ ⊆ Z₂) : HasDistinctCoords Z₁ :=
  fun x hx y hy i j hij ↦ hZ₂ x (hsub hx) y (hsub hy) i j hij

/-- The empty point set trivially has pairwise distinct coordinates. -/
@[simp] theorem hasDistinctCoords_empty : HasDistinctCoords (∅ : Finset (Fin s → α)) :=
  fun _ hx ↦ absurd hx (Finset.notMem_empty _)

/-- A subset of `Finset (Fin s → α)` obtained by filtering has distinct coordinates whenever the
ambient set does. -/
theorem HasDistinctCoords.filter {Z : Finset (Fin s → α)} (hZ : HasDistinctCoords Z)
    (p : (Fin s → α) → Prop) [DecidablePred p] : HasDistinctCoords (Z.filter p) :=
  hZ.subset (Finset.filter_subset _ _)

/-- For `0 < s`, the strict relation `SignLT τ` is irreflexive on any preorder. -/
theorem signLT_irrefl [Preorder α] (hs : 0 < s) (τ : Fin s → Bool) (x : Fin s → α) :
    ¬ SignLT τ x x := by
  intro h
  have h0 := h ⟨0, hs⟩
  cases hτ : τ ⟨0, hs⟩ <;> simp [hτ] at h0

/-- On any preorder, `SignLT τ` is transitive. -/
theorem signLT_trans [Preorder α] (τ : Fin s → Bool) {x y z : Fin s → α}
    (hxy : SignLT τ x y) (hyz : SignLT τ y z) : SignLT τ x z := by
  intro i
  have h1 := hxy i
  have h2 := hyz i
  cases hτ : τ i <;> simp only [hτ, ↓reduceIte, Bool.false_eq_true] at h1 h2 ⊢
  · exact h2.trans h1
  · exact h1.trans h2

/-- For `0 < s`, `SignLT τ` is asymmetric on any preorder. -/
theorem signLT_asymm [Preorder α] (hs : 0 < s) (τ : Fin s → Bool) {x y : Fin s → α}
    (hxy : SignLT τ x y) : ¬ SignLT τ y x :=
  fun hyx ↦ signLT_irrefl hs τ x (signLT_trans τ hxy hyx)

/-- Reversing the sign vector swaps the arguments of `SignLT`. -/
theorem signLT_not_iff [LT α] (τ : Fin s → Bool) (x y : Fin s → α) :
    SignLT (fun i ↦ !(τ i)) x y ↔ SignLT τ y x := by
  constructor <;> intro h i <;> specialize h i <;> cases hτ : τ i <;>
    simpa only [hτ, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using h

/-- Reversing a finite sequence replaces `τ`-monotonicity by `(!τ ·)`-monotonicity. -/
theorem isSignMonotone_rev_iff [LT α] (τ : Fin s → Bool) {m : ℕ} (z : Fin m → Fin s → α) :
    IsSignMonotone (fun i ↦ !(τ i)) (z ∘ Fin.rev) ↔ IsSignMonotone τ z := by
  constructor
  · intro h a b hab
    have := h (Fin.rev_lt_rev.mpr hab)
    simpa only [Function.comp_apply, Fin.rev_rev, signLT_not_iff] using this
  · intro h a b hab
    have := h (Fin.rev_lt_rev.mpr hab)
    simpa only [Function.comp_apply, signLT_not_iff] using this

/-- Helper for `existsUnique_signLT_or_gt`: when `x i₀ < y i₀` at `i₀ = ⟨0, hs⟩`, a unique
normalized sign vector `τ` satisfies `SignLT τ x y`, and none satisfies `SignLT τ y x`. -/
private lemma existsUnique_signLT_of_lt [LinearOrder α] (hs : 0 < s) {x y : Fin s → α}
    (hxy : ∀ i : Fin s, x i ≠ y i) (h0 : x ⟨0, hs⟩ < y ⟨0, hs⟩) :
    ∃! τ : {τ : Fin s → Bool // τ ⟨0, hs⟩ = true}, SignLT τ.val x y ∨ SignLT τ.val y x := by
  classical
  refine ⟨⟨fun i ↦ decide (x i < y i), by simp [h0]⟩, Or.inl ?_, ?_⟩
  · intro i
    by_cases hi : x i < y i
    · simp [hi]
    · simp [hi, lt_of_le_of_ne (le_of_not_gt hi) (hxy i).symm]
  · rintro ⟨τ, hτ0⟩ (h | h)
    · ext i
      have hi := h i
      cases hτi : τ i
      · simp only [hτi, Bool.false_eq_true, ↓reduceIte] at hi
        simp [hτi, not_lt_of_gt hi]
      · simp only [hτi, ↓reduceIte] at hi
        simp [hτi, hi]
    · have hcontra := h ⟨0, hs⟩
      simp only [hτ0, ↓reduceIte] at hcontra
      exact (lt_asymm h0 hcontra).elim

/-- Two points in `Fin s → α` (`0 < s`) with distinct corresponding coordinates are comparable
under `SignLT τ` for a unique normalized sign vector `τ` with `τ ⟨0, hs⟩ = true`. -/
theorem existsUnique_signLT_or_gt [LinearOrder α] (hs : 0 < s) {x y : Fin s → α}
    (hxy : ∀ i : Fin s, x i ≠ y i) :
    ∃! τ : {τ : Fin s → Bool // τ ⟨0, hs⟩ = true}, SignLT τ.val x y ∨ SignLT τ.val y x := by
  rcases lt_or_gt_of_ne (hxy ⟨0, hs⟩) with h0 | h0
  · exact existsUnique_signLT_of_lt hs hxy h0
  · simpa only [or_comm] using existsUnique_signLT_of_lt hs (fun i ↦ (hxy i).symm) h0

/-- The number of normalized sign vectors `τ : Fin s → Bool` with `τ ⟨0, hs⟩ = true` is
`2 ^ (s - 1)`. -/
theorem card_normalizedSigns {s : ℕ} (hs : 0 < s) :
    Fintype.card {τ : Fin s → Bool // τ ⟨0, hs⟩ = true} = 2 ^ (s - 1) := by
  classical
  cases s with
  | zero => exact (Nat.lt_irrefl 0 hs).elim
  | succ k =>
    let e : {τ : Fin (k + 1) → Bool // τ ⟨0, hs⟩ = true} ≃ (Fin k → Bool) :=
      { toFun := fun τ i ↦ τ.val i.succ
        invFun := fun f ↦ ⟨Fin.cons true f, rfl⟩
        left_inv := fun ⟨τ, hτ⟩ ↦ by
          ext j
          refine Fin.cases ?_ (fun i ↦ by simp) j
          simpa using hτ.symm
        right_inv := fun f ↦ by ext i; simp }
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rfl

end SignDefs

/-! ### Order-preserving transfer and translation invariance -/

section Transfer

variable {s : ℕ} {α β : Type*}

/-- Any order-reflecting and order-preserving map `f : α → β` preserves `SignLT`
coordinatewise. -/
theorem signLT_comp_iff [LT α] [LT β] {f : α → β} (hf : ∀ a b : α, f a < f b ↔ a < b)
    (τ : Fin s → Bool) (x y : Fin s → α) :
    SignLT τ (fun i ↦ f (x i)) (fun i ↦ f (y i)) ↔ SignLT τ x y := by
  constructor <;> intro h i <;> have hi := h i <;> cases hτ : τ i <;>
    simpa only [hτ, Bool.false_eq_true, ↓reduceIte, hf] using hi

/-- Any order-reflecting and order-preserving map `f : α → β` preserves `IsSignMonotone`
coordinatewise. -/
theorem isSignMonotone_comp_iff [LT α] [LT β] {f : α → β} (hf : ∀ a b : α, f a < f b ↔ a < b)
    (τ : Fin s → Bool) {m : ℕ} (z : Fin m → Fin s → α) :
    IsSignMonotone τ (fun k i ↦ f (z k i)) ↔ IsSignMonotone τ z := by
  simp only [isSignMonotone_iff]
  exact forall_congr' fun a ↦ forall_congr' fun b ↦ imp_congr_right fun _ ↦
    signLT_comp_iff hf τ (z a) (z b)

/-- Any injective map `f : α → β` applied coordinatewise preserves `HasDistinctCoords`. -/
theorem HasDistinctCoords.image_comp {Z : Finset (Fin s → α)} (hZ : HasDistinctCoords Z)
    {f : α → β} (hf : Function.Injective f) [DecidableEq (Fin s → β)] :
    HasDistinctCoords (Z.image (fun x i ↦ f (x i))) := by
  intro u hu v hv i j hij
  rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
  rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
  obtain ⟨rfl, rfl⟩ := hZ.eq_of_eq hx hy (hf hij)
  exact ⟨rfl, rfl⟩

end Transfer

section Translation

variable {s : ℕ} {α : Type*} [AddCommGroup α]

/-- Adding a constant coordinatewise preserves `SignLT`. -/
theorem signLT_add_const_iff [PartialOrder α] [IsOrderedAddMonoid α]
    (τ : Fin s → Bool) (x y : Fin s → α) (c : α) :
    SignLT τ (fun i ↦ x i + c) (fun i ↦ y i + c) ↔ SignLT τ x y :=
  signLT_comp_iff (fun _ _ ↦ add_lt_add_iff_right c) τ x y

/-- Adding a constant coordinatewise preserves `IsSignMonotone`. -/
theorem isSignMonotone_add_const_iff [PartialOrder α] [IsOrderedAddMonoid α]
    (τ : Fin s → Bool) {m : ℕ} (z : Fin m → Fin s → α) (c : α) :
    IsSignMonotone τ (fun k i ↦ z k i + c) ↔ IsSignMonotone τ z :=
  isSignMonotone_comp_iff (fun _ _ ↦ add_lt_add_iff_right c) τ z

/-- Adding a constant coordinatewise preserves global coordinate distinctness. -/
theorem HasDistinctCoords.image_add_const {Z : Finset (Fin s → α)} (hZ : HasDistinctCoords Z)
    (c : α) [DecidableEq (Fin s → α)] :
    HasDistinctCoords (Z.image (fun x i ↦ x i + c)) :=
  hZ.image_comp (add_left_injective c)

end Translation

/-! ### Mirsky antichain pigeonhole lemma and multi-dimensional upper bound -/

section UpperBound

/-- Predicate that there exists an `r`-chain of length `k` inside `Z` ending at `x`. -/
private def ChainInEndingAt {β : Type*} (r : β → β → Prop) (Z : Finset β) (x : β) (k : ℕ) :
    Prop :=
  ∃ c : Fin k → β, (∀ j, c j ∈ Z) ∧ (∀ ⦃a b : Fin k⦄, a < b → r (c a) (c b)) ∧
    ∃ hk : 0 < k, c ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ = x

/-- **Mirsky antichain pigeonhole lemma**: let `r` be a transitive relation on a type `β`, and let
`Z : Finset β`. If every strictly increasing `r`-chain in `Z` has length at most `m`, then there
exists an `r`-antichain `Z' ⊆ Z` satisfying `Z.card ≤ m * Z'.card`. -/
theorem exists_antichain_mul_ge_of_forall_chain_le {β : Type*} (r : β → β → Prop)
    (htrans : ∀ ⦃x y z⦄, r x y → r y z → r x z)
    (Z : Finset β) {m : ℕ}
    (hm : ∀ k : ℕ, ∀ c : Fin k → β, (∀ j, c j ∈ Z) →
      (∀ ⦃a b : Fin k⦄, a < b → r (c a) (c b)) → k ≤ m) :
    ∃ Z' ⊆ Z, (∀ x ∈ Z', ∀ y ∈ Z', ¬ r x y) ∧ Z.card ≤ m * Z'.card := by
  classical
  -- Step 1: Define the height `h x` as the maximum length of an `r`-chain in `Z` ending at `x`.
  have hex (x : β) (hx : x ∈ Z) :
      ∃ k : ℕ, ChainInEndingAt r Z x k ∧ ∀ k' : ℕ, ChainInEndingAt r Z x k' → k' ≤ k := by
    have hP1 : ChainInEndingAt r Z x 1 :=
      ⟨fun _ ↦ x, fun _ ↦ hx, fun a b hab ↦ by omega, Nat.one_pos, rfl⟩
    have hPbdd : ∀ k, ChainInEndingAt r Z x k → k ≤ m := by
      rintro k ⟨c, hcZ, hcr, _⟩
      exact hm k c hcZ hcr
    let S : Finset ℕ := (Finset.range (m + 1)).filter (ChainInEndingAt r Z x)
    have h1S : 1 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hPbdd 1 hP1)), hP1⟩
    have hSne : S.Nonempty := ⟨1, h1S⟩
    refine ⟨S.max' hSne, (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2, fun k' hk' ↦ ?_⟩
    exact Finset.le_max' S k' (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hPbdd k' hk')), hk'⟩)
  let h : β → ℕ := fun x ↦ if hx : x ∈ Z then (hex x hx).choose else 0
  have hh_mem : ∀ x ∈ Z, h x ∈ Finset.Icc 1 m := by
    intro x hx
    have hspec := (hex x hx).choose_spec
    simp only [h, dite_eq_left hx]
    rcases hspec.1 with ⟨c, hcZ, hcr, hkpos, _⟩
    exact Finset.mem_Icc.mpr ⟨hkpos, hm _ c hcZ hcr⟩
  -- Step 2: Show `h` is strictly increasing along `r` on `Z`, so every fiber is an antichain.
  have hh_lt : ∀ x ∈ Z, ∀ y ∈ Z, r x y → h x < h y := by
    intro x hx y hy hxy
    have hspecx := (hex x hx).choose_spec
    have hspecy := (hex y hy).choose_spec
    simp only [h, dite_eq_left hx, dite_eq_left hy]
    set k := (hex x hx).choose
    rcases hspecx.1 with ⟨cx, hcxZ, hcxr, hkpos, hcxend⟩
    let cy : Fin (k + 1) → β := fun j ↦
      if hj : (j : ℕ) < k then cx ⟨j, hj⟩ else y
    have hcyZ : ∀ j, cy j ∈ Z := fun j ↦ by
      dsimp only [cy]; split_ifs with hj
      · exact hcxZ ⟨j, hj⟩
      · exact hy
    have hcyr : ∀ ⦃a b : Fin (k + 1)⦄, a < b → r (cy a) (cy b) := by
      intro a b hab
      have ha : (a : ℕ) < k := by omega
      dsimp only [cy]
      rw [dite_eq_left ha]
      split_ifs with hb
      · exact hcxr (show (⟨a, ha⟩ : Fin k) < ⟨b, hb⟩ from hab)
      · by_cases hak : (a : ℕ) = k - 1
        · have hidx : (⟨a, ha⟩ : Fin k) = ⟨k - 1, Nat.sub_lt hkpos Nat.one_pos⟩ :=
            Fin.ext hak
          rw [hidx, hcxend]
          exact hxy
        · have hal : (⟨a, ha⟩ : Fin k) < ⟨k - 1, Nat.sub_lt hkpos Nat.one_pos⟩ := by
            change (a : ℕ) < k - 1; omega
          exact htrans (hcxr hal) (hcxend ▸ hxy)
    have hcyend : cy ⟨(k + 1) - 1, Nat.sub_lt (Nat.succ_pos k) Nat.one_pos⟩ = y := by
      dsimp only [cy]
      rw [dite_eq_right (by omega)]
    have hle : k + 1 ≤ (hex y hy).choose :=
      hspecy.2 (k + 1) ⟨cy, hcyZ, hcyr, Nat.succ_pos k, hcyend⟩
    omega
  -- Step 3: Partition `Z` into the `m` antichain fibers over `Icc 1 m` and pick the largest fiber.
  rcases eq_or_ne m 0 with rfl | hm0
  · refine ⟨∅, Finset.empty_subset Z, by simp, ?_⟩
    have hZempty : Z = ∅ := by
      by_contra hne
      obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.mp hne
      have h1 := hm 1 (fun _ ↦ x) (fun _ ↦ hx) (fun a b hab ↦ by omega)
      omega
    simp [hZempty]
  · have hIcc_ne : (Finset.Icc 1 m).Nonempty :=
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.pos_of_ne_zero hm0⟩⟩
    have hsum : Z.card = ∑ t ∈ Finset.Icc 1 m, (Z.filter (fun x ↦ h x = t)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun hx ↦ ⟨h x, hh_mem x hx, hx, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
      · intro t₁ _ t₂ _ hne
        exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
          hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
    obtain ⟨t₀, _ht₀, hmax⟩ :=
      (Finset.Icc 1 m).exists_max_image (fun t ↦ (Z.filter (fun x ↦ h x = t)).card) hIcc_ne
    refine ⟨Z.filter (fun x ↦ h x = t₀), Finset.filter_subset _ _, ?_, ?_⟩
    · intro x hx y hy hxy
      have hlt := hh_lt x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      omega
    · calc Z.card
          = ∑ t ∈ Finset.Icc 1 m, (Z.filter (fun x ↦ h x = t)).card := hsum
        _ ≤ ∑ _t ∈ Finset.Icc 1 m, (Z.filter (fun x ↦ h x = t₀)).card :=
            Finset.sum_le_sum fun t ht ↦ hmax t ht
        _ = (Finset.Icc 1 m).card * (Z.filter (fun x ↦ h x = t₀)).card := by
            rw [Finset.sum_const, smul_eq_mul]
        _ = m * (Z.filter (fun x ↦ h x = t₀)).card := by
            rw [Nat.card_Icc, Nat.add_sub_cancel]

/-- **Multi-dimensional Erdős–Szekeres theorem (upper bound)**: let `s > 0`, let `α` be a linear
order, and let `Z : Finset (Fin s → α)` be a finite collection of points whose corresponding
coordinates are pairwise distinct across distinct points. If for every normalized sign vector
`τ : Fin s → Bool` with `τ ⟨0, hs⟩ = true`, every `τ`-monotone sequence in `Z` has length at most
`m τ`, then `Z.card ≤ ∏ τ, m τ`. -/
theorem card_le_prod_of_forall_isSignMonotone_le {s : ℕ} (hs : 0 < s) {α : Type*} [LinearOrder α]
    (Z : Finset (Fin s → α))
    (hZ : ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → ∀ i : Fin s, x i ≠ y i)
    (m : {τ : Fin s → Bool // τ ⟨0, hs⟩ = true} → ℕ)
    (hm : ∀ τ : {τ : Fin s → Bool // τ ⟨0, hs⟩ = true}, ∀ k : ℕ, ∀ z : Fin k → Fin s → α,
      (∀ j, z j ∈ Z) → IsSignMonotone τ.val z → k ≤ m τ) :
    Z.card ≤ ∏ τ : {τ : Fin s → Bool // τ ⟨0, hs⟩ = true}, m τ := by
  classical
  -- Step 1: Iteratively pass to `SignLT τ`-antichains across all normalized sign vectors `τ`.
  have hiter : ∀ (T : Finset {τ : Fin s → Bool // τ ⟨0, hs⟩ = true}),
      ∃ Z' ⊆ Z, (∀ τ ∈ T, ∀ x ∈ Z', ∀ y ∈ Z', ¬ SignLT τ.val x y) ∧
        Z.card ≤ (∏ τ ∈ T, m τ) * Z'.card := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      exact ⟨Z, Finset.Subset.refl _, by simp, by simp⟩
    | @insert τ T hτ ih =>
      obtain ⟨Z₁, hZ₁sub, hZ₁anti, hZ₁card⟩ := ih
      have hm₁ : ∀ k : ℕ, ∀ c : Fin k → Fin s → α, (∀ j, c j ∈ Z₁) →
          (∀ ⦃a b : Fin k⦄, a < b → SignLT τ.val (c a) (c b)) → k ≤ m τ :=
        fun k c hc hcr ↦ hm τ k c (fun j ↦ hZ₁sub (hc j)) hcr
      obtain ⟨Z₂, hZ₂sub, hZ₂anti, hZ₂card⟩ :=
        exists_antichain_mul_ge_of_forall_chain_le (SignLT τ.val)
          (fun _ _ _ h1 h2 ↦ signLT_trans τ.val h1 h2) Z₁ hm₁
      refine ⟨Z₂, hZ₂sub.trans hZ₁sub, ?_, ?_⟩
      · intro σ hσ x hx y hy
        rcases Finset.mem_insert.mp hσ with rfl | hσT
        · exact hZ₂anti x hx y hy
        · exact hZ₁anti σ hσT x (hZ₂sub hx) y (hZ₂sub hy)
      · rw [Finset.prod_insert hτ]
        calc Z.card
            ≤ (∏ σ ∈ T, m σ) * Z₁.card := hZ₁card
          _ ≤ (∏ σ ∈ T, m σ) * (m τ * Z₂.card) := Nat.mul_le_mul_left _ hZ₂card
          _ = m τ * (∏ σ ∈ T, m σ) * Z₂.card := by ring
  -- Step 2: A simultaneous antichain for all normalized sign vectors has at most one element.
  obtain ⟨Z', hZ'sub, hZ'anti, hZ'card⟩ := hiter Finset.univ
  have hZ'le : Z'.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
    by_contra hxy
    obtain ⟨τ, hτ, _⟩ := existsUnique_signLT_or_gt hs (hZ x (hZ'sub hx) y (hZ'sub hy) hxy)
    rcases hτ with hlt | hgt
    · exact hZ'anti τ (Finset.mem_univ τ) x hx y hy hlt
    · exact hZ'anti τ (Finset.mem_univ τ) y hy x hx hgt
  calc Z.card
      ≤ (∏ τ : {τ : Fin s → Bool // τ ⟨0, hs⟩ = true}, m τ) * Z'.card := hZ'card
    _ ≤ (∏ τ : {τ : Fin s → Bool // τ ⟨0, hs⟩ = true}, m τ) * 1 := Nat.mul_le_mul_left _ hZ'le
    _ = ∏ τ : {τ : Fin s → Bool // τ ⟨0, hs⟩ = true}, m τ := mul_one _

/-- **Multi-dimensional Erdős–Szekeres theorem (distinct-coordinates form)**: if
`Z : Finset (Fin s → α)` satisfies `HasDistinctCoords Z` (`0 < s`) and every `τ`-monotone
sequence in `Z` has length at most `m τ`, then `Z.card ≤ ∏ τ, m τ`. -/
theorem card_le_prod_of_hasDistinctCoords {s : ℕ} (hs : 0 < s) {α : Type*} [LinearOrder α]
    (Z : Finset (Fin s → α)) (hZ : HasDistinctCoords Z)
    (m : {τ : Fin s → Bool // τ ⟨0, hs⟩ = true} → ℕ)
    (hm : ∀ τ : {τ : Fin s → Bool // τ ⟨0, hs⟩ = true}, ∀ k : ℕ, ∀ z : Fin k → Fin s → α,
      (∀ j, z j ∈ Z) → IsSignMonotone τ.val z → k ≤ m τ) :
    Z.card ≤ ∏ τ : {τ : Fin s → Bool // τ ⟨0, hs⟩ = true}, m τ :=
  card_le_prod_of_forall_isSignMonotone_le hs Z (fun _ hx _ hy hne ↦ hZ.ne_of_ne hx hy hne) m hm

end UpperBound

/-! ### Balanced base-$N$ sharpness construction -/

section LowerBound

private def signToInt (b : Bool) : ℤ := if b then 1 else -1

private lemma abs_signToInt (b : Bool) : |signToInt b| = 1 := by
  cases b <;> simp [signToInt]

private lemma signToInt_mul_signToInt_eq_one_iff (b₁ b₂ : Bool) :
    signToInt b₁ * signToInt b₂ = 1 ↔ b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> decide

/-- Two distinct dependent functions `∀ i : Fin n, γ i` agree above a unique largest differing
index `k`. -/
private lemma exists_max_diff_idx {n : ℕ} {γ : Fin n → Type*} {f g : ∀ i : Fin n, γ i}
    (hne : f ≠ g) :
    ∃ k : Fin n, f k ≠ g k ∧ ∀ i : Fin n, k < i → f i = g i := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun i ↦ f i ≠ g i)
  have hSne : S.Nonempty := by
    have : ∃ i, f i ≠ g i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨i, hi⟩ := this
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  refine ⟨S.max' hSne, (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2, fun i hi ↦ ?_⟩
  by_contra hne_i
  have hle : i ≤ S.max' hSne :=
    Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne_i⟩)
  exact not_lt_of_ge hle hi

/-- Bound on signed differences `signToInt b₁ * u - signToInt b₂ * v` when `0 ≤ u, v ≤ M`. -/
private lemma abs_signToInt_mul_sub_le {M : ℤ} {b₁ b₂ : Bool} {u v : ℤ}
    (hu0 : 0 ≤ u) (huM : u ≤ M) (hv0 : 0 ≤ v) (hvM : v ≤ M) :
    |signToInt b₁ * u - signToInt b₂ * v| ≤ 2 * M := by
  have h1 : |signToInt b₁ * u| ≤ M := by
    rw [abs_mul, abs_signToInt, one_mul, abs_of_nonneg hu0]; exact huM
  have h2 : |signToInt b₂ * v| ≤ M := by
    rw [abs_mul, abs_signToInt, one_mul, abs_of_nonneg hv0]; exact hvM
  calc |signToInt b₁ * u - signToInt b₂ * v|
      ≤ |signToInt b₁ * u| + |signToInt b₂ * v| := abs_sub _ _
    _ ≤ M + M := add_le_add h1 h2
    _ = 2 * M := by ring

/-- Helper: if `|d i| ≤ B` for all `i < k` and `B + 1 ≤ N`, then
`|∑_{i < k} N^i * d i| < N^k`. -/
private lemma abs_sum_pow_mul_lt {n : ℕ} {N B : ℤ} (hB : 0 ≤ B) (hN : B + 1 ≤ N)
    (d : Fin n → ℤ) (hd : ∀ i, |d i| ≤ B) (k : ℕ) (hk : k ≤ n) :
    |∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k), N ^ (i : ℕ) * d i| < N ^ k := by
  have hNpos : (0 : ℤ) < N := by omega
  induction k with
  | zero =>
    have hempty : Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < 0) = ∅ := by
      ext i; simp
    rw [hempty, Finset.sum_empty, abs_zero, pow_zero]
    exact zero_lt_one
  | succ k ih =>
    have hsplit : Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k + 1) =
        insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : (⟨k, hk⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k) := by
      simp
    rw [hsplit, Finset.sum_insert hnotmem]
    have hprev := ih (Nat.le_of_succ_le hk)
    have hterm : |N ^ k * d ⟨k, hk⟩| ≤ N ^ k * B := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hNpos.le k)]
      exact mul_le_mul_of_nonneg_left (hd ⟨k, hk⟩) (pow_nonneg hNpos.le k)
    have htri := abs_add_le (N ^ k * d ⟨k, hk⟩)
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k), N ^ (i : ℕ) * d i)
    calc |N ^ k * d ⟨k, hk⟩ +
            ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k), N ^ (i : ℕ) * d i|
        ≤ |N ^ k * d ⟨k, hk⟩| +
            |∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k), N ^ (i : ℕ) * d i| := htri
      _ < N ^ k * B + N ^ k := add_lt_add_of_le_of_lt hterm hprev
      _ = N ^ k * (B + 1) := by ring
      _ ≤ N ^ k * N := mul_le_mul_of_nonneg_left hN (pow_nonneg hNpos.le k)
      _ = N ^ (k + 1) := by rw [pow_succ]

/-- Dominant-term sign lemma for balanced base-`N` integer expansions: if `d i = 0` for all
`i > k`, `|d i| ≤ B` for all `i < k`, `d k ≠ 0`, and `B + 1 ≤ N`, then `∑ i, N^i * d i` has
the exact same sign as `d k`. -/
private lemma mul_sum_pow_pos_of_top {n : ℕ} {N B : ℤ} (hB : 0 ≤ B) (hN : B + 1 ≤ N)
    (d : Fin n → ℤ) (hd : ∀ i, |d i| ≤ B) (k : Fin n)
    (htop : ∀ i : Fin n, k < i → d i = 0) (hkne : d k ≠ 0) :
    0 < d k * ∑ i : Fin n, N ^ (i : ℕ) * d i := by
  have hNpos : (0 : ℤ) < N := by omega
  have hsplit : ∑ i : Fin n, N ^ (i : ℕ) * d i =
      N ^ (k : ℕ) * d k +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < (k : ℕ)), N ^ (i : ℕ) * d i := by
    have hsub : ∑ i : Fin n, N ^ (i : ℕ) * d i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) ≤ (k : ℕ)), N ^ (i : ℕ) * d i := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
      have hgt : k < i := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
        exact hi
      rw [htop i hgt, mul_zero]
    rw [hsub]
    have hins : Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) ≤ (k : ℕ)) =
        insert k (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < (k : ℕ))) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : k ∉ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < (k : ℕ)) := by simp
    rw [hins, Finset.sum_insert hnotmem]
  rw [hsplit]
  set tail := ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < (k : ℕ)), N ^ (i : ℕ) * d i
  have htail : |tail| < N ^ (k : ℕ) := abs_sum_pow_mul_lt hB hN d hd k (Nat.le_of_lt k.isLt)
  have hdk_abs : 1 ≤ |d k| := Int.one_le_abs hkne
  have hprod : |d k * tail| < |d k| * N ^ (k : ℕ) := by
    rw [abs_mul]
    exact mul_lt_mul_of_pos_left htail (by omega)
  have hsq : d k * (N ^ (k : ℕ) * d k) = |d k| * |d k| * N ^ (k : ℕ) := by
    have h1 : d k * d k = |d k| * |d k| := (abs_mul_abs_self (d k)).symm
    calc d k * (N ^ (k : ℕ) * d k) = (d k * d k) * N ^ (k : ℕ) := by ring
      _ = |d k| * |d k| * N ^ (k : ℕ) := by rw [h1]
  have hge : |d k| * N ^ (k : ℕ) ≤ |d k| * |d k| * N ^ (k : ℕ) := by
    have : |d k| ≤ |d k| * |d k| := by nlinarith
    exact mul_le_mul_of_nonneg_right this (pow_nonneg hNpos.le (k : ℕ))
  have hneg : -(d k * tail) ≤ |d k * tail| := neg_le_abs _
  linarith

/-- For any two distinct coordinates `j₁ ≠ j₂` in `Fin s` (`0 < s`), there exists a normalized
sign vector `τ` (`τ ⟨0, hs⟩ = true`) taking different values at `j₁` and `j₂`. -/
private lemma exists_normalizedSign_ne {s : ℕ} (hs : 0 < s) {j₁ j₂ : Fin s} (hne : j₁ ≠ j₂) :
    ∃ τ : {τ : Fin s → Bool // τ ⟨0, hs⟩ = true}, τ.val j₁ ≠ τ.val j₂ := by
  let i₀ : Fin s := ⟨0, hs⟩
  by_cases h1 : j₁ = i₀
  · subst h1
    refine ⟨⟨fun i ↦ decide (i ≠ j₂), decide_eq_true hne⟩, ?_⟩
    simp [hne]
  · refine ⟨⟨fun i ↦ decide (i ≠ j₁), decide_eq_true (Ne.symm h1)⟩, ?_⟩
    simp [hne.symm]

/-- **Multi-dimensional Erdős–Szekeres theorem (sharpness construction in `ℤ`)**: for any `s > 0`
and bounds `m τ : ℕ` over normalized sign vectors `τ`, there exists a finite set
`Z : Finset (Fin s → ℤ)` of cardinality `∏ τ, m τ` with pairwise distinct coordinates
(`HasDistinctCoords Z`) such that every `τ`-monotone sequence in `Z` has length at most `m τ`. -/
theorem exists_finset_int_card_eq_prod {s : ℕ} (hs : 0 < s)
    (m : {τ : Fin s → Bool // τ ⟨0, hs⟩ = true} → ℕ) :
    ∃ Z : Finset (Fin s → ℤ),
      Z.card = ∏ τ : {τ : Fin s → Bool // τ ⟨0, hs⟩ = true}, m τ ∧
      HasDistinctCoords Z ∧
      ∀ τ : {τ : Fin s → Bool // τ ⟨0, hs⟩ = true}, ∀ k : ℕ, ∀ z : Fin k → Fin s → ℤ,
        (∀ j, z j ∈ Z) → IsSignMonotone τ.val z → k ≤ m τ := by
  classical
  let T := {τ : Fin s → Bool // τ ⟨0, hs⟩ = true}
  let n : ℕ := Fintype.card T
  let e : Fin n ≃ T := (Fintype.equivFin T).symm
  -- Step 1: Index boxes `A := Π i, Fin (m (e i))`, coordinates `1 ≤ val a i ≤ M`, `N = 2M + 1`.
  let A := ∀ i : Fin n, Fin (m (e i))
  let M : ℕ := Finset.univ.sup (fun i : Fin n ↦ m (e i))
  let B : ℤ := 2 * (M : ℤ)
  let N : ℤ := B + 1
  have hB : 0 ≤ B := by positivity
  have hN : B + 1 ≤ N := le_rfl
  let val (a : A) (i : Fin n) : ℤ := ((a i : ℕ) : ℤ) + 1
  have hval_pos (a : A) (i : Fin n) : 1 ≤ val a i := by dsimp only [val]; omega
  have hval_le (a : A) (i : Fin n) : val a i ≤ (M : ℤ) := by
    have h1 : (a i : ℕ) + 1 ≤ m (e i) := (a i).isLt
    have h2 : m (e i) ≤ M := Finset.le_sup (f := fun i : Fin n ↦ m (e i)) (Finset.mem_univ i)
    dsimp only [val]; omega
  let pt (a : A) (j : Fin s) : ℤ :=
    ∑ i : Fin n, N ^ (i : ℕ) * (signToInt ((e i).val j) * val a i)
  -- Step 2: Prove global coordinate distinctness `pt a j₁ = pt b j₂ → a = b ∧ j₁ = j₂`.
  have hpt_coord : ∀ a b : A, ∀ j₁ j₂ : Fin s, pt a j₁ = pt b j₂ → a = b ∧ j₁ = j₂ := by
    intro a b j₁ j₂ heq
    let d : Fin n → ℤ := fun i ↦
      signToInt ((e i).val j₁) * val a i - signToInt ((e i).val j₂) * val b i
    have hd_bdd : ∀ i : Fin n, |d i| ≤ B := fun i ↦
      abs_signToInt_mul_sub_le (by linarith [hval_pos a i]) (hval_le a i)
        (by linarith [hval_pos b i]) (hval_le b i)
    have hd_zero : ∀ i : Fin n, d i = 0 := by
      by_contra hne
      have hne_fun : d ≠ 0 := fun h ↦ hne (fun i ↦ congr_fun h i)
      obtain ⟨k, hkne, htop⟩ := exists_max_diff_idx hne_fun
      have hsum_zero : ∑ i : Fin n, N ^ (i : ℕ) * d i = 0 := by
        have : ∑ i : Fin n, N ^ (i : ℕ) * d i = pt a j₁ - pt b j₂ := by
          dsimp only [pt, d]
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [this, heq, sub_self]
      have hpos := mul_sum_pow_pos_of_top hB hN d hd_bdd k htop hkne
      rw [hsum_zero, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    have hcoeff : ∀ i : Fin n, (e i).val j₁ = (e i).val j₂ ∧ a i = b i := by
      intro i
      have heq_term : signToInt ((e i).val j₁) * val a i = signToInt ((e i).val j₂) * val b i :=
        sub_eq_zero.mp (hd_zero i)
      have hpos_a := hval_pos a i
      have hpos_b := hval_pos b i
      have hsign : (e i).val j₁ = (e i).val j₂ := by
        cases h1 : (e i).val j₁ <;> cases h2 : (e i).val j₂ <;>
          simp [signToInt, h1, h2] at heq_term ⊢ <;> omega
      rw [hsign] at heq_term
      have hval_eq : val a i = val b i := by
        cases h2 : (e i).val j₂ <;> simp [signToInt, h2] at heq_term <;> omega
      have ha_eq : a i = b i := by
        ext; dsimp only [val] at hval_eq; omega
      exact ⟨hsign, ha_eq⟩
    refine ⟨funext fun i ↦ (hcoeff i).2, ?_⟩
    by_contra hj
    obtain ⟨τ, hτ⟩ := exists_normalizedSign_ne hs hj
    have := (hcoeff (e.symm τ)).1
    rw [Equiv.apply_symm_apply] at this
    exact hτ this
  have hpt_inj : Function.Injective pt := fun a b h ↦
    (hpt_coord a b ⟨0, hs⟩ ⟨0, hs⟩ (congr_fun h ⟨0, hs⟩)).1
  let Z : Finset (Fin s → ℤ) := Finset.univ.image pt
  refine ⟨Z, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hpt_inj, Finset.card_univ, Fintype.card_pi]
    simp only [Fintype.card_fin]
    exact Fintype.prod_equiv e (fun i ↦ m (e i)) m (fun _ ↦ rfl)
  · intro x hx y hy j₁ j₂ hxy
    rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
    obtain ⟨rfl, rfl⟩ := hpt_coord a b j₁ j₂ hxy
    exact ⟨rfl, rfl⟩
  -- Step 3: Upper bound `τ`-monotone sequences in `Z` via injection into `Fin (m τ)`.
  · intro τ k z hz hmono
    let idx : Fin n := e.symm τ
    have he_idx : e idx = τ := e.apply_symm_apply τ
    have hpre : ∀ ℓ : Fin k, ∃ a : A, pt a = z ℓ := fun ℓ ↦ by
      rcases Finset.mem_image.mp (hz ℓ) with ⟨a, _, ha⟩
      exact ⟨a, ha⟩
    let a : Fin k → A := fun ℓ ↦ (hpre ℓ).choose
    have ha_eq : ∀ ℓ : Fin k, pt (a ℓ) = z ℓ := fun ℓ ↦ (hpre ℓ).choose_spec
    have hinj : Function.Injective (fun ℓ : Fin k ↦ a ℓ idx) := by
      intro ℓ₁ ℓ₂ heq_idx
      by_contra hne
      wlog hlt : ℓ₁ < ℓ₂ generalizing ℓ₁ ℓ₂
      · exact this heq_idx.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
      have hab_ne : a ℓ₁ ≠ a ℓ₂ := fun heq ↦ by
        have hlt_pt := hmono hlt
        rw [← ha_eq ℓ₁, ← ha_eq ℓ₂, heq] at hlt_pt
        exact signLT_irrefl hs τ.val (pt (a ℓ₂)) hlt_pt
      obtain ⟨k', hk'_ne, hk'_top⟩ := exists_max_diff_idx hab_ne
      have hsign_prod : ∀ j : Fin s,
          0 < signToInt (τ.val j) * signToInt ((e k').val j) * (val (a ℓ₂) k' - val (a ℓ₁) k') := by
        intro j
        let d : Fin n → ℤ := fun i ↦ signToInt ((e i).val j) * (val (a ℓ₂) i - val (a ℓ₁) i)
        have hd_bdd : ∀ i : Fin n, |d i| ≤ B := fun i ↦ by
          rw [abs_mul, abs_signToInt, one_mul]
          have := abs_signToInt_mul_sub_le (b₁ := true) (b₂ := true)
            (by linarith [hval_pos (a ℓ₂) i]) (hval_le (a ℓ₂) i)
            (by linarith [hval_pos (a ℓ₁) i]) (hval_le (a ℓ₁) i)
          simpa [signToInt] using this
        have hd_top : ∀ i : Fin n, k' < i → d i = 0 := fun i hi ↦ by
          dsimp only [d, val]; rw [hk'_top i hi, sub_self, mul_zero]
        have hd_kne : d k' ≠ 0 := by
          dsimp only [d]
          refine mul_ne_zero (by cases (e k').val j <;> decide) fun hsub ↦ hk'_ne ?_
          ext
          have := sub_eq_zero.mp hsub
          dsimp only [val] at this
          omega
        have hdom := mul_sum_pow_pos_of_top hB hN d hd_bdd k' hd_top hd_kne
        have hsum_eq : ∑ i : Fin n, N ^ (i : ℕ) * d i = pt (a ℓ₂) j - pt (a ℓ₁) j := by
          dsimp only [pt, d]
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hsum_eq] at hdom
        have hmono_j : 0 < signToInt (τ.val j) * (pt (a ℓ₂) j - pt (a ℓ₁) j) := by
          have hj := hmono hlt j
          rw [← ha_eq ℓ₁, ← ha_eq ℓ₂] at hj
          cases hτj : τ.val j <;> simp [signToInt, hτj] at hj ⊢ <;> linarith
        have hmul : 0 < (signToInt (τ.val j) * d k') * (pt (a ℓ₂) j - pt (a ℓ₁) j) ^ 2 := by
          have := mul_pos hmono_j hdom
          linarith
        have hsq_pos : 0 < (pt (a ℓ₂) j - pt (a ℓ₁) j) ^ 2 := by
          have hne0 : pt (a ℓ₂) j - pt (a ℓ₁) j ≠ 0 := by
            intro h0; rw [h0, mul_zero] at hmono_j; exact lt_irrefl 0 hmono_j
          exact sq_pos_of_ne_zero hne0
        simpa only [d, mul_assoc] using pos_of_mul_pos_left hmul hsq_pos.le
      have hdiff_pos : 0 < val (a ℓ₂) k' - val (a ℓ₁) k' := by
        have h0 := hsign_prod ⟨0, hs⟩
        rw [τ.property, (e k').property] at h0
        simpa [signToInt] using h0
      have hek'_eq : e k' = τ := by
        apply Subtype.ext
        funext j
        have h1 : 0 < signToInt (τ.val j) * signToInt ((e k').val j) :=
          pos_of_mul_pos_left (hsign_prod j) hdiff_pos.le
        have h2 : signToInt (τ.val j) * signToInt ((e k').val j) = 1 := by
          cases hτj : τ.val j <;> cases hej : (e k').val j <;> simp [signToInt, hτj, hej] at h1 ⊢
        exact ((signToInt_mul_signToInt_eq_one_iff _ _).mp h2).symm
      have hk'_eq : k' = idx := e.injective (hek'_eq.trans he_idx.symm)
      exact hk'_ne (hk'_eq ▸ heq_idx)
    have hcard := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin, he_idx] at hcard
    exact hcard

/-- **Multi-dimensional Erdős–Szekeres theorem (sharpness construction in `ℝ`)**: for any `s > 0`
and bounds `m τ : ℕ` over normalized sign vectors `τ`, there exists a finite set
`Z : Finset (Fin s → ℝ)` of cardinality `∏ τ, m τ` with pairwise distinct coordinates
(`HasDistinctCoords Z`) such that every `τ`-monotone sequence in `Z` has length at most `m τ`. -/
theorem exists_finset_real_card_eq_prod {s : ℕ} (hs : 0 < s)
    (m : {τ : Fin s → Bool // τ ⟨0, hs⟩ = true} → ℕ) :
    ∃ Z : Finset (Fin s → ℝ),
      Z.card = ∏ τ : {τ : Fin s → Bool // τ ⟨0, hs⟩ = true}, m τ ∧
      HasDistinctCoords Z ∧
      ∀ τ : {τ : Fin s → Bool // τ ⟨0, hs⟩ = true}, ∀ k : ℕ, ∀ z : Fin k → Fin s → ℝ,
        (∀ j, z j ∈ Z) → IsSignMonotone τ.val z → k ≤ m τ := by
  classical
  obtain ⟨Z₀, hcard₀, hdist₀, hmono₀⟩ := exists_finset_int_card_eq_prod hs m
  let castPt : (Fin s → ℤ) → (Fin s → ℝ) := fun x i ↦ (x i : ℝ)
  have hcast_inj : Function.Injective castPt := fun x y h ↦
    funext fun i ↦ Int.cast_injective (congr_fun h i)
  refine ⟨Z₀.image castPt, ?_, hdist₀.image_comp Int.cast_injective, ?_⟩
  · rw [Finset.card_image_of_injective _ hcast_inj, hcard₀]
  · intro τ k z hz hmono
    have hpre : ∀ ℓ : Fin k, ∃ x ∈ Z₀, castPt x = z ℓ := fun ℓ ↦ Finset.mem_image.mp (hz ℓ)
    let x : Fin k → Fin s → ℤ := fun ℓ ↦ (hpre ℓ).choose
    have hxZ : ∀ ℓ, x ℓ ∈ Z₀ := fun ℓ ↦ (hpre ℓ).choose_spec.1
    have hxeq : (fun ℓ i ↦ ((x ℓ i : ℤ) : ℝ)) = z :=
      funext fun ℓ ↦ (hpre ℓ).choose_spec.2
    refine hmono₀ τ k x hxZ ?_
    rw [← isSignMonotone_comp_iff (f := ((↑) : ℤ → ℝ)) (fun _ _ ↦ Int.cast_lt) τ.val x, hxeq]
    exact hmono

/-- **Multi-dimensional Erdős–Szekeres theorem (positive-coordinate sharpness in `ℝ`)**: the sharp
real point set `Z : Finset (Fin s → ℝ)` of size `∏ τ, m τ` can additionally be chosen with all
coordinates strictly positive. -/
theorem exists_finset_real_pos_card_eq_prod {s : ℕ} (hs : 0 < s)
    (m : {τ : Fin s → Bool // τ ⟨0, hs⟩ = true} → ℕ) :
    ∃ Z : Finset (Fin s → ℝ),
      Z.card = ∏ τ : {τ : Fin s → Bool // τ ⟨0, hs⟩ = true}, m τ ∧
      HasDistinctCoords Z ∧
      (∀ z ∈ Z, ∀ i : Fin s, 0 < z i) ∧
      ∀ τ : {τ : Fin s → Bool // τ ⟨0, hs⟩ = true}, ∀ k : ℕ, ∀ z : Fin k → Fin s → ℝ,
        (∀ j, z j ∈ Z) → IsSignMonotone τ.val z → k ≤ m τ := by
  classical
  obtain ⟨Z₀, hcard₀, hdist₀, hmono₀⟩ := exists_finset_real_card_eq_prod hs m
  let C : ℝ := 1 + ∑ x ∈ Z₀, ∑ i : Fin s, |x i|
  let shift : (Fin s → ℝ) → (Fin s → ℝ) := fun x i ↦ x i + C
  have hshift_inj : Function.Injective shift := fun x y h ↦
    funext fun i ↦ add_right_cancel (congr_fun h i)
  refine ⟨Z₀.image shift, ?_, hdist₀.image_add_const C, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hshift_inj, hcard₀]
  · intro u hu i
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    have hle1 : |x i| ≤ ∑ j : Fin s, |x j| :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)
    have hle2 : ∑ j : Fin s, |x j| ≤ ∑ y ∈ Z₀, ∑ j : Fin s, |y j| :=
      Finset.single_le_sum (fun y _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (y j)) hx
    have hneg : -x i ≤ |x i| := neg_le_abs (x i)
    dsimp only [shift, C]
    linarith
  · intro τ k z hz hmono
    have hpre : ∀ ℓ : Fin k, ∃ x ∈ Z₀, shift x = z ℓ := fun ℓ ↦ Finset.mem_image.mp (hz ℓ)
    let x : Fin k → Fin s → ℝ := fun ℓ ↦ (hpre ℓ).choose
    have hxZ : ∀ ℓ, x ℓ ∈ Z₀ := fun ℓ ↦ (hpre ℓ).choose_spec.1
    have hxeq : (fun ℓ i ↦ x ℓ i + C) = z := funext fun ℓ ↦ (hpre ℓ).choose_spec.2
    refine hmono₀ τ k x hxZ ?_
    rw [← isSignMonotone_add_const_iff τ.val x C, hxeq]
    exact hmono

end LowerBound

/-! ### Non-vacuity witness and two-dimensional threshold -/

section Witnesses

-- Non-vacuity and sharpness witness at `s = 2` with bounds `m (+, +) = 2`, `m (+, -) = 3`.
example :
    ∃ Z : Finset (Fin 2 → ℝ),
      Z.card = 6 ∧
      HasDistinctCoords Z ∧
      ∀ τ : {τ : Fin 2 → Bool // τ ⟨0, by decide⟩ = true}, ∀ k : ℕ, ∀ z : Fin k → Fin 2 → ℝ,
        (∀ j, z j ∈ Z) → IsSignMonotone τ.val z →
          k ≤ if τ.val ⟨1, by decide⟩ then 2 else 3 := by
  classical
  let m : {τ : Fin 2 → Bool // τ ⟨0, by decide⟩ = true} → ℕ :=
    fun τ ↦ if τ.val ⟨1, by decide⟩ then 2 else 3
  obtain ⟨Z, hcard, hdist, hmono⟩ := exists_finset_real_card_eq_prod (by decide : 0 < 2) m
  refine ⟨Z, ?_, hdist, hmono⟩
  rw [hcard]
  decide

/-- Concrete threshold theorem verifying the upper bound is tight at `s = 2` with bounds `(2, 3)`:
any `7`-element subset of `ℝ^2` with pairwise distinct coordinates contains either a
`(+, +)`-monotone sequence of length `3` or a `(+, -)`-monotone sequence of length `4`. -/
theorem exists_signMonotone_of_card_seven (Z : Finset (Fin 2 → ℝ)) (hZ : HasDistinctCoords Z)
    (hcard : Z.card = 7) :
    (∃ z : Fin 3 → Fin 2 → ℝ, (∀ j, z j ∈ Z) ∧ IsSignMonotone (fun _ ↦ true) z) ∨
    (∃ z : Fin 4 → Fin 2 → ℝ, (∀ j, z j ∈ Z) ∧
      IsSignMonotone (fun i : Fin 2 ↦ i = ⟨0, by decide⟩) z) := by
  classical
  by_contra h
  push Not at h
  let m : {τ : Fin 2 → Bool // τ ⟨0, by decide⟩ = true} → ℕ :=
    fun τ ↦ if τ.val ⟨1, by decide⟩ then 2 else 3
  have hm : ∀ τ : {τ : Fin 2 → Bool // τ ⟨0, by decide⟩ = true}, ∀ k : ℕ,
      ∀ z : Fin k → Fin 2 → ℝ, (∀ j, z j ∈ Z) → IsSignMonotone τ.val z → k ≤ m τ := by
    intro τ k z hz hmono
    by_contra hlt
    push Not at hlt
    dsimp only [m] at hlt
    have hrestrict : ∀ (n : ℕ), n ≤ k → ∀ {σ : Fin 2 → Bool}, τ.val = σ →
        ∃ z' : Fin n → Fin 2 → ℝ, (∀ j, z' j ∈ Z) ∧ IsSignMonotone σ z' := fun n _hn σ hστ ↦
      ⟨fun j ↦ z ⟨j.val, by omega⟩, fun j ↦ hz _, fun a b hab ↦ by
        rw [← hστ]
        exact hmono (show (⟨a.val, by omega⟩ : Fin k) < ⟨b.val, by omega⟩ from hab)⟩
    cases h1 : τ.val ⟨1, by decide⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hlt
      have hτeq : τ.val = fun i : Fin 2 ↦ decide (i = ⟨0, by decide⟩) := by
        funext i; rcases i with ⟨_ | _ | n, hn⟩ <;> [exact τ.property; exact h1; omega]
      exact h.2 (hrestrict 4 (by omega) hτeq).choose
        (hrestrict 4 (by omega) hτeq).choose_spec.1 (hrestrict 4 (by omega) hτeq).choose_spec.2
    · simp only [h1, ↓reduceIte] at hlt
      have hτeq : τ.val = fun _ ↦ true := by
        funext i; rcases i with ⟨_ | _ | n, hn⟩ <;> [exact τ.property; exact h1; omega]
      exact h.1 (hrestrict 3 (by omega) hτeq).choose
        (hrestrict 3 (by omega) hτeq).choose_spec.1 (hrestrict 3 (by omega) hτeq).choose_spec.2
  have hle := card_le_prod_of_hasDistinctCoords (by decide : 0 < 2) Z hZ m hm
  have hprod : (∏ τ : {τ : Fin 2 → Bool // τ ⟨0, by decide⟩ = true}, m τ) = 6 := by decide
  omega

end Witnesses

end PaperLib.Order
