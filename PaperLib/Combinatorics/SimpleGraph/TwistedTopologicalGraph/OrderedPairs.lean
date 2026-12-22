/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Order.Sym2

/-!
# Nested, Interleaved, and Separated Unordered Pairs on Linear Orders

This module develops the endpoint-order combinatorics of unordered pairs `Sym2 α` over a linearly
ordered type `α`, defining strict nesting (`PaperLib.Sym2.IsNested`), strict interleaving
(`PaperLib.Sym2.IsInterleaved`), and strict separation (`PaperLib.Sym2.IsSeparatedPairs`), and
proving their symmetry, irreflexivity, vertex-disjointness, mutual exclusivity, exact trichotomy on
disjoint non-diagonal pairs, order-dual invariance, and strict-monotonicity functoriality under
standard Lean axioms.

## Main definitions

* `PaperLib.Sym2.IsNested`: strict nesting relation on unordered pairs in a linear order.
* `PaperLib.Sym2.IsInterleaved`: strict interleaving (alternating) relation on unordered pairs
  in a linear order.
* `PaperLib.Sym2.IsSeparatedPairs`: strict separation relation on unordered pairs in a linear
  order.

## Main results

* `PaperLib.Sym2.mk_inf_sup`: reconstructs an unordered pair in a linear order from `e.inf` and
  `e.sup`.
* `PaperLib.Sym2.isNested_iff`, `PaperLib.Sym2.isInterleaved_iff`,
  `PaperLib.Sym2.isSeparatedPairs_iff`: endpoint characterizations of the three relations.
* `PaperLib.Sym2.IsNested.disjoint`, `PaperLib.Sym2.IsInterleaved.disjoint`,
  `PaperLib.Sym2.IsSeparatedPairs.disjoint`: pairs satisfying any of the three relations are
  non-diagonal and vertex-disjoint.
* `PaperLib.Sym2.isNested_iff_exists`, `PaperLib.Sym2.isInterleaved_iff_exists`,
  `PaperLib.Sym2.isSeparatedPairs_iff_exists`: existential four-point chain normal forms.
* `PaperLib.Sym2.isNested_orderDual_iff`, `PaperLib.Sym2.isInterleaved_orderDual_iff`,
  `PaperLib.Sym2.isSeparatedPairs_orderDual_iff`: invariance under order duality `αᵒᵈ`.
* `PaperLib.Sym2.IsNested.map_iff_of_strictMono`,
  `PaperLib.Sym2.IsInterleaved.map_iff_of_strictMono`,
  `PaperLib.Sym2.IsSeparatedPairs.map_iff_of_strictMono`: functoriality under strictly monotone
  maps.
* `PaperLib.Sym2.IsNested.not_isInterleaved`, `PaperLib.Sym2.IsNested.not_isSeparatedPairs`,
  `PaperLib.Sym2.IsInterleaved.not_isSeparatedPairs`: pairwise mutual exclusivity.
* `PaperLib.Sym2.disjoint_pairs_trichotomy`: any two disjoint non-diagonal unordered pairs in a
  linear order are strictly nested, strictly interleaved, or strictly separated.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics, Springer, New York,
  2002, doi:10.1007/978-1-4613-0039-7.
* J. Pach and P. K. Agarwal, *Combinatorial Geometry*, John Wiley & Sons, 1995,
  doi:10.1002/9781118033203.
* B. Aronov, P. Erdős, W. Goddard, D. J. Kleitman, M. Klugerman, J. Pach, and L. J. Schulman,
  *Crossing families*, Combinatorica (1994), doi:10.1007/bf01215345.
* E. Ackerman, *On the Maximum Number of Edges in Topological Graphs with no Four Pairwise
  Crossing Edges*, Discrete & Computational Geometry (2009), doi:10.1007/s00454-009-9143-9.
* J. Pach and E. Sterling, *Conway's Conjecture for Monotone Thrackles*, The American Mathematical
  Monthly (2011), doi:10.4169/amer.math.monthly.118.06.544.
* Oswin Aichholzer, Johannes Obenaus, Joachim Orthaber, Rosna Paul, Patrick Schnider, et al.,
  *Edge Partitions of Complete Geometric Graphs (Part 2)*, arXiv:2112.08456 (2021) (source
  licensed under CC BY 4.0).

## Tags

unordered pair, Sym2, linear order, nested pairs, interleaved pairs, separated pairs, trichotomy
-/

public section

namespace PaperLib.Sym2

section OrderedPairs

variable {α : Type*} [LinearOrder α]

/-- Reconstruct an unordered pair in a linear order from its infimum and supremum. -/
@[simp]
theorem mk_inf_sup (e : Sym2 α) : s(e.inf, e.sup) = e :=
  _root_.Sym2.sortEquiv.left_inv e

private theorem mem_iff_eq_inf_or_eq_sup {e : Sym2 α} {x : α} :
    x ∈ e ↔ x = e.inf ∨ x = e.sup := by
  conv_lhs => rw [← mk_inf_sup e]
  exact _root_.Sym2.mem_iff

private theorem isDiag_iff_inf_eq_sup {e : Sym2 α} : e.IsDiag ↔ e.inf = e.sup := by
  conv_lhs => rw [← mk_inf_sup e]
  exact _root_.Sym2.mk_isDiag_iff

private theorem not_isDiag_iff_inf_lt_sup {e : Sym2 α} : ¬ e.IsDiag ↔ e.inf < e.sup := by
  rw [isDiag_iff_inf_eq_sup]
  exact (_root_.Sym2.inf_le_sup e).lt_iff_ne.symm

private theorem inf_map_of_monotone {β : Type*} [LinearOrder β] {φ : α → β} (hφ : Monotone φ)
    (e : Sym2 α) : (e.map φ).inf = φ e.inf := by
  induction e using _root_.Sym2.ind with
  | _ a b =>
    rcases le_total a b with hab | hba
    · simp [inf_of_le_left hab, inf_of_le_left (hφ hab)]
    · simp [inf_of_le_right hba, inf_of_le_right (hφ hba)]

private theorem sup_map_of_monotone {β : Type*} [LinearOrder β] {φ : α → β} (hφ : Monotone φ)
    (e : Sym2 α) : (e.map φ).sup = φ e.sup := by
  induction e using _root_.Sym2.ind with
  | _ a b =>
    rcases le_total a b with hab | hba
    · simp [sup_of_le_right hab, sup_of_le_right (hφ hab)]
    · simp [sup_of_le_left hba, sup_of_le_left (hφ hba)]

/-- Two unordered pairs in a linear order are strictly nested when the endpoints of one lie
strictly between the endpoints of the other. -/
@[expose]
def IsNested (e f : Sym2 α) : Prop :=
  (e.inf < f.inf ∧ f.inf < f.sup ∧ f.sup < e.sup) ∨
    (f.inf < e.inf ∧ e.inf < e.sup ∧ e.sup < f.sup)

/-- Definitional equality for `PaperLib.Sym2.IsNested`. -/
theorem isNested_def (e f : Sym2 α) :
    IsNested e f =
      ((e.inf < f.inf ∧ f.inf < f.sup ∧ f.sup < e.sup) ∨
        (f.inf < e.inf ∧ e.inf < e.sup ∧ e.sup < f.sup)) :=
  rfl

/-- Unfolding equivalence for `PaperLib.Sym2.IsNested`. -/
@[grind =]
theorem isNested_iff {e f : Sym2 α} :
    IsNested e f ↔
      (e.inf < f.inf ∧ f.inf < f.sup ∧ f.sup < e.sup) ∨
        (f.inf < e.inf ∧ e.inf < e.sup ∧ e.sup < f.sup) :=
  Iff.rfl

/-- Decidability of `PaperLib.Sym2.IsNested` in a linear order. -/
instance instDecidableRelIsNested : DecidableRel (@IsNested α _) :=
  fun e f ↦ inferInstanceAs <| Decidable ((e.inf < f.inf ∧ f.inf < f.sup ∧ f.sup < e.sup) ∨ _)

/-- `PaperLib.Sym2.IsNested` is symmetric. -/
@[symm]
theorem IsNested.symm {e f : Sym2 α} (h : IsNested e f) : IsNested f e :=
  Or.symm h

/-- Symmetry equivalence for `PaperLib.Sym2.IsNested`. -/
theorem isNested_comm {e f : Sym2 α} : IsNested e f ↔ IsNested f e :=
  or_comm

/-- No unordered pair is strictly nested with itself. -/
@[simp]
theorem not_isNested_self (e : Sym2 α) : ¬ IsNested e e := by
  rintro (⟨h, _, _⟩ | ⟨h, _, _⟩) <;> exact lt_irrefl _ h

/-- Nested unordered pairs are distinct. -/
theorem IsNested.ne {e f : Sym2 α} (h : IsNested e f) : e ≠ f := by
  rintro rfl
  exact not_isNested_self e h

/-- The left pair in `PaperLib.Sym2.IsNested` has strictly ordered endpoints. -/
theorem IsNested.inf_lt_sup_left {e f : Sym2 α} (h : IsNested e f) : e.inf < e.sup := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨_, h2, _⟩
  · exact h1.trans (h2.trans h3)
  · exact h2

/-- The right pair in `PaperLib.Sym2.IsNested` has strictly ordered endpoints. -/
theorem IsNested.inf_lt_sup_right {e f : Sym2 α} (h : IsNested e f) : f.inf < f.sup :=
  h.symm.inf_lt_sup_left

/-- The left pair in `PaperLib.Sym2.IsNested` is non-diagonal. -/
theorem IsNested.not_isDiag_left {e f : Sym2 α} (h : IsNested e f) : ¬ e.IsDiag :=
  not_isDiag_iff_inf_lt_sup.mpr h.inf_lt_sup_left

/-- The right pair in `PaperLib.Sym2.IsNested` is non-diagonal. -/
theorem IsNested.not_isDiag_right {e f : Sym2 α} (h : IsNested e f) : ¬ f.IsDiag :=
  h.symm.not_isDiag_left

/-- Nested unordered pairs share no common element. -/
theorem IsNested.disjoint {e f : Sym2 α} (h : IsNested e f) : ∀ x : α, ¬ (x ∈ e ∧ x ∈ f) := by
  intro x ⟨hxe, hxf⟩
  rw [mem_iff_eq_inf_or_eq_sup] at hxe hxf
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rcases hxe with rfl | rfl <;> rcases hxf with hx | hx
    exacts [h1.ne hx, (h1.trans h2).ne hx, (h2.trans h3).ne' hx, h3.ne' hx]
  · rcases hxe with rfl | rfl <;> rcases hxf with hx | hx
    exacts [h1.ne' hx, (h2.trans h3).ne hx, (h1.trans h2).ne' hx, h3.ne hx]

/-- Characterization of `PaperLib.Sym2.IsNested` on pairs presented with strictly increasing
endpoints. -/
theorem isNested_mk_iff_of_lt {a b c d : α} (hab : a < b) (hcd : c < d) :
    IsNested s(a, b) s(c, d) ↔ (a < c ∧ d < b) ∨ (c < a ∧ b < d) := by
  simp [isNested_iff, inf_of_le_left hab.le, sup_of_le_right hab.le,
    inf_of_le_left hcd.le, sup_of_le_right hcd.le, hab, hcd]

/-- Existential normal form for `PaperLib.Sym2.IsNested`. -/
theorem isNested_iff_exists {e f : Sym2 α} :
    IsNested e f ↔
      ∃ a b c d : α, a < c ∧ c < d ∧ d < b ∧
        ((e = s(a, b) ∧ f = s(c, d)) ∨ (e = s(c, d) ∧ f = s(a, b))) := by
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨e.inf, e.sup, f.inf, f.sup, h1, h2, h3,
        .inl ⟨(mk_inf_sup e).symm, (mk_inf_sup f).symm⟩⟩
    · exact ⟨f.inf, f.sup, e.inf, e.sup, h1, h2, h3,
        .inr ⟨(mk_inf_sup e).symm, (mk_inf_sup f).symm⟩⟩
  · rintro ⟨a, b, c, d, h1, h2, h3, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact (isNested_mk_iff_of_lt (h1.trans (h2.trans h3)) h2).mpr (.inl ⟨h1, h3⟩)
    · exact (isNested_mk_iff_of_lt h2 (h1.trans (h2.trans h3))).mpr (.inr ⟨h1, h3⟩)

/-- `PaperLib.Sym2.IsNested` is invariant under reversing the linear order. -/
@[simp]
theorem isNested_orderDual_iff (e f : Sym2 α) : @IsNested αᵒᵈ _ e f ↔ IsNested e f := by
  induction e using _root_.Sym2.ind with | _ a b => ?_
  induction f using _root_.Sym2.ind with | _ c d => ?_
  change ((s(c, d).sup < s(a, b).sup ∧ s(c, d).inf < s(c, d).sup ∧ s(a, b).inf < s(c, d).inf) ∨
    (s(a, b).sup < s(c, d).sup ∧ s(a, b).inf < s(a, b).sup ∧ s(c, d).inf < s(a, b).inf)) ↔
    IsNested s(a, b) s(c, d)
  rw [isNested_iff]
  tauto

/-- Strict monotone maps preserve and reflect `PaperLib.Sym2.IsNested`. -/
theorem IsNested.map_iff_of_strictMono {β : Type*} [LinearOrder β] {φ : α → β}
    (hφ : StrictMono φ) {e f : Sym2 α} :
    IsNested (e.map φ) (f.map φ) ↔ IsNested e f := by
  simp only [isNested_iff, inf_map_of_monotone hφ.monotone, sup_map_of_monotone hφ.monotone,
    hφ.lt_iff_lt]

/-- Two unordered pairs in a linear order are strictly interleaved when their endpoints alternate
strictly along the linear order. -/
@[expose]
def IsInterleaved (e f : Sym2 α) : Prop :=
  (e.inf < f.inf ∧ f.inf < e.sup ∧ e.sup < f.sup) ∨
    (f.inf < e.inf ∧ e.inf < f.sup ∧ f.sup < e.sup)

/-- Definitional equality for `PaperLib.Sym2.IsInterleaved`. -/
theorem isInterleaved_def (e f : Sym2 α) :
    IsInterleaved e f =
      ((e.inf < f.inf ∧ f.inf < e.sup ∧ e.sup < f.sup) ∨
        (f.inf < e.inf ∧ e.inf < f.sup ∧ f.sup < e.sup)) :=
  rfl

/-- Unfolding equivalence for `PaperLib.Sym2.IsInterleaved`. -/
@[grind =]
theorem isInterleaved_iff {e f : Sym2 α} :
    IsInterleaved e f ↔
      (e.inf < f.inf ∧ f.inf < e.sup ∧ e.sup < f.sup) ∨
        (f.inf < e.inf ∧ e.inf < f.sup ∧ f.sup < e.sup) :=
  Iff.rfl

/-- Decidability of `PaperLib.Sym2.IsInterleaved` in a linear order. -/
instance instDecidableRelIsInterleaved : DecidableRel (@IsInterleaved α _) :=
  fun e f ↦ inferInstanceAs <| Decidable ((e.inf < f.inf ∧ f.inf < e.sup ∧ e.sup < f.sup) ∨ _)

/-- `PaperLib.Sym2.IsInterleaved` is symmetric. -/
@[symm]
theorem IsInterleaved.symm {e f : Sym2 α} (h : IsInterleaved e f) : IsInterleaved f e :=
  Or.symm h

/-- Symmetry equivalence for `PaperLib.Sym2.IsInterleaved`. -/
theorem isInterleaved_comm {e f : Sym2 α} : IsInterleaved e f ↔ IsInterleaved f e :=
  or_comm

/-- No unordered pair is strictly interleaved with itself. -/
@[simp]
theorem not_isInterleaved_self (e : Sym2 α) : ¬ IsInterleaved e e := by
  rintro (⟨h, _, _⟩ | ⟨h, _, _⟩) <;> exact lt_irrefl _ h

/-- Interleaved unordered pairs are distinct. -/
theorem IsInterleaved.ne {e f : Sym2 α} (h : IsInterleaved e f) : e ≠ f := by
  rintro rfl
  exact not_isInterleaved_self e h

/-- The left pair in `PaperLib.Sym2.IsInterleaved` has strictly ordered endpoints. -/
theorem IsInterleaved.inf_lt_sup_left {e f : Sym2 α} (h : IsInterleaved e f) : e.inf < e.sup := by
  rcases h with ⟨h1, h2, _⟩ | ⟨_, h2, h3⟩
  · exact h1.trans h2
  · exact h2.trans h3

/-- The right pair in `PaperLib.Sym2.IsInterleaved` has strictly ordered endpoints. -/
theorem IsInterleaved.inf_lt_sup_right {e f : Sym2 α} (h : IsInterleaved e f) : f.inf < f.sup :=
  h.symm.inf_lt_sup_left

/-- The left pair in `PaperLib.Sym2.IsInterleaved` is non-diagonal. -/
theorem IsInterleaved.not_isDiag_left {e f : Sym2 α} (h : IsInterleaved e f) : ¬ e.IsDiag :=
  not_isDiag_iff_inf_lt_sup.mpr h.inf_lt_sup_left

/-- The right pair in `PaperLib.Sym2.IsInterleaved` is non-diagonal. -/
theorem IsInterleaved.not_isDiag_right {e f : Sym2 α} (h : IsInterleaved e f) : ¬ f.IsDiag :=
  h.symm.not_isDiag_left

/-- Interleaved unordered pairs share no common element. -/
theorem IsInterleaved.disjoint {e f : Sym2 α} (h : IsInterleaved e f) :
    ∀ x : α, ¬ (x ∈ e ∧ x ∈ f) := by
  intro x ⟨hxe, hxf⟩
  rw [mem_iff_eq_inf_or_eq_sup] at hxe hxf
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rcases hxe with rfl | rfl <;> rcases hxf with hx | hx
    exacts [h1.ne hx, (h1.trans (h2.trans h3)).ne hx, h2.ne' hx, h3.ne hx]
  · rcases hxe with rfl | rfl <;> rcases hxf with hx | hx
    exacts [h1.ne' hx, h2.ne hx, (h1.trans (h2.trans h3)).ne' hx, h3.ne' hx]

/-- Characterization of `PaperLib.Sym2.IsInterleaved` on pairs with strictly increasing
endpoints. -/
theorem isInterleaved_mk_iff_of_lt {a b c d : α} (hab : a < b) (hcd : c < d) :
    IsInterleaved s(a, b) s(c, d) ↔ (a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b) := by
  simp [isInterleaved_iff, inf_of_le_left hab.le, sup_of_le_right hab.le,
    inf_of_le_left hcd.le, sup_of_le_right hcd.le]

/-- Existential normal form for `PaperLib.Sym2.IsInterleaved`. -/
theorem isInterleaved_iff_exists {e f : Sym2 α} :
    IsInterleaved e f ↔
      ∃ a b c d : α, a < c ∧ c < b ∧ b < d ∧
        ((e = s(a, b) ∧ f = s(c, d)) ∨ (e = s(c, d) ∧ f = s(a, b))) := by
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨e.inf, e.sup, f.inf, f.sup, h1, h2, h3,
        .inl ⟨(mk_inf_sup e).symm, (mk_inf_sup f).symm⟩⟩
    · exact ⟨f.inf, f.sup, e.inf, e.sup, h1, h2, h3,
        .inr ⟨(mk_inf_sup e).symm, (mk_inf_sup f).symm⟩⟩
  · rintro ⟨a, b, c, d, h1, h2, h3, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact (isInterleaved_mk_iff_of_lt (h1.trans h2) (h2.trans h3)).mpr (.inl ⟨h1, h2, h3⟩)
    · exact (isInterleaved_mk_iff_of_lt (h2.trans h3) (h1.trans h2)).mpr (.inr ⟨h1, h2, h3⟩)

/-- `PaperLib.Sym2.IsInterleaved` is invariant under reversing the linear order. -/
@[simp]
theorem isInterleaved_orderDual_iff (e f : Sym2 α) :
    @IsInterleaved αᵒᵈ _ e f ↔ IsInterleaved e f := by
  induction e using _root_.Sym2.ind with | _ a b => ?_
  induction f using _root_.Sym2.ind with | _ c d => ?_
  change ((s(c, d).sup < s(a, b).sup ∧ s(a, b).inf < s(c, d).sup ∧ s(c, d).inf < s(a, b).inf) ∨
    (s(a, b).sup < s(c, d).sup ∧ s(c, d).inf < s(a, b).sup ∧ s(a, b).inf < s(c, d).inf)) ↔
    IsInterleaved s(a, b) s(c, d)
  rw [isInterleaved_iff]
  tauto

/-- Strict monotone maps preserve and reflect `PaperLib.Sym2.IsInterleaved`. -/
theorem IsInterleaved.map_iff_of_strictMono {β : Type*} [LinearOrder β] {φ : α → β}
    (hφ : StrictMono φ) {e f : Sym2 α} :
    IsInterleaved (e.map φ) (f.map φ) ↔ IsInterleaved e f := by
  simp only [isInterleaved_iff, inf_map_of_monotone hφ.monotone, sup_map_of_monotone hφ.monotone,
    hφ.lt_iff_lt]

/-- Two unordered pairs in a linear order are strictly separated when both endpoints of one
strictly precede both endpoints of the other, with each pair non-diagonal. -/
@[expose]
def IsSeparatedPairs (e f : Sym2 α) : Prop :=
  (e.inf < e.sup ∧ e.sup < f.inf ∧ f.inf < f.sup) ∨
    (f.inf < f.sup ∧ f.sup < e.inf ∧ e.inf < e.sup)

/-- Definitional equality for `PaperLib.Sym2.IsSeparatedPairs`. -/
theorem isSeparatedPairs_def (e f : Sym2 α) :
    IsSeparatedPairs e f =
      ((e.inf < e.sup ∧ e.sup < f.inf ∧ f.inf < f.sup) ∨
        (f.inf < f.sup ∧ f.sup < e.inf ∧ e.inf < e.sup)) :=
  rfl

/-- Unfolding equivalence for `PaperLib.Sym2.IsSeparatedPairs`. -/
@[grind =]
theorem isSeparatedPairs_iff {e f : Sym2 α} :
    IsSeparatedPairs e f ↔
      (e.inf < e.sup ∧ e.sup < f.inf ∧ f.inf < f.sup) ∨
        (f.inf < f.sup ∧ f.sup < e.inf ∧ e.inf < e.sup) :=
  Iff.rfl

/-- Decidability of `PaperLib.Sym2.IsSeparatedPairs` in a linear order. -/
instance instDecidableRelIsSeparatedPairs : DecidableRel (@IsSeparatedPairs α _) :=
  fun e f ↦ inferInstanceAs <| Decidable ((e.inf < e.sup ∧ e.sup < f.inf ∧ f.inf < f.sup) ∨ _)

/-- `PaperLib.Sym2.IsSeparatedPairs` is symmetric. -/
@[symm]
theorem IsSeparatedPairs.symm {e f : Sym2 α} (h : IsSeparatedPairs e f) : IsSeparatedPairs f e :=
  Or.symm h

/-- Symmetry equivalence for `PaperLib.Sym2.IsSeparatedPairs`. -/
theorem isSeparatedPairs_comm {e f : Sym2 α} : IsSeparatedPairs e f ↔ IsSeparatedPairs f e :=
  or_comm

/-- No unordered pair is strictly separated from itself. -/
@[simp]
theorem not_isSeparatedPairs_self (e : Sym2 α) : ¬ IsSeparatedPairs e e := by
  rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact lt_irrefl _ (h1.trans h2)

/-- Separated unordered pairs are distinct. -/
theorem IsSeparatedPairs.ne {e f : Sym2 α} (h : IsSeparatedPairs e f) : e ≠ f := by
  rintro rfl
  exact not_isSeparatedPairs_self e h

/-- The left pair in `PaperLib.Sym2.IsSeparatedPairs` has strictly ordered endpoints. -/
theorem IsSeparatedPairs.inf_lt_sup_left {e f : Sym2 α} (h : IsSeparatedPairs e f) :
    e.inf < e.sup := by
  rcases h with ⟨h1, _, _⟩ | ⟨_, _, h3⟩
  exacts [h1, h3]

/-- The right pair in `PaperLib.Sym2.IsSeparatedPairs` has strictly ordered endpoints. -/
theorem IsSeparatedPairs.inf_lt_sup_right {e f : Sym2 α} (h : IsSeparatedPairs e f) :
    f.inf < f.sup :=
  h.symm.inf_lt_sup_left

/-- The left pair in `PaperLib.Sym2.IsSeparatedPairs` is non-diagonal. -/
theorem IsSeparatedPairs.not_isDiag_left {e f : Sym2 α} (h : IsSeparatedPairs e f) : ¬ e.IsDiag :=
  not_isDiag_iff_inf_lt_sup.mpr h.inf_lt_sup_left

/-- The right pair in `PaperLib.Sym2.IsSeparatedPairs` is non-diagonal. -/
theorem IsSeparatedPairs.not_isDiag_right {e f : Sym2 α} (h : IsSeparatedPairs e f) : ¬ f.IsDiag :=
  h.symm.not_isDiag_left

/-- Separated unordered pairs share no common element. -/
theorem IsSeparatedPairs.disjoint {e f : Sym2 α} (h : IsSeparatedPairs e f) :
    ∀ x : α, ¬ (x ∈ e ∧ x ∈ f) := by
  intro x ⟨hxe, hxf⟩
  rw [mem_iff_eq_inf_or_eq_sup] at hxe hxf
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rcases hxe with rfl | rfl <;> rcases hxf with hx | hx
    exacts [(h1.trans h2).ne hx, (h1.trans (h2.trans h3)).ne hx, h2.ne hx, (h2.trans h3).ne hx]
  · rcases hxe with rfl | rfl <;> rcases hxf with hx | hx
    exacts [(h1.trans h2).ne' hx, h2.ne' hx, (h1.trans (h2.trans h3)).ne' hx,
      (h2.trans h3).ne' hx]

/-- Characterization of `PaperLib.Sym2.IsSeparatedPairs` on pairs with strictly increasing
endpoints. -/
theorem isSeparatedPairs_mk_iff_of_lt {a b c d : α} (hab : a < b) (hcd : c < d) :
    IsSeparatedPairs s(a, b) s(c, d) ↔ b < c ∨ d < a := by
  simp [isSeparatedPairs_iff, inf_of_le_left hab.le, sup_of_le_right hab.le,
    inf_of_le_left hcd.le, sup_of_le_right hcd.le, hab, hcd]

/-- Existential normal form for `PaperLib.Sym2.IsSeparatedPairs`. -/
theorem isSeparatedPairs_iff_exists {e f : Sym2 α} :
    IsSeparatedPairs e f ↔
      ∃ a b c d : α, a < b ∧ b < c ∧ c < d ∧
        ((e = s(a, b) ∧ f = s(c, d)) ∨ (e = s(c, d) ∧ f = s(a, b))) := by
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨e.inf, e.sup, f.inf, f.sup, h1, h2, h3,
        .inl ⟨(mk_inf_sup e).symm, (mk_inf_sup f).symm⟩⟩
    · exact ⟨f.inf, f.sup, e.inf, e.sup, h1, h2, h3,
        .inr ⟨(mk_inf_sup e).symm, (mk_inf_sup f).symm⟩⟩
  · rintro ⟨a, b, c, d, h1, h2, h3, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact (isSeparatedPairs_mk_iff_of_lt h1 h3).mpr (.inl h2)
    · exact (isSeparatedPairs_mk_iff_of_lt h3 h1).mpr (.inr h2)

/-- `PaperLib.Sym2.IsSeparatedPairs` is invariant under reversing the linear order. -/
@[simp]
theorem isSeparatedPairs_orderDual_iff (e f : Sym2 α) :
    @IsSeparatedPairs αᵒᵈ _ e f ↔ IsSeparatedPairs e f := by
  induction e using _root_.Sym2.ind with | _ a b => ?_
  induction f using _root_.Sym2.ind with | _ c d => ?_
  change ((s(a, b).inf < s(a, b).sup ∧ s(c, d).sup < s(a, b).inf ∧ s(c, d).inf < s(c, d).sup) ∨
    (s(c, d).inf < s(c, d).sup ∧ s(a, b).sup < s(c, d).inf ∧ s(a, b).inf < s(a, b).sup)) ↔
    IsSeparatedPairs s(a, b) s(c, d)
  rw [isSeparatedPairs_iff]
  tauto

/-- Strict monotone maps preserve and reflect `PaperLib.Sym2.IsSeparatedPairs`. -/
theorem IsSeparatedPairs.map_iff_of_strictMono {β : Type*} [LinearOrder β] {φ : α → β}
    (hφ : StrictMono φ) {e f : Sym2 α} :
    IsSeparatedPairs (e.map φ) (f.map φ) ↔ IsSeparatedPairs e f := by
  simp only [isSeparatedPairs_iff, inf_map_of_monotone hφ.monotone,
    sup_map_of_monotone hφ.monotone, hφ.lt_iff_lt]

/-- Nested pairs cannot be interleaved. -/
theorem IsNested.not_isInterleaved {e f : Sym2 α} (h : IsNested e f) : ¬ IsInterleaved e f := by
  rintro (⟨g1, _, g3⟩ | ⟨g1, _, g3⟩) <;> rcases h with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩
  exacts [lt_asymm h3 g3, lt_asymm h1 g1, lt_asymm h1 g1, lt_asymm h3 g3]

/-- Nested pairs cannot be separated. -/
theorem IsNested.not_isSeparatedPairs {e f : Sym2 α} (h : IsNested e f) :
    ¬ IsSeparatedPairs e f := by
  rintro (⟨_, g2, g3⟩ | ⟨_, g2, g3⟩)
  · rcases h with ⟨_, _, h3⟩ | ⟨h1, h2, _⟩
    exacts [lt_asymm (g2.trans g3) h3, lt_asymm g2 (h1.trans h2)]
  · rcases h with ⟨h1, h2, _⟩ | ⟨_, _, h3⟩
    exacts [lt_asymm g2 (h1.trans h2), lt_asymm (g2.trans g3) h3]

/-- Interleaved pairs cannot be separated. -/
theorem IsInterleaved.not_isSeparatedPairs {e f : Sym2 α} (h : IsInterleaved e f) :
    ¬ IsSeparatedPairs e f := by
  rintro (⟨_, g2, g3⟩ | ⟨_, g2, g3⟩)
  · rcases h with ⟨_, h2, _⟩ | ⟨_, _, h3⟩
    exacts [lt_asymm g2 h2, lt_asymm (g2.trans g3) h3]
  · rcases h with ⟨_, _, h3⟩ | ⟨_, h2, _⟩
    exacts [lt_asymm (g2.trans g3) h3, lt_asymm g2 h2]

/-- Any two disjoint non-diagonal unordered pairs in a linear order are strictly nested,
strictly interleaved, or strictly separated. -/
theorem disjoint_pairs_trichotomy {e f : Sym2 α} (he : ¬ e.IsDiag) (hf : ¬ f.IsDiag)
    (hdisj : ∀ x : α, ¬ (x ∈ e ∧ x ∈ f)) :
    IsNested e f ∨ IsInterleaved e f ∨ IsSeparatedPairs e f := by
  have he' : e.inf < e.sup := not_isDiag_iff_inf_lt_sup.mp he
  have hf' : f.inf < f.sup := not_isDiag_iff_inf_lt_sup.mp hf
  have he_inf : e.inf ∈ e := mem_iff_eq_inf_or_eq_sup.mpr (.inl rfl)
  have he_sup : e.sup ∈ e := mem_iff_eq_inf_or_eq_sup.mpr (.inr rfl)
  have hf_inf : f.inf ∈ f := mem_iff_eq_inf_or_eq_sup.mpr (.inl rfl)
  have hf_sup : f.sup ∈ f := mem_iff_eq_inf_or_eq_sup.mpr (.inr rfl)
  have h1ne : e.inf ≠ f.inf := fun h ↦ hdisj e.inf ⟨he_inf, h ▸ hf_inf⟩
  have h2ne : e.inf ≠ f.sup := fun h ↦ hdisj e.inf ⟨he_inf, h ▸ hf_sup⟩
  have h3ne : e.sup ≠ f.inf := fun h ↦ hdisj e.sup ⟨he_sup, h ▸ hf_inf⟩
  have h4ne : e.sup ≠ f.sup := fun h ↦ hdisj e.sup ⟨he_sup, h ▸ hf_sup⟩
  rcases lt_or_gt_of_ne h1ne with h1 | h1
  · rcases lt_or_gt_of_ne h3ne with h3 | h3
    · exact .inr (.inr (.inl ⟨he', h3, hf'⟩))
    · rcases lt_or_gt_of_ne h4ne with h4 | h4
      · exact .inr (.inl (.inl ⟨h1, h3, h4⟩))
      · exact .inl (.inl ⟨h1, hf', h4⟩)
  · rcases lt_or_gt_of_ne h2ne with h2 | h2
    · rcases lt_or_gt_of_ne h4ne with h4 | h4
      · exact .inl (.inr ⟨h1, he', h4⟩)
      · exact .inr (.inl (.inr ⟨h1, h2, h4⟩))
    · exact .inr (.inr (.inr ⟨hf', h2, he'⟩))

end OrderedPairs

end PaperLib.Sym2
