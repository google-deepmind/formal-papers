/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import PaperLib.Order.LinearOrder.Laver.Embeddability
public import Mathlib.Data.List.Forall2
public import Mathlib.Order.SetNotation
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.ULift
public import Mathlib.Order.Fin.Basic
import Mathlib.Order.Hom.Lex
import Mathlib.Order.Hom.Set

/-!
# Labelled linear orders

For a quasi-order `Q`, a *`Q`-labelled linear order* (a "`Q`-type" in Laver's terminology) is
a linear order together with a labelling of its points by `Q`. They are quasi-ordered by
labelled embeddability: `A ≤ B` iff there is an order embedding `f` of `A` into `B` with
`lab x ≤ lab (f x)` for all `x`. Laver's theorem asserts that this quasi-order is a better
quasi-order on σ-scattered labelled orders whenever `Q` is.

This module sets up the bundled structure `QLO Q` and its constructions: one-point orders,
the empty order, ordered sums `Σ_{i ∈ I} A i`, binary and finite sums, reversal, restriction
and relabelling, together with the bookkeeping isomorphisms used in Laver's proof
(associativity, block decompositions, splitting, dropping empty summands, collecting finite
sums). `QLO.LIso` (labelled isomorphism) and `QLO.LEquiv` (mutual embeddability) are
propositions.

## Main declarations

- `PaperLib.Order.Laver.QLO`: `Q`-labelled linear orders.
- `PaperLib.Order.Laver.QLO.LEmb`, `PaperLib.Order.Laver.QLO.LIso`,
  `PaperLib.Order.Laver.QLO.LEquiv`: labelled embeddability, isomorphism, equivalence.
- `PaperLib.Order.Laver.QLO.sum`, `PaperLib.Order.Laver.QLO.add`,
  `PaperLib.Order.Laver.QLO.lsum`, `PaperLib.Order.Laver.QLO.dual`: sums and reversal.
- `PaperLib.Order.Laver.QLO.sum_le_sum`, `PaperLib.Order.Laver.QLO.sum_assoc`,
  `PaperLib.Order.Laver.QLO.dual_sum`, `PaperLib.Order.Laver.QLO.sum_lsum`: the main
  bookkeeping facts.

## References

- R. Laver, *On Fraïssé's order type conjecture*, Ann. of Math. (2) 93 (1971), 89–111,
  DOI: 10.2307/1970754.
-/

public section

universe u v w

namespace PaperLib.Order.Laver



/-- A `Q`-labelled linear order with carrier in `Type u`. -/
structure QLO (Q : Type v) : Type (max (u+1) v) where
  /-- the underlying type -/
  carrier : Type u
  [lo : LinearOrder carrier]
  /-- the labelling -/
  lab : carrier → Q

attribute [instance] QLO.lo

namespace QLO

variable {Q : Type v} {Q' : Type w}

/-- Labelled embedding with respect to a relation `r` between labels. -/
@[expose] def LEmb (r : Q → Q' → Prop) (A : QLO.{u} Q) (B : QLO.{u} Q') : Prop :=
  ∃ f : A.carrier ↪o B.carrier, ∀ x, r (A.lab x) (B.lab (f x))

/-- Labelled isomorphism. -/
@[expose] def LIso (A B : QLO.{u} Q) : Prop :=
  ∃ e : A.carrier ≃o B.carrier, ∀ x, B.lab (e x) = A.lab x

/-- Laver's order on `Q`-types: labelled embeddability. -/
instance instLE [Preorder Q] : LE (QLO.{u} Q) := ⟨LEmb (· ≤ ·)⟩

/-- Laver's quasi-order on `Q`-types: labelled embeddability. -/
instance instPreorder [Preorder Q] : Preorder (QLO.{u} Q) where
  le_refl A := ⟨(OrderIso.refl _).toOrderEmbedding, fun _ ↦ le_rfl⟩
  le_trans A B C := by
    rintro ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨f.trans g, fun x ↦ (hf x).trans (hg (f x))⟩

/-- Unfolding Laver's order on labelled orders. -/
theorem le_def [Preorder Q] {A B : QLO.{u} Q} : A ≤ B ↔ LEmb (· ≤ ·) A B := Iff.rfl

/-- Mutual labelled embeddability (Laver's `≡`). -/
@[expose] def LEquiv [Preorder Q] (A B : QLO.{u} Q) : Prop := A ≤ B ∧ B ≤ A

/-- The one-point order labelled `q`. -/
@[expose] def pt (q : Q) : QLO.{u} Q := ⟨PUnit, fun _ ↦ q⟩

/-- The empty labelled order. -/
@[expose] def empty : QLO.{u} Q := ⟨PEmpty, PEmpty.elim⟩

/-- The ordered sum `Σ_{i ∈ I} A i`. -/
@[expose] def sum (I : Type u) [LinearOrder I] (A : I → QLO.{u} Q) : QLO.{u} Q :=
  ⟨Σₗ i, (A i).carrier, fun x ↦ (A (ofLex x).1).lab (ofLex x).2⟩

/-- The binary sum `A + B`. -/
@[expose] def add (A B : QLO.{u} Q) : QLO.{u} Q :=
  ⟨A.carrier ⊕ₗ B.carrier, fun x ↦ Sum.elim A.lab B.lab (ofLex x)⟩

/-- Finite sums `A₀ + ⋯ + A_{n-1}`. -/
@[expose] def lsum : List (QLO.{u} Q) → QLO.{u} Q
  | [] => empty
  | A :: l => add A (lsum l)

/-- The reverse order `A*`. -/
@[expose] def dual (A : QLO.{u} Q) : QLO.{u} Q := ⟨A.carrierᵒᵈ, fun x ↦ A.lab (OrderDual.ofDual x)⟩

/-- Restriction to a subset. -/
@[expose] def restrict (A : QLO.{u} Q) (K : Set A.carrier) : QLO.{u} Q := ⟨K, fun x ↦ A.lab x⟩

/-- Relabelling along `g : Q → Q'`. -/
@[expose] def relabel (A : QLO.{u} Q) (g : Q → Q') : QLO.{u} Q' := ⟨A.carrier, g ∘ A.lab⟩

/-- A labelled order from an unbundled linear order. -/
@[expose] def ofLO (L : Type u) [LinearOrder L] (ℓ : L → Q) : QLO.{u} Q := ⟨L, ℓ⟩

/-! ## `LIso` and `LEquiv` -/

section Basic

variable {A B C : QLO.{u} Q}

/-- Labelled isomorphism is reflexive. -/
theorem LIso.refl (A : QLO.{u} Q) : LIso A A := ⟨OrderIso.refl _, fun _ ↦ rfl⟩

/-- Labelled isomorphism is symmetric. -/
theorem LIso.symm (h : LIso A B) : LIso B A := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun x ↦ by rw [← he (e.symm x)]; simp⟩

/-- Labelled isomorphism is transitive. -/
theorem LIso.trans (h₁ : LIso A B) (h₂ : LIso B C) : LIso A C := by
  obtain ⟨e, he⟩ := h₁
  obtain ⟨e', he'⟩ := h₂
  exact ⟨e.trans e', fun x ↦ by simp [he', he]⟩

/-- Labelled isomorphic orders embed into each other. -/
theorem LIso.le [Preorder Q] (h : LIso A B) : A ≤ B := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.toOrderEmbedding, fun x ↦ (he x).ge⟩

/-- Labelled isomorphic orders are equivalent. -/
theorem LIso.lequiv [Preorder Q] (h : LIso A B) : LEquiv A B := ⟨h.le, h.symm.le⟩

/-- Labelled equivalence is reflexive. -/
theorem LEquiv.refl [Preorder Q] (A : QLO.{u} Q) : LEquiv A A := ⟨le_rfl, le_rfl⟩

/-- Labelled equivalence is symmetric. -/
theorem LEquiv.symm [Preorder Q] (h : LEquiv A B) : LEquiv B A := ⟨h.2, h.1⟩

/-- Labelled equivalence is transitive. -/
theorem LEquiv.trans [Preorder Q] (h₁ : LEquiv A B) (h₂ : LEquiv B C) : LEquiv A C :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

end Basic

/-! ## Sums -/

section Sums

variable {I J : Type u} [LinearOrder I] [LinearOrder J]

/-! ### Auxiliary constructions -/

/-- A strictly monotone surjection preserving labels gives a labelled isomorphism. -/
theorem liso_of_strictMono {A B : QLO.{u} Q} (f : A.carrier → B.carrier) (hf : StrictMono f)
    (hs : Function.Surjective f) (hl : ∀ x, B.lab (f x) = A.lab x) : LIso A B :=
  ⟨StrictMono.orderIsoOfSurjective f hf hs, hl⟩

/-- A strictly monotone map increasing labels gives a labelled embedding. -/
theorem le_of_strictMono [Preorder Q] {A B : QLO.{u} Q} (f : A.carrier → B.carrier)
    (hf : StrictMono f) (hl : ∀ x, A.lab x ≤ B.lab (f x)) : A ≤ B :=
  ⟨OrderEmbedding.ofStrictMono f hf, hl⟩

/-- Binary sums are monotone in both summands. -/
theorem add_le_add_aux [Preorder Q] {A A' B B' : QLO.{u} Q} (hA : A ≤ A') (hB : B ≤ B') :
    add A B ≤ add A' B' := by
  obtain ⟨f, hf⟩ := hA
  obtain ⟨g, hg⟩ := hB
  refine ⟨sumLexMapEmb f g, ?_⟩
  rintro (a | b)
  · exact hf a
  · exact hg b

/-- Binary sums respect labelled isomorphism in both summands. -/
theorem liso_add_aux {A A' B B' : QLO.{u} Q} (hA : LIso A A') (hB : LIso B B') :
    LIso (QLO.add A B) (QLO.add A' B') := by
  obtain ⟨f, hf⟩ := hA
  obtain ⟨g, hg⟩ := hB
  refine ⟨OrderIso.sumLexCongr f g, ?_⟩
  rintro (a | b)
  · exact hf a
  · exact hg b

/-- The empty labelled order embeds into every labelled order. -/
theorem empty_le_any [Preorder Q] (A : QLO.{u} Q) : (empty : QLO.{u} Q) ≤ A :=
  le_of_strictMono (A := empty) (fun a ↦ PEmpty.elim a) (fun a ↦ PEmpty.elim a)
    (fun a ↦ PEmpty.elim a)

/-- `A + ∅ ≅ A`. -/
theorem add_empty_liso (A : QLO.{u} Q) : LIso (add A empty) A := by
  refine LIso.symm (liso_of_strictMono (B := add A empty) (fun a ↦ toLex (Sum.inl a))
    (fun a b h ↦ Sum.Lex.inl_lt_inl_iff.2 h) ?_ (fun _ ↦ rfl))
  rintro (a | x)
  · exact ⟨a, rfl⟩
  · exact PEmpty.elim x

/-- `∅ + A ≅ A`. -/
theorem empty_add_liso (A : QLO.{u} Q) : LIso (add empty A) A := by
  refine LIso.symm (liso_of_strictMono (B := add empty A) (fun a ↦ toLex (Sum.inr a))
    (fun a b h ↦ Sum.Lex.inr_lt_inr_iff.2 h) ?_ (fun _ ↦ rfl))
  rintro (x | a)
  · exact PEmpty.elim x
  · exact ⟨a, rfl⟩

/-- Associativity of binary sums up to labelled isomorphism. -/
theorem add_assoc_liso (A B C : QLO.{u} Q) : LIso (add (add A B) C) (add A (add B C)) := by
  refine ⟨OrderIso.sumLexAssoc _ _ _, ?_⟩
  rintro ((a | b) | c) <;> rfl

/-- Reversal of a binary sum: `(A + B)* ≅ B* + A*`. -/
theorem dual_add_liso (A B : QLO.{u} Q) : LIso (dual (add A B)) (add (dual B) (dual A)) := by
  refine liso_of_strictMono (B := add (dual B) (dual A))
    (fun x ↦ toLex (Sum.elim
      (fun a ↦ (Sum.inr (OrderDual.toDual a) : (dual B).carrier ⊕ (dual A).carrier))
      (fun b ↦ Sum.inl (OrderDual.toDual b)) (ofLex (OrderDual.ofDual x)))) ?_ ?_ ?_
  · rintro (a | b) (a' | b') h
    · have h' := Sum.Lex.inl_lt_inl_iff.1 h
      exact Sum.Lex.inr_lt_inr_iff.2 h'
    · exact absurd h Sum.Lex.not_inr_lt_inl
    · exact Sum.Lex.inl_lt_inr _ _
    · have h' := Sum.Lex.inr_lt_inr_iff.1 h
      exact Sum.Lex.inl_lt_inl_iff.2 h'
  · rintro (b | a)
    · exact ⟨OrderDual.toDual (toLex (Sum.inr (OrderDual.ofDual b))), rfl⟩
    · exact ⟨OrderDual.toDual (toLex (Sum.inl (OrderDual.ofDual a))), rfl⟩
  · rintro (a | b) <;> rfl

/-- A sum over an empty index order is empty. -/
theorem sum_isEmpty_aux [IsEmpty I] (A : I → QLO.{u} Q) : LIso (sum I A) empty := by
  refine LIso.symm (liso_of_strictMono (A := empty) (B := sum I A) (fun a ↦ PEmpty.elim a)
    (fun a ↦ PEmpty.elim a) ?_ (fun a ↦ PEmpty.elim a))
  intro x
  exact isEmptyElim (ofLex x).1

/-- Ordered sums respect blockwise labelled isomorphism. -/
theorem sum_congr_liso_aux {A B : I → QLO.{u} Q} (h : ∀ i, LIso (A i) (B i)) :
    LIso (sum I A) (sum I B) := by
  have h' : ∀ i, ∃ e : (A i).carrier ≃o (B i).carrier, ∀ x, (B i).lab (e x) = (A i).lab x := h
  choose e he using h'
  refine liso_of_strictMono (fun x ↦ toLex ⟨(ofLex x).1, e (ofLex x).1 (ofLex x).2⟩) ?_ ?_
    (fun x ↦ he (ofLex x).1 (ofLex x).2)
  · exact (sigmaLexMapEmb (A := fun i ↦ (A i).carrier) (B := fun i ↦ (B i).carrier)
      (OrderIso.refl I).toOrderEmbedding (fun i ↦ (e i).toOrderEmbedding)).strictMono
  · rintro ⟨i, b⟩
    exact ⟨toLex ⟨i, (e i).symm b⟩,
      congrArg (fun y ↦ (toLex (Sigma.mk i y) : Σₗ i, (B i).carrier)) ((e i).apply_symm_apply b)⟩

/-- Restricting the index order of a sum to a set containing every nonempty block. -/
theorem sum_restrict_index_aux (A : I → QLO.{u} Q) (K : Set I)
    (hK : ∀ i ∉ K, IsEmpty (A i).carrier) : LIso (sum I A) (sum K (fun i ↦ A i)) := by
  refine LIso.symm (liso_of_strictMono (B := sum I A)
    (fun x ↦ toLex ⟨((ofLex x).1 : I), (ofLex x).2⟩) ?_ ?_ (fun _ ↦ rfl))
  · exact (sigmaLexMapEmb (A := fun i : K ↦ (A i).carrier) (B := fun i ↦ (A i).carrier)
      (OrderEmbedding.subtype (· ∈ K)) (fun i ↦ (OrderIso.refl _).toOrderEmbedding)).strictMono
  · rintro ⟨i, a⟩
    by_cases hi : i ∈ K
    · exact ⟨toLex ⟨⟨i, hi⟩, a⟩, rfl⟩
    · exact ((hK i hi).false a).elim

/-- Finite sums turn list concatenation into binary sums. -/
theorem lsum_append_aux (l l' : List (QLO.{u} Q)) :
    LIso (lsum (l ++ l')) (add (lsum l) (lsum l')) := by
  induction l with
  | nil => exact (empty_add_liso _).symm
  | cons A l ih =>
    exact (liso_add_aux (LIso.refl A) ih).trans (add_assoc_liso _ _ _).symm

/-- Each block embeds into the ordered sum. -/
theorem le_sum [Preorder Q] (A : I → QLO.{u} Q) (i : I) : A i ≤ sum I A :=
  ⟨blockEmb (fun i ↦ (A i).carrier) i, fun _ ↦ le_rfl⟩

/-- An embedding of index orders together with blockwise embeddings yields an embedding of ordered
sums. -/
theorem sum_le_sum [Preorder Q] (f : I ↪o J) (A : I → QLO.{u} Q) (B : J → QLO.{u} Q)
    (h : ∀ i, A i ≤ B (f i)) : sum I A ≤ sum J B := by
  have h' : ∀ i, ∃ g : (A i).carrier ↪o (B (f i)).carrier,
      ∀ x, (A i).lab x ≤ (B (f i)).lab (g x) := h
  choose g hg using h'
  exact ⟨sigmaLexMapEmb f g, fun x ↦ hg (ofLex x).1 (ofLex x).2⟩

/-- Ordered sums respect blockwise labelled equivalence. -/
theorem sum_lequiv [Preorder Q] {A B : I → QLO.{u} Q} (h : ∀ i, LEquiv (A i) (B i)) :
    LEquiv (sum I A) (sum I B) := by
  exact ⟨sum_le_sum (OrderIso.refl I).toOrderEmbedding A B (fun i ↦ (h i).1),
    sum_le_sum (OrderIso.refl I).toOrderEmbedding B A (fun i ↦ (h i).2)⟩

/-- Reindexing an ordered sum along an order isomorphism of index orders. -/
theorem sum_reindex (e : I ≃o J) (A : J → QLO.{u} Q) : LIso (sum I (A ∘ e)) (sum J A) := by
  refine liso_of_strictMono (fun x ↦ toLex ⟨e (ofLex x).1, (ofLex x).2⟩) ?_ ?_ (fun _ ↦ rfl)
  · exact (sigmaLexMapEmb (B := fun j ↦ (A j).carrier) e.toOrderEmbedding
      (fun i ↦ (OrderIso.refl _).toOrderEmbedding)).strictMono
  · rintro ⟨j, b⟩
    obtain ⟨i, rfl⟩ := e.surjective j
    exact ⟨toLex ⟨i, b⟩, rfl⟩

/-- Associativity of ordered sums: a sum over `Σₗ i, J i` is a sum of sums. -/
theorem sum_assoc {J : I → Type u} [∀ i, LinearOrder (J i)] (A : ∀ i, J i → QLO.{u} Q) :
    LIso (sum (Σₗ i, J i) (fun x ↦ A (ofLex x).1 (ofLex x).2))
      (sum I (fun i ↦ sum (J i) (A i))) := by
  refine liso_of_strictMono
    (fun x ↦ toLex ⟨(ofLex (ofLex x).1).1, toLex ⟨(ofLex (ofLex x).1).2, (ofLex x).2⟩⟩)
    ?_ ?_ (fun _ ↦ rfl)
  · rintro ⟨⟨i, j⟩, a⟩ ⟨⟨i', j'⟩, b⟩ (⟨_, _, h⟩ | ⟨_, _, h⟩)
    · rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩
      · exact Sigma.Lex.left _ _ h
      · exact Sigma.Lex.right _ _ (Sigma.Lex.left _ _ h)
    · exact Sigma.Lex.right _ _ (Sigma.Lex.right _ _ h)
  · rintro ⟨i, ⟨j, a⟩⟩
    exact ⟨toLex ⟨toLex ⟨i, j⟩, a⟩, rfl⟩

/-- Every labelled order is the sum of its one-point labelled suborders. -/
theorem liso_sum_pt (A : QLO.{u} Q) : LIso A (sum A.carrier (fun x ↦ pt (A.lab x))) := by
  refine liso_of_strictMono (fun x ↦ toLex ⟨x, PUnit.unit⟩) ?_ ?_ (fun _ ↦ rfl)
  · intro x y h
    exact Sigma.Lex.left _ _ h
  · rintro ⟨x, ⟨⟩⟩
    exact ⟨x, rfl⟩

/-- A union of consecutive blocks is the ordered sum of the blocks. -/
theorem restrict_iUnion_blocks {W : Type u} [LinearOrder W] (A : QLO.{u} Q)
    (P : W → Set A.carrier)
    (hP : ∀ w w', w < w' → ∀ x ∈ P w, ∀ y ∈ P w', x < y) :
    LIso (restrict A (⋃ w, P w)) (sum W (fun w ↦ restrict A (P w))) := by
  refine LIso.symm (liso_of_strictMono (B := restrict A (⋃ w, P w))
    (fun x ↦ ⟨Subtype.val (show ↥(P (ofLex x).1) from (ofLex x).2),
      Set.mem_iUnion.2 ⟨(ofLex x).1, Subtype.property (show ↥(P (ofLex x).1) from (ofLex x).2)⟩⟩)
    ?_ ?_ (fun _ ↦ rfl))
  · rintro ⟨w, x⟩ ⟨w', y⟩ (⟨_, _, h⟩ | ⟨_, _, h⟩)
    · exact hP _ _ h _ x.property _ y.property
    · exact h
  · rintro ⟨x, hx⟩
    obtain ⟨w, hw⟩ := Set.mem_iUnion.1 hx
    exact ⟨toLex ⟨w, ⟨x, hw⟩⟩, rfl⟩

/-- A union of two consecutive sets is the binary sum of the restrictions. -/
theorem restrict_union {A : QLO.{u} Q} {K₁ K₂ : Set A.carrier}
    (hK : ∀ x ∈ K₁, ∀ y ∈ K₂, x < y) :
    LIso (restrict A (K₁ ∪ K₂)) (add (restrict A K₁) (restrict A K₂)) := by
  refine LIso.symm (liso_of_strictMono (B := restrict A (K₁ ∪ K₂))
    (fun x ↦ Sum.elim (fun a : K₁ ↦ (⟨a.val, Or.inl a.property⟩ : (K₁ ∪ K₂ : Set A.carrier)))
      (fun a : K₂ ↦ ⟨a.val, Or.inr a.property⟩) (ofLex x)) ?_ ?_ ?_)
  · rintro (a | a) (b | b) h
    · have h' := Sum.Lex.inl_lt_inl_iff.1 h
      exact h'
    · exact hK _ a.property _ b.property
    · exact absurd h Sum.Lex.not_inr_lt_inl
    · have h' := Sum.Lex.inr_lt_inr_iff.1 h
      exact h'
  · rintro ⟨x, hx | hx⟩
    · exact ⟨toLex (Sum.inl ⟨x, hx⟩), rfl⟩
    · exact ⟨toLex (Sum.inr ⟨x, hx⟩), rfl⟩
  · rintro (a | a) <;> rfl

/-- Finite sums are monotone along the subsequence domination order on lists. -/
theorem lsum_le_lsum [Preorder Q] {l l' : List (QLO.{u} Q)}
    (h : List.SublistForall₂ (· ≤ ·) l l') : lsum l ≤ lsum l' := by
  induction h with
  | nil => exact empty_le_any _
  | cons h _ ih => exact add_le_add_aux h ih
  | cons_right _ ih =>
    exact ih.trans ⟨inrEmb _ _, fun _ ↦ le_rfl⟩

/-- Finite sums turn list concatenation into binary sums. -/
theorem lsum_append (l l' : List (QLO.{u} Q)) :
    LIso (lsum (l ++ l')) (add (lsum l) (lsum l')) := by
  exact lsum_append_aux l l'

/-- Finite sums respect termwise labelled equivalence. -/
theorem lsum_lequiv [Preorder Q] {l l' : List (QLO.{u} Q)} (h : List.Forall₂ LEquiv l l') :
    LEquiv (lsum l) (lsum l') := by
  induction h with
  | nil => exact LEquiv.refl _
  | cons h _ ih => exact ⟨add_le_add_aux h.1 ih.1, add_le_add_aux h.2 ih.2⟩

/-- A finite sum is the ordered sum indexed by `Fin l.length`. -/
theorem sum_ulift_fin_liso (l : List (QLO.{u} Q)) :
    LIso (sum (ULift (Fin l.length)) (fun i ↦ l.get i.down)) (lsum l) := by
  induction l with
  | nil =>
    refine LIso.symm (liso_of_strictMono (A := empty) (fun a ↦ PEmpty.elim a)
      (fun a ↦ PEmpty.elim a) ?_ (fun a ↦ PEmpty.elim a))
    intro x
    exact (ofLex x).1.down.elim0
  | cons A l ih =>
    refine LIso.trans ?_ (liso_add_aux (LIso.refl A) ih)
    refine LIso.symm (liso_of_strictMono
      (B := sum (ULift (Fin (A :: l).length)) (fun i ↦ (A :: l).get i.down))
      (fun x ↦ Sum.elim (fun a ↦ toLex ⟨ULift.up (0 : Fin (l.length + 1)), a⟩)
        (fun y ↦ toLex ⟨ULift.up (ofLex y).1.down.succ, (ofLex y).2⟩) (ofLex x)) ?_ ?_ ?_)
    · rintro (a | ⟨⟨i⟩, a⟩) (b | ⟨⟨j⟩, b⟩) h
      · have h' := Sum.Lex.inl_lt_inl_iff.1 h
        exact Sigma.Lex.right _ _ h'
      · exact Sigma.Lex.left _ _ (show (0 : Fin (l.length + 1)) < j.succ from Fin.succ_pos _)
      · exact absurd h Sum.Lex.not_inr_lt_inl
      · have h' := Sum.Lex.inr_lt_inr_iff.1 h
        rcases h' with ⟨_, _, h2⟩ | ⟨_, _, h2⟩
        · exact Sigma.Lex.left _ _ (show i.succ < j.succ from Fin.succ_lt_succ_iff.2 h2)
        · exact Sigma.Lex.right _ _ h2
    · rintro ⟨⟨⟨_ | k, hk⟩⟩, a⟩
      · exact ⟨toLex (Sum.inl a), rfl⟩
      · exact ⟨toLex (Sum.inr (toLex ⟨ULift.up ⟨k, Nat.lt_of_succ_lt_succ hk⟩, a⟩)), rfl⟩
    · rintro (a | b) <;> rfl

/-- Reversal of an ordered sum is the reversed sum of the reversed blocks. -/
theorem dual_sum (A : I → QLO.{u} Q) :
    LIso (dual (sum I A)) (sum Iᵒᵈ (fun i ↦ dual (A (OrderDual.ofDual i)))) := by
  refine liso_of_strictMono (B := sum Iᵒᵈ (fun i ↦ dual (A (OrderDual.ofDual i))))
    (fun x ↦ toLex ⟨OrderDual.toDual (ofLex (OrderDual.ofDual x)).1,
      OrderDual.toDual (ofLex (OrderDual.ofDual x)).2⟩) ?_ ?_ (fun _ ↦ rfl)
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    rcases h with ⟨_, _, h2⟩ | ⟨_, _, h2⟩
    · exact Sigma.Lex.left _ _ h2
    · exact Sigma.Lex.right _ _ h2
  · rintro ⟨i, a⟩
    exact ⟨OrderDual.toDual (toLex ⟨OrderDual.ofDual i, OrderDual.ofDual a⟩), rfl⟩

/-- Reversal preserves and reflects labelled embeddability. -/
theorem dual_le_dual_iff [Preorder Q] {A B : QLO.{u} Q} : dual A ≤ dual B ↔ A ≤ B := by
  constructor
  · rintro ⟨f, hf⟩
    exact le_of_strictMono (fun x ↦ OrderDual.ofDual (f (OrderDual.toDual x)))
      (fun x y h ↦ f.strictMono (show OrderDual.toDual y < OrderDual.toDual x from h))
      (fun x ↦ hf (OrderDual.toDual x))
  · rintro ⟨f, hf⟩
    exact le_of_strictMono (A := dual A) (B := dual B)
      (fun x ↦ OrderDual.toDual (f (OrderDual.ofDual x)))
      (fun x y h ↦ f.strictMono h) (fun x ↦ hf (OrderDual.ofDual x))

/-- Reversal of a finite sum is the finite sum of the reversed terms in reverse order. -/
theorem dual_lsum (l : List (QLO.{u} Q)) : LIso (dual (lsum l)) (lsum (l.reverse.map dual)) := by
  induction l with
  | nil =>
    exact liso_of_strictMono (A := dual empty) (B := empty)
      (fun x ↦ PEmpty.elim (OrderDual.ofDual x)) (fun x ↦ PEmpty.elim (OrderDual.ofDual x))
      (fun x ↦ PEmpty.elim x) (fun x ↦ PEmpty.elim (OrderDual.ofDual x))
  | cons A l ih =>
    rw [List.reverse_cons, List.map_append]
    refine (dual_add_liso A (lsum l)).trans ?_
    refine LIso.trans ?_ (lsum_append_aux _ _).symm
    exact liso_add_aux ih (add_empty_liso _).symm

/-- Relabelling along an order-reflecting map reflects labelled embeddability. -/
theorem relabel_le_relabel {A B : QLO.{u} Q} {g : Q → Q'} [Preorder Q] [Preorder Q']
    (hg : ∀ a b, g a ≤ g b → a ≤ b) : relabel A g ≤ relabel B g → A ≤ B := by
  rintro ⟨f, hf⟩
  exact ⟨f, fun x ↦ hg _ _ (hf x)⟩

/-- A labelled embedding yields an embedding of the underlying orders. -/
theorem emb_of_le [Preorder Q] (A B : QLO.{u} Q) : A ≤ B → Emb A.carrier B.carrier := by
  rintro ⟨f, -⟩
  exact ⟨f⟩

/-! ### Further API -/

/-- Labelled embeddability is monotone in the label relation. -/
theorem LEmb.mono {r s : Q → Q' → Prop} {A : QLO.{u} Q} {B : QLO.{u} Q'}
    (hrs : ∀ a b, r a b → s a b) : LEmb r A B → LEmb s A B := by
  rintro ⟨f, hf⟩
  exact ⟨f, fun x ↦ hrs _ _ (hf x)⟩

/-- Labelled embeddability after relabelling the source. -/
theorem LEmb.comp_relabel {Q'' : Type*} {r : Q' → Q'' → Prop} {A : QLO.{u} Q} {g : Q → Q'}
    {B : QLO.{u} Q''} : LEmb r (A.relabel g) B ↔ LEmb (fun a b ↦ r (g a) b) A B :=
  Iff.rfl

/-- One-point labelled orders compare as their labels. -/
theorem pt_le_pt_iff [Preorder Q] {a b : Q} : pt.{u} a ≤ pt b ↔ a ≤ b := by
  constructor
  · rintro ⟨f, hf⟩
    exact hf PUnit.unit
  · intro h
    exact ⟨(OrderIso.refl _).toOrderEmbedding, fun _ ↦ h⟩

/-- Restricting to the whole order does nothing. -/
theorem liso_restrict_univ (A : QLO.{u} Q) : LIso (restrict A Set.univ) A := by
  exact ⟨OrderIso.Set.univ, fun _ ↦ rfl⟩

/-- Iterated restriction is restriction to the image. -/
theorem restrict_restrict (A : QLO.{u} Q) (K : Set A.carrier) (K' : Set K) :
    LIso (restrict (restrict A K) K') (restrict A (Subtype.val '' K')) := by
  refine liso_of_strictMono (B := restrict A (Subtype.val '' K'))
    (fun x ↦ ⟨x.val.val, ⟨x.val, x.property, rfl⟩⟩) (fun x y h ↦ h) ?_ (fun _ ↦ rfl)
  rintro ⟨_, ⟨⟨x, hx⟩, hx', rfl⟩⟩
  exact ⟨⟨⟨x, hx⟩, hx'⟩, rfl⟩

/-- A sum over a subsingleton index order is its unique block. -/
theorem sum_subsingleton [Subsingleton I] (i : I) (A : I → QLO.{u} Q) : LIso (sum I A) (A i) := by
  refine LIso.symm (liso_of_strictMono (B := sum I A) (fun a ↦ toLex ⟨i, a⟩)
    (fun a b h ↦ Sigma.Lex.right _ _ h) ?_ (fun _ ↦ rfl))
  rintro ⟨j, b⟩
  obtain rfl := Subsingleton.elim i j
  exact ⟨b, rfl⟩

/-- A sum over an empty index order is empty. -/
theorem sum_isEmpty [IsEmpty I] (A : I → QLO.{u} Q) : LIso (sum I A) empty := by
  exact sum_isEmpty_aux A

/-- Splitting an ordered sum at an index `v` into the parts below and from `v`. -/
theorem sum_split (A : I → QLO.{u} Q) (v : I) :
    LIso (sum I A) (add (sum (Set.Iio v) (fun i ↦ A i)) (sum (Set.Ici v) (fun i ↦ A i))) := by
  refine LIso.symm (liso_of_strictMono (B := sum I A)
    (fun x ↦ Sum.elim (fun y ↦ toLex ⟨((ofLex y).1 : I), (ofLex y).2⟩)
      (fun y ↦ toLex ⟨((ofLex y).1 : I), (ofLex y).2⟩) (ofLex x)) ?_ ?_ ?_)
  · rintro (⟨⟨i, hi⟩, a⟩ | ⟨⟨i, hi⟩, a⟩) (⟨⟨j, hj⟩, b⟩ | ⟨⟨j, hj⟩, b⟩) h
    · have h' := Sum.Lex.inl_lt_inl_iff.1 h
      rcases h' with ⟨_, _, h2⟩ | ⟨_, _, h2⟩
      · exact Sigma.Lex.left _ _ h2
      · exact Sigma.Lex.right _ _ h2
    · exact Sigma.Lex.left _ _ (lt_of_lt_of_le (Set.mem_Iio.1 hi) (Set.mem_Ici.1 hj))
    · exact absurd h Sum.Lex.not_inr_lt_inl
    · have h' := Sum.Lex.inr_lt_inr_iff.1 h
      rcases h' with ⟨_, _, h2⟩ | ⟨_, _, h2⟩
      · exact Sigma.Lex.left _ _ h2
      · exact Sigma.Lex.right _ _ h2
  · rintro ⟨i, a⟩
    rcases lt_or_ge i v with hi | hi
    · exact ⟨toLex (Sum.inl (toLex ⟨⟨i, hi⟩, a⟩)), rfl⟩
    · exact ⟨toLex (Sum.inr (toLex ⟨⟨i, hi⟩, a⟩)), rfl⟩
  · rintro (a | a) <;> rfl

/-- Dropping empty summands from an ordered sum. -/
theorem sum_nonempty (A : I → QLO.{u} Q) :
    LIso (sum I A) (sum {i // Nonempty (A i).carrier} (fun i ↦ A i.val)) := by
  exact sum_restrict_index_aux A {i | Nonempty (A i).carrier} (fun _ hi ↦ not_nonempty_iff.1 hi)

/-- Restricting the index order of a sum to a set containing every nonempty block. -/
theorem sum_restrict_index (A : I → QLO.{u} Q) (K : Set I)
    (hK : ∀ i ∉ K, IsEmpty (A i).carrier) : LIso (sum I A) (sum K (fun i ↦ A i)) := by
  exact sum_restrict_index_aux A K hK

/-- Collecting finite sums: a sum of finite sums is a single sum over a sum of finite index
orders. -/
theorem sum_lsum (l : I → List (QLO.{u} Q)) :
    LIso (sum I (fun i ↦ lsum (l i)))
      (sum (Σₗ i, ULift.{u} (Fin (l i).length))
        (fun x ↦ (l (ofLex x).fst).get (ofLex x).snd.down)) := by
  refine LIso.trans ?_ (sum_assoc (J := fun i ↦ ULift.{u} (Fin (l i).length))
    (fun i j ↦ (l i).get j.down)).symm
  exact sum_congr_liso_aux (fun i ↦ (sum_ulift_fin_liso (l i)).symm)

/-- Binary sums are monotone in both summands. -/
theorem add_le_add [Preorder Q] {A A' B B' : QLO.{u} Q} (hA : A ≤ A') (hB : B ≤ B') :
    add A B ≤ add A' B' := by
  exact add_le_add_aux hA hB

/-- Binary sums respect labelled equivalence in both summands. -/
theorem add_lequiv [Preorder Q] {A A' B B' : QLO.{u} Q} (hA : LEquiv A A') (hB : LEquiv B B') :
    LEquiv (add A B) (add A' B') :=
  ⟨add_le_add hA.1 hB.1, add_le_add hA.2 hB.2⟩

/-- Binary sums respect labelled isomorphism in both summands. -/
theorem LIso.add {A A' B B' : QLO.{u} Q} (hA : LIso A A') (hB : LIso B B') :
    LIso (QLO.add A B) (QLO.add A' B') := by
  exact liso_add_aux hA hB

/-- Ordered sums respect blockwise labelled isomorphism. -/
theorem sum_congr_liso {A B : I → QLO.{u} Q} (h : ∀ i, LIso (A i) (B i)) :
    LIso (sum I A) (sum I B) := by
  exact sum_congr_liso_aux h

end Sums

end QLO

end PaperLib.Order.Laver
