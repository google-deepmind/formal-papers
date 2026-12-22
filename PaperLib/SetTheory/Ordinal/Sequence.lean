/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Transfinite Ordinal-Indexed Sequences

This module develops universe-polymorphic ordinal-indexed sequences `Ordinal.Seq.{u, v} α` over
an arbitrary alphabet `α : Type u` with lengths in `Ordinal.{v}`, together with concatenation,
initial prefixes and suffixes, block flattening of uniform-length sequence families, transfinite
repetition, well-ordering common-prefix splitting, and concrete counterexamples on `Seq ℕ`.

## Main definitions

* `Ordinal.Seq`: structure packaging an ordinal length `len : Ordinal.{v}` and indexing map
  `get : ∀ i : Ordinal.{v}, i < len → α`, with `@[ext]` theorem `Ordinal.Seq.ext` and
  `Inhabited` instance `Ordinal.Seq.instInhabited`.
* `Ordinal.Seq.empty`, `Ordinal.Seq.singleton`, `Ordinal.Seq.ofFn`, `Ordinal.Seq.ofList`,
  `Ordinal.Seq.append`, `Ordinal.Seq.cons`: core constructors, concatenation, prepending, and
  finite-list embedding.
* `Ordinal.Seq.take`, `Ordinal.Seq.suffix`: initial-segment truncation and ordinal suffix
  extraction.
* `Ordinal.Seq.flatten`, `Ordinal.Seq.flattenFn`, `Ordinal.Seq.repeat`: uniform-length block
  flattening via ordinal Euclidean division (`ξ / γ`, `ξ % γ`) and transfinite repetition.

## Main results

* `Ordinal.Seq.append_assoc`, `Ordinal.Seq.append_left_cancel`, `Ordinal.Seq.ofList_cons`,
  `Ordinal.Seq.ofList_append`, `Ordinal.Seq.ofList_inj`: monoid structure, left cancellation,
  and injective list-embedding homomorphism.
* `Ordinal.Seq.take_append_suffix`, `Ordinal.Seq.suffix_add`, `Ordinal.Seq.suffix_append_left`,
  `Ordinal.Seq.suffix_append_right`, `Ordinal.Seq.suffix_cons`: prefix–suffix reconstruction and
  ordinal suffix algebra.
* `Ordinal.Seq.flatten_get_mul_add`, `Ordinal.Seq.cons_flatten`, `Ordinal.Seq.append_flatten`,
  `Ordinal.Seq.repeat_add`, `Ordinal.Seq.repeat_mul`, `Ordinal.Seq.append_repeat_omega0`: block
  flattening laws, repetition algebra, and the $\omega$-absorption identity.
* `Ordinal.Seq.exists_common_prefix_split`: well-ordering longest common-prefix decomposition for
  any two distinct ordinal-indexed sequences.
* `Ordinal.Seq.not_append_right_cancel_nat`, `Ordinal.Seq.append_not_comm_nat`,
  `Ordinal.Seq.suffix_append_left_not_of_gt_nat`, `Ordinal.Seq.suffix_cons_add_one_ne_nat`:
  counterexamples for right cancellation, commutativity, and suffix side conditions on `Seq ℕ`.

## References

* T. Jech, *Set Theory*, 3rd millennium ed., Springer-Verlag, Berlin, 2003, Chapter 2 (Ordinal
  Numbers), `ISBN 978-3-540-44085-7`, `doi:10.1007/3-540-44761-x`.
* W. Sierpiński, *Cardinal and Ordinal Numbers*, Państwowe Wydawnictwo Naukowe, Warsaw, 1958.
* K. Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland, Amsterdam, 1980,
  `ISBN 978-0-444-85401-8`.
* Stefan Hetzl, Jannik Vierling, *Quantifier-free induction for lists*, arXiv:2305.08682 (2023)
  (source licensed under CC BY 4.0).

## Tags

set theory, ordinals, ordinal-indexed sequences, concatenation, block flattening, common prefix
-/

public section

namespace Ordinal

universe u v

/-- A transfinite ordinal-indexed sequence over an alphabet `α : Type u`, consisting of an ordinal
length `len : Ordinal.{v}` and an entry map `get` defined on indices strictly below `len`. -/
structure Seq (α : Type u) : Type (max u (v + 1)) where
  /-- The ordinal length of the sequence. -/
  len : Ordinal.{v}
  /-- The entry of the sequence at ordinal index `i < len`. -/
  get : ∀ i : Ordinal.{v}, i < len → α

namespace Seq

section Core

/-- Extensionality for `Ordinal.Seq`: two sequences are equal iff they have the same length and
equal entries at all valid ordinal indices. -/
@[ext]
theorem ext {α : Type u} {a b : Seq.{u, v} α} (hlen : a.len = b.len)
    (hget : ∀ (i : Ordinal.{v}) (ha : i < a.len) (hb : i < b.len), a.get i ha = b.get i hb) :
    a = b := by
  rcases a with ⟨la, ga⟩; rcases b with ⟨lb, gb⟩
  simp only at hlen; subst hlen; congr 1; funext i ha; exact hget i ha ha

/-- Equal sequences have equal entries at equal valid indices. -/
theorem get_congr {α : Type u} {a b : Seq.{u, v} α} (h : a = b)
    {i j : Ordinal.{v}} (hij : i = j) (ha : i < a.len) (hb : j < b.len) :
    a.get i ha = b.get j hb := by subst h hij; rfl

/-- The empty ordinal-indexed sequence of length $0$. -/
@[expose]
def empty {α : Type u} : Seq.{u, v} α where
  len := 0
  get := fun _ hi ↦ (not_lt_bot hi).elim

/-- Definitional unfolding of `Ordinal.Seq.empty`. -/
lemma empty_def {α : Type u} :
    (empty : Seq.{u, v} α) = ⟨0, fun _ hi ↦ (not_lt_bot hi).elim⟩ := rfl

/-- The empty sequence has length $0$. -/
@[simp, grind =] theorem len_empty {α : Type u} : (empty : Seq.{u, v} α).len = 0 := rfl

/-- Canonical `Inhabited` instance on `Ordinal.Seq`, given by `Ordinal.Seq.empty`. -/
instance instInhabited {α : Type u} : Inhabited (Seq.{u, v} α) := ⟨empty⟩

/-- The default `Ordinal.Seq` element is `Ordinal.Seq.empty`. -/
@[simp, grind =] theorem default_eq_empty {α : Type u} : (default : Seq.{u, v} α) = empty := rfl

/-- A sequence has length $0$ iff it equals `Ordinal.Seq.empty`. -/
@[simp, grind =]
theorem len_eq_zero_iff {α : Type u} {a : Seq.{u, v} α} : a.len = 0 ↔ a = empty :=
  ⟨fun h ↦ ext h fun _ hi ↦ (not_lt_bot (h ▸ hi)).elim, fun h ↦ h ▸ rfl⟩

/-- A sequence is nonempty iff its length is strictly positive. -/
theorem ne_empty_iff_len_pos {α : Type u} {a : Seq.{u, v} α} : a ≠ empty ↔ 0 < a.len := by
  rw [ne_eq, ← len_eq_zero_iff, pos_iff_ne_zero]

/-- The singleton sequence of length $1$ with sole entry `x : α`. -/
@[expose]
def singleton {α : Type u} (x : α) : Seq.{u, v} α where
  len := 1
  get := fun _ _ ↦ x

/-- Definitional unfolding of `Ordinal.Seq.singleton`. -/
lemma singleton_def {α : Type u} (x : α) : (singleton x : Seq.{u, v} α) = ⟨1, fun _ _ ↦ x⟩ := rfl

/-- Every singleton sequence has length $1$. -/
@[simp, grind =] theorem len_singleton {α : Type u} (x : α) :
    (singleton x : Seq.{u, v} α).len = 1 := rfl

/-- Every valid index access of `singleton x` returns `x`. -/
@[simp, grind =]
theorem singleton_get {α : Type u} (x : α) (i : Ordinal.{v})
    (hi : i < (singleton x : Seq.{u, v} α).len) : (singleton x : Seq.{u, v} α).get i hi = x := rfl

/-- No singleton sequence equals the empty sequence. -/
@[simp]
theorem singleton_ne_empty {α : Type u} (x : α) : (singleton x : Seq.{u, v} α) ≠ empty :=
  fun h ↦ one_ne_zero (congrArg len h)

/-- Singletons are equal iff their entries are equal. -/
@[simp, grind =]
theorem singleton_inj {α : Type u} {x y : α} :
    (singleton x : Seq.{u, v} α) = singleton y ↔ x = y :=
  ⟨fun h ↦ get_congr h rfl zero_lt_one zero_lt_one, fun h ↦ h ▸ rfl⟩

/-- Construct a sequence of ordinal length `γ` from a function defined on indices below `γ`. -/
@[expose]
def ofFn {α : Type u} {γ : Ordinal.{v}} (f : ∀ i : Ordinal.{v}, i < γ → α) : Seq.{u, v} α where
  len := γ
  get := f

/-- Definitional unfolding of `Ordinal.Seq.ofFn`. -/
lemma ofFn_def {α : Type u} {γ : Ordinal.{v}} (f : ∀ i : Ordinal.{v}, i < γ → α) :
    ofFn f = ⟨γ, f⟩ := rfl

/-- The sequence `ofFn f` has length `γ`. -/
@[simp, grind =]
theorem len_ofFn {α : Type u} {γ : Ordinal.{v}} (f : ∀ i : Ordinal.{v}, i < γ → α) :
    (ofFn f).len = γ := rfl

/-- Indexing `ofFn f` at `i < (ofFn f).len` yields `f i (len_ofFn f ▸ hi)`. -/
@[simp, grind =]
theorem ofFn_get {α : Type u} {γ : Ordinal.{v}} (f : ∀ i : Ordinal.{v}, i < γ → α)
    (i : Ordinal.{v}) (hi : i < (ofFn f).len) : (ofFn f).get i hi = f i (len_ofFn f ▸ hi) := rfl

/-- The sequence `ofFn f` is empty iff its length ordinal `γ` is $0$. -/
@[simp, grind =]
theorem ofFn_eq_empty_iff {α : Type u} {γ : Ordinal.{v}} (f : ∀ i : Ordinal.{v}, i < γ → α) :
    ofFn f = empty ↔ γ = 0 := by
  rw [← len_eq_zero_iff, len_ofFn]

/-- Embed a finite list `w : List α` as an ordinal-indexed sequence of length `w.length`. -/
@[expose]
noncomputable def ofList {α : Type u} (w : List α) : Seq.{u, v} α where
  len := w.length
  get := fun i hi ↦
    let h : ∃ k : ℕ, i = (k : Ordinal.{v}) :=
      Ordinal.lt_omega0.mp (hi.trans (Ordinal.natCast_lt_omega0 w.length))
    w[Classical.choose h]'(Nat.cast_lt.mp ((Classical.choose_spec h) ▸ hi))

/-- Definitional unfolding of `Ordinal.Seq.ofList`. -/
lemma ofList_def {α : Type u} (w : List α) :
    (ofList w : Seq.{u, v} α) = ⟨w.length, fun i hi ↦
      let h : ∃ k : ℕ, i = (k : Ordinal.{v}) :=
        Ordinal.lt_omega0.mp (hi.trans (Ordinal.natCast_lt_omega0 w.length))
      w[Classical.choose h]'(Nat.cast_lt.mp ((Classical.choose_spec h) ▸ hi))⟩ := rfl

/-- The embedding `ofList w` has ordinal length `(w.length : Ordinal.{v})`. -/
@[simp, grind =]
theorem len_ofList {α : Type u} (w : List α) : (ofList w : Seq.{u, v} α).len = w.length := rfl

/-- Indexing `ofList w` at a natural-number ordinal `(n : Ordinal.{v}) < (ofList w).len` recovers
`w[n]`. -/
@[simp, grind =]
theorem ofList_get_natCast {α : Type u} (w : List α) (n : ℕ)
    (hn : (n : Ordinal.{v}) < (ofList w : Seq.{u, v} α).len) :
    (ofList w : Seq.{u, v} α).get n hn = w[n]'(Nat.cast_lt.mp (len_ofList w ▸ hn)) := by
  have hk :
      Classical.choose
          (Ordinal.lt_omega0.mp (hn.trans (Ordinal.natCast_lt_omega0 w.length))) = n :=
    Nat.cast_inj.mp
      (Classical.choose_spec
        (Ordinal.lt_omega0.mp (hn.trans (Ordinal.natCast_lt_omega0 w.length)))).symm
  simp only [ofList]; congr 1

/-- Concatenation `a.append b` of two ordinal-indexed sequences, of length `a.len + b.len`. -/
@[expose]
noncomputable def append {α : Type u} (a b : Seq.{u, v} α) : Seq.{u, v} α where
  len := a.len + b.len
  get := fun i hi ↦ by
    classical
    exact if h : i < a.len then a.get i h
      else b.get (i - a.len) ((Ordinal.sub_lt_of_le (not_lt.mp h)).mpr hi)

/-- Definitional unfolding of `Ordinal.Seq.append`. -/
lemma append_def {α : Type u} (a b : Seq.{u, v} α) :
    a.append b = ⟨a.len + b.len, fun i hi ↦ by
      classical
      exact if h : i < a.len then a.get i h
        else b.get (i - a.len) ((Ordinal.sub_lt_of_le (not_lt.mp h)).mpr hi)⟩ := rfl

/-- The length of `a.append b` is `a.len + b.len`. -/
@[simp, grind =]
theorem len_append {α : Type u} (a b : Seq.{u, v} α) : (a.append b).len = a.len + b.len := rfl

/-- Indexing `a.append b` below `a.len` evaluates in `a`. -/
@[simp, grind =]
theorem append_get_left {α : Type u} (a b : Seq.{u, v} α) {i : Ordinal.{v}}
    (hi : i < a.len) {hab : i < (a.append b).len} : (a.append b).get i hab = a.get i hi := by
  dsimp only [append]; split_ifs; rfl

/-- Indexing `a.append b` at `i ≥ a.len` evaluates in `b` at index `i - a.len`. -/
@[simp, grind =]
theorem append_get_right {α : Type u} (a b : Seq.{u, v} α) {i : Ordinal.{v}}
    (hi : a.len ≤ i) {hab : i < (a.append b).len} :
    (a.append b).get i hab =
      b.get (i - a.len) ((Ordinal.sub_lt_of_le hi).mpr (len_append a b ▸ hab)) := by
  dsimp only [append]; split_ifs with h
  · exact (not_lt_of_ge hi h).elim
  · rfl

/-- Indexing `a.append b` at shifted index `a.len + j` with `j < b.len` evaluates to
`b.get j hj`. -/
theorem append_get_add {α : Type u} (a b : Seq.{u, v} α) {j : Ordinal.{v}}
    (hj : j < b.len) {hab : a.len + j < (a.append b).len} :
    (a.append b).get (a.len + j) hab = b.get j hj := by
  rw [append_get_right a b le_self_add]
  exact get_congr rfl (Ordinal.add_sub_cancel a.len j) _ hj

/-- Prepend a single element `x : α` to the front of an ordinal-indexed sequence `a`. -/
@[expose]
noncomputable def cons {α : Type u} (x : α) (a : Seq.{u, v} α) : Seq.{u, v} α :=
  (singleton x).append a

/-- Definitional unfolding of `Ordinal.Seq.cons`. -/
lemma cons_def {α : Type u} (x : α) (a : Seq.{u, v} α) : cons x a = (singleton x).append a := rfl

/-- Prepending an element gives length `1 + a.len`. -/
@[simp, grind =]
theorem len_cons {α : Type u} (x : α) (a : Seq.{u, v} α) : (cons x a).len = 1 + a.len := rfl

/-- The entry at index $0$ of `cons x a` is `x`. -/
@[simp, grind =]
theorem cons_get_zero {α : Type u} (x : α) (a : Seq.{u, v} α) {h : 0 < (cons x a).len} :
    (cons x a).get 0 h = x :=
  (append_get_left (singleton x) a zero_lt_one (hab := h)).trans
    (singleton_get.{u, v} x 0 zero_lt_one)

/-- The entry at index `1 + i` of `cons x a` is `a.get i hi`. -/
@[simp, grind =]
theorem cons_get_add_one {α : Type u} (x : α) (a : Seq.{u, v} α) {i : Ordinal.{v}}
    (hi : i < a.len) {h : 1 + i < (cons x a).len} : (cons x a).get (1 + i) h = a.get i hi :=
  append_get_add (singleton x) a hi (hab := h)

/-- At any strictly positive index `i`, `cons x a` evaluates to `a.get (i - 1)`. -/
theorem cons_get_of_pos {α : Type u} (x : α) (a : Seq.{u, v} α) {i : Ordinal.{v}}
    (hi0 : 0 < i) (hi : i < (cons x a).len) :
    (cons x a).get i hi =
      a.get (i - 1)
        ((Ordinal.sub_lt_of_le (Order.one_le_iff_pos.mpr hi0)).mpr (len_cons x a ▸ hi)) :=
  append_get_right (singleton x) a (Order.one_le_iff_pos.mpr hi0) (hab := hi)

/-- Concatenation of ordinal-indexed sequences is associative. -/
@[simp, grind =]
theorem append_assoc {α : Type u} (a b c : Seq.{u, v} α) :
    (a.append b).append c = a.append (b.append c) := by
  apply ext (add_assoc a.len b.len c.len)
  intro i hi₁ hi₂
  by_cases ha : i < a.len
  · rw [append_get_left (a.append b) c (ha.trans_le le_self_add), append_get_left a b ha,
      append_get_left a (b.append c) ha]
  · have hle_a : a.len ≤ i := not_lt.mp ha
    by_cases hab : i < (a.append b).len
    · rw [append_get_left (a.append b) c hab, append_get_right a b hle_a,
        append_get_right a (b.append c) hle_a,
        append_get_left b c ((Ordinal.sub_lt_of_le hle_a).mpr (len_append a b ▸ hab))]
    · have hle_ab : a.len + b.len ≤ i := not_lt.mp hab
      rw [append_get_right (a.append b) c hle_ab, append_get_right a (b.append c) hle_a,
        append_get_right b c (Ordinal.le_sub_of_add_le hle_ab)]
      exact get_congr rfl (Ordinal.sub_sub i a.len b.len).symm _ _

/-- `empty` is a left identity for `append`. -/
@[simp, grind =]
theorem empty_append {α : Type u} (a : Seq.{u, v} α) : empty.append a = a := by
  apply ext (zero_add a.len); intro i hi₁ hi₂
  rw [append_get_right empty a bot_le]; exact get_congr rfl (Ordinal.sub_zero i) _ hi₂

/-- `empty` is a right identity for `append`. -/
@[simp, grind =]
theorem append_empty {α : Type u} (a : Seq.{u, v} α) : a.append empty = a :=
  ext (add_zero a.len) fun _ _ hi₂ ↦ append_get_left a empty hi₂

/-- A concatenation `a.append b` is empty iff both `a` and `b` are empty. -/
@[simp, grind =]
theorem append_eq_empty_iff {α : Type u} {a b : Seq.{u, v} α} :
    a.append b = empty ↔ a = empty ∧ b = empty := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by subst ha hb; exact empty_append empty⟩
  have hlen : a.len + b.len = 0 := by simpa [len_append] using congrArg len h
  have ha : a.len = 0 := nonpos_iff_eq_zero.mp (le_self_add.trans hlen.le)
  exact ⟨len_eq_zero_iff.mp ha, len_eq_zero_iff.mp (by simpa [ha] using hlen)⟩

/-- Concatenation is left-cancellative: `a.append b = a.append c` implies `b = c`. -/
theorem append_left_cancel {α : Type u} {a b c : Seq.{u, v} α}
    (h : a.append b = a.append c) : b = c := by
  apply ext (add_left_cancel (a := a.len) (by simpa [len_append] using congrArg len h))
  intro i hb hc
  have h1 := get_congr h rfl ((add_lt_add_iff_left a.len).mpr hb)
    ((add_lt_add_iff_left a.len).mpr hc)
  have hL := append_get_add a b hb (hab := (add_lt_add_iff_left a.len).mpr hb)
  have hR := append_get_add a c hc (hab := (add_lt_add_iff_left a.len).mpr hc)
  exact hL.symm.trans (h1.trans hR)

/-- Left cancellation equivalence for `Ordinal.Seq.append`. -/
@[simp, grind =]
theorem append_left_cancel_iff {α : Type u} (a b c : Seq.{u, v} α) :
    a.append b = a.append c ↔ b = c := ⟨append_left_cancel, fun h ↦ h ▸ rfl⟩

/-- Appending to a singleton equals `cons`. -/
@[simp, grind =]
theorem singleton_append {α : Type u} (x : α) (a : Seq.{u, v} α) :
    (singleton x).append a = cons x a := rfl

/-- Prepending `x` to `empty` gives `singleton x`. -/
@[simp, grind =]
theorem cons_empty {α : Type u} (x : α) : cons x (empty : Seq.{u, v} α) = singleton x :=
  append_empty (singleton x)

/-- Associativity of `cons` with `append`. -/
@[simp, grind =]
theorem cons_append {α : Type u} (x : α) (a b : Seq.{u, v} α) :
    (cons x a).append b = cons x (a.append b) := append_assoc (singleton x) a b

/-- `cons x a` is never equal to `empty`. -/
@[simp]
theorem cons_ne_empty {α : Type u} (x : α) (a : Seq.{u, v} α) : cons x a ≠ empty :=
  fun h ↦ singleton_ne_empty x (append_eq_empty_iff.mp h).1

/-- Injectivity of `cons`: `cons x a = cons y b ↔ x = y ∧ a = b`. -/
@[simp, grind =]
theorem cons_inj {α : Type u} {x y : α} {a b : Seq.{u, v} α} :
    cons x a = cons y b ↔ x = y ∧ a = b := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, ha⟩ ↦ by subst hx ha; rfl⟩
  have ha0 : 0 < (cons x a).len := by rw [len_cons]; exact zero_lt_one.trans_le le_self_add
  have hb0 : 0 < (cons y b).len := by rw [len_cons]; exact zero_lt_one.trans_le le_self_add
  have hx : x = y := by simpa using get_congr h rfl ha0 hb0
  subst hx; exact ⟨rfl, append_left_cancel h⟩

/-- `ofList []` is the empty sequence. -/
@[simp, grind =]
theorem ofList_nil {α : Type u} : (ofList ([] : List α) : Seq.{u, v} α) = empty := by
  rw [← len_eq_zero_iff]; simp

/-- `ofList (x :: w)` equals `cons x (ofList w)`. -/
@[simp, grind =]
theorem ofList_cons {α : Type u} (x : α) (w : List α) :
    (ofList (x :: w) : Seq.{u, v} α) = cons x (ofList w) := by
  apply ext (by simp [Nat.cast_add_one_comm])
  intro i hi₁ hi₂
  obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp (hi₁.trans (Ordinal.natCast_lt_omega0 (x :: w).length))
  rw [ofList_get_natCast]
  cases k with
  | zero => simp
  | succ m =>
    have hm : m < w.length := Nat.lt_of_succ_lt_succ ((Nat.cast_lt (α := Ordinal.{v})).mp hi₁)
    have heq : ((m + 1 : ℕ) : Ordinal.{v}) = 1 + (m : Ordinal.{v}) := Nat.cast_add_one_comm m
    have hm_ord : (m : Ordinal.{v}) < (ofList w : Seq.{u, v} α).len := by
      simpa using (Nat.cast_lt (α := Ordinal.{v})).mpr hm
    rw [get_congr rfl heq hi₂ (by simpa [len_cons] using (add_lt_add_iff_left 1).mpr hm_ord)]
    rw [cons_get_add_one x (ofList w) hm_ord, ofList_get_natCast]; rfl

/-- Embedding lists into `Ordinal.Seq` preserves concatenation. -/
@[simp, grind =]
theorem ofList_append {α : Type u} (w₁ w₂ : List α) :
    (ofList (w₁ ++ w₂) : Seq.{u, v} α) = (ofList w₁).append (ofList w₂) := by
  induction w₁ with
  | nil => simp
  | cons x w₁ ih => simp [List.cons_append, ih]

/-- `ofList` is injective on `List α`. -/
@[simp, grind =]
theorem ofList_inj {α : Type u} {w₁ w₂ : List α} :
    (ofList w₁ : Seq.{u, v} α) = ofList w₂ ↔ w₁ = w₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hlen : w₁.length = w₂.length := by simpa [len_ofList] using congrArg len h
  refine List.ext_getElem hlen fun n hn₁ hn₂ ↦ ?_
  have hn1' : (n : Ordinal.{v}) < (ofList w₁ : Seq.{u, v} α).len :=
    (Nat.cast_lt (α := Ordinal.{v})).mpr hn₁
  have hn2' : (n : Ordinal.{v}) < (ofList w₂ : Seq.{u, v} α).len :=
    (Nat.cast_lt (α := Ordinal.{v})).mpr hn₂
  simpa using get_congr h rfl hn1' hn2'

end Core

section TakeSuffix

variable {α : Type u}

/-- Initial segment `a.take β` of `a` of length `min β a.len`. -/
@[expose]
noncomputable def take (a : Seq.{u, v} α) (β : Ordinal.{v}) : Seq.{u, v} α where
  len := min β a.len
  get := fun i hi ↦ a.get i (lt_of_lt_of_le hi (min_le_right _ _))

/-- Definitional unfolding of `Ordinal.Seq.take`. -/
lemma take_def (a : Seq.{u, v} α) (β : Ordinal.{v}) :
    a.take β = ⟨min β a.len, fun i hi ↦ a.get i (lt_of_lt_of_le hi (min_le_right _ _))⟩ := rfl

/-- The length of `a.take β` is `min β a.len`. -/
@[simp, grind =] theorem len_take (a : Seq.{u, v} α) (β : Ordinal.{v}) :
    (a.take β).len = min β a.len := rfl

/-- Indexing `a.take β` agrees with indexing `a`. -/
@[simp, grind =]
theorem take_get (a : Seq.{u, v} α) (β : Ordinal.{v}) {i : Ordinal.{v}} (hi : i < (a.take β).len) :
    (a.take β).get i hi = a.get i (lt_of_lt_of_le (len_take a β ▸ hi) (min_le_right _ _)) := rfl

/-- Taking length $0$ yields `empty`. -/
@[simp, grind =] theorem take_zero (a : Seq.{u, v} α) : a.take 0 = empty := by
  rw [← len_eq_zero_iff]; simp

/-- Taking `β ≥ a.len` returns `a`. -/
theorem take_of_le (a : Seq.{u, v} α) {β : Ordinal.{v}} (hβ : a.len ≤ β) : a.take β = a :=
  ext (min_eq_right hβ) fun _ _ _ ↦ rfl

/-- Taking the full length `a.len` returns `a`. -/
@[simp, grind =] theorem take_self (a : Seq.{u, v} α) : a.take a.len = a :=
  take_of_le a le_rfl

/-- Repeated `take` truncates to the minimum of the two lengths. -/
@[simp, grind =]
theorem take_take (a : Seq.{u, v} α) (β γ : Ordinal.{v}) :
    (a.take β).take γ = a.take (min β γ) :=
  ext (by simp [min_comm, min_left_comm]) fun _ _ _ ↦ rfl

/-- Truncating `a.append b` to `β ≤ a.len` agrees with `a.take β`. -/
theorem take_append_of_le (a b : Seq.{u, v} α) {β : Ordinal.{v}} (hβ : β ≤ a.len) :
    (a.append b).take β = a.take β := by
  apply ext (by simp [min_eq_left (hβ.trans le_self_add), min_eq_left hβ])
  intro i _ hi₂
  rw [take_get, take_get, append_get_left a b (lt_of_lt_of_le hi₂ (min_le_right _ _))]

/-- Taking `a.len` elements from `a.append b` recovers `a`. -/
@[simp, grind =] theorem take_append_left (a b : Seq.{u, v} α) : (a.append b).take a.len = a := by
  rw [take_append_of_le a b le_rfl, take_self]

/-- Truncating `a.append b` at `β ≥ a.len` splits as `a.append (b.take (β - a.len))`. -/
theorem take_append_right (a b : Seq.{u, v} α) {β : Ordinal.{v}} (hβ : a.len ≤ β) :
    (a.append b).take β = a.append (b.take (β - a.len)) := by
  have hlen : min β (a.len + b.len) = a.len + min (β - a.len) b.len := by
    rcases le_or_gt β (a.len + b.len) with h | h
    · rw [min_eq_left h,
        min_eq_left ((Ordinal.sub_le).mpr (by simpa [Ordinal.add_sub_cancel_of_le hβ] using h)),
        Ordinal.add_sub_cancel_of_le hβ]
    · rw [min_eq_right h.le, min_eq_right (Ordinal.le_sub_of_add_le h.le)]
  apply ext (by simpa using hlen); intro i _ _; rw [take_get]
  by_cases ha : i < a.len
  · rw [append_get_left a b ha, append_get_left a (b.take (β - a.len)) ha]
  · have hle : a.len ≤ i := not_lt.mp ha
    rw [append_get_right a b hle, append_get_right a (b.take (β - a.len)) hle, take_get]

/-- Suffix `a.suffix β` of `a` starting at index `β`, of length `a.len - β`. -/
@[expose]
noncomputable def suffix (a : Seq.{u, v} α) (β : Ordinal.{v}) : Seq.{u, v} α where
  len := a.len - β
  get := fun i hi ↦ a.get (β + i) (Ordinal.lt_sub.mp hi)

/-- Definitional unfolding of `Ordinal.Seq.suffix`. -/
lemma suffix_def (a : Seq.{u, v} α) (β : Ordinal.{v}) :
    a.suffix β = ⟨a.len - β, fun i hi ↦ a.get (β + i) (Ordinal.lt_sub.mp hi)⟩ := rfl

/-- The length of `a.suffix β` is `a.len - β`. -/
@[simp, grind =] theorem len_suffix (a : Seq.{u, v} α) (β : Ordinal.{v}) :
    (a.suffix β).len = a.len - β := rfl

/-- Indexing `a.suffix β` at `i < (a.suffix β).len` evaluates `a` at `β + i`. -/
@[simp, grind =]
theorem suffix_get (a : Seq.{u, v} α) (β : Ordinal.{v}) {i : Ordinal.{v}}
    (hi : i < (a.suffix β).len) :
    (a.suffix β).get i hi = a.get (β + i) (Ordinal.lt_sub.mp (len_suffix a β ▸ hi)) := rfl

/-- Splitting a sequence at `β ≤ a.len` into prefix `a.take β` and suffix `a.suffix β`
reconstructs `a`. -/
theorem take_append_suffix (a : Seq.{u, v} α) {β : Ordinal.{v}} (hβ : β ≤ a.len) :
    (a.take β).append (a.suffix β) = a := by
  apply ext (by
    rw [len_append, len_take, len_suffix, min_eq_left hβ, Ordinal.add_sub_cancel_of_le hβ])
  intro i _ hi₂
  by_cases hlt : i < β
  · rw [append_get_left (a.take β) (a.suffix β) (by simpa [min_eq_left hβ] using hlt), take_get]
  · have hle : β ≤ i := not_lt.mp hlt
    have hle' : (a.take β).len ≤ i := by simpa [min_eq_left hβ] using hle
    rw [append_get_right (a.take β) (a.suffix β) hle', suffix_get]
    exact get_congr rfl (by rw [len_take, min_eq_left hβ, Ordinal.add_sub_cancel_of_le hle]) _ hi₂

/-- Taking the suffix from index $0$ returns the sequence unchanged. -/
@[simp, grind =] theorem suffix_zero (a : Seq.{u, v} α) : a.suffix 0 = a := by
  apply ext (Ordinal.sub_zero a.len); intro i _ hi₂
  rw [suffix_get]; exact get_congr rfl (zero_add i) _ hi₂

/-- Taking the suffix at `β ≥ a.len` yields `empty`. -/
theorem suffix_of_le (a : Seq.{u, v} α) {β : Ordinal.{v}} (hβ : a.len ≤ β) :
    a.suffix β = empty := by
  rw [← len_eq_zero_iff, len_suffix, Ordinal.sub_eq_zero_iff_le]; exact hβ

/-- Taking the suffix at `a.len` yields `empty`. -/
@[simp, grind =] theorem suffix_self (a : Seq.{u, v} α) : a.suffix a.len = empty :=
  suffix_of_le a le_rfl

/-- Iterated suffix extraction composes additively: `(a.suffix β).suffix γ = a.suffix (β + γ)`. -/
@[simp, grind =]
theorem suffix_add (a : Seq.{u, v} α) (β γ : Ordinal.{v}) :
    (a.suffix β).suffix γ = a.suffix (β + γ) := by
  apply ext (Ordinal.sub_sub a.len β γ); intro i _ _
  rw [suffix_get, suffix_get, suffix_get]; exact get_congr rfl (add_assoc β γ i).symm _ _

/-- For `β ≤ a.len`, the suffix of `a.append b` at `β` equals `(a.suffix β).append b`. -/
theorem suffix_append_left (a b : Seq.{u, v} α) {β : Ordinal.{v}} (hβ : β ≤ a.len) :
    (a.append b).suffix β = (a.suffix β).append b := by
  have hlen : (a.len + b.len) - β = (a.len - β) + b.len := by
    conv_lhs => rw [← Ordinal.add_sub_cancel_of_le hβ, add_assoc, Ordinal.add_sub_cancel]
  apply ext hlen; intro i _ _; rw [suffix_get]
  by_cases hi_s : i < a.len - β
  · rw [append_get_left a b (Ordinal.lt_sub.mp hi_s),
      append_get_left (a.suffix β) b (len_suffix a β ▸ hi_s), suffix_get]
  · have hle_s : a.len - β ≤ i := not_lt.mp hi_s
    have hle_a : a.len ≤ β + i := by
      simpa [Ordinal.add_sub_cancel_of_le hβ] using (add_le_add_iff_left β).mpr hle_s
    rw [append_get_right a b hle_a, append_get_right (a.suffix β) b (len_suffix a β ▸ hle_s)]
    have hidx : (β + i) - a.len = i - (a.len - β) := by
      conv_lhs => rw [← Ordinal.add_sub_cancel_of_le hβ, Ordinal.add_sub_add_cancel]
    exact get_congr rfl hidx _ _

/-- For `a.len ≤ β`, the suffix of `a.append b` at `β` equals `b.suffix (β - a.len)`. -/
theorem suffix_append_right (a b : Seq.{u, v} α) {β : Ordinal.{v}} (hβ : a.len ≤ β) :
    (a.append b).suffix β = b.suffix (β - a.len) := by
  have hlen : (a.len + b.len) - β = b.len - (β - a.len) := by
    conv_lhs => rw [← Ordinal.add_sub_cancel_of_le hβ, Ordinal.add_sub_add_cancel]
  apply ext hlen; intro i _ _
  rw [suffix_get, suffix_get, append_get_right a b (hβ.trans le_self_add)]
  have hidx : (β + i) - a.len = (β - a.len) + i := by
    conv_lhs => rw [← Ordinal.add_sub_cancel_of_le hβ, add_assoc, Ordinal.add_sub_cancel]
  exact get_congr rfl hidx _ _

/-- The suffix of `cons x a` at index $1$ is `a`. -/
@[simp, grind =] theorem suffix_cons_one (x : α) (a : Seq.{u, v} α) : (cons x a).suffix 1 = a := by
  rw [cons_def, ← len_singleton x, suffix_append_right (singleton x) a le_rfl]; simp

/-- The suffix of `cons x a` at `1 + β` equals `a.suffix β` (note `1 + β` rather than `β + 1`
is essential at transfinite `β ≥ ω`). -/
@[simp, grind =] theorem suffix_cons (x : α) (a : Seq.{u, v} α) (β : Ordinal.{v}) :
    (cons x a).suffix (1 + β) = a.suffix β := by rw [← suffix_add, suffix_cons_one]

end TakeSuffix

section FlattenRepeat

private lemma mul_add_div_eq {γ j i : Ordinal.{v}} (hγ : 0 < γ) (hi : i < γ) :
    (γ * j + i) / γ = j := by
  rw [Ordinal.mul_add_div j hγ.ne' i, Ordinal.div_eq_zero_of_lt hi, add_zero]

private lemma mul_add_div_sub {γ c r : Ordinal.{v}} (hγ : 0 < γ) (hc : γ * c ≤ r) :
    r / γ = c + (r - γ * c) / γ := by
  nth_rw 1 [← Ordinal.add_sub_cancel_of_le hc]
  exact Ordinal.mul_add_div c hγ.ne' (r - γ * c)

private lemma mul_add_mod_sub {γ c r : Ordinal.{v}} (hc : γ * c ≤ r) :
    r % γ = (r - γ * c) % γ := by
  nth_rw 1 [← Ordinal.add_sub_cancel_of_le hc]
  exact Ordinal.mul_add_mod_self γ c (r - γ * c)

variable {α : Type u}

/-- Flatten a sequence `f` of sequences all having uniform positive ordinal length `γ` into a
single sequence of length `γ * f.len`. -/
@[expose]
noncomputable def flatten (γ : Ordinal.{v}) (hγ : 0 < γ)
    (f : Seq.{max u (v + 1), v} (Seq.{u, v} α))
    (hf : ∀ i hi, (f.get i hi).len = γ) : Seq.{u, v} α where
  len := γ * f.len
  get := fun ξ hξ ↦
    (f.get (ξ / γ) ((Ordinal.lt_mul_iff_div_lt hγ.ne').mp hξ)).get (ξ % γ)
      ((hf _ _).symm ▸ Ordinal.mod_lt ξ hγ.ne')

/-- Definitional unfolding of `Ordinal.Seq.flatten`. -/
lemma flatten_def (γ : Ordinal.{v}) (hγ : 0 < γ)
    (f : Seq.{max u (v + 1), v} (Seq.{u, v} α)) (hf : ∀ i hi, (f.get i hi).len = γ) :
    flatten γ hγ f hf = ⟨γ * f.len, fun ξ hξ ↦
      (f.get (ξ / γ) ((Ordinal.lt_mul_iff_div_lt hγ.ne').mp hξ)).get (ξ % γ)
        ((hf _ _).symm ▸ Ordinal.mod_lt ξ hγ.ne')⟩ := rfl

/-- The length of `flatten γ hγ f hf` is `γ * f.len`. -/
@[simp, grind =] theorem len_flatten (γ : Ordinal.{v}) (hγ : 0 < γ)
    (f : Seq.{max u (v + 1), v} (Seq.{u, v} α)) (hf : ∀ i hi, (f.get i hi).len = γ) :
    (flatten γ hγ f hf).len = γ * f.len := rfl

/-- Pointwise evaluation of `flatten γ hγ f hf` at `ξ < (flatten γ hγ f hf).len` via `ξ / γ`
and `ξ % γ`. -/
@[simp, grind =]
theorem flatten_get (γ : Ordinal.{v}) (hγ : 0 < γ) (f : Seq.{max u (v + 1), v} (Seq.{u, v} α))
    (hf : ∀ i hi, (f.get i hi).len = γ) {ξ : Ordinal.{v}} (hξ : ξ < (flatten γ hγ f hf).len) :
    (flatten γ hγ f hf).get ξ hξ =
      (f.get (ξ / γ) ((Ordinal.lt_mul_iff_div_lt hγ.ne').mp (len_flatten γ hγ f hf ▸ hξ))).get
        (ξ % γ) ((hf _ _).symm ▸ Ordinal.mod_lt ξ hγ.ne') := rfl

/-- Evaluation of `flatten γ hγ f hf` at block index `γ * j + i` (`j < f.len`, `i < γ`). -/
theorem flatten_get_mul_add (γ : Ordinal.{v}) (hγ : 0 < γ)
    (f : Seq.{max u (v + 1), v} (Seq.{u, v} α)) (hf : ∀ i hi, (f.get i hi).len = γ)
    {j i : Ordinal.{v}} (hj : j < f.len) (hi : i < γ)
    {hξ : γ * j + i < (flatten γ hγ f hf).len} :
    (flatten γ hγ f hf).get (γ * j + i) hξ = (f.get j hj).get i ((hf j hj).symm ▸ hi) := by
  rw [flatten_get]
  have hdiv : (γ * j + i) / γ = j := mul_add_div_eq hγ hi
  have hmod : (γ * j + i) % γ = i := by rw [Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt hi]
  exact get_congr (get_congr rfl hdiv _ hj) hmod _ ((hf j hj).symm ▸ hi)

/-- Flatten a dependent `β`-by-`γ` family of entries into an ordinal sequence of length `γ * β`. -/
@[expose]
noncomputable def flattenFn {γ β : Ordinal.{v}} (hγ : 0 < γ)
    (f : ∀ j : Ordinal.{v}, j < β → ∀ i : Ordinal.{v}, i < γ → α) : Seq.{u, v} α :=
  flatten γ hγ (ofFn fun j hj ↦ ofFn (f j hj)) fun _ _ ↦ rfl

/-- Definitional unfolding of `Ordinal.Seq.flattenFn`. -/
lemma flattenFn_def {γ β : Ordinal.{v}} (hγ : 0 < γ)
    (f : ∀ j : Ordinal.{v}, j < β → ∀ i : Ordinal.{v}, i < γ → α) :
    flattenFn hγ f = flatten γ hγ (ofFn fun j hj ↦ ofFn (f j hj)) fun _ _ ↦ rfl := rfl

/-- The length of `flattenFn hγ f` is `γ * β`. -/
@[simp, grind =] theorem len_flattenFn {γ β : Ordinal.{v}} (hγ : 0 < γ)
    (f : ∀ j : Ordinal.{v}, j < β → ∀ i : Ordinal.{v}, i < γ → α) :
    (flattenFn hγ f).len = γ * β := rfl

/-- Evaluation of `flattenFn hγ f` at `ξ < (flattenFn hγ f).len` via `ξ / γ` and `ξ % γ`. -/
@[simp, grind =]
theorem flattenFn_get {γ β : Ordinal.{v}} (hγ : 0 < γ)
    (f : ∀ j : Ordinal.{v}, j < β → ∀ i : Ordinal.{v}, i < γ → α) {ξ : Ordinal.{v}}
    (hξ : ξ < (flattenFn hγ f).len) :
    (flattenFn hγ f).get ξ hξ =
      f (ξ / γ) ((Ordinal.lt_mul_iff_div_lt hγ.ne').mp (len_flattenFn hγ f ▸ hξ)) (ξ % γ)
        (Ordinal.mod_lt ξ hγ.ne') := rfl

/-- Evaluation of `flattenFn hγ f` at block index `γ * j + i` (`j < β`, `i < γ`). -/
theorem flattenFn_get_mul_add {γ β : Ordinal.{v}} (hγ : 0 < γ)
    (f : ∀ j : Ordinal.{v}, j < β → ∀ i : Ordinal.{v}, i < γ → α) {j i : Ordinal.{v}}
    (hj : j < β) (hi : i < γ) {hξ : γ * j + i < (flattenFn hγ f).len} :
    (flattenFn hγ f).get (γ * j + i) hξ = f j hj i hi := by
  rw [flattenFn_get]
  have hdiv : (γ * j + i) / γ = j := mul_add_div_eq hγ hi
  have hmod : (γ * j + i) % γ = i := by rw [Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt hi]
  have H : ∀ {j' i'} (hj' : j' < β) (hi' : i' < γ),
      j' = j → i' = i → f j' hj' i' hi' = f j hj i hi := fun _ _ h1 h2 ↦ by subst h1 h2; rfl
  exact H _ _ hdiv hmod

/-- Flattening the empty sequence of sequences yields `empty`. -/
@[simp, grind =]
theorem flatten_empty (γ : Ordinal.{v}) (hγ : 0 < γ)
    (hf : ∀ i hi, ((empty : Seq.{max u (v + 1), v} (Seq.{u, v} α)).get i hi).len = γ) :
    flatten γ hγ empty hf = empty := by rw [← len_eq_zero_iff]; simp

/-- Flattening a singleton sequence `singleton x` recovers `x`. -/
@[simp, grind =]
theorem flatten_singleton (γ : Ordinal.{v}) (hγ : 0 < γ) (x : Seq.{u, v} α)
    (hx : ∀ i hi, ((singleton x : Seq.{max u (v + 1), v} (Seq.{u, v} α)).get i hi).len = γ) :
    flatten γ hγ (singleton x) hx = x := by
  have hxlen : x.len = γ :=
    (congrArg len (singleton_get (α := Seq.{u, v} α) x 0 (by simp))).symm.trans (hx 0 (by simp))
  apply ext (by simpa [mul_one] using hxlen.symm); intro ξ _ hξx; rw [flatten_get]
  exact get_congr (singleton_get x _ _) (Ordinal.mod_eq_of_lt (hxlen ▸ hξx)) _ hξx

/-- Flattening `cons x f` extracts `x` on the left via `append`. -/
@[simp, grind =]
theorem cons_flatten (γ : Ordinal.{v}) (hγ : 0 < γ) (x : Seq.{u, v} α)
    (f : Seq.{max u (v + 1), v} (Seq.{u, v} α))
    (hxf : ∀ i hi, ((cons x f).get i hi).len = γ) :
    flatten γ hγ (cons x f) hxf =
      x.append (flatten γ hγ f fun i hi ↦
        (congrArg len (cons_get_add_one x f hi)).symm.trans
          (hxf (1 + i) ((add_lt_add_iff_left 1).mpr hi))) := by
  -- Step 1: Equate lengths via `x.len = γ` and `γ * (1 + f.len) = γ + γ * f.len`.
  have hcons0 : 0 < (cons x f).len := by rw [len_cons]; exact zero_lt_one.trans_le le_self_add
  have hxlen : x.len = γ :=
    (congrArg len (cons_get_zero x f (h := hcons0))).symm.trans (hxf 0 hcons0)
  apply ext (by rw [len_flatten, len_append, len_flatten, len_cons, mul_add, mul_one, hxlen])
  intro ξ hξ₁ hξ₂
  rw [flatten_get]
  by_cases hlt : ξ < γ
  -- Step 2: Indices `ξ < γ` fall in the head block `x`.
  · have hlt_x : ξ < x.len := hxlen ▸ hlt
    rw [append_get_left x _ hlt_x]
    have heq : (cons x f).get (ξ / γ) ((Ordinal.lt_mul_iff_div_lt hγ.ne').mp hξ₁) = x := by
      simpa using get_congr rfl (Ordinal.div_eq_zero_of_lt hlt)
        ((Ordinal.lt_mul_iff_div_lt hγ.ne').mp hξ₁) hcons0
    exact get_congr heq (Ordinal.mod_eq_of_lt hlt) _ hlt_x
  -- Step 3: Indices `γ ≤ ξ` shift block quotient by `1 + (ξ - γ) / γ` in `f`.
  · have hle : γ ≤ ξ := not_lt.mp hlt
    have hle_x : x.len ≤ ξ := hxlen ▸ hle
    rw [append_get_right x _ hle_x, flatten_get]
    have hsub_x : ξ - x.len = ξ - γ := by rw [hxlen]
    have hsub_lt : (ξ - γ) / γ < f.len :=
      (Ordinal.lt_mul_iff_div_lt hγ.ne').mp
        (by simpa [← hsub_x] using (Ordinal.sub_lt_of_le hle_x).mpr (by simpa using hξ₂))
    have h1 : 1 + (ξ - γ) / γ < (cons x f).len := by
      simpa [len_cons] using (add_lt_add_iff_left 1).mpr hsub_lt
    have hdiv : ξ / γ = 1 + (ξ - γ) / γ := by
      simpa [mul_one] using mul_add_div_sub hγ (c := 1) (by simpa [mul_one] using hle)
    have htmp := get_congr rfl hdiv ((Ordinal.lt_mul_iff_div_lt hγ.ne').mp hξ₁) h1
    rw [cons_get_add_one x f hsub_lt] at htmp
    have heq : (cons x f).get (ξ / γ) ((Ordinal.lt_mul_iff_div_lt hγ.ne').mp hξ₁) =
        f.get ((ξ - x.len) / γ) (by rwa [hsub_x]) :=
      htmp.trans (get_congr rfl (congrArg (· / γ) hsub_x.symm) hsub_lt (by rwa [hsub_x]))
    have hmod : ξ % γ = (ξ - γ) % γ := by
      simpa [mul_one] using mul_add_mod_sub (c := 1) (by simpa [mul_one] using hle)
    exact get_congr heq (by rw [hmod, hsub_x]) _ _

/-- Flattening distributes over `append`. -/
@[simp, grind =]
theorem append_flatten (γ : Ordinal.{v}) (hγ : 0 < γ)
    (f g : Seq.{max u (v + 1), v} (Seq.{u, v} α))
    (hfg : ∀ i hi, ((f.append g).get i hi).len = γ) :
    flatten γ hγ (f.append g) hfg =
      (flatten γ hγ f fun i hi ↦
          (congrArg len (append_get_left f g hi)).symm.trans
            (hfg i (hi.trans_le le_self_add))).append
        (flatten γ hγ g fun i hi ↦
          (congrArg len (append_get_add f g hi)).symm.trans
            (hfg (f.len + i) ((add_lt_add_iff_left f.len).mpr hi))) := by
  -- Step 1: Name the left and right flattened parts and equate lengths.
  let ff := flatten γ hγ f fun i hi ↦
    (congrArg len (append_get_left f g hi)).symm.trans (hfg i (hi.trans_le le_self_add))
  let fg := flatten γ hγ g fun i hi ↦
    (congrArg len (append_get_add f g hi)).symm.trans
      (hfg (f.len + i) ((add_lt_add_iff_left f.len).mpr hi))
  change flatten γ hγ (f.append g) hfg = ff.append fg
  apply ext (by simp [ff, fg, mul_add]); intro ξ hξ₁ hξ₂; rw [flatten_get]
  by_cases hlt : ξ < γ * f.len
  -- Step 2: Indices `ξ < γ * f.len` evaluate inside `ff`.
  · rw [append_get_left ff fg (by simpa [ff] using hlt) (hab := hξ₂)]; simp only [ff, flatten_get]
    exact get_congr (append_get_left f g ((Ordinal.lt_mul_iff_div_lt hγ.ne').mp hlt)) rfl _ _
  -- Step 3: Indices `γ * f.len ≤ ξ` shift quotient by `f.len` and evaluate inside `fg`.
  · have hle : γ * f.len ≤ ξ := not_lt.mp hlt
    rw [append_get_right ff fg (by simpa [ff] using hle) (hab := hξ₂)]; simp only [fg, flatten_get]
    have hsub_div : (ξ - γ * f.len) / γ < g.len := (Ordinal.lt_mul_iff_div_lt hγ.ne').mp
      ((Ordinal.sub_lt_of_le hle).mpr (by simpa [ff, fg] using hξ₂))
    have h1 : f.len + (ξ - γ * f.len) / γ < (f.append g).len := by
      simpa [len_append] using (add_lt_add_iff_left f.len).mpr hsub_div
    have htmp :=
      get_congr rfl (mul_add_div_sub hγ hle) ((Ordinal.lt_mul_iff_div_lt hγ.ne').mp hξ₁) h1
    exact get_congr (htmp.trans (append_get_add f g hsub_div)) (mul_add_mod_sub hle) _ _

/-- Repeat a sequence `a` transfinitely `β` times (`flatten` of constant `a` over `β` when
`0 < a.len`, and `empty` when `a = empty`). -/
@[expose]
noncomputable def «repeat» {α : Type u} (a : Seq.{u, v} α) (β : Ordinal.{v}) : Seq.{u, v} α := by
  classical
  exact if h : 0 < a.len then flatten a.len h (ofFn (γ := β) fun _ _ ↦ a) fun _ _ ↦ rfl
    else empty

/-- Definitional unfolding of `Ordinal.Seq.repeat`. -/
lemma repeat_def {α : Type u} (a : Seq.{u, v} α) (β : Ordinal.{v}) :
    a.repeat β = by classical
      exact if h : 0 < a.len then flatten a.len h (ofFn (γ := β) fun _ _ ↦ a) fun _ _ ↦ rfl
        else empty := rfl

/-- The length of `a.repeat β` is `a.len * β`. -/
@[simp, grind =]
theorem len_repeat {α : Type u} (a : Seq.{u, v} α) (β : Ordinal.{v}) :
    (a.repeat β).len = a.len * β := by
  dsimp only [«repeat»]; split_ifs with h
  · rfl
  · rw [len_empty, nonpos_iff_eq_zero.mp (not_lt.mp h), zero_mul]

/-- Evaluation of `a.repeat β` at `ξ < (a.repeat β).len` via `ξ % a.len`. -/
@[simp, grind =]
theorem repeat_get {α : Type u} (a : Seq.{u, v} α) (β : Ordinal.{v}) {ξ : Ordinal.{v}}
    (hξ : ξ < (a.repeat β).len) :
    (a.repeat β).get ξ hξ = a.get (ξ % a.len) (Ordinal.mod_lt ξ (fun h0 ↦ by
      have hlt := hξ; rw [len_repeat, h0, zero_mul] at hlt; exact not_lt_bot hlt)) := by
  have ha : 0 < a.len := by
    rw [pos_iff_ne_zero]; intro h0
    have hlt := hξ; rw [len_repeat, h0, zero_mul] at hlt; exact not_lt_bot hlt
  dsimp only [«repeat»]; split_ifs; rfl

/-- Evaluation of `a.repeat β` at block index `a.len * j + i` (`i < a.len`). -/
theorem repeat_get_mul_add {α : Type u} (a : Seq.{u, v} α) {β j i : Ordinal.{v}}
    (hi : i < a.len) {hξ : a.len * j + i < (a.repeat β).len} :
    (a.repeat β).get (a.len * j + i) hξ = a.get i hi := by
  rw [repeat_get]
  exact get_congr rfl (by rw [Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt hi]) _ hi

/-- Repeating any sequence $0$ times gives `empty`. -/
@[simp, grind =] theorem repeat_zero {α : Type u} (a : Seq.{u, v} α) : a.repeat 0 = empty := by
  rw [← len_eq_zero_iff]; simp

/-- Repeating `empty` any number of times gives `empty`. -/
@[simp, grind =] theorem empty_repeat {α : Type u} (β : Ordinal.{v}) :
    (empty : Seq.{u, v} α).repeat β = empty := by
  rw [← len_eq_zero_iff]; simp

/-- Repeating a sequence once recovers `a`. -/
@[simp, grind =] theorem repeat_one {α : Type u} (a : Seq.{u, v} α) : a.repeat 1 = a := by
  apply ext (by simp); intro ξ hξ hξa; rw [repeat_get]
  exact get_congr rfl (Ordinal.mod_eq_of_lt hξa) _ hξa

/-- Concatenating `a.repeat β` and `a.repeat δ` equals `a.repeat (β + δ)`. -/
@[simp, grind =]
theorem repeat_add {α : Type u} (a : Seq.{u, v} α) (β δ : Ordinal.{v}) :
    (a.repeat β).append (a.repeat δ) = a.repeat (β + δ) := by
  apply ext (by simp [mul_add]); intro ξ hξ₁ hξ₂; rw [repeat_get]
  by_cases hlt : ξ < a.len * β
  · rw [append_get_left _ _ (by simpa using hlt), repeat_get]
  · have hle : a.len * β ≤ ξ := not_lt.mp hlt
    rw [append_get_right _ _ (by simpa using hle), repeat_get]
    exact get_congr rfl (by simpa using (mul_add_mod_sub hle).symm) _ _

/-- Iterated repetition multiplies exponents: `(a.repeat β).repeat δ = a.repeat (β * δ)`. -/
@[simp, grind =]
theorem repeat_mul {α : Type u} (a : Seq.{u, v} α) (β δ : Ordinal.{v}) :
    (a.repeat β).repeat δ = a.repeat (β * δ) := by
  apply ext (by simp [mul_assoc]); intro ξ hξ₁ hξ₂; rw [repeat_get, repeat_get, repeat_get]
  exact get_congr rfl (by simpa using Ordinal.mod_mod_of_dvd ξ (dvd_mul_right a.len β)) _ _

/-- Prepending `a` to its $\omega$-fold repetition leaves `a.repeat Ordinal.omega0` invariant
(via `1 + ω = ω`). -/
@[simp, grind =]
theorem append_repeat_omega0 {α : Type u} (a : Seq.{u, v} α) :
    a.append (a.repeat Ordinal.omega0) = a.repeat Ordinal.omega0 := by
  by_cases ha : 0 < a.len
  · have hlen : a.len + a.len * Ordinal.omega0 = a.len * Ordinal.omega0 := by
      nth_rw 1 [← mul_one a.len]; rw [← mul_add, Ordinal.one_add_omega0]
    apply ext (by simpa using hlen); intro ξ hξ₁ hξ₂; rw [repeat_get]
    by_cases hlt : ξ < a.len
    · rw [append_get_left a _ hlt]; exact get_congr rfl (Ordinal.mod_eq_of_lt hlt).symm _ _
    · have hle : a.len ≤ ξ := not_lt.mp hlt
      rw [append_get_right a _ hle, repeat_get]
      exact get_congr rfl
        (by simpa [mul_one] using (mul_add_mod_sub (c := 1) (by simpa using hle)).symm) _ _
  · have ha0 : a = empty := len_eq_zero_iff.mp (nonpos_iff_eq_zero.mp (not_lt.mp ha))
    subst ha0; simp

/-- Indexing `a.repeat Ordinal.omega0` at block `n : ℕ` and offset `i < a.len` returns
`a.get i hi`. -/
theorem repeat_omega0_get {α : Type u} (a : Seq.{u, v} α) (n : ℕ) {i : Ordinal.{v}}
    (hi : i < a.len) {hξ : a.len * (n : Ordinal.{v}) + i < (a.repeat Ordinal.omega0).len} :
    (a.repeat Ordinal.omega0).get (a.len * (n : Ordinal.{v}) + i) hξ = a.get i hi :=
  repeat_get_mul_add a hi

end FlattenRepeat

section CommonPrefixSplit

/-- Well-ordering common-prefix decomposition: any two distinct sequences `a ≠ b` admit a common
prefix `p` and residual suffixes `a'`, `b'` with `a = p.append a'`, `b = p.append b'`, where
either one suffix is empty and the other has positive length, or both have positive length and
disagree at index $0$. -/
theorem exists_common_prefix_split {α : Type u} {a b : Seq.{u, v} α} (hne : a ≠ b) :
    ∃ p a' b' : Seq.{u, v} α,
      a = p.append a' ∧ b = p.append b' ∧
        ((a' = empty ∧ 0 < b'.len) ∨ (b' = empty ∧ 0 < a'.len) ∨
          (∃ (ha : 0 < a'.len) (hb : 0 < b'.len), a'.get 0 ha ≠ b'.get 0 hb)) := by
  -- Step 1: Take the least ordinal `γ = sInf S` where `a` and `b` fail to both exist and agree.
  let S : Set Ordinal.{v} :=
    {i : Ordinal.{v} | ¬ ∃ (ha : i < a.len) (hb : i < b.len), a.get i ha = b.get i hb}
  have hS_ne : S.Nonempty := ⟨min a.len b.len, fun ⟨ha, hb, _⟩ ↦ lt_irrefl _ (lt_min ha hb)⟩
  let γ : Ordinal.{v} := sInf S
  have hγ_mem : γ ∈ S := csInf_mem hS_ne
  have hγ_le_min : γ ≤ min a.len b.len :=
    csInf_le (OrderBot.bddBelow S) fun ⟨ha, hb, _⟩ ↦ lt_irrefl _ (lt_min ha hb)
  have hγ_a : γ ≤ a.len := hγ_le_min.trans (min_le_left _ _)
  have hγ_b : γ ≤ b.len := hγ_le_min.trans (min_le_right _ _)
  -- Step 2: Reconstruct `a` and `b` around the common prefix `p = a.take γ = b.take γ`.
  have hp_eq : a.take γ = b.take γ := by
    apply ext (by rw [len_take, len_take, min_eq_left hγ_a, min_eq_left hγ_b])
    intro i hi₁ _
    have hi_not_mem : i ∉ S :=
      fun hmem ↦ (not_le_of_gt (lt_of_lt_of_le hi₁ (min_le_left _ _)))
        (csInf_le (OrderBot.bddBelow S) hmem)
    dsimp only [S] at hi_not_mem
    change ¬ ¬ ∃ (ha : i < a.len) (hb : i < b.len), a.get i ha = b.get i hb at hi_not_mem
    push Not at hi_not_mem
    exact hi_not_mem.choose_spec.choose_spec
  refine ⟨a.take γ, a.suffix γ, b.suffix γ, (take_append_suffix a hγ_a).symm,
    hp_eq ▸ (take_append_suffix b hγ_b).symm, ?_⟩
  -- Step 3: Classify the residual suffixes `a.suffix γ` and `b.suffix γ` using `a ≠ b` and `γ ∈ S`.
  by_cases ha' : a.suffix γ = empty
  · have hb' : b.suffix γ ≠ empty := fun hb' ↦ hne <| by
      calc a = (a.take γ).append (a.suffix γ) := (take_append_suffix a hγ_a).symm
        _ = b.take γ := by rw [ha', append_empty, hp_eq]
        _ = (b.take γ).append (b.suffix γ) := by rw [hb', append_empty]
        _ = b := take_append_suffix b hγ_b
    exact Or.inl ⟨ha', ne_empty_iff_len_pos.mp hb'⟩
  · by_cases hb' : b.suffix γ = empty
    · exact Or.inr (Or.inl ⟨hb', ne_empty_iff_len_pos.mp ha'⟩)
    · have ha_pos : 0 < (a.suffix γ).len := ne_empty_iff_len_pos.mp ha'
      have hb_pos : 0 < (b.suffix γ).len := ne_empty_iff_len_pos.mp hb'
      refine Or.inr (Or.inr ⟨ha_pos, hb_pos, fun h0 ↦ hγ_mem ?_⟩)
      have ha_lt : γ < a.len := by simpa [add_zero] using Ordinal.lt_sub.mp ha_pos
      have hb_lt : γ < b.len := by simpa [add_zero] using Ordinal.lt_sub.mp hb_pos
      rw [suffix_get, suffix_get] at h0
      exact ⟨ha_lt, hb_lt,
        (get_congr rfl (add_zero γ).symm ha_lt _).trans
          (h0.trans (get_congr rfl (add_zero γ) _ hb_lt))⟩

end CommonPrefixSplit

section Witnesses

/-- Concrete $\omega$-absorption witness on `Seq ℕ`: prepending `singleton 0` to
`(singleton 0).repeat Ordinal.omega0` leaves it unchanged. -/
theorem singleton_zero_append_repeat_omega0 :
    (singleton (0 : ℕ) : Seq.{0, v} ℕ).append ((singleton 0).repeat Ordinal.omega0) =
      (singleton 0).repeat Ordinal.omega0 := append_repeat_omega0 (singleton 0)

/-- Negative witness showing `Ordinal.Seq.append` is not right-cancellative on `Seq ℕ`. -/
theorem not_append_right_cancel_nat :
    ∃ a b c : Seq.{0, v} ℕ, a ≠ b ∧ a.append c = b.append c :=
  ⟨singleton 0, empty, (singleton 0).repeat Ordinal.omega0, singleton_ne_empty 0,
    by rw [singleton_zero_append_repeat_omega0, empty_append]⟩

/-- Distinctness of `(singleton 0).append (singleton 1)` and `(singleton 1).append (singleton 0)`
in `Seq ℕ`. -/
theorem append_singleton_zero_one_ne :
    ((singleton (0 : ℕ) : Seq.{0, v} ℕ).append (singleton 1)) ≠
      (singleton 1).append (singleton 0) := by
  intro h
  have h0 := get_congr h rfl
    (by simp : 0 < ((singleton (0 : ℕ) : Seq.{0, v} ℕ).append (singleton 1)).len)
    (by simp : 0 < ((singleton (1 : ℕ) : Seq.{0, v} ℕ).append (singleton 0)).len)
  simp at h0

/-- Negative witness showing `Ordinal.Seq.append` is non-commutative on `Seq ℕ`. -/
theorem append_not_comm_nat :
    ∃ a b : Seq.{0, v} ℕ, a.append b ≠ b.append a :=
  ⟨singleton 0, singleton 1, append_singleton_zero_one_ne⟩

/-- Sharpness witness for `Ordinal.Seq.suffix_append_left`: when `a.len < β`,
`(a.append b).suffix β` need not equal `(a.suffix β).append b`. -/
theorem suffix_append_left_not_of_gt_nat :
    ∃ (a b : Seq.{0, v} ℕ) (β : Ordinal.{v}),
      a.len < β ∧ (a.append b).suffix β ≠ (a.suffix β).append b := by
  refine ⟨singleton 0, singleton 1, 2, one_lt_two, fun h ↦ zero_ne_one (by
    simpa only [len_suffix, len_append, len_singleton, one_add_one_eq_two, Ordinal.sub_self,
      Ordinal.sub_eq_zero_iff_le.mpr one_le_two, zero_add] using congrArg len h)⟩

/-- Sharpness witness for `Ordinal.Seq.suffix_cons`: `(cons x a).suffix (β + 1)` need not equal
`a.suffix β` when `β = Ordinal.omega0`. -/
theorem suffix_cons_add_one_ne_nat :
    ∃ (x : ℕ) (a : Seq.{0, v} ℕ) (β : Ordinal.{v}),
      (cons x a).suffix (β + 1) ≠ a.suffix β := by
  refine ⟨0, (singleton (0 : ℕ) : Seq.{0, v} ℕ).repeat (Ordinal.omega0 + 1),
    Ordinal.omega0, fun h ↦ zero_ne_one (by
      simpa only [len_suffix, len_cons, len_repeat, len_singleton, one_mul, ← add_assoc,
        Ordinal.one_add_omega0, Ordinal.sub_self, Ordinal.add_sub_cancel] using congrArg len h)⟩

end Witnesses

end Seq

end Ordinal
