module

public import PaperLib.Computability.AutomaticSequence.ThueMorse

/-!
# General Prolongable Word Morphisms and the Morphic Sequence Taxonomy

This module develops general word morphisms `Computability.WordMorphism α` on free monoids `List α`
(`expandWord`, `id`, `comp`, `pow`, `IsNonErasing`, `IsUniform`), prolongable finite iterates
`iterWord`, infinite fixed points `fixedPoint`, the infinite-word concatenation action `mapSeq`
with unique fixed-point characterization and identity sharpness, the five-level morphic sequence
taxonomy (`IsMorphic`, `IsKUniformlyMorphic`, `IsUniformlyMorphic`, `IsPurelyMorphic`,
`IsKPurelyMorphic`), bridges to `TauCeti.UniformMorphism` and `TauCeti.IsAutomatic`, the
power-prefix proliferation criterion, and concrete separation witnesses (`thueMorse` vs
`fun n ↦ decide (n = 1)`).

## Main declarations

- `Computability.WordMorphism`, `Computability.WordMorphism.expandWord`,
  `Computability.WordMorphism.id`, `Computability.WordMorphism.comp`,
  `Computability.WordMorphism.pow`, `Computability.WordMorphism.IsNonErasing`,
  `Computability.WordMorphism.IsUniform`.
- `Computability.WordMorphism.IsProlongable`,
  `Computability.WordMorphism.IsProlongable.tailWord`,
  `Computability.WordMorphism.isProlongable_iff_length_and_head`,
  `Computability.WordMorphism.iterWord`, `Computability.WordMorphism.fixedPoint`,
  `Computability.WordMorphism.mapSeq`, `Computability.WordMorphism.mapEquiv`.
- `Computability.WordMorphism.IsProlongable.add_one_le_length_iterWord`,
  `Computability.WordMorphism.IsProlongable.iterWord_isPrefix_of_le`,
  `Computability.WordMorphism.IsProlongable.getElem_iterWord`,
  `Computability.WordMorphism.IsProlongable.mapSeq_fixedPoint`,
  `Computability.WordMorphism.IsProlongable.eq_fixedPoint_of_mapSeq_eq`,
  `Computability.WordMorphism.mapSeq_id`.
- `Computability.IsMorphic`, `Computability.IsKUniformlyMorphic`,
  `Computability.IsUniformlyMorphic`, `Computability.IsPurelyMorphic`,
  `Computability.IsKPurelyMorphic`.
- `Computability.WordMorphism.ofUniformMorphism`,
  `Computability.isKUniformlyMorphic_iff_isAutomatic`,
  `Computability.isKPurelyMorphic_iff_exists_uniformMorphism`,
  `Computability.isPurelyMorphic_comp_equiv_iff`,
  `Computability.IsPurelyMorphic.exists_length_ge_replicate_flatten_prefix`.
- `Computability.isKPurelyMorphic_thueMorse`, `Computability.isPurelyMorphic_thueMorse`,
  `Computability.isKUniformlyMorphic_decide_eq_one`,
  `Computability.not_isPurelyMorphic_decide_eq_one`.

## References

* Antoine Abram, Yining Hu, Shuo Li, *Block-counting sequences are not purely morphic*,
  arXiv:2304.14595 (2023) (source licensed under CC BY 4.0).
-/

public section

universe u v

namespace Computability

open TauCeti

/-- A **word morphism** on an alphabet `α`, specified by its finite word image `letterImage a` on
each letter `a : α` and extending to a monoid endomorphism of `List α` via `expandWord`. -/
@[ext]
structure WordMorphism (α : Type u) where
  /-- The finite word assigned to each letter `a : α`. -/
  letterImage : α → List α

namespace WordMorphism

section WordAction

variable {α : Type u} {β : Type v}

/-- Free-monoid endomorphism `List α → List α` induced by `φ`, concatenating `φ.letterImage a`
across the letters `a` of `w`. -/
def expandWord (φ : WordMorphism α) (w : List α) : List α := w.flatMap φ.letterImage

theorem expandWord_def (φ : WordMorphism α) (w : List α) :
    φ.expandWord w = w.flatMap φ.letterImage := (rfl)

@[simp, grind =]
theorem expandWord_nil (φ : WordMorphism α) : φ.expandWord [] = [] := (rfl)

@[simp, grind =]
theorem expandWord_cons (φ : WordMorphism α) (a : α) (w : List α) :
    φ.expandWord (a :: w) = φ.letterImage a ++ φ.expandWord w := (rfl)

/-- Expanding a singleton word `[a]` yields `φ.letterImage a`. -/
theorem expandWord_singleton (φ : WordMorphism α) (a : α) :
    φ.expandWord [a] = φ.letterImage a := by simp

/-- Word expansion is a monoid endomorphism of `List α` under concatenation. -/
@[simp, grind =]
theorem expandWord_append (φ : WordMorphism α) (u v : List α) :
    φ.expandWord (u ++ v) = φ.expandWord u ++ φ.expandWord v := by simp [expandWord_def]

/-- Expanding an `r`-th word power `(List.replicate r u).flatten` yields the `r`-th word power of
`φ.expandWord u`. -/
@[simp, grind =]
theorem expandWord_replicate_flatten (φ : WordMorphism α) (r : ℕ) (u : List α) :
    φ.expandWord ((List.replicate r u).flatten) =
      (List.replicate r (φ.expandWord u)).flatten := by
  induction r with
  | zero => simp
  | succ r ih => simp [List.replicate_succ, ih]

private lemma expandWord_isPrefix_of_isPrefix (φ : WordMorphism α) {u v : List α} (h : u <+: v) :
    φ.expandWord u <+: φ.expandWord v := by
  rcases h with ⟨t, rfl⟩
  exact ⟨φ.expandWord t, (φ.expandWord_append u t).symm⟩

private lemma expandWord_iterate_append (φ : WordMorphism α) (m : ℕ) (u v : List α) :
    φ.expandWord^[m] (u ++ v) = φ.expandWord^[m] u ++ φ.expandWord^[m] v := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply', ih, expandWord_append]

private lemma expandWord_iterate_replicate_flatten (φ : WordMorphism α) (m r : ℕ) (u : List α) :
    φ.expandWord^[m] ((List.replicate r u).flatten) =
      (List.replicate r (φ.expandWord^[m] u)).flatten := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply', ih, expandWord_replicate_flatten]

/-- The identity word morphism on `α`, sending each letter `a` to `[a]`. -/
def id : WordMorphism α := ⟨fun a ↦ [a]⟩

theorem id_def : (WordMorphism.id : WordMorphism α) = ⟨fun a ↦ [a]⟩ := (rfl)

@[simp, grind =]
theorem id_letterImage (a : α) : (WordMorphism.id : WordMorphism α).letterImage a = [a] := (rfl)

@[simp, grind =]
theorem expandWord_id (w : List α) : (WordMorphism.id : WordMorphism α).expandWord w = w := by
  induction w with
  | nil => rfl
  | cons a u ih => simp [ih]

/-- Composition `ψ.comp φ` of two word morphisms on `α`, expanding each `φ.letterImage a` by `ψ`. -/
def comp (ψ φ : WordMorphism α) : WordMorphism α := ⟨fun a ↦ ψ.expandWord (φ.letterImage a)⟩

theorem comp_def (ψ φ : WordMorphism α) :
    ψ.comp φ = ⟨fun a ↦ ψ.expandWord (φ.letterImage a)⟩ := (rfl)

@[simp, grind =]
theorem comp_letterImage (ψ φ : WordMorphism α) (a : α) :
    (ψ.comp φ).letterImage a = ψ.expandWord (φ.letterImage a) := (rfl)

@[simp, grind =]
theorem expandWord_comp (ψ φ : WordMorphism α) (w : List α) :
    (ψ.comp φ).expandWord w = ψ.expandWord (φ.expandWord w) := by
  induction w with
  | nil => rfl
  | cons a u ih => simp [ih]

/-- Associativity of word morphism composition. -/
theorem comp_assoc (χ ψ φ : WordMorphism α) : (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := by
  ext a; simp

@[simp, grind =]
theorem id_comp (φ : WordMorphism α) : (WordMorphism.id).comp φ = φ := by ext a; simp

@[simp, grind =]
theorem comp_id (φ : WordMorphism α) : φ.comp WordMorphism.id = φ := by ext a; simp

/-- The `m`-th iterate `φ.pow m` of a word morphism `φ : WordMorphism α`. -/
def pow (φ : WordMorphism α) : ℕ → WordMorphism α
  | 0 => WordMorphism.id
  | m + 1 => φ.comp (φ.pow m)

@[simp, grind =]
theorem pow_zero (φ : WordMorphism α) : φ.pow 0 = WordMorphism.id := (rfl)

/-- Successor recursion for `WordMorphism.pow`. -/
theorem pow_succ (φ : WordMorphism α) (m : ℕ) : φ.pow (m + 1) = φ.comp (φ.pow m) := (rfl)

@[simp, grind =]
theorem expandWord_pow (φ : WordMorphism α) (m : ℕ) (w : List α) :
    (φ.pow m).expandWord w = φ.expandWord^[m] w := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, expandWord_comp, ih, Function.iterate_succ_apply']

/-- Letter image of `φ.pow m` at `a` equals `φ.expandWord^[m] [a]`. -/
theorem letterImage_pow (φ : WordMorphism α) (m : ℕ) (a : α) :
    (φ.pow m).letterImage a = φ.expandWord^[m] [a] := by
  rw [← expandWord_singleton, expandWord_pow]

/-- A word morphism `φ` is **non-erasing** if `φ.letterImage a ≠ []` for every `a : α`. -/
def IsNonErasing (φ : WordMorphism α) : Prop := ∀ a, φ.letterImage a ≠ []

theorem isNonErasing_def (φ : WordMorphism α) :
    φ.IsNonErasing = ∀ a, φ.letterImage a ≠ [] := (rfl)

@[simp, grind =]
theorem isNonErasing_iff (φ : WordMorphism α) :
    φ.IsNonErasing ↔ ∀ a, φ.letterImage a ≠ [] := Iff.rfl

/-- A non-erasing morphism never shortens finite words: `w.length ≤ (φ.expandWord w).length`. -/
theorem IsNonErasing.length_expandWord_ge {φ : WordMorphism α} (hφ : φ.IsNonErasing)
    (w : List α) : w.length ≤ (φ.expandWord w).length := by
  induction w with
  | nil => simp
  | cons a u ih =>
    rw [expandWord_cons, List.length_append, List.length_cons]
    have ha : 0 < (φ.letterImage a).length := List.length_pos_iff.mpr (hφ a)
    omega

/-- Iterating a non-erasing morphism never shortens finite words. -/
theorem IsNonErasing.length_iterate_expandWord_ge {φ : WordMorphism α} (hφ : φ.IsNonErasing)
    (m : ℕ) (w : List α) : w.length ≤ (φ.expandWord^[m] w).length := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (hφ.length_expandWord_ge _)

/-- A non-erasing morphism maps nonempty words to nonempty words. -/
theorem IsNonErasing.expandWord_ne_nil {φ : WordMorphism α} (hφ : φ.IsNonErasing) {w : List α}
    (hw : w ≠ []) : φ.expandWord w ≠ [] :=
  List.length_pos_iff.mp (Nat.lt_of_lt_of_le (List.length_pos_iff.mpr hw)
    (hφ.length_expandWord_ge w))

/-- The identity word morphism is non-erasing. -/
theorem isNonErasing_id : (WordMorphism.id : WordMorphism α).IsNonErasing :=
  fun _ ↦ List.cons_ne_nil _ _

/-- Composition of non-erasing morphisms is non-erasing. -/
theorem IsNonErasing.comp {ψ φ : WordMorphism α} (hψ : ψ.IsNonErasing) (hφ : φ.IsNonErasing) :
    (ψ.comp φ).IsNonErasing := fun a ↦ hψ.expandWord_ne_nil (hφ a)

/-- Every natural power `φ.pow m` of a non-erasing morphism is non-erasing. -/
theorem IsNonErasing.pow {φ : WordMorphism α} (hφ : φ.IsNonErasing) (m : ℕ) :
    (φ.pow m).IsNonErasing := by
  induction m with
  | zero => exact isNonErasing_id
  | succ m ih => exact hφ.comp ih

/-- A word morphism `φ` is **`k`-uniform** if `(φ.letterImage a).length = k` for every `a : α`. -/
def IsUniform (k : ℕ) (φ : WordMorphism α) : Prop := ∀ a, (φ.letterImage a).length = k

theorem isUniform_def (k : ℕ) (φ : WordMorphism α) :
    φ.IsUniform k = ∀ a, (φ.letterImage a).length = k := (rfl)

@[simp, grind =]
theorem isUniform_iff (k : ℕ) (φ : WordMorphism α) :
    φ.IsUniform k ↔ ∀ a, (φ.letterImage a).length = k := Iff.rfl

/-- Expanding a word `w` under a `k`-uniform morphism multiplies its length by `k`. -/
theorem IsUniform.length_expandWord {k : ℕ} {φ : WordMorphism α} (hφ : φ.IsUniform k)
    (w : List α) : (φ.expandWord w).length = k * w.length := by
  induction w with
  | nil => simp
  | cons a u ih =>
    rw [expandWord_cons, List.length_append, hφ a, ih, List.length_cons]; ring

/-- Every `k`-uniform morphism with `1 ≤ k` is non-erasing. -/
theorem IsUniform.isNonErasing {k : ℕ} {φ : WordMorphism α} (hk : 1 ≤ k) (hφ : φ.IsUniform k) :
    φ.IsNonErasing :=
  fun a ↦ List.length_pos_iff.mp (by rw [hφ a]; omega)

/-- The identity word morphism is `1`-uniform. -/
theorem isUniform_id : (WordMorphism.id : WordMorphism α).IsUniform 1 := fun _ ↦ rfl

end WordAction

section ProlongableAndFixedPoint

variable {α : Type u} {β : Type v}

private lemma isPrefix_getElem {u v : List α} (h : u <+: v) {n : ℕ} (hn : n < u.length) :
    v[n]'(Nat.lt_of_lt_of_le hn h.length_le) = u[n] := by
  rcases h with ⟨t, rfl⟩; exact List.getElem_append_left hn

private lemma range_isPrefix_of_le {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    List.range m₁ <+: List.range m₂ := by
  have htake : (List.range m₂).take m₁ = List.range m₁ := by
    rw [List.take_range, Nat.min_eq_left h]
  rw [← htake]; exact List.take_prefix m₁ (List.range m₂)

/-- A word morphism `φ` is **prolongable** at `a₀ : α` if `φ` is non-erasing and `φ.letterImage a₀`
has the form `a₀ :: u` for a nonempty word `u ≠ []`. -/
def IsProlongable (φ : WordMorphism α) (a₀ : α) : Prop :=
  φ.IsNonErasing ∧ ∃ u : List α, u ≠ [] ∧ φ.letterImage a₀ = a₀ :: u

theorem isProlongable_def (φ : WordMorphism α) (a₀ : α) :
    φ.IsProlongable a₀ =
      (φ.IsNonErasing ∧ ∃ u : List α, u ≠ [] ∧ φ.letterImage a₀ = a₀ :: u) := (rfl)

/-- Unfolding equivalence for `WordMorphism.IsProlongable`. -/
theorem isProlongable_iff (φ : WordMorphism α) (a₀ : α) :
    φ.IsProlongable a₀ ↔
      φ.IsNonErasing ∧ ∃ u : List α, u ≠ [] ∧ φ.letterImage a₀ = a₀ :: u := Iff.rfl

/-- Every prolongable morphism is non-erasing. -/
theorem IsProlongable.isNonErasing {φ : WordMorphism α} {a₀ : α} (hφ : φ.IsProlongable a₀) :
    φ.IsNonErasing := hφ.1

/-- The nonempty suffix `u` in `φ.letterImage a₀ = a₀ :: u` for a prolongable morphism `φ`. -/
noncomputable def IsProlongable.tailWord {φ : WordMorphism α} {a₀ : α}
    (hφ : φ.IsProlongable a₀) : List α := hφ.2.choose

/-- The prolongability suffix `hφ.tailWord` is nonempty. -/
theorem IsProlongable.tailWord_ne_nil {φ : WordMorphism α} {a₀ : α}
    (hφ : φ.IsProlongable a₀) : hφ.tailWord ≠ [] := hφ.2.choose_spec.1

/-- Decomposition `φ.letterImage a₀ = a₀ :: hφ.tailWord` at the prolongable letter `a₀`. -/
theorem IsProlongable.letterImage_eq_cons_tailWord {φ : WordMorphism α} {a₀ : α}
    (hφ : φ.IsProlongable a₀) : φ.letterImage a₀ = a₀ :: hφ.tailWord := hφ.2.choose_spec.2

/-- Length-and-head criterion for prolongability: `φ` is prolongable at `a₀` iff `φ` is
non-erasing, `2 ≤ (φ.letterImage a₀).length`, and `(φ.letterImage a₀)[0]? = some a₀`. -/
theorem isProlongable_iff_length_and_head (φ : WordMorphism α) (a₀ : α) :
    φ.IsProlongable a₀ ↔
      φ.IsNonErasing ∧ 2 ≤ (φ.letterImage a₀).length ∧ (φ.letterImage a₀)[0]? = some a₀ := by
  constructor
  · rintro ⟨hne, u, hu, hcons⟩
    have hu_pos : 0 < u.length := List.length_pos_iff.mpr hu
    refine ⟨hne, ?_, ?_⟩
    · rw [hcons, List.length_cons]
      omega
    · simp [hcons]
  · rintro ⟨hne, hlen, hhead⟩
    cases hL : φ.letterImage a₀ with
    | nil =>
      rw [hL] at hlen
      simp at hlen
    | cons b u =>
      rw [hL] at hlen hhead
      simp only [List.length_cons, List.getElem?_cons_zero, Option.some.injEq] at hlen hhead
      subst hhead
      exact ⟨hne, u, List.length_pos_iff.mp (by omega), hL⟩

/-- The `m`-th iterated prefix word `φ.expandWord^[m] [a₀]` generated by `φ` from `a₀`. -/
def iterWord (φ : WordMorphism α) (a₀ : α) (m : ℕ) : List α := φ.expandWord^[m] [a₀]

theorem iterWord_def (φ : WordMorphism α) (a₀ : α) (m : ℕ) :
    φ.iterWord a₀ m = φ.expandWord^[m] [a₀] := (rfl)

@[simp, grind =]
theorem iterWord_zero (φ : WordMorphism α) (a₀ : α) : φ.iterWord a₀ 0 = [a₀] := (rfl)

/-- The first iterated prefix word is `φ.letterImage a₀`. -/
theorem iterWord_one (φ : WordMorphism α) (a₀ : α) :
    φ.iterWord a₀ 1 = φ.letterImage a₀ := by simp [iterWord_def]

/-- Applying `φ.expandWord` to `φ.iterWord a₀ m` yields `φ.iterWord a₀ (m + 1)`. -/
theorem iterWord_succ (φ : WordMorphism α) (a₀ : α) (m : ℕ) :
    φ.iterWord a₀ (m + 1) = φ.expandWord (φ.iterWord a₀ m) :=
  Function.iterate_succ_apply' φ.expandWord m [a₀]

/-- Alternative unfolding `φ.iterWord a₀ (m + 1) = φ.expandWord^[m] (φ.letterImage a₀)`. -/
theorem iterWord_succ' (φ : WordMorphism α) (a₀ : α) (m : ℕ) :
    φ.iterWord a₀ (m + 1) = φ.expandWord^[m] (φ.letterImage a₀) := by
  rw [iterWord_def, Function.iterate_succ_apply, expandWord_singleton]

/-- Prefix-append decomposition `W_{m+1} = W_m ++ φ^m(u)` for a prolongable morphism `φ`. -/
theorem IsProlongable.iterWord_succ_eq_append {φ : WordMorphism α} {a₀ : α}
    (hφ : φ.IsProlongable a₀) (m : ℕ) :
    φ.iterWord a₀ (m + 1) = φ.iterWord a₀ m ++ φ.expandWord^[m] hφ.tailWord := by
  rw [iterWord_succ', hφ.letterImage_eq_cons_tailWord, ← List.singleton_append,
    expandWord_iterate_append, ← iterWord_def]

/-- Consecutive iterated words of a prolongable morphism satisfy `W_m <+: W_{m+1}`. -/
theorem IsProlongable.iterWord_isPrefix_succ {φ : WordMorphism α} {a₀ : α}
    (hφ : φ.IsProlongable a₀) (m : ℕ) : φ.iterWord a₀ m <+: φ.iterWord a₀ (m + 1) :=
  ⟨φ.expandWord^[m] hφ.tailWord, (hφ.iterWord_succ_eq_append m).symm⟩

/-- Monotonicity of iterated prefix words: `m₁ ≤ m₂` implies `W_{m₁} <+: W_{m₂}`. -/
theorem IsProlongable.iterWord_isPrefix_of_le {φ : WordMorphism α} {a₀ : α}
    (hφ : φ.IsProlongable a₀) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    φ.iterWord a₀ m₁ <+: φ.iterWord a₀ m₂ := by
  induction h with
  | refl => exact List.prefix_rfl
  | @step k _ ih => exact ih.trans (hφ.iterWord_isPrefix_succ k)

/-- Strict length growth of iterated words: `m + 1 ≤ (φ.iterWord a₀ m).length` for every `m : ℕ`. -/
theorem IsProlongable.add_one_le_length_iterWord {φ : WordMorphism α} {a₀ : α}
    (hφ : φ.IsProlongable a₀) (m : ℕ) : m + 1 ≤ (φ.iterWord a₀ m).length := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [hφ.iterWord_succ_eq_append m, List.length_append]
    have htail_pos : 1 ≤ hφ.tailWord.length := List.length_pos_iff.mpr hφ.tailWord_ne_nil
    have hiter_ge := hφ.isNonErasing.length_iterate_expandWord_ge m hφ.tailWord
    omega

/-- The infinite fixed-point sequence `ℕ → α` of a prolongable word morphism `φ` at `a₀`, reading
the stabilized `n`-th letter from `φ.iterWord a₀ (n + 1)`. -/
def fixedPoint {φ : WordMorphism α} {a₀ : α} (hφ : φ.IsProlongable a₀) (n : ℕ) : α :=
  (φ.iterWord a₀ (n + 1))[n]'(by have := hφ.add_one_le_length_iterWord (n + 1); omega)

theorem fixedPoint_def {φ : WordMorphism α} {a₀ : α} (hφ : φ.IsProlongable a₀) (n : ℕ) :
    φ.fixedPoint hφ n =
      (φ.iterWord a₀ (n + 1))[n]'(by have := hφ.add_one_le_length_iterWord (n + 1); omega) :=
  (rfl)

private lemma fixedPoint_congr {φ₁ φ₂ : WordMorphism α} {a₀ : α} (h : φ₁ = φ₂)
    (h₁ : φ₁.IsProlongable a₀) (h₂ : φ₂.IsProlongable a₀) (n : ℕ) :
    φ₁.fixedPoint h₁ n = φ₂.fixedPoint h₂ n := by subst h; rfl

/-- Coordinate stabilization: for every `m : ℕ` and `n < (φ.iterWord a₀ m).length`, the `n`-th
symbol of `φ.iterWord a₀ m` equals `φ.fixedPoint hφ n`. -/
theorem IsProlongable.getElem_iterWord {φ : WordMorphism α} {a₀ : α} (hφ : φ.IsProlongable a₀)
    (m : ℕ) {n : ℕ} (hn : n < (φ.iterWord a₀ m).length) :
    (φ.iterWord a₀ m)[n] = φ.fixedPoint hφ n := by
  rcases le_total m (n + 1) with hle | hge
  · exact (isPrefix_getElem (hφ.iterWord_isPrefix_of_le hle) hn).symm
  · have hn_succ : n < (φ.iterWord a₀ (n + 1)).length := by
      have := hφ.add_one_le_length_iterWord (n + 1); omega
    exact isPrefix_getElem (hφ.iterWord_isPrefix_of_le hge) hn_succ

/-- Initial value of the morphic fixed point: `φ.fixedPoint hφ 0 = a₀`. -/
@[simp, grind =]
theorem fixedPoint_zero {φ : WordMorphism α} {a₀ : α} (hφ : φ.IsProlongable a₀) :
    φ.fixedPoint hφ 0 = a₀ := by
  simpa using (hφ.getElem_iterWord 0 (n := 0) (by simp)).symm

/-- The initial prefix of `φ.fixedPoint hφ` of length `(φ.iterWord a₀ m).length` equals
`φ.iterWord a₀ m`. -/
theorem IsProlongable.map_range_fixedPoint_iterWord {φ : WordMorphism α} {a₀ : α}
    (hφ : φ.IsProlongable a₀) (m : ℕ) :
    (List.range (φ.iterWord a₀ m).length).map (φ.fixedPoint hφ) = φ.iterWord a₀ m :=
  List.ext_getElem (by simp) fun n _ hn₂ ↦ by simp [hφ.getElem_iterWord m hn₂]

/-- Infinite-word concatenation action `A^ℕ → A^ℕ` of a non-erasing word morphism `φ`, mapping
`b : ℕ → α` to `φ(b 0) φ(b 1) φ(b 2) ⋯`. -/
def mapSeq {φ : WordMorphism α} (hne : φ.IsNonErasing) (b : ℕ → α) (n : ℕ) : α :=
  (φ.expandWord ((List.range (n + 1)).map b))[n]'(by
    have := hne.length_expandWord_ge ((List.range (n + 1)).map b)
    rw [List.length_map, List.length_range] at this; omega)

theorem mapSeq_def {φ : WordMorphism α} (hne : φ.IsNonErasing) (b : ℕ → α) (n : ℕ) :
    φ.mapSeq hne b n =
      (φ.expandWord ((List.range (n + 1)).map b))[n]'(by
        have := hne.length_expandWord_ge ((List.range (n + 1)).map b)
        rw [List.length_map, List.length_range] at this; omega) := (rfl)

/-- Every expanded finite prefix `φ.expandWord ((List.range N).map b)` agrees coordinatewise with
`φ.mapSeq hne b`. -/
theorem IsNonErasing.getElem_expandWord_map_range {φ : WordMorphism α} (hne : φ.IsNonErasing)
    (b : ℕ → α) (N : ℕ) {n : ℕ} (hn : n < (φ.expandWord ((List.range N).map b)).length) :
    (φ.expandWord ((List.range N).map b))[n] = φ.mapSeq hne b n := by
  rcases le_total N (n + 1) with hle | hge
  · exact (isPrefix_getElem
      (φ.expandWord_isPrefix_of_isPrefix ((range_isPrefix_of_le hle).map b)) hn).symm
  · have hn_succ : n < (φ.expandWord ((List.range (n + 1)).map b)).length := by
      have := hne.length_expandWord_ge ((List.range (n + 1)).map b)
      rw [List.length_map, List.length_range] at this; omega
    exact isPrefix_getElem
      (φ.expandWord_isPrefix_of_isPrefix ((range_isPrefix_of_le hge).map b)) hn_succ

/-- Prefix agreement of `φ.mapSeq hne b`: the initial segment of `φ.mapSeq hne b` of length
`(φ.expandWord ((List.range N).map b)).length` equals `φ.expandWord ((List.range N).map b)`. -/
theorem IsNonErasing.map_range_mapSeq_expandWord {φ : WordMorphism α} (hne : φ.IsNonErasing)
    (b : ℕ → α) (N : ℕ) :
    (List.range (φ.expandWord ((List.range N).map b)).length).map (φ.mapSeq hne b) =
      φ.expandWord ((List.range N).map b) :=
  List.ext_getElem (by simp) fun n _ hn₂ ↦ by simp [hne.getElem_expandWord_map_range b N hn₂]

/-- The infinite sequence `φ.fixedPoint hφ` is a fixed point of `φ.mapSeq hφ.isNonErasing`. -/
theorem IsProlongable.mapSeq_fixedPoint {φ : WordMorphism α} {a₀ : α} (hφ : φ.IsProlongable a₀) :
    φ.mapSeq hφ.isNonErasing (φ.fixedPoint hφ) = φ.fixedPoint hφ := by
  funext n
  let N : ℕ := (φ.iterWord a₀ (n + 1)).length
  have hexp : φ.expandWord ((List.range N).map (φ.fixedPoint hφ)) = φ.iterWord a₀ (n + 2) := by
    rw [hφ.map_range_fixedPoint_iterWord (n + 1), ← iterWord_succ]
  have hn₂ : n < (φ.iterWord a₀ (n + 2)).length := by
    have := hφ.add_one_le_length_iterWord (n + 2); omega
  have hn₁ : n < (φ.expandWord ((List.range N).map (φ.fixedPoint hφ))).length := hexp ▸ hn₂
  exact (hφ.isNonErasing.getElem_expandWord_map_range (φ.fixedPoint hφ) N hn₁).symm.trans
    ((by congr 1 : (φ.expandWord ((List.range N).map (φ.fixedPoint hφ)))[n]'hn₁ =
      (φ.iterWord a₀ (n + 2))[n]'hn₂).trans (hφ.getElem_iterWord (n + 2) hn₂))

/-- **Uniqueness of the prolongable infinite fixed point**: any sequence `b : ℕ → α` starting at
`b 0 = a₀` and fixed by `φ.mapSeq hφ.isNonErasing` equals `φ.fixedPoint hφ`. -/
theorem IsProlongable.eq_fixedPoint_of_mapSeq_eq {φ : WordMorphism α} {a₀ : α}
    (hφ : φ.IsProlongable a₀) {b : ℕ → α} (hb₀ : b 0 = a₀)
    (hfix : φ.mapSeq hφ.isNonErasing b = b) : b = φ.fixedPoint hφ := by
  have hiter (m : ℕ) : (List.range (φ.iterWord a₀ m).length).map b = φ.iterWord a₀ m := by
    induction m with
    | zero => simpa using hb₀
    | succ m ih =>
      have hmap := hφ.isNonErasing.map_range_mapSeq_expandWord b (φ.iterWord a₀ m).length
      rwa [hfix, ih, ← iterWord_succ] at hmap
  funext n
  have hn : n < (φ.iterWord a₀ (n + 1)).length := by
    have := hφ.add_one_le_length_iterWord (n + 1); omega
  have hget := congrArg (fun w : List α ↦ w[n]?) (hiter (n + 1))
  rw [List.getElem?_map, List.getElem?_range hn, Option.map_some, List.getElem?_eq_getElem hn,
    Option.some.injEq] at hget
  exact hget.trans (hφ.getElem_iterWord (n + 1) hn)

/-- Fixed-point characterization of `φ.fixedPoint hφ` under `φ.mapSeq hφ.isNonErasing`. -/
theorem IsProlongable.eq_fixedPoint_iff_mapSeq_eq {φ : WordMorphism α} {a₀ : α}
    (hφ : φ.IsProlongable a₀) {b : ℕ → α} :
    b = φ.fixedPoint hφ ↔ b 0 = a₀ ∧ φ.mapSeq hφ.isNonErasing b = b :=
  ⟨fun hb ↦ hb ▸ ⟨fixedPoint_zero hφ, hφ.mapSeq_fixedPoint⟩,
    fun ⟨hb₀, hfix⟩ ↦ hφ.eq_fixedPoint_of_mapSeq_eq hb₀ hfix⟩

/-- Sharpness of `2 ≤ (φ.letterImage a₀).length` for fixed-point uniqueness: the `1`-uniform
identity morphism `WordMorphism.id` fixes every infinite sequence `b : ℕ → α`. -/
@[simp, grind =]
theorem mapSeq_id (b : ℕ → α) : (WordMorphism.id (α := α)).mapSeq isNonErasing_id b = b := by
  funext n; simp [mapSeq_def]

/-- Conjugate a word morphism `φ : WordMorphism α` along an alphabet equivalence `e : α ≃ β`. -/
def mapEquiv (e : α ≃ β) (φ : WordMorphism α) : WordMorphism β :=
  ⟨fun b ↦ (φ.letterImage (e.symm b)).map e⟩

theorem mapEquiv_def (e : α ≃ β) (φ : WordMorphism α) :
    φ.mapEquiv e = ⟨fun b ↦ (φ.letterImage (e.symm b)).map e⟩ := (rfl)

@[simp, grind =]
theorem mapEquiv_letterImage (e : α ≃ β) (φ : WordMorphism α) (b : β) :
    (φ.mapEquiv e).letterImage b = (φ.letterImage (e.symm b)).map e := (rfl)

private lemma expandWord_mapEquiv (e : α ≃ β) (φ : WordMorphism α) (w : List α) :
    (φ.mapEquiv e).expandWord (w.map e) = (φ.expandWord w).map e := by
  induction w with | nil => rfl | cons a u ih => simp [ih]

private lemma iterWord_mapEquiv (e : α ≃ β) (φ : WordMorphism α) (a₀ : α) (m : ℕ) :
    (φ.mapEquiv e).iterWord (e a₀) m = (φ.iterWord a₀ m).map e := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterWord_succ, ih, expandWord_mapEquiv, ← iterWord_succ]

/-- Conjugating a non-erasing morphism along an equivalence yields a non-erasing morphism. -/
theorem IsNonErasing.mapEquiv {φ : WordMorphism α} (hφ : φ.IsNonErasing) (e : α ≃ β) :
    (φ.mapEquiv e).IsNonErasing := fun b ↦ by simp [hφ (e.symm b)]

/-- Conjugating a `k`-uniform morphism along an equivalence yields a `k`-uniform morphism. -/
theorem IsUniform.mapEquiv {k : ℕ} {φ : WordMorphism α} (hφ : φ.IsUniform k) (e : α ≃ β) :
    (φ.mapEquiv e).IsUniform k := fun b ↦ by simp [hφ (e.symm b)]

/-- Conjugating a prolongable morphism along `e : α ≃ β` preserves prolongability at `e a₀`. -/
theorem IsProlongable.mapEquiv {φ : WordMorphism α} {a₀ : α} (hφ : φ.IsProlongable a₀)
    (e : α ≃ β) : (φ.mapEquiv e).IsProlongable (e a₀) := by
  rcases hφ with ⟨hne, u, hu, hcons⟩
  exact ⟨hne.mapEquiv e, u.map e, by simpa using hu, by simp [hcons]⟩

/-- The fixed point of `φ.mapEquiv e` at `e a₀` equals `e` applied pointwise to `φ.fixedPoint`. -/
theorem fixedPoint_mapEquiv {φ : WordMorphism α} {a₀ : α} (hφ : φ.IsProlongable a₀)
    (e : α ≃ β) (n : ℕ) :
    (φ.mapEquiv e).fixedPoint (hφ.mapEquiv e) n = e (φ.fixedPoint hφ n) := by
  simp only [fixedPoint_def, iterWord_mapEquiv, List.getElem_map]

end ProlongableAndFixedPoint

end WordMorphism

/-! ### Morphic sequence taxonomy -/

section TaxonomyDefs

/-- A sequence `a : ℕ → Δ` is **morphic** if it is the letter-to-letter coding `τ` of the infinite
fixed point of a prolongable word morphism over a finite alphabet. -/
def IsMorphic {Δ : Type u} (a : ℕ → Δ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (φ : WordMorphism α) (a₀ : α) (hφ : φ.IsProlongable a₀)
    (τ : α → Δ), ∀ n, a n = τ (φ.fixedPoint hφ n)

theorem isMorphic_def {Δ : Type u} (a : ℕ → Δ) :
    IsMorphic a =
      ∃ (α : Type) (_ : Fintype α) (φ : WordMorphism α) (a₀ : α) (hφ : φ.IsProlongable a₀)
        (τ : α → Δ), ∀ n, a n = τ (φ.fixedPoint hφ n) := (rfl)

@[simp, grind =]
theorem isMorphic_iff {Δ : Type u} {a : ℕ → Δ} :
    IsMorphic a ↔
      ∃ (α : Type) (_ : Fintype α) (φ : WordMorphism α) (a₀ : α) (hφ : φ.IsProlongable a₀)
        (τ : α → Δ), ∀ n, a n = τ (φ.fixedPoint hφ n) := Iff.rfl

/-- A sequence `a : ℕ → Δ` is **`k`-uniformly morphic** if `2 ≤ k` and `a` is the coding of the
fixed point of a prolongable `k`-uniform word morphism over a finite alphabet. -/
def IsKUniformlyMorphic (k : ℕ) {Δ : Type u} (a : ℕ → Δ) : Prop :=
  2 ≤ k ∧ ∃ (α : Type) (_ : Fintype α) (φ : WordMorphism α) (a₀ : α) (hφ : φ.IsProlongable a₀)
    (τ : α → Δ), φ.IsUniform k ∧ ∀ n, a n = τ (φ.fixedPoint hφ n)

theorem isKUniformlyMorphic_def (k : ℕ) {Δ : Type u} (a : ℕ → Δ) :
    IsKUniformlyMorphic k a =
      (2 ≤ k ∧ ∃ (α : Type) (_ : Fintype α) (φ : WordMorphism α) (a₀ : α)
        (hφ : φ.IsProlongable a₀) (τ : α → Δ),
        φ.IsUniform k ∧ ∀ n, a n = τ (φ.fixedPoint hφ n)) := (rfl)

@[simp, grind =]
theorem isKUniformlyMorphic_iff {k : ℕ} {Δ : Type u} {a : ℕ → Δ} :
    IsKUniformlyMorphic k a ↔
      2 ≤ k ∧ ∃ (α : Type) (_ : Fintype α) (φ : WordMorphism α) (a₀ : α)
        (hφ : φ.IsProlongable a₀) (τ : α → Δ),
        φ.IsUniform k ∧ ∀ n, a n = τ (φ.fixedPoint hφ n) := Iff.rfl

/-- A sequence `a : ℕ → Δ` is **uniformly morphic** if it is `k`-uniformly morphic for some base
`k ≥ 2`. -/
def IsUniformlyMorphic {Δ : Type u} (a : ℕ → Δ) : Prop := ∃ k, IsKUniformlyMorphic k a

theorem isUniformlyMorphic_def {Δ : Type u} (a : ℕ → Δ) :
    IsUniformlyMorphic a = ∃ k, IsKUniformlyMorphic k a := (rfl)

@[simp, grind =]
theorem isUniformlyMorphic_iff {Δ : Type u} {a : ℕ → Δ} :
    IsUniformlyMorphic a ↔ ∃ k, IsKUniformlyMorphic k a := Iff.rfl

/-- A sequence `a : ℕ → α` is **purely morphic** if `a` equals the infinite fixed point of a
word morphism on `α` prolongable at `a 0`. -/
def IsPurelyMorphic {α : Type u} (a : ℕ → α) : Prop :=
  ∃ (φ : WordMorphism α) (hφ : φ.IsProlongable (a 0)), ∀ n, a n = φ.fixedPoint hφ n

theorem isPurelyMorphic_def {α : Type u} (a : ℕ → α) :
    IsPurelyMorphic a =
      ∃ (φ : WordMorphism α) (hφ : φ.IsProlongable (a 0)), ∀ n, a n = φ.fixedPoint hφ n := (rfl)

@[simp, grind =]
theorem isPurelyMorphic_iff {α : Type u} {a : ℕ → α} :
    IsPurelyMorphic a ↔
      ∃ (φ : WordMorphism α) (hφ : φ.IsProlongable (a 0)), ∀ n, a n = φ.fixedPoint hφ n := Iff.rfl

/-- A sequence `a : ℕ → α` is **`k`-purely morphic** if `2 ≤ k` and `a` equals the infinite fixed
point of a `k`-uniform word morphism on `α` prolongable at `a 0`. -/
def IsKPurelyMorphic (k : ℕ) {α : Type u} (a : ℕ → α) : Prop :=
  2 ≤ k ∧ ∃ (φ : WordMorphism α) (hφ : φ.IsProlongable (a 0)),
    φ.IsUniform k ∧ ∀ n, a n = φ.fixedPoint hφ n

theorem isKPurelyMorphic_def (k : ℕ) {α : Type u} (a : ℕ → α) :
    IsKPurelyMorphic k a =
      (2 ≤ k ∧ ∃ (φ : WordMorphism α) (hφ : φ.IsProlongable (a 0)),
        φ.IsUniform k ∧ ∀ n, a n = φ.fixedPoint hφ n) := (rfl)

@[simp, grind =]
theorem isKPurelyMorphic_iff {k : ℕ} {Δ : Type u} {a : ℕ → Δ} :
    IsKPurelyMorphic k a ↔
      2 ≤ k ∧ ∃ (φ : WordMorphism Δ) (hφ : φ.IsProlongable (a 0)),
        φ.IsUniform k ∧ ∀ n, a n = φ.fixedPoint hφ n := Iff.rfl

end TaxonomyDefs

/-! ### Bridges between `UniformMorphism` and `WordMorphism` -/

namespace WordMorphism

section UniformBridge

variable {k : ℕ} {α : Type u}

/-- Embed a `k`-uniform morphism specification `φ : UniformMorphism k α` as a general
`WordMorphism α` with letter images `φ.wordBlock`. -/
def ofUniformMorphism (φ : UniformMorphism k α) : WordMorphism α := ⟨φ.wordBlock⟩

theorem ofUniformMorphism_def (φ : UniformMorphism k α) :
    ofUniformMorphism φ = ⟨φ.wordBlock⟩ := (rfl)

@[simp, grind =]
theorem ofUniformMorphism_letterImage (φ : UniformMorphism k α) (a : α) :
    (ofUniformMorphism φ).letterImage a = φ.wordBlock a := (rfl)

/-- Word expansion under `ofUniformMorphism φ` coincides with `φ.expandWord`. -/
@[simp, grind =]
theorem ofUniformMorphism_expandWord (φ : UniformMorphism k α) (w : List α) :
    (ofUniformMorphism φ).expandWord w = φ.expandWord w := by
  rw [WordMorphism.expandWord_def, ofUniformMorphism_def, φ.expandWord_def]

@[simp, grind =]
theorem ofUniformMorphism_iterWord (φ : UniformMorphism k α) (a₀ : α) (m : ℕ) :
    (ofUniformMorphism φ).iterWord a₀ m = φ.iterWord a₀ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [WordMorphism.iterWord_succ, φ.iterWord_succ, ofUniformMorphism_expandWord, ih]

/-- The embedded word morphism `ofUniformMorphism φ` is `k`-uniform. -/
theorem ofUniformMorphism_isUniform (φ : UniformMorphism k α) :
    (ofUniformMorphism φ).IsUniform k :=
  fun a ↦ φ.length_wordBlock a

/-- For `2 ≤ k`, `UniformMorphism.IsProlongable` implies `WordMorphism.IsProlongable` on
`ofUniformMorphism φ`. -/
theorem ofUniformMorphism_isProlongable_of_isProlongable [NeZero k] {φ : UniformMorphism k α}
    {a₀ : α} (hk : 2 ≤ k) (hφ : φ.IsProlongable a₀) : (ofUniformMorphism φ).IsProlongable a₀ := by
  rw [WordMorphism.isProlongable_iff_length_and_head]
  have hlen : 0 < (φ.wordBlock a₀).length := by rw [φ.length_wordBlock]; omega
  refine ⟨(ofUniformMorphism_isUniform φ).isNonErasing (by omega), ?_, ?_⟩
  · rw [ofUniformMorphism_letterImage, φ.length_wordBlock]; exact hk
  · simp only [ofUniformMorphism_letterImage, List.getElem?_eq_getElem hlen, φ.getElem_wordBlock,
      Option.some.injEq]
    exact hφ.block_zero

/-- For `2 ≤ k`, `ofUniformMorphism φ` is prolongable at `a₀` iff `φ` is prolongable at `a₀`. -/
theorem ofUniformMorphism_isProlongable_iff [NeZero k] (φ : UniformMorphism k α) (a₀ : α)
    (hk : 2 ≤ k) : (ofUniformMorphism φ).IsProlongable a₀ ↔ φ.IsProlongable a₀ := by
  refine ⟨fun hφ' ↦ ?_, fun hφ ↦ ofUniformMorphism_isProlongable_of_isProlongable hk hφ⟩
  obtain ⟨-, -, hhead⟩ := (WordMorphism.isProlongable_iff_length_and_head _ _).mp hφ'
  have hlen : 0 < (φ.wordBlock a₀).length := by rw [φ.length_wordBlock]; omega
  simp only [ofUniformMorphism_letterImage, List.getElem?_eq_getElem hlen, φ.getElem_wordBlock,
    Option.some.injEq] at hhead
  exact (φ.isProlongable_iff a₀).mpr hhead

/-- Whenever `ofUniformMorphism φ` is prolongable at `a₀`, its infinite fixed point coincides
pointwise with `φ.fixedPoint a₀`. -/
@[simp, grind =]
theorem ofUniformMorphism_fixedPoint [NeZero k] (φ : UniformMorphism k α) (a₀ : α)
    (hφ : (ofUniformMorphism φ).IsProlongable a₀) (n : ℕ) :
    (ofUniformMorphism φ).fixedPoint hφ n = φ.fixedPoint a₀ n := by
  obtain ⟨-, hk_len, _⟩ := (WordMorphism.isProlongable_iff_length_and_head _ _).mp hφ
  have hk : 2 ≤ k := by rwa [ofUniformMorphism_letterImage, φ.length_wordBlock] at hk_len
  have hφ_unif : φ.IsProlongable a₀ := (ofUniformMorphism_isProlongable_iff φ a₀ hk).mp hφ
  have hn_word : n < ((ofUniformMorphism φ).iterWord a₀ (n + 1)).length := by
    have := hφ.add_one_le_length_iterWord (n + 1); omega
  have hn : n < (φ.iterWord a₀ (n + 1)).length := ofUniformMorphism_iterWord φ a₀ (n + 1) ▸ hn_word
  have hget₁ := List.getElem?_eq_getElem (l := (ofUniformMorphism φ).iterWord a₀ (n + 1)) hn_word
  have hget₂ : ((ofUniformMorphism φ).iterWord a₀ (n + 1))[n]? = some (φ.fixedPoint a₀ n) := by
    rw [ofUniformMorphism_iterWord, List.getElem?_eq_getElem hn,
      hφ_unif.getElem_iterWord hk (n + 1) hn]
  exact Option.some.inj (hget₁.symm.trans hget₂)

end UniformBridge

/-- Reconstruct a `UniformMorphism k α` from a `k`-uniform `WordMorphism α`. -/
def IsUniform.toUniformMorphism {k : ℕ} {α : Type u} {φ : WordMorphism α} (hφ : φ.IsUniform k) :
    UniformMorphism k α where
  block a d := (φ.letterImage a)[d.val]'(by rw [hφ a]; exact d.isLt)

@[simp, grind =]
theorem IsUniform.toUniformMorphism_block {k : ℕ} {α : Type u} {φ : WordMorphism α}
    (hφ : φ.IsUniform k) (a : α) (d : Fin k) :
    hφ.toUniformMorphism.block a d = (φ.letterImage a)[d.val]'(by rw [hφ a]; exact d.isLt) := (rfl)

/-- Embedding `hφ.toUniformMorphism` back as a `WordMorphism α` recovers `φ`. -/
@[simp, grind =]
theorem IsUniform.ofUniformMorphism_toUniformMorphism {k : ℕ} {α : Type u} {φ : WordMorphism α}
    (hφ : φ.IsUniform k) : ofUniformMorphism hφ.toUniformMorphism = φ := by
  apply WordMorphism.ext; funext a; rw [ofUniformMorphism_letterImage]
  refine List.ext_getElem (by simp [hφ a]) fun i hi₁ _ ↦ ?_
  rw [UniformMorphism.getElem_wordBlock, toUniformMorphism_block]

private lemma IsUniform.exists_uniformMorphism_eq_fixedPoint {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    {α : Type u} {φ : WordMorphism α} {a₀ : α} (hφ : φ.IsProlongable a₀) (huni : φ.IsUniform k) :
    ∃ ψ : UniformMorphism k α, ψ.IsProlongable a₀ ∧ ∀ n, ψ.fixedPoint a₀ n = φ.fixedPoint hφ n := by
  let ψ : UniformMorphism k α := huni.toUniformMorphism
  have hψ_eq : ofUniformMorphism ψ = φ := huni.ofUniformMorphism_toUniformMorphism
  have hψ_prol : (ofUniformMorphism ψ).IsProlongable a₀ := hψ_eq.symm ▸ hφ
  refine ⟨ψ, (ofUniformMorphism_isProlongable_iff ψ a₀ hk).mp hψ_prol, fun n ↦ ?_⟩
  rw [← ofUniformMorphism_fixedPoint ψ a₀ hψ_prol n]
  exact fixedPoint_congr hψ_eq hψ_prol hφ n

end WordMorphism

/-! ### Morphic hierarchy, bijection transport, and power-prefix proliferation -/

section HierarchyAndProliferation

/-- **Equivalence of `k`-uniform morphicity and `k`-automaticity** (`2 ≤ k`): a sequence is
`k`-uniformly morphic if and only if it is `k`-automatic. -/
theorem isKUniformlyMorphic_iff_isAutomatic {k : ℕ} [NeZero k] (hk : 2 ≤ k) {Δ : Type u}
    {a : ℕ → Δ} : IsKUniformlyMorphic k a ↔ IsAutomatic k a := by
  rw [isAutomatic_iff_exists_uniformMorphism hk, isKUniformlyMorphic_iff]
  constructor
  · rintro ⟨-, α, hfin, φ, a₀, hφ, τ, huni, ha⟩
    obtain ⟨ψ, hψ, hfp⟩ := huni.exists_uniformMorphism_eq_fixedPoint hk hφ
    exact ⟨α, hfin, ψ, a₀, τ, hψ, fun n ↦ by rw [ha n, hfp n]⟩
  · rintro ⟨α, hfin, ψ, a₀, τ, hψ, ha⟩
    have hψ' := WordMorphism.ofUniformMorphism_isProlongable_of_isProlongable hk hψ
    exact ⟨hk, α, hfin, WordMorphism.ofUniformMorphism ψ, a₀, hψ', τ,
      WordMorphism.ofUniformMorphism_isUniform ψ,
      fun n ↦ by rw [WordMorphism.ofUniformMorphism_fixedPoint ψ a₀ hψ' n, ha n]⟩

/-- **Characterization of `k`-purely morphic sequences via `UniformMorphism`** (`2 ≤ k`). -/
theorem isKPurelyMorphic_iff_exists_uniformMorphism {k : ℕ} [NeZero k] (hk : 2 ≤ k) {α : Type u}
    {a : ℕ → α} :
    IsKPurelyMorphic k a ↔
      ∃ φ : UniformMorphism k α, φ.IsProlongable (a 0) ∧ ∀ n, a n = φ.fixedPoint (a 0) n := by
  rw [isKPurelyMorphic_iff]
  constructor
  · rintro ⟨-, φ, hφ, huni, ha⟩
    obtain ⟨ψ, hψ, hfp⟩ := huni.exists_uniformMorphism_eq_fixedPoint hk hφ
    exact ⟨ψ, hψ, fun n ↦ by rw [ha n, hfp n]⟩
  · rintro ⟨ψ, hψ, ha⟩
    have hψ' := WordMorphism.ofUniformMorphism_isProlongable_of_isProlongable hk hψ
    exact ⟨hk, WordMorphism.ofUniformMorphism ψ, hψ', WordMorphism.ofUniformMorphism_isUniform ψ,
      fun n ↦ by rw [WordMorphism.ofUniformMorphism_fixedPoint ψ (a 0) hψ' n, ha n]⟩

/-- Every `k`-purely morphic sequence is purely morphic. -/
theorem IsKPurelyMorphic.isPurelyMorphic {k : ℕ} {α : Type u} {a : ℕ → α}
    (ha : IsKPurelyMorphic k a) : IsPurelyMorphic a := by
  rcases ha with ⟨-, φ, hφ, -, h⟩; exact ⟨φ, hφ, h⟩

/-- Over a finite alphabet `α`, every `k`-purely morphic sequence is `k`-uniformly morphic. -/
theorem IsKPurelyMorphic.isKUniformlyMorphic {k : ℕ} {α : Type u} [Finite α] {a : ℕ → α}
    (ha : IsKPurelyMorphic k a) : IsKUniformlyMorphic k a := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  rcases ha with ⟨hk, φ, hφ, huni, h⟩
  exact ⟨hk, Fin m, inferInstance, φ.mapEquiv e, e (a 0), hφ.mapEquiv e, e.symm, huni.mapEquiv e,
    fun n ↦ by rw [WordMorphism.fixedPoint_mapEquiv, e.symm_apply_apply, h n]⟩

/-- Over a finite alphabet `α`, every purely morphic sequence is morphic. -/
theorem IsPurelyMorphic.isMorphic {α : Type u} [Finite α] {a : ℕ → α} (ha : IsPurelyMorphic a) :
    IsMorphic a := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  rcases ha with ⟨φ, hφ, h⟩
  exact ⟨Fin m, inferInstance, φ.mapEquiv e, e (a 0), hφ.mapEquiv e, e.symm,
    fun n ↦ by rw [WordMorphism.fixedPoint_mapEquiv, e.symm_apply_apply, h n]⟩

/-- Every `k`-uniformly morphic sequence is uniformly morphic. -/
theorem IsKUniformlyMorphic.isUniformlyMorphic {k : ℕ} {Δ : Type u} {a : ℕ → Δ}
    (ha : IsKUniformlyMorphic k a) : IsUniformlyMorphic a := ⟨k, ha⟩

/-- Every uniformly morphic sequence is morphic. -/
theorem IsUniformlyMorphic.isMorphic {Δ : Type u} {a : ℕ → Δ} (ha : IsUniformlyMorphic a) :
    IsMorphic a := by
  rcases ha with ⟨-, -, α, hfin, φ, a₀, hφ, τ, -, h⟩; exact ⟨α, hfin, φ, a₀, hφ, τ, h⟩

/-- Post-composing a morphic sequence with any function preserves morphicity. -/
theorem IsMorphic.map {Δ : Type u} {Δ' : Type v} {a : ℕ → Δ} (ha : IsMorphic a) (f : Δ → Δ') :
    IsMorphic fun n ↦ f (a n) := by
  rcases ha with ⟨α, hfin, φ, a₀, hφ, τ, h⟩
  exact ⟨α, hfin, φ, a₀, hφ, fun x ↦ f (τ x), fun n ↦ congrArg f (h n)⟩

/-- Post-composing a `k`-uniformly morphic sequence with any function preserves `k`-uniform
morphicity. -/
theorem IsKUniformlyMorphic.map {k : ℕ} {Δ : Type u} {Δ' : Type v} {a : ℕ → Δ}
    (ha : IsKUniformlyMorphic k a) (f : Δ → Δ') : IsKUniformlyMorphic k fun n ↦ f (a n) := by
  rcases ha with ⟨hk, α, hfin, φ, a₀, hφ, τ, huni, h⟩
  exact ⟨hk, α, hfin, φ, a₀, hφ, fun x ↦ f (τ x), huni, fun n ↦ congrArg f (h n)⟩

/-- Post-composing a uniformly morphic sequence with any function preserves uniform morphicity. -/
theorem IsUniformlyMorphic.map {Δ : Type u} {Δ' : Type v} {a : ℕ → Δ} (ha : IsUniformlyMorphic a)
    (f : Δ → Δ') : IsUniformlyMorphic fun n ↦ f (a n) := by
  rcases ha with ⟨k, ha⟩; exact ⟨k, ha.map f⟩

/-- Transporting a purely morphic sequence along an alphabet bijection `e : α ≃ β` preserves pure
morphicity. -/
theorem IsPurelyMorphic.comp_equiv {α : Type u} {β : Type v} (e : α ≃ β) {a : ℕ → α}
    (ha : IsPurelyMorphic a) : IsPurelyMorphic fun n ↦ e (a n) := by
  rcases ha with ⟨φ, hφ, h⟩
  exact ⟨φ.mapEquiv e, hφ.mapEquiv e,
    fun n ↦ (congrArg e (h n)).trans (WordMorphism.fixedPoint_mapEquiv hφ e n).symm⟩

/-- Pure morphicity is invariant under post-composition with an alphabet equivalence `e : α ≃ β`. -/
theorem isPurelyMorphic_comp_equiv_iff {α : Type u} {β : Type v} (e : α ≃ β) (a : ℕ → α) :
    IsPurelyMorphic (fun n ↦ e (a n)) ↔ IsPurelyMorphic a :=
  ⟨fun he ↦ by convert he.comp_equiv e.symm with n; exact (e.symm_apply_apply (a n)).symm,
    fun ha ↦ ha.comp_equiv e⟩

private lemma map_range_fixedPoint_iterate_expandWord {α : Type u} {φ : WordMorphism α} {a₀ : α}
    (hφ : φ.IsProlongable a₀) {w : List α}
    (hw : (List.range w.length).map (φ.fixedPoint hφ) = w) (m : ℕ) :
    (List.range (φ.expandWord^[m] w).length).map (φ.fixedPoint hφ) = φ.expandWord^[m] w := by
  induction m with
  | zero => exact hw
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hmap := hφ.isNonErasing.map_range_mapSeq_expandWord (φ.fixedPoint hφ)
      (φ.expandWord^[m] w).length
    rwa [hφ.mapSeq_fixedPoint, ih] at hmap

/-- **Power-prefix proliferation criterion**: if `a : ℕ → α` is purely morphic and `u ^ r`
(`(List.replicate r u).flatten`, with `u ≠ []`) is a prefix of `a`, then for every `N : ℕ` there
exists a word `v : List α` of length `N ≤ v.length` such that `v ^ r` is a prefix of `a`. -/
theorem IsPurelyMorphic.exists_length_ge_replicate_flatten_prefix {α : Type u} {a : ℕ → α}
    (ha : IsPurelyMorphic a) {u : List α} (hu : u ≠ []) {r : ℕ}
    (hpref : (List.range ((List.replicate r u).flatten).length).map a =
      (List.replicate r u).flatten) (N : ℕ) :
    ∃ v : List α, N ≤ v.length ∧
      (List.range ((List.replicate r v).flatten).length).map a =
        (List.replicate r v).flatten := by
  rcases eq_or_ne r 0 with rfl | hr
  · exact ⟨List.replicate N (a 0), by simp, by simp⟩
  · rcases ha with ⟨φ, hφ, ha_eq⟩
    have ha_fun : a = φ.fixedPoint hφ := funext ha_eq
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
    obtain ⟨c, u', rfl⟩ := List.exists_cons_of_ne_nil hu
    let a₀ : α := a 0
    have hφ' : φ.IsProlongable a₀ := hφ
    have hc : c = a₀ := by
      have h0 := congrArg (fun w : List α ↦ w[0]?) hpref
      have hpos : 0 < ((List.replicate (r' + 1) (c :: u')).flatten).length := by
        simp [List.replicate_succ]
      rw [List.getElem?_map, List.getElem?_range hpos, Option.map_some] at h0
      simpa [a₀, List.replicate_succ] using h0.symm
    subst hc
    let v : List α := φ.expandWord^[N] (a₀ :: u')
    have hv_len : N ≤ v.length := by
      have hv_split : v = φ.iterWord a₀ N ++ φ.expandWord^[N] u' := by
        change φ.expandWord^[N] ([a₀] ++ u') = _
        rw [φ.expandWord_iterate_append, ← WordMorphism.iterWord_def]
      rw [hv_split, List.length_append]
      have := hφ'.add_one_le_length_iterWord N; omega
    refine ⟨v, hv_len, ?_⟩
    have hpref_fp :
        (List.range ((List.replicate (r' + 1) (a₀ :: u')).flatten).length).map
          (φ.fixedPoint hφ') = (List.replicate (r' + 1) (a₀ :: u')).flatten := ha_fun ▸ hpref
    have hiter := map_range_fixedPoint_iterate_expandWord hφ' hpref_fp N
    rw [φ.expandWord_iterate_replicate_flatten N (r' + 1) (a₀ :: u')] at hiter
    exact ha_fun.symm ▸ hiter

end HierarchyAndProliferation

/-! ### Non-vacuity and separation witnesses -/

section SeparationWitnesses

/-- The Thue–Morse sequence `thueMorse` is `2`-purely morphic. -/
theorem isKPurelyMorphic_thueMorse : IsKPurelyMorphic 2 thueMorse := by
  rw [isKPurelyMorphic_iff_exists_uniformMorphism (by decide : 2 ≤ 2)]
  exact ⟨thueMorseMorphism, by simp, fun n ↦ by simp⟩

/-- The Thue–Morse sequence `thueMorse` is purely morphic. -/
theorem isPurelyMorphic_thueMorse : IsPurelyMorphic thueMorse :=
  isKPurelyMorphic_thueMorse.isPurelyMorphic

/-- The binary point-mass indicator `fun n ↦ decide (n = 1)` is `2`-uniformly morphic. -/
theorem isKUniformlyMorphic_decide_eq_one :
    IsKUniformlyMorphic 2 (fun n : ℕ ↦ decide (n = 1)) := by
  rw [isKUniformlyMorphic_iff_isAutomatic (by decide : 2 ≤ 2)]
  exact isAutomatic_of_eventually_periodic (N := 2) (p := 1) one_pos fun n hn ↦ by
    have hn1 : n ≠ 1 := by omega
    have hn0 : n ≠ 0 := by omega
    simp [hn1, hn0]

/-- Separation of `2`-uniformly morphic and purely morphic sequences: the `2`-uniformly morphic
sequence `fun n ↦ decide (n = 1)` is not purely morphic. -/
theorem not_isPurelyMorphic_decide_eq_one :
    ¬ IsPurelyMorphic (fun n : ℕ ↦ decide (n = 1)) := by
  rintro ⟨φ, hφ, ha⟩
  have hφ' : φ.IsProlongable false := hφ
  have hfp (n : ℕ) : φ.fixedPoint hφ' n = decide (n = 1) := (ha n).symm
  obtain ⟨b₁, t, htail⟩ := List.exists_cons_of_ne_nil hφ'.tailWord_ne_nil
  have himg_false : φ.letterImage false = false :: b₁ :: t :=
    hφ'.letterImage_eq_cons_tailWord.trans (congrArg (false :: ·) htail)
  have hb₁ : b₁ = true := by
    have h1 : (φ.iterWord false 1)[1]'(by simp [WordMorphism.iterWord_one, himg_false]) =
        φ.fixedPoint hφ' 1 := hφ'.getElem_iterWord 1 _
    simpa [WordMorphism.iterWord_one, himg_false, hfp 1] using h1
  subst hb₁
  obtain ⟨c, s, himg_true⟩ := List.exists_cons_of_ne_nil (hφ'.isNonErasing true)
  let L : ℕ := (φ.letterImage false).length
  have hL_ge : 2 ≤ L := by simp [L, himg_false]
  have hw₂ : φ.iterWord false 2 = φ.letterImage false ++ (c :: (s ++ φ.expandWord t)) := by
    simp [WordMorphism.iterWord_succ, himg_false, himg_true]
  have hc : c = false := by
    have hL_lt : L < (φ.iterWord false 2).length := by simp [hw₂, L]
    have hget := hφ'.getElem_iterWord 2 hL_lt
    have hget_rhs : (φ.iterWord false 2)[L]'hL_lt = c := by
      simp only [hw₂]; rw [List.getElem_append_right (le_refl L)]; simp [L]
    rw [hget_rhs, hfp L] at hget
    simpa [show L ≠ 1 by omega] using hget
  subst hc
  let M : ℕ := (φ.expandWord (φ.letterImage false)).length
  have hM_ge : 2 ≤ M := hL_ge.trans (hφ'.isNonErasing.length_expandWord_ge (φ.letterImage false))
  have hw₃ : φ.iterWord false 3 =
      φ.expandWord (φ.letterImage false) ++
        (false :: true :: (t ++ φ.expandWord (s ++ φ.expandWord t))) := by
    rw [WordMorphism.iterWord_succ, hw₂, φ.expandWord_append, φ.expandWord_cons, himg_false]
    simp [List.append_assoc]
  have hM1_lt : M + 1 < (φ.iterWord false 3).length := by
    rw [hw₃, List.length_append]; change M + 1 < M + _; simp
  have hget₃ := hφ'.getElem_iterWord 3 hM1_lt
  have hget₃_lhs : (φ.iterWord false 3)[M + 1]'hM1_lt = true := by
    simp only [hw₃]; rw [List.getElem_append_right (Nat.le_succ M)]
    have hsub : M + 1 - (φ.expandWord (φ.letterImage false)).length = 1 :=
      Nat.add_sub_cancel_left M 1
    simp [hsub]
  rw [hget₃_lhs, hfp (M + 1)] at hget₃
  exact absurd (decide_eq_true_iff.mp hget₃.symm) (by omega)

end SeparationWitnesses

end Computability
