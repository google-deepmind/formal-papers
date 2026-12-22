module

public import PaperLib.Combinatorics.Words.Bifix
public import PaperLib.GroupTheory.Equations.FreeMonoidAbelianization
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Abelian Equivalence, Fractional Abelian Powers, and Repetition Thresholds

This module develops combinatorics on words over arbitrary alphabets `α β : Type*`
for Abelian equivalence (anagrams), Abelian squares, two-block and multi-block fractional Abelian
exponents, ordinary fractional powers, avoidance on right-infinite words `ℕ → α`, and repetition
thresholds `ART(n)` and `RT(n)`:

1. **Abelian equivalence (`List.IsAnagram`)**:
   equivalence via list permutation (`List.Perm`), bridged to `FreeMonoid.abelianize` and
   letterwise counts `List.count`, with congruence under concatenation and letterwise maps,
   commutativity of concatenation, and finite-alphabet count-sum identities
   (`List.sum_count_eq_length`, `List.sum_int_count_sub_eq_length_sub`).
2. **Abelian powers, fractional exponents, and ordinary fractional powers**:
   `List.IsAbelianSquare`, `List.IsAbelianFactor`, `List.abelianExponent`,
   `List.abelianExponentRat`, guarded exponent bounds `1 < abelianExponent x₁ y x₂ ≤ 2` with
   equality at `2` iff `y = []`, cleared-denominator equivalences, invariance under `List.map`,
   duplicate-free obstruction `List.Nodup.not_isAbelianFactor`, multi-block ordinary powers
   (`List.IsPowerFactor`, `List.powerExponent`, `List.multiPowerExponent`, `List.AvoidsPowerAbove`,
   `List.avoidsPowerAbove_iff_of_lt_two`, `List.repetitiveThreshold`), and multi-block Abelian
   powers (`List.IsMultiAbelianFactor`, `List.multiAbelianExponent`).
3. **Abelian repetition avoidance and `ART(n)`**:
   `List.AvoidsAbelianPowerAbove`, `List.AvoidsAbelianPowerGt`,
   `List.avoidsAbelianPowerAbove_iff_of_lt_two` (equivalence to 2-block avoidance for `r < 2`),
   `List.abelianRepetitionThreshold`, unconditional `BddBelow` bounds, `Nonempty`-guarded pigeonhole
   lower bounds `1 + 1 / n ≤ RT(n) ≤ ART(n)`, alphabet-size antitonicity
   `List.abelianRepetitionThreshold_anti`, non-avoidance over `Fin 1`, and Abelian-square forcing
   lengths `2`, `4`, and `8` proving `2 ≤ r` for every `w : ℕ → Fin n` (`1 ≤ n ≤ 3`) avoiding
   Abelian powers above `r`.
4. **Concrete separation and sharpness witnesses**:
   explicit witnesses separating anagrams, binary `[0, 1, 0]` vs. ternary `[0, 1, 2]`, Abelian
   squares `[0, 1, 0, 1]` and `[0, 1, 1, 0]` (non-square), injective avoidance `id : ℕ → ℕ`, and
   maximal Abelian-square-free finite words `[0, 1, 0]` and `[0, 1, 0, 2, 0, 1, 0]`.

## Main declarations

- `List.IsAnagram`, `List.isAnagram_iff_abelianize`, `List.isAnagram_iff_count`,
  `List.sum_count_eq_length`, `List.sum_int_count_sub_eq_length_sub`.
- `List.IsAbelianSquare`, `List.IsAbelianFactor`, `List.abelianExponent`,
  `List.abelianExponentRat`, `List.Nodup.not_isAbelianFactor`, `List.IsPowerFactor`,
  `List.powerExponent`, `List.multiPowerExponent`, `List.IsMultiAbelianFactor`,
  `List.multiAbelianExponent`.
- `List.AvoidsAbelianPowerAbove`, `List.avoidsAbelianPowerAbove_iff_of_lt_two`,
  `List.AvoidsAbelianPowerGt`, `List.AvoidsPowerAbove`, `List.avoidsPowerAbove_iff_of_lt_two`,
  `List.abelianRepetitionThreshold`, `List.repetitiveThreshold`.
- `List.one_add_inv_le_abelianRepetitionThreshold`,
  `List.abelianRepetitionThreshold_le_of_avoidsAbelianPowerAbove`,
  `List.repetitiveThreshold_le_abelianRepetitionThreshold`,
  `List.abelianRepetitionThreshold_anti`, `List.not_avoidsAbelianPowerAbove_fin_one`,
  `List.two_le_of_avoidsAbelianPowerAbove_of_le_three`,
  `List.not_exists_avoidsAbelianPowerAbove_of_le_three_of_lt_two`.

## References

* James D. Currie, Narad Rampersad, *A small morphism giving Abelian repetition threshold less
  than 2*, arXiv:2312.16665 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace List

/-! ### 1. Abelian Equivalence (Anagrams) on Finite Words -/

section Anagram

variable {α β : Type*}

/-- Two finite words `u, v : List α` are anagrams (Abelian-equivalent) if `v` is a permutation of
the letters of `u` (`u.Perm v`). -/
def IsAnagram (u v : List α) : Prop := u.Perm v

lemma isAnagram_def (u v : List α) : IsAnagram u v = u.Perm v := rfl

@[simp, grind =] lemma isAnagram_iff {u v : List α} : IsAnagram u v ↔ u.Perm v := Iff.rfl

/-- Two words are anagrams if and only if they have the same image under `FreeMonoid.abelianize`. -/
lemma isAnagram_iff_abelianize {u v : List α} :
    IsAnagram u v ↔
      FreeMonoid.abelianize (FreeMonoid.ofList u) =
        FreeMonoid.abelianize (FreeMonoid.ofList v) := by
  rw [isAnagram_iff, FreeMonoid.abelianize_eq_iff_perm]

/-- Over an alphabet with decidable equality, two words are anagrams iff every letter has the same
occurrence count in both. -/
lemma isAnagram_iff_count [DecidableEq α] {u v : List α} :
    IsAnagram u v ↔ ∀ a : α, u.count a = v.count a := by
  rw [isAnagram_iff, perm_iff_count]

/-- Reflexivity of `List.IsAnagram`. -/
@[refl] lemma IsAnagram.refl (u : List α) : IsAnagram u u := Perm.refl u

/-- Symmetry of `List.IsAnagram`. -/
@[symm] lemma IsAnagram.symm {u v : List α} (h : IsAnagram u v) : IsAnagram v u := Perm.symm h

/-- Transitivity of `List.IsAnagram`. -/
@[trans] lemma IsAnagram.trans {u v w : List α} (h₁ : IsAnagram u v) (h₂ : IsAnagram v w) :
    IsAnagram u w := Perm.trans h₁ h₂

lemma isAnagram_comm {u v : List α} : IsAnagram u v ↔ IsAnagram v u := perm_comm

/-- `List.IsAnagram` is an equivalence relation on `List α`. -/
lemma isAnagram_equivalence (α : Type*) : Equivalence (IsAnagram (α := α)) :=
  ⟨IsAnagram.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Anagrams have equal lengths. -/
lemma IsAnagram.length_eq {u v : List α} (h : IsAnagram u v) : u.length = v.length :=
  Perm.length_eq h

/-- Letterwise mapping preserves `List.IsAnagram`. -/
lemma IsAnagram.map (f : α → β) {u v : List α} (h : IsAnagram u v) :
    IsAnagram (u.map f) (v.map f) := Perm.map f h

/-- Under an injective letter map `f : α → β`, `u.map f` and `v.map f` are anagrams iff `u` and
`v` are anagrams. -/
lemma isAnagram_map_iff {f : α → β} (hf : Function.Injective f) {u v : List α} :
    IsAnagram (u.map f) (v.map f) ↔ IsAnagram u v := by
  classical
  refine ⟨fun h ↦ ?_, IsAnagram.map f⟩
  rw [isAnagram_iff_count] at h ⊢
  intro a; simpa only [count_map_of_injective _ _ hf] using h (f a)

/-- Left concatenation preserves `List.IsAnagram`. -/
lemma IsAnagram.append_left {u v : List α} (h : IsAnagram u v) (t : List α) :
    IsAnagram (t ++ u) (t ++ v) := Perm.append_left t h

/-- Right concatenation preserves `List.IsAnagram`. -/
lemma IsAnagram.append_right {u v : List α} (h : IsAnagram u v) (t : List α) :
    IsAnagram (u ++ t) (v ++ t) := Perm.append_right t h

/-- Concatenation respects `List.IsAnagram` in both arguments. -/
lemma IsAnagram.append {u₁ u₂ v₁ v₂ : List α} (h₁ : IsAnagram u₁ u₂) (h₂ : IsAnagram v₁ v₂) :
    IsAnagram (u₁ ++ v₁) (u₂ ++ v₂) := Perm.append h₁ h₂

/-- `u ++ v` is an anagram of `v ++ u`. -/
lemma isAnagram_append_comm (u v : List α) : IsAnagram (u ++ v) (v ++ u) := perm_append_comm

/-- Every word is an anagram of its reversal. -/
lemma isAnagram_reverse (u : List α) : IsAnagram u.reverse u := reverse_perm u

lemma isAnagram_nil_left {u : List α} : IsAnagram [] u ↔ u = [] := nil_perm

lemma isAnagram_nil_right {u : List α} : IsAnagram u [] ↔ u = [] := perm_nil

lemma isAnagram_singleton_iff {a b : α} : IsAnagram [a] [b] ↔ a = b := by simp [perm_singleton]

/-- Anagrams have identical letter counts for every letter `a : α`. -/
lemma IsAnagram.count_eq [DecidableEq α] {u v : List α} (h : IsAnagram u v) (a : α) :
    u.count a = v.count a := Perm.count_eq h a

/-- Decidability of `List.IsAnagram u v` when `α` has decidable equality. -/
instance instDecidableIsAnagram [DecidableEq α] (u v : List α) : Decidable (IsAnagram u v) :=
  inferInstanceAs (Decidable (u.Perm v))

/-- Over a finite alphabet `α`, the sum of letter counts `u.count a` equals `u.length`. -/
lemma sum_count_eq_length [Fintype α] [DecidableEq α] (u : List α) :
    ∑ a : α, u.count a = u.length := by
  induction u with
  | nil => simp
  | cons x xs ih => simp [count_cons, Finset.sum_add_distrib, ih]

/-- Over a finite alphabet `α`, the integer sum of count differences `(u.count a : ℤ) - v.count a`
equals `(u.length : ℤ) - v.length`. -/
lemma sum_int_count_sub_eq_length_sub [Fintype α] [DecidableEq α] (u v : List α) :
    ∑ a : α, ((u.count a : ℤ) - v.count a) = (u.length : ℤ) - v.length := by
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum,
    sum_count_eq_length, sum_count_eq_length]
end Anagram

/-! ### 2. Abelian Squares, Fractional Abelian Exponents, and Ordinary Powers -/

section AbelianSquareAndFactor
variable {α β : Type*}
/-- A finite word `w : List α` is an Abelian square if `w = u ++ v` for nonempty anagrams
`u` and `v`. -/
def IsAbelianSquare (w : List α) : Prop :=
  ∃ u v : List α, u.IsAnagram v ∧ 0 < u.length ∧ w = u ++ v

lemma isAbelianSquare_def (w : List α) :
    IsAbelianSquare w = (∃ u v : List α, u.IsAnagram v ∧ 0 < u.length ∧ w = u ++ v) := rfl

lemma isAbelianSquare_iff {w : List α} :
    IsAbelianSquare w ↔ ∃ u v : List α, u.IsAnagram v ∧ 0 < u.length ∧ w = u ++ v := Iff.rfl

/-- Every Abelian square has positive length. -/
lemma IsAbelianSquare.length_pos {w : List α} (h : IsAbelianSquare w) : 0 < w.length := by
  rcases h with ⟨u, v, _, hu, rfl⟩; simp only [length_append]; omega

/-- Every Abelian square is nonempty. -/
lemma IsAbelianSquare.ne_nil {w : List α} (h : IsAbelianSquare w) : w ≠ [] :=
  ne_nil_of_length_pos h.length_pos

/-- Every Abelian square has even length. -/
lemma IsAbelianSquare.even_length {w : List α} (h : IsAbelianSquare w) : Even w.length := by
  rcases h with ⟨u, v, huv, _, rfl⟩; exact ⟨u.length, by rw [length_append, huv.length_eq]⟩

lemma not_isAbelianSquare_nil : ¬ IsAbelianSquare ([] : List α) := fun h ↦ h.ne_nil rfl

lemma not_isAbelianSquare_singleton (a : α) : ¬ IsAbelianSquare [a] := by
  intro h; rcases h.even_length with ⟨k, hk⟩; simp only [length_singleton] at hk; omega

/-- Half-split characterization of `IsAbelianSquare`: `w` is an Abelian square iff `0 < w.length`,
`w.length % 2 = 0`, and its first half is an anagram of its second half. -/
lemma isAbelianSquare_iff_take_drop {w : List α} :
    IsAbelianSquare w ↔
      0 < w.length ∧ w.length % 2 = 0 ∧
        (w.take (w.length / 2)).IsAnagram (w.drop (w.length / 2)) := by
  constructor
  · rintro ⟨u, v, huv, hpos, rfl⟩
    have hlen : (u ++ v).length = 2 * u.length := by rw [length_append, huv.length_eq]; omega
    have hhalf : (u ++ v).length / 2 = u.length := by omega
    rw [hhalf, take_left, drop_left]
    exact ⟨by omega, by omega, huv⟩
  · rintro ⟨hpos, hmod, hperm⟩
    refine ⟨w.take (w.length / 2), w.drop (w.length / 2), hperm, ?_, (take_append_drop _ _).symm⟩
    rw [length_take]; omega

/-- Decidability of `List.IsAbelianSquare w` when `α` has decidable equality. -/
instance instDecidableIsAbelianSquare [DecidableEq α] (w : List α) :
    Decidable (IsAbelianSquare w) :=
  decidable_of_iff _ isAbelianSquare_iff_take_drop.symm

/-- Letterwise mapping preserves Abelian squares. -/
lemma IsAbelianSquare.map (f : α → β) {w : List α} (h : IsAbelianSquare w) :
    IsAbelianSquare (w.map f) := by
  rcases h with ⟨u, v, huv, hpos, rfl⟩
  exact ⟨u.map f, v.map f, huv.map f, by simpa only [length_map] using hpos, map_append⟩

/-- Under an injective map `f : α → β`, `w.map f` is an Abelian square iff `w` is. -/
lemma isAbelianSquare_map_iff {f : α → β} (hf : Function.Injective f) {w : List α} :
    IsAbelianSquare (w.map f) ↔ IsAbelianSquare w := by
  rw [isAbelianSquare_iff_take_drop, isAbelianSquare_iff_take_drop, length_map, ← map_take,
    ← map_drop, isAnagram_map_iff hf]

/-- A triple `(x₁, y, x₂)` forms an Abelian factor `x₁ ++ y ++ x₂` if `x₁` is nonempty and an
anagram of `x₂`. -/
def IsAbelianFactor (x₁ _y x₂ : List α) : Prop := x₁.IsAnagram x₂ ∧ 0 < x₁.length

lemma isAbelianFactor_def (x₁ y x₂ : List α) :
    IsAbelianFactor x₁ y x₂ = (x₁.IsAnagram x₂ ∧ 0 < x₁.length) := rfl

@[simp, grind =] lemma isAbelianFactor_iff {x₁ y x₂ : List α} :
    IsAbelianFactor x₁ y x₂ ↔ x₁.IsAnagram x₂ ∧ 0 < x₁.length := Iff.rfl

lemma IsAbelianFactor.isAnagram {x₁ y x₂ : List α} (h : IsAbelianFactor x₁ y x₂) :
    x₁.IsAnagram x₂ := h.1

lemma IsAbelianFactor.length_pos {x₁ y x₂ : List α} (h : IsAbelianFactor x₁ y x₂) :
    0 < x₁.length := h.2

lemma IsAbelianFactor.length_eq {x₁ y x₂ : List α} (h : IsAbelianFactor x₁ y x₂) :
    x₁.length = x₂.length := h.1.length_eq

lemma IsAbelianFactor.length_pos_right {x₁ y x₂ : List α} (h : IsAbelianFactor x₁ y x₂) :
    0 < x₂.length := h.length_eq ▸ h.length_pos

lemma IsAbelianFactor.length_add_pos {x₁ y x₂ : List α} (h : IsAbelianFactor x₁ y x₂) :
    0 < x₁.length + y.length := Nat.add_pos_left h.length_pos _

lemma IsAbelianFactor.symm {x₁ y x₂ : List α} (h : IsAbelianFactor x₁ y x₂) :
    IsAbelianFactor x₂ y x₁ := ⟨h.1.symm, h.length_pos_right⟩

/-- Letterwise mapping preserves `List.IsAbelianFactor`. -/
lemma IsAbelianFactor.map (f : α → β) {x₁ y x₂ : List α} (h : IsAbelianFactor x₁ y x₂) :
    IsAbelianFactor (x₁.map f) (y.map f) (x₂.map f) :=
  ⟨h.1.map f, by simpa only [length_map] using h.2⟩

/-- Under an injective map `f : α → β`, `(x₁.map f, y.map f, x₂.map f)` is an Abelian factor iff
`(x₁, y, x₂)` is. -/
lemma isAbelianFactor_map_iff {f : α → β} (hf : Function.Injective f) {x₁ y x₂ : List α} :
    IsAbelianFactor (x₁.map f) (y.map f) (x₂.map f) ↔ IsAbelianFactor x₁ y x₂ := by
  simp only [isAbelianFactor_iff, isAnagram_map_iff hf, length_map]

lemma isAbelianSquare_iff_exists_isAbelianFactor {w : List α} :
    IsAbelianSquare w ↔ ∃ x₁ x₂ : List α, IsAbelianFactor x₁ [] x₂ ∧ w = x₁ ++ x₂ := by
  simp only [isAbelianSquare_iff, isAbelianFactor_iff, and_assoc]

lemma IsAbelianFactor.isAbelianSquare_append {x₁ x₂ : List α} (h : IsAbelianFactor x₁ [] x₂) :
    IsAbelianSquare (x₁ ++ x₂) := ⟨x₁, x₂, h.1, h.2, rfl⟩

/-- No duplicate-free word `w : List α` contains an Abelian factor `x₁ ++ y ++ x₂`. -/
lemma Nodup.not_isAbelianFactor {w x₁ y x₂ : List α} (hw : w.Nodup)
    (hinf : x₁ ++ y ++ x₂ <:+: w) (hab : IsAbelianFactor x₁ y x₂) : False := by
  have hnd : (x₁ ++ (y ++ x₂)).Nodup := (append_assoc x₁ y x₂ ▸ hinf).nodup hw
  have hdisj := (nodup_append.mp hnd).2.2
  have hx₀ : x₁[0]'hab.length_pos ∈ x₁ := getElem_mem hab.length_pos
  have hx₂ : x₁[0]'hab.length_pos ∈ x₂ := hab.isAnagram.mem_iff.mp hx₀
  exact hdisj _ hx₀ _ (mem_append_right y hx₂) rfl

/-- The real-valued fractional Abelian exponent `(|x₁| + |y| + |x₂|) / (|x₁| + |y|)` of `x₁ y x₂`.
When `IsAbelianFactor x₁ y x₂` holds, the denominator is positive and the exponent lies in `(1, 2]`.
-/
noncomputable def abelianExponent (x₁ y x₂ : List α) : ℝ :=
  ((x₁.length + y.length + x₂.length : ℕ) : ℝ) / ((x₁.length + y.length : ℕ) : ℝ)

lemma abelianExponent_def (x₁ y x₂ : List α) :
    abelianExponent x₁ y x₂ =
      ((x₁.length + y.length + x₂.length : ℕ) : ℝ) / ((x₁.length + y.length : ℕ) : ℝ) := rfl

/-- The rational-valued fractional Abelian exponent `(|x₁| + |y| + |x₂|) / (|x₁| + |y|)` of
`x₁ y x₂`. -/
def abelianExponentRat (x₁ y x₂ : List α) : ℚ :=
  ((x₁.length + y.length + x₂.length : ℕ) : ℚ) / ((x₁.length + y.length : ℕ) : ℚ)

lemma abelianExponentRat_def (x₁ y x₂ : List α) :
    abelianExponentRat x₁ y x₂ =
      ((x₁.length + y.length + x₂.length : ℕ) : ℚ) / ((x₁.length + y.length : ℕ) : ℚ) := rfl

/-- `abelianExponent` is the real cast of `abelianExponentRat`. -/
lemma abelianExponent_eq_cast_rat (x₁ y x₂ : List α) :
    abelianExponent x₁ y x₂ = (abelianExponentRat x₁ y x₂ : ℝ) := by
  simp only [abelianExponent, abelianExponentRat, Rat.cast_div, Rat.cast_natCast]

@[simp, grind =] lemma abelianExponent_map (f : α → β) (x₁ y x₂ : List α) :
    abelianExponent (x₁.map f) (y.map f) (x₂.map f) = abelianExponent x₁ y x₂ := by
  simp only [abelianExponent, length_map]

@[simp, grind =] lemma abelianExponentRat_map (f : α → β) (x₁ y x₂ : List α) :
    abelianExponentRat (x₁.map f) (y.map f) (x₂.map f) = abelianExponentRat x₁ y x₂ := by
  simp only [abelianExponentRat, length_map]

/-- Every Abelian factor `x₁ y x₂` has `1 < abelianExponent x₁ y x₂`. -/
lemma IsAbelianFactor.one_lt_abelianExponent {x₁ y x₂ : List α} (h : IsAbelianFactor x₁ y x₂) :
    1 < abelianExponent x₁ y x₂ := by
  rw [abelianExponent, lt_div_iff₀ (Nat.cast_pos.mpr h.length_add_pos), one_mul]
  exact_mod_cast Nat.lt_add_of_pos_right h.length_pos_right

/-- Every Abelian factor `x₁ y x₂` has `abelianExponent x₁ y x₂ ≤ 2`. -/
lemma IsAbelianFactor.abelianExponent_le_two {x₁ y x₂ : List α} (h : IsAbelianFactor x₁ y x₂) :
    abelianExponent x₁ y x₂ ≤ 2 := by
  rw [abelianExponent, div_le_iff₀ (Nat.cast_pos.mpr h.length_add_pos)]
  have hle : x₁.length + y.length + x₂.length ≤ 2 * (x₁.length + y.length) := by
    rw [h.length_eq]; omega
  exact_mod_cast hle

/-- For an Abelian factor `x₁ y x₂`, `abelianExponent x₁ y x₂ = 2` if and only if `y = []`. -/
lemma IsAbelianFactor.abelianExponent_eq_two_iff {x₁ y x₂ : List α}
    (h : IsAbelianFactor x₁ y x₂) : abelianExponent x₁ y x₂ = 2 ↔ y = [] := by
  rw [abelianExponent, div_eq_iff (Nat.cast_pos.mpr h.length_add_pos).ne']
  norm_cast; rw [h.length_eq, ← length_eq_zero_iff]; omega

lemma IsAbelianFactor.abelianExponent_nil {x₁ x₂ : List α} (h : IsAbelianFactor x₁ [] x₂) :
    abelianExponent x₁ [] x₂ = 2 := h.abelianExponent_eq_two_iff.mpr rfl

/-- Cleared-denominator characterization of `abelianExponent x₁ y x₂ ≤ r` over `ℝ`. -/
lemma IsAbelianFactor.abelianExponent_le_iff {x₁ y x₂ : List α} (h : IsAbelianFactor x₁ y x₂)
    {r : ℝ} :
    abelianExponent x₁ y x₂ ≤ r ↔
      ((x₁.length + y.length + x₂.length : ℕ) : ℝ) ≤ r * ((x₁.length + y.length : ℕ) : ℝ) :=
  div_le_iff₀ (Nat.cast_pos.mpr h.length_add_pos)

/-- Cleared-denominator characterization of `r < abelianExponent x₁ y x₂` over `ℝ`. -/
lemma IsAbelianFactor.lt_abelianExponent_iff {x₁ y x₂ : List α} (h : IsAbelianFactor x₁ y x₂)
    {r : ℝ} :
    r < abelianExponent x₁ y x₂ ↔
      r * ((x₁.length + y.length : ℕ) : ℝ) < ((x₁.length + y.length + x₂.length : ℕ) : ℝ) :=
  lt_div_iff₀ (Nat.cast_pos.mpr h.length_add_pos)

/-- Cleared-denominator characterization of `abelianExponentRat x₁ y x₂ ≤ q` over `ℚ`. -/
lemma IsAbelianFactor.abelianExponentRat_le_iff {x₁ y x₂ : List α} (h : IsAbelianFactor x₁ y x₂)
    {q : ℚ} :
    abelianExponentRat x₁ y x₂ ≤ q ↔
      ((x₁.length + y.length + x₂.length : ℕ) : ℚ) ≤ q * ((x₁.length + y.length : ℕ) : ℚ) :=
  div_le_iff₀ (Nat.cast_pos.mpr h.length_add_pos)

/-- Cleared-denominator characterization of `q < abelianExponentRat x₁ y x₂` over `ℚ`. -/
lemma IsAbelianFactor.lt_abelianExponentRat_iff {x₁ y x₂ : List α} (h : IsAbelianFactor x₁ y x₂)
    {q : ℚ} :
    q < abelianExponentRat x₁ y x₂ ↔
      q * ((x₁.length + y.length : ℕ) : ℚ) < ((x₁.length + y.length + x₂.length : ℕ) : ℚ) :=
  lt_div_iff₀ (Nat.cast_pos.mpr h.length_add_pos)

lemma IsAbelianFactor.abelianExponent_le_ratCast_iff {x₁ y x₂ : List α}
    (h : IsAbelianFactor x₁ y x₂) {q : ℚ} :
    abelianExponent x₁ y x₂ ≤ (q : ℝ) ↔
      ((x₁.length + y.length + x₂.length : ℕ) : ℚ) ≤ q * ((x₁.length + y.length : ℕ) : ℚ) := by
  rw [abelianExponent_eq_cast_rat, Rat.cast_le, h.abelianExponentRat_le_iff]

lemma IsAbelianFactor.ratCast_lt_abelianExponent_iff {x₁ y x₂ : List α}
    (h : IsAbelianFactor x₁ y x₂) {q : ℚ} :
    (q : ℝ) < abelianExponent x₁ y x₂ ↔
      q * ((x₁.length + y.length : ℕ) : ℚ) < ((x₁.length + y.length + x₂.length : ℕ) : ℚ) := by
  rw [abelianExponent_eq_cast_rat, Rat.cast_lt, h.lt_abelianExponentRat_iff]

end AbelianSquareAndFactor

section FactorPullback

private lemma exists_pair_map_eq_of_map_eq {α β : Type*} {f : α → β} {v : List α}
    {x' y' : List β} (hmap : v.map f = x' ++ y') :
    ∃ x y : List α, x.map f = x' ∧ y.map f = y' ∧ x ++ y = v := by
  let x := v.take x'.length
  let y := v.drop x'.length
  have hx : x.map f = x' := by
    simpa only [x, ← map_take, take_left] using congrArg (take x'.length) hmap
  have hy : y.map f = y' := by
    simpa only [y, ← map_drop, drop_left] using congrArg (drop x'.length) hmap
  exact ⟨x, y, hx, hy, take_append_drop x'.length v⟩

private lemma exists_triple_map_eq_of_map_eq {α β : Type*} {f : α → β} {v : List α}
    {x₁' y' x₂' : List β} (hmap : v.map f = x₁' ++ y' ++ x₂') :
    ∃ x₁ y x₂ : List α,
      x₁.map f = x₁' ∧ y.map f = y' ∧ x₂.map f = x₂' ∧ x₁ ++ y ++ x₂ = v := by
  obtain ⟨u, x₂, hu, hx₂, hux₂⟩ := exists_pair_map_eq_of_map_eq hmap
  obtain ⟨x₁, y, hx₁, hy, hxy⟩ := exists_pair_map_eq_of_map_eq hu
  exact ⟨x₁, y, x₂, hx₁, hy, hx₂, hxy ▸ hux₂⟩

private lemma exists_list_map_eq_of_map_eq {α β : Type*} {f : α → β} :
    ∀ (rest' : List (List β)) {w : List α}, w.map f = rest'.flatten →
      ∃ rest : List (List α), rest.map (map f) = rest' ∧ rest.flatten = w
  | [], w, hw => ⟨[], rfl, (map_eq_nil_iff.mp hw).symm⟩
  | u' :: tl', w, hw => by
    obtain ⟨u, w', hu, hw', huw'⟩ := exists_pair_map_eq_of_map_eq (by simpa using hw)
    obtain ⟨tl, htl_map, htl_flat⟩ := exists_list_map_eq_of_map_eq tl' hw'
    exact ⟨u :: tl, by simp [hu, htl_map], by simp [htl_flat, huw']⟩

end FactorPullback

section OrdinaryFractionalPower

variable {α β : Type*}

/-- A pair `(x, y)` forms an ordinary fractional power `x ++ y ++ x` when `x` is nonempty. -/
def IsPowerFactor (x _y : List α) : Prop := 0 < x.length

lemma isPowerFactor_def (x y : List α) : IsPowerFactor x y = (0 < x.length) := rfl

@[simp, grind =] lemma isPowerFactor_iff {x y : List α} :
    IsPowerFactor x y ↔ 0 < x.length := Iff.rfl

lemma IsPowerFactor.isAbelianFactor {x y : List α} (h : IsPowerFactor x y) :
    IsAbelianFactor x y x := ⟨IsAnagram.refl x, h⟩

lemma isPowerFactor_iff_isAbelianFactor {x y : List α} :
    IsPowerFactor x y ↔ IsAbelianFactor x y x := by
  simp only [isPowerFactor_iff, isAbelianFactor_iff, IsAnagram.refl, true_and]

lemma IsPowerFactor.map (f : α → β) {x y : List α} (h : IsPowerFactor x y) :
    IsPowerFactor (x.map f) (y.map f) := by simpa only [isPowerFactor_iff, length_map] using h

lemma isPowerFactor_map_iff (f : α → β) {x y : List α} :
    IsPowerFactor (x.map f) (y.map f) ↔ IsPowerFactor x y := by
  simp only [isPowerFactor_iff, length_map]

/-- The real-valued fractional exponent `(|x| + |y| + |x|) / (|x| + |y|)` of `x ++ y ++ x`. -/
noncomputable def powerExponent (x y : List α) : ℝ :=
  ((x.length + y.length + x.length : ℕ) : ℝ) / ((x.length + y.length : ℕ) : ℝ)

lemma powerExponent_def (x y : List α) :
    powerExponent x y =
      ((x.length + y.length + x.length : ℕ) : ℝ) / ((x.length + y.length : ℕ) : ℝ) := rfl

lemma powerExponent_eq_abelianExponent (x y : List α) :
    powerExponent x y = abelianExponent x y x := rfl

@[simp, grind =] lemma powerExponent_map (f : α → β) (x y : List α) :
    powerExponent (x.map f) (y.map f) = powerExponent x y := by
  simp only [powerExponent, length_map]

lemma IsPowerFactor.one_lt_powerExponent {x y : List α} (h : IsPowerFactor x y) :
    1 < powerExponent x y := h.isAbelianFactor.one_lt_abelianExponent

lemma IsPowerFactor.powerExponent_le_two {x y : List α} (h : IsPowerFactor x y) :
    powerExponent x y ≤ 2 := h.isAbelianFactor.abelianExponent_le_two

lemma IsPowerFactor.powerExponent_eq_two_iff {x y : List α} (h : IsPowerFactor x y) :
    powerExponent x y = 2 ↔ y = [] := h.isAbelianFactor.abelianExponent_eq_two_iff

/-- The real-valued fractional exponent `(((k + 1) * (|x| + |y|) + |x|) / (|x| + |y|))` of the
multi-block ordinary fractional power `(x ++ y) ++ (replicate k (x ++ y)).flatten ++ x`. -/
noncomputable def multiPowerExponent (x y : List α) (k : ℕ) : ℝ :=
  (((k + 1) * (x.length + y.length) + x.length : ℕ) : ℝ) / ((x.length + y.length : ℕ) : ℝ)

lemma multiPowerExponent_def (x y : List α) (k : ℕ) :
    multiPowerExponent x y k =
      (((k + 1) * (x.length + y.length) + x.length : ℕ) : ℝ) / ((x.length + y.length : ℕ) : ℝ) :=
  rfl

@[simp, grind =] lemma multiPowerExponent_zero (x y : List α) :
    multiPowerExponent x y 0 = powerExponent x y := by
  simp only [multiPowerExponent, powerExponent, Nat.zero_add, Nat.one_mul]

@[simp, grind =] lemma multiPowerExponent_map (f : α → β) (x y : List α) (k : ℕ) :
    multiPowerExponent (x.map f) (y.map f) k = multiPowerExponent x y k := by
  simp only [multiPowerExponent, length_map]

/-- A right-infinite word `w : ℕ → α` avoids ordinary fractional powers above `r` if every factor
`(x ++ y) ++ (replicate k (x ++ y)).flatten ++ x` (`k : ℕ`, `0 < x.length`) satisfies
`multiPowerExponent x y k ≤ r`. -/
def AvoidsPowerAbove (w : ℕ → α) (r : ℝ) : Prop :=
  ∀ (x y : List α) (k : ℕ),
    IsFactorOfInf ((x ++ y) ++ (replicate k (x ++ y)).flatten ++ x) w →
    IsPowerFactor x y → multiPowerExponent x y k ≤ r

lemma avoidsPowerAbove_def (w : ℕ → α) (r : ℝ) :
    AvoidsPowerAbove w r =
      (∀ (x y : List α) (k : ℕ),
        IsFactorOfInf ((x ++ y) ++ (replicate k (x ++ y)).flatten ++ x) w →
        IsPowerFactor x y → multiPowerExponent x y k ≤ r) := rfl

lemma avoidsPowerAbove_iff {w : ℕ → α} {r : ℝ} :
    AvoidsPowerAbove w r ↔
      ∀ (x y : List α) (k : ℕ),
        IsFactorOfInf ((x ++ y) ++ (replicate k (x ++ y)).flatten ++ x) w →
        IsPowerFactor x y → multiPowerExponent x y k ≤ r := Iff.rfl

/-- Two-block (`k = 0`) specialization of `AvoidsPowerAbove`. -/
lemma AvoidsPowerAbove.le_of_isPowerFactor {w : ℕ → α} {r : ℝ} (hw : AvoidsPowerAbove w r)
    {x y : List α} (hfac : IsFactorOfInf (x ++ y ++ x) w) (hpf : IsPowerFactor x y) :
    powerExponent x y ≤ r := by
  simpa only [replicate_zero, flatten_nil, append_nil, multiPowerExponent_zero] using
    hw x y 0 (by simpa only [replicate_zero, flatten_nil, append_nil] using hfac) hpf

/-- When `r < 2`, `AvoidsPowerAbove w r` is equivalent to avoiding 2-block factors `x ++ y ++ x`
of exponent exceeding `r` (since any factor with `k ≥ 1` begins with the square
`(x ++ y) ++ (x ++ y)` of exponent `2 > r`). -/
lemma avoidsPowerAbove_iff_of_lt_two {w : ℕ → α} {r : ℝ} (hr : r < 2) :
    AvoidsPowerAbove w r ↔
      ∀ x y : List α, IsFactorOfInf (x ++ y ++ x) w → IsPowerFactor x y → powerExponent x y ≤ r :=
  ⟨fun hw _ _ hfac hpf ↦ hw.le_of_isPowerFactor hfac hpf, fun h x y k hfac hpf ↦ by
    cases k with
    | zero =>
      rw [multiPowerExponent_zero]
      exact h x y (by simpa only [replicate_zero, flatten_nil, append_nil] using hfac) hpf
    | succ k' =>
      have hpref : ((x ++ y) ++ [] ++ (x ++ y)) <+:
          ((x ++ y) ++ (replicate (k' + 1) (x ++ y)).flatten ++ x) :=
        ⟨(replicate k' (x ++ y)).flatten ++ x, by simp [replicate_succ]⟩
      have hsq_fac : IsFactorOfInf ((x ++ y) ++ [] ++ (x ++ y)) w :=
        hfac.of_infix hpref.isInfix
      have hpf_sq : IsPowerFactor (x ++ y) ([] : List α) := by
        rw [isPowerFactor_iff, length_append]; exact hpf.isAbelianFactor.length_add_pos
      have hle2 := h (x ++ y) [] hsq_fac hpf_sq
      rw [hpf_sq.powerExponent_eq_two_iff.mpr rfl] at hle2
      exact absurd hle2 (not_le_of_gt hr)⟩

lemma AvoidsPowerAbove.mono {w : ℕ → α} {r₁ r₂ : ℝ} (h : AvoidsPowerAbove w r₁) (hle : r₁ ≤ r₂) :
    AvoidsPowerAbove w r₂ := fun x y k hfac hpf ↦ (h x y k hfac hpf).trans hle

lemma AvoidsPowerAbove.comp (f : α → β) {w : ℕ → α} {r : ℝ}
    (h : AvoidsPowerAbove (f ∘ w) r) : AvoidsPowerAbove w r := by
  intro x y k hfac hpf
  have hflat : ((replicate k (x ++ y)).flatten).map f =
      (replicate k (x.map f ++ y.map f)).flatten := by
    rw [map_flatten, map_replicate, map_append]
  have hfac' : IsFactorOfInf
      ((x.map f ++ y.map f) ++ (replicate k (x.map f ++ y.map f)).flatten ++ x.map f) (f ∘ w) := by
    simpa only [map_append, hflat] using hfac.map_comp f
  simpa only [multiPowerExponent_map] using h (x.map f) (y.map f) k hfac' (hpf.map f)

/-- Composing `w` with an injective letter map preserves `AvoidsPowerAbove`. -/
lemma avoidsPowerAbove_comp_iff {f : α → β} (hf : Function.Injective f) (w : ℕ → α) (r : ℝ) :
    AvoidsPowerAbove (f ∘ w) r ↔ AvoidsPowerAbove w r := by
  refine ⟨fun h ↦ h.comp f, fun h x' y' k hfac hpf ↦ ?_⟩
  rcases isFactorOfInf_comp_iff.mp hfac with ⟨v, hv, hmap⟩
  obtain ⟨u, mid, x₂, hu, hmid, hx₂, hv_eq⟩ := exists_triple_map_eq_of_map_eq hmap
  obtain ⟨x₁, y, hx₁, hy, hxy⟩ := exists_pair_map_eq_of_map_eq hu
  obtain ⟨rest, hrest_map, hrest_flat⟩ := exists_list_map_eq_of_map_eq _ hmid
  obtain rfl : x₁ = x₂ := map_injective_iff.mpr hf (hx₁.trans hx₂.symm)
  have hrest_eq : rest = replicate k (x₁ ++ y) := by
    have hmap_rep : rest.map (map f) = replicate k ((x₁ ++ y).map f) := by
      simpa only [map_append, hx₁, hy] using hrest_map
    exact map_injective_iff.mpr (map_injective_iff.mpr hf) (hmap_rep.trans map_replicate.symm)
  have hx_pos : IsPowerFactor x₁ y := by
    rw [isPowerFactor_iff, ← length_map (f := f), hx₁]; exact hpf
  have hv_form : (x₁ ++ y) ++ (replicate k (x₁ ++ y)).flatten ++ x₁ = v := by
    rw [← hrest_eq, hrest_flat, hxy, hv_eq]
  have hres := h x₁ y k (hv_form ▸ hv) hx_pos
  have hlen_x : x₁.length = x'.length := by rw [← length_map (f := f), hx₁]
  have hlen_y : y.length = y'.length := by rw [← length_map (f := f), hy]
  simpa only [multiPowerExponent, hlen_x, hlen_y] using hres

/-- The ordinary repetitive threshold `RT(n)` on an `n`-letter alphabet `Fin n`. -/
noncomputable def repetitiveThreshold (n : ℕ) : ℝ :=
  sInf { r : ℝ | ∃ w : ℕ → Fin n, AvoidsPowerAbove w r }

lemma repetitiveThreshold_def (n : ℕ) :
    repetitiveThreshold n = sInf { r : ℝ | ∃ w : ℕ → Fin n, AvoidsPowerAbove w r } := rfl

lemma repetitiveThreshold_zero : repetitiveThreshold 0 = 0 := by
  have hempty : { r : ℝ | ∃ w : ℕ → Fin 0, AvoidsPowerAbove w r } = ∅ := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
    intro w _; exact Fin.elim0 (w 0)
  rw [repetitiveThreshold_def, hempty, Real.sInf_empty]
end OrdinaryFractionalPower

/-! ### 3. Abelian Repetition Avoidance and Threshold `ART(n)` -/

section AbelianAvoidance
variable {α β : Type*}

/-- A tuple `(x₁, y, rest, x₂)` forms a multi-block fractional Abelian factor
`(x₁ ++ y) ++ rest.flatten ++ x₂` if `(x₁, y, x₂)` is an Abelian factor and every intermediate
period block `u ∈ rest` is an anagram of `x₁ ++ y`. -/
def IsMultiAbelianFactor (x₁ y : List α) (rest : List (List α)) (x₂ : List α) : Prop :=
  IsAbelianFactor x₁ y x₂ ∧ ∀ u ∈ rest, (x₁ ++ y).IsAnagram u

lemma isMultiAbelianFactor_def (x₁ y : List α) (rest : List (List α)) (x₂ : List α) :
    IsMultiAbelianFactor x₁ y rest x₂ =
      (IsAbelianFactor x₁ y x₂ ∧ ∀ u ∈ rest, (x₁ ++ y).IsAnagram u) := rfl

lemma isMultiAbelianFactor_iff {x₁ y : List α} {rest : List (List α)} {x₂ : List α} :
    IsMultiAbelianFactor x₁ y rest x₂ ↔
      IsAbelianFactor x₁ y x₂ ∧ ∀ u ∈ rest, (x₁ ++ y).IsAnagram u := Iff.rfl

@[grind =] lemma isMultiAbelianFactor_nil {x₁ y x₂ : List α} :
    IsMultiAbelianFactor x₁ y [] x₂ ↔ IsAbelianFactor x₁ y x₂ := by
  simp only [isMultiAbelianFactor_iff, not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]

lemma IsMultiAbelianFactor.map (f : α → β) {x₁ y : List α} {rest : List (List α)} {x₂ : List α}
    (h : IsMultiAbelianFactor x₁ y rest x₂) :
    IsMultiAbelianFactor (x₁.map f) (y.map f) (rest.map (map f)) (x₂.map f) := by
  refine ⟨h.1.map f, fun u' hu' ↦ ?_⟩
  rcases mem_map.mp hu' with ⟨u, hu, rfl⟩
  simpa only [map_append] using (h.2 u hu).map f

lemma isMultiAbelianFactor_map_iff {f : α → β} (hf : Function.Injective f)
    {x₁ y : List α} {rest : List (List α)} {x₂ : List α} :
    IsMultiAbelianFactor (x₁.map f) (y.map f) (rest.map (map f)) (x₂.map f) ↔
      IsMultiAbelianFactor x₁ y rest x₂ := by
  refine ⟨fun h ↦ ⟨(isAbelianFactor_map_iff hf).mp h.1, fun u hu ↦ ?_⟩,
    IsMultiAbelianFactor.map f⟩
  have hmem : u.map f ∈ rest.map (map f) := mem_map_of_mem hu
  have hana := h.2 (u.map f) hmem
  rw [← map_append, isAnagram_map_iff hf] at hana
  exact hana

/-- The real-valued fractional Abelian exponent
`(((rest.length + 1) * (|x₁| + |y|) + |x₂|) / (|x₁| + |y|))` of `(x₁ ++ y) ++ rest.flatten ++ x₂`.
When `rest = []`, this equals `abelianExponent x₁ y x₂`. -/
noncomputable def multiAbelianExponent (x₁ y : List α) (rest : List (List α)) (x₂ : List α) : ℝ :=
  (((rest.length + 1) * (x₁.length + y.length) + x₂.length : ℕ) : ℝ) /
    ((x₁.length + y.length : ℕ) : ℝ)

lemma multiAbelianExponent_def (x₁ y : List α) (rest : List (List α)) (x₂ : List α) :
    multiAbelianExponent x₁ y rest x₂ =
      (((rest.length + 1) * (x₁.length + y.length) + x₂.length : ℕ) : ℝ) /
        ((x₁.length + y.length : ℕ) : ℝ) := rfl

@[simp, grind =] lemma multiAbelianExponent_nil (x₁ y x₂ : List α) :
    multiAbelianExponent x₁ y [] x₂ = abelianExponent x₁ y x₂ := by
  simp only [multiAbelianExponent, abelianExponent, length_nil, Nat.zero_add, Nat.one_mul]

@[simp, grind =] lemma multiAbelianExponent_map (f : α → β)
    (x₁ y : List α) (rest : List (List α)) (x₂ : List α) :
    multiAbelianExponent (x₁.map f) (y.map f) (rest.map (map f)) (x₂.map f) =
      multiAbelianExponent x₁ y rest x₂ := by
  simp only [multiAbelianExponent, length_map]

/-- A right-infinite word `w : ℕ → α` avoids Abelian powers above `r` if every multi-block Abelian
factor `(x₁ ++ y) ++ rest.flatten ++ x₂` occurring in `w` satisfies
`multiAbelianExponent x₁ y rest x₂ ≤ r`. -/
def AvoidsAbelianPowerAbove (w : ℕ → α) (r : ℝ) : Prop :=
  ∀ (x₁ y : List α) (rest : List (List α)) (x₂ : List α),
    IsFactorOfInf ((x₁ ++ y) ++ rest.flatten ++ x₂) w →
    IsMultiAbelianFactor x₁ y rest x₂ → multiAbelianExponent x₁ y rest x₂ ≤ r

lemma avoidsAbelianPowerAbove_def (w : ℕ → α) (r : ℝ) :
    AvoidsAbelianPowerAbove w r =
      (∀ (x₁ y : List α) (rest : List (List α)) (x₂ : List α),
        IsFactorOfInf ((x₁ ++ y) ++ rest.flatten ++ x₂) w →
        IsMultiAbelianFactor x₁ y rest x₂ → multiAbelianExponent x₁ y rest x₂ ≤ r) := rfl

lemma avoidsAbelianPowerAbove_iff {w : ℕ → α} {r : ℝ} :
    AvoidsAbelianPowerAbove w r ↔
      ∀ (x₁ y : List α) (rest : List (List α)) (x₂ : List α),
        IsFactorOfInf ((x₁ ++ y) ++ rest.flatten ++ x₂) w →
        IsMultiAbelianFactor x₁ y rest x₂ → multiAbelianExponent x₁ y rest x₂ ≤ r := Iff.rfl

/-- Two-block (`rest = []`) specialization of `AvoidsAbelianPowerAbove`. -/
lemma AvoidsAbelianPowerAbove.le_of_isAbelianFactor {w : ℕ → α} {r : ℝ}
    (hw : AvoidsAbelianPowerAbove w r) {x₁ y x₂ : List α}
    (hfac : IsFactorOfInf (x₁ ++ y ++ x₂) w) (hab : IsAbelianFactor x₁ y x₂) :
    abelianExponent x₁ y x₂ ≤ r := by
  simpa only [flatten_nil, append_nil, multiAbelianExponent_nil] using
    hw x₁ y [] x₂ (by simpa only [flatten_nil, append_nil] using hfac)
      (isMultiAbelianFactor_nil.mpr hab)

/-- When `r < 2`, `AvoidsAbelianPowerAbove w r` is equivalent to avoiding 2-block Abelian factors
`x₁ ++ y ++ x₂` above `r` (since any multi-block factor with `rest = u₂ :: _` begins with the
Abelian square `(x₁ ++ y) ++ u₂` of exponent `2 > r`). -/
lemma avoidsAbelianPowerAbove_iff_of_lt_two {w : ℕ → α} {r : ℝ} (hr : r < 2) :
    AvoidsAbelianPowerAbove w r ↔
      ∀ x₁ y x₂ : List α, IsFactorOfInf (x₁ ++ y ++ x₂) w → IsAbelianFactor x₁ y x₂ →
        abelianExponent x₁ y x₂ ≤ r :=
  ⟨fun hw _ _ _ hfac hab ↦ hw.le_of_isAbelianFactor hfac hab, fun h x₁ y rest x₂ hfac hm ↦ by
    cases rest with
    | nil =>
      rw [multiAbelianExponent_nil]
      exact h x₁ y x₂ (by simpa only [flatten_nil, append_nil] using hfac)
        (isMultiAbelianFactor_nil.mp hm)
    | cons u₂ tl =>
      have hpref : ((x₁ ++ y) ++ [] ++ u₂) <+:
          ((x₁ ++ y) ++ (u₂ :: tl).flatten ++ x₂) := ⟨tl.flatten ++ x₂, by simp⟩
      have hsq_fac : IsFactorOfInf ((x₁ ++ y) ++ [] ++ u₂) w := hfac.of_infix hpref.isInfix
      have hab_sq : IsAbelianFactor (x₁ ++ y) [] u₂ :=
        ⟨hm.2 u₂ mem_cons_self, by rw [length_append]; exact hm.1.length_add_pos⟩
      have hle2 := h (x₁ ++ y) [] u₂ hsq_fac hab_sq
      rw [hab_sq.abelianExponent_nil] at hle2
      exact absurd hle2 (not_le_of_gt hr)⟩

/-- Strict-inequality formulation: `w : ℕ → α` avoids Abelian powers strictly exceeding `r`. -/
def AvoidsAbelianPowerGt (w : ℕ → α) (r : ℝ) : Prop :=
  ∀ (x₁ y : List α) (rest : List (List α)) (x₂ : List α),
    IsFactorOfInf ((x₁ ++ y) ++ rest.flatten ++ x₂) w →
    IsMultiAbelianFactor x₁ y rest x₂ → ¬ r < multiAbelianExponent x₁ y rest x₂

lemma avoidsAbelianPowerGt_def (w : ℕ → α) (r : ℝ) :
    AvoidsAbelianPowerGt w r =
      (∀ (x₁ y : List α) (rest : List (List α)) (x₂ : List α),
        IsFactorOfInf ((x₁ ++ y) ++ rest.flatten ++ x₂) w →
        IsMultiAbelianFactor x₁ y rest x₂ → ¬ r < multiAbelianExponent x₁ y rest x₂) := rfl

lemma avoidsAbelianPowerGt_iff {w : ℕ → α} {r : ℝ} :
    AvoidsAbelianPowerGt w r ↔
      ∀ (x₁ y : List α) (rest : List (List α)) (x₂ : List α),
        IsFactorOfInf ((x₁ ++ y) ++ rest.flatten ++ x₂) w →
        IsMultiAbelianFactor x₁ y rest x₂ → ¬ r < multiAbelianExponent x₁ y rest x₂ := Iff.rfl

/-- `AvoidsAbelianPowerGt w r` is equivalent to `AvoidsAbelianPowerAbove w r`. -/
lemma avoidsAbelianPowerGt_iff_above {w : ℕ → α} {r : ℝ} :
    AvoidsAbelianPowerGt w r ↔ AvoidsAbelianPowerAbove w r := by
  simp only [avoidsAbelianPowerGt_iff, avoidsAbelianPowerAbove_iff, not_lt]

lemma AvoidsAbelianPowerGt.not_lt_of_isAbelianFactor {w : ℕ → α} {r : ℝ}
    (hw : AvoidsAbelianPowerGt w r) {x₁ y x₂ : List α}
    (hfac : IsFactorOfInf (x₁ ++ y ++ x₂) w) (hab : IsAbelianFactor x₁ y x₂) :
    ¬ r < abelianExponent x₁ y x₂ :=
  not_lt.mpr ((avoidsAbelianPowerGt_iff_above.mp hw).le_of_isAbelianFactor hfac hab)

lemma AvoidsAbelianPowerAbove.mono {w : ℕ → α} {r₁ r₂ : ℝ}
    (h : AvoidsAbelianPowerAbove w r₁) (hle : r₁ ≤ r₂) : AvoidsAbelianPowerAbove w r₂ :=
  fun x₁ y rest x₂ hfac hm ↦ (h x₁ y rest x₂ hfac hm).trans hle

/-- Avoiding Abelian powers above `r` implies avoiding ordinary fractional powers above `r`. -/
lemma AvoidsAbelianPowerAbove.avoidsPowerAbove {w : ℕ → α} {r : ℝ}
    (h : AvoidsAbelianPowerAbove w r) : AvoidsPowerAbove w r := by
  intro x y k hfac hpf
  have hm : IsMultiAbelianFactor x y (replicate k (x ++ y)) x :=
    ⟨hpf.isAbelianFactor, fun u hu ↦ (eq_of_mem_replicate hu) ▸ IsAnagram.refl _⟩
  simpa only [multiAbelianExponent, multiPowerExponent, length_replicate] using
    h x y (replicate k (x ++ y)) x hfac hm

lemma AvoidsAbelianPowerAbove.comp (f : α → β) {w : ℕ → α} {r : ℝ}
    (h : AvoidsAbelianPowerAbove (f ∘ w) r) : AvoidsAbelianPowerAbove w r := by
  intro x₁ y rest x₂ hfac hm
  have hfac' : IsFactorOfInf
      ((x₁.map f ++ y.map f) ++ (rest.map (map f)).flatten ++ x₂.map f) (f ∘ w) := by
    simpa only [map_append, map_flatten] using hfac.map_comp f
  simpa only [multiAbelianExponent_map] using
    h (x₁.map f) (y.map f) (rest.map (map f)) (x₂.map f) hfac' (hm.map f)

/-- Composing `w` with an injective letter map preserves `AvoidsAbelianPowerAbove`. -/
lemma avoidsAbelianPowerAbove_comp_iff {f : α → β} (hf : Function.Injective f)
    (w : ℕ → α) (r : ℝ) :
    AvoidsAbelianPowerAbove (f ∘ w) r ↔ AvoidsAbelianPowerAbove w r := by
  refine ⟨fun h ↦ h.comp f, fun h x₁' y' rest' x₂' hfac hm ↦ ?_⟩
  rcases isFactorOfInf_comp_iff.mp hfac with ⟨v, hv, hmap⟩
  obtain ⟨u, mid, x₂, hu, hmid, hx₂, hv_eq⟩ := exists_triple_map_eq_of_map_eq hmap
  obtain ⟨x₁, y, hx₁, hy, hxy⟩ := exists_pair_map_eq_of_map_eq hu
  obtain ⟨rest, hrest_map, hrest_flat⟩ := exists_list_map_eq_of_map_eq rest' hmid
  have hm_v : IsMultiAbelianFactor x₁ y rest x₂ := by
    rw [← isMultiAbelianFactor_map_iff hf, hx₁, hy, hrest_map, hx₂]; exact hm
  have hv_form : (x₁ ++ y) ++ rest.flatten ++ x₂ = v := by rw [hrest_flat, hxy, hv_eq]
  have hres := h x₁ y rest x₂ (hv_form ▸ hv) hm_v
  have hlen₁ : x₁.length = x₁'.length := by rw [← length_map (f := f), hx₁]
  have hlen_y : y.length = y'.length := by rw [← length_map (f := f), hy]
  have hlen_r : rest.length = rest'.length := by rw [← length_map (f := map f), hrest_map]
  have hlen₂ : x₂.length = x₂'.length := by rw [← length_map (f := f), hx₂]
  simpa only [multiAbelianExponent, hlen₁, hlen_y, hlen_r, hlen₂] using hres

/-- Every injective infinite word `w : ℕ → α` contains no Abelian factors and hence avoids Abelian
powers above every `r : ℝ`. -/
lemma avoidsAbelianPowerAbove_of_injective {w : ℕ → α} (hw : Function.Injective w) (r : ℝ) :
    AvoidsAbelianPowerAbove w r := by
  intro x₁ y rest x₂ hfac hm
  rcases hfac with ⟨i, hi⟩
  have hnd : (infSlice w i ((x₁ ++ y) ++ rest.flatten ++ x₂).length).Nodup := by
    rw [infSlice_def]
    exact nodup_range.map (fun _ _ h ↦ Nat.add_left_cancel (hw h))
  have hinf : (x₁ ++ (y ++ rest.flatten) ++ x₂) <:+:
      infSlice w i ((x₁ ++ y) ++ rest.flatten ++ x₂).length := by
    rw [hi]; simp only [append_assoc]; exact infix_refl _
  exact False.elim (hnd.not_isAbelianFactor hinf ⟨hm.1.1, hm.1.2⟩)

/-- If `w` contains an Abelian square as a factor and avoids Abelian powers above `r`, then
`2 ≤ r`. -/
lemma two_le_of_avoidsAbelianPowerAbove_of_isAbelianSquare {w : ℕ → α} {r : ℝ}
    (hw : AvoidsAbelianPowerAbove w r) {u : List α} (hu : IsFactorOfInf u w)
    (hsq : IsAbelianSquare u) : 2 ≤ r := by
  rcases isAbelianSquare_iff_exists_isAbelianFactor.mp hsq with ⟨x₁, x₂, hab, rfl⟩
  have hfac : IsFactorOfInf (x₁ ++ [] ++ x₂) w := by simpa only [append_nil] using hu
  have hle := hw.le_of_isAbelianFactor hfac hab
  rwa [hab.abelianExponent_nil] at hle

/-- The Abelian repetition threshold `ART(n)` on an `n`-letter alphabet `Fin n`. -/
noncomputable def abelianRepetitionThreshold (n : ℕ) : ℝ :=
  sInf { r : ℝ | ∃ w : ℕ → Fin n, AvoidsAbelianPowerAbove w r }

lemma abelianRepetitionThreshold_def (n : ℕ) :
    abelianRepetitionThreshold n =
      sInf { r : ℝ | ∃ w : ℕ → Fin n, AvoidsAbelianPowerAbove w r } := rfl

lemma abelianRepetitionThreshold_zero : abelianRepetitionThreshold 0 = 0 := by
  have hempty : { r : ℝ | ∃ w : ℕ → Fin 0, AvoidsAbelianPowerAbove w r } = ∅ := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
    intro w _; exact Fin.elim0 (w 0)
  rw [abelianRepetitionThreshold_def, hempty, Real.sInf_empty]
end AbelianAvoidance

section ThresholdBounds

private lemma exists_repeated_letter_factor_fin {n : ℕ} (w : ℕ → Fin n) :
    ∃ (x y : List (Fin n)),
      IsFactorOfInf (x ++ y ++ x) w ∧ IsPowerFactor x y ∧ x.length = 1 ∧
        x.length + y.length ≤ n := by
  have hcard : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by
    simp only [Fintype.card_fin, Nat.lt_succ_self]
  obtain ⟨i₀, j₀, hne, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (n + 1) ↦ w k.val) hcard
  suffices h : ∀ i j : ℕ, i < j → j ≤ n → w i = w j →
      ∃ x y : List (Fin n), IsFactorOfInf (x ++ y ++ x) w ∧ IsPowerFactor x y ∧
        x.length = 1 ∧ x.length + y.length ≤ n by
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact h i₀.val j₀.val hlt (Nat.le_of_lt_succ j₀.isLt) heq
    · exact h j₀.val i₀.val hgt (Nat.le_of_lt_succ i₀.isLt) heq.symm
  intro i j hij hjn hwij
  let x : List (Fin n) := [w i]
  let y : List (Fin n) := infSlice w (i + 1) (j - i - 1)
  have hslice_eq : infSlice w i (j - i + 1) = x ++ y ++ x := by
    have h1 : 1 + (j - i - 1) = j - i := by omega
    have h2 : i + (j - i) = j := by omega
    calc infSlice w i (j - i + 1)
        = infSlice w i (j - i) ++ infSlice w (i + (j - i)) 1 := infSlice_add w i (j - i) 1
      _ = infSlice w i (1 + (j - i - 1)) ++ [w j] := by rw [h1, h2, infSlice_one]
      _ = infSlice w i 1 ++ infSlice w (i + 1) (j - i - 1) ++ [w j] := by rw [infSlice_add]
      _ = x ++ y ++ x := by simp only [infSlice_one, x, y, hwij]
  refine ⟨x, y, ?_, by simp [isPowerFactor_iff, x], rfl, ?_⟩
  · rw [← hslice_eq]; exact isFactorOfInf_infSlice w i (j - i + 1)
  · simp only [x, y, length_singleton, length_infSlice]; omega

/-- Pigeonhole lower bound for ordinary power avoidance over `Fin n`: any `w : ℕ → Fin n` and `r`
satisfying `AvoidsPowerAbove w r` obeys `1 + 1 / (n : ℝ) ≤ r`. -/
lemma one_add_inv_le_of_avoidsPowerAbove {n : ℕ} {w : ℕ → Fin n} {r : ℝ}
    (hw : AvoidsPowerAbove w r) : 1 + 1 / (n : ℝ) ≤ r := by
  obtain ⟨x, y, hfac, hpf, hx_len, hxy_le⟩ := exists_repeated_letter_factor_fin w
  have hle : powerExponent x y ≤ r := hw.le_of_isPowerFactor hfac hpf
  have hm_pos : (0 : ℝ) < ((x.length + y.length : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < x.length + y.length)
  have hm_le : ((x.length + y.length : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hxy_le
  have hexp : powerExponent x y = 1 + 1 / ((x.length + y.length : ℕ) : ℝ) := by
    rw [powerExponent, Nat.cast_add, add_div, div_self hm_pos.ne', hx_len, Nat.cast_one]
  have hinv : 1 / (n : ℝ) ≤ 1 / ((x.length + y.length : ℕ) : ℝ) :=
    one_div_le_one_div_of_le hm_pos hm_le
  linarith

/-- Pigeonhole lower bound for Abelian power avoidance over `Fin n`: any `w : ℕ → Fin n` and `r`
satisfying `AvoidsAbelianPowerAbove w r` obeys `1 + 1 / (n : ℝ) ≤ r`. -/
lemma one_add_inv_le_of_avoidsAbelianPowerAbove {n : ℕ} {w : ℕ → Fin n} {r : ℝ}
    (hw : AvoidsAbelianPowerAbove w r) : 1 + 1 / (n : ℝ) ≤ r :=
  one_add_inv_le_of_avoidsPowerAbove hw.avoidsPowerAbove

/-- For every `n : ℕ`, `{ r : ℝ | ∃ w : ℕ → Fin n, AvoidsAbelianPowerAbove w r }` is bounded below
by `1 + 1 / (n : ℝ)`. -/
lemma bddBelow_avoidsAbelianPowerAbove (n : ℕ) :
    BddBelow { r : ℝ | ∃ w : ℕ → Fin n, AvoidsAbelianPowerAbove w r } :=
  ⟨1 + 1 / (n : ℝ), fun _ ⟨_, hw⟩ ↦ one_add_inv_le_of_avoidsAbelianPowerAbove hw⟩

/-- For every `n : ℕ`, `{ r : ℝ | ∃ w : ℕ → Fin n, AvoidsPowerAbove w r }` is bounded below by
`1 + 1 / (n : ℝ)`. -/
lemma bddBelow_avoidsPowerAbove (n : ℕ) :
    BddBelow { r : ℝ | ∃ w : ℕ → Fin n, AvoidsPowerAbove w r } :=
  ⟨1 + 1 / (n : ℝ), fun _ ⟨_, hw⟩ ↦ one_add_inv_le_of_avoidsPowerAbove hw⟩

/-- Any explicit avoidance witness `AvoidsAbelianPowerAbove w r` over `Fin n` implies
`ART(n) ≤ r`. -/
lemma abelianRepetitionThreshold_le_of_avoidsAbelianPowerAbove {n : ℕ} {w : ℕ → Fin n} {r : ℝ}
    (hw : AvoidsAbelianPowerAbove w r) : abelianRepetitionThreshold n ≤ r :=
  csInf_le (bddBelow_avoidsAbelianPowerAbove n) ⟨w, hw⟩

/-- Any explicit avoidance witness `AvoidsPowerAbove w r` over `Fin n` implies `RT(n) ≤ r`. -/
lemma repetitiveThreshold_le_of_avoidsPowerAbove {n : ℕ} {w : ℕ → Fin n} {r : ℝ}
    (hw : AvoidsPowerAbove w r) : repetitiveThreshold n ≤ r :=
  csInf_le (bddBelow_avoidsPowerAbove n) ⟨w, hw⟩

/-- Universal pigeonhole lower bound `1 + 1 / n ≤ ART(n)` whenever the avoidance set on `Fin n` is
nonempty. -/
theorem one_add_inv_le_abelianRepetitionThreshold {n : ℕ}
    (hne : { r : ℝ | ∃ w : ℕ → Fin n, AvoidsAbelianPowerAbove w r }.Nonempty) :
    1 + 1 / (n : ℝ) ≤ abelianRepetitionThreshold n :=
  le_csInf hne fun _ ⟨_, hw⟩ ↦ one_add_inv_le_of_avoidsAbelianPowerAbove hw

/-- Strict lower bound `1 < ART(n)` whenever the avoidance set on `Fin n` is nonempty. -/
theorem one_lt_abelianRepetitionThreshold {n : ℕ}
    (hne : { r : ℝ | ∃ w : ℕ → Fin n, AvoidsAbelianPowerAbove w r }.Nonempty) :
    1 < abelianRepetitionThreshold n := by
  rcases hne with ⟨r₀, w₀, hw₀⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fin.pos (w₀ 0))
  exact (lt_add_of_pos_right _ (one_div_pos.mpr hn_pos)).trans_le
    (one_add_inv_le_abelianRepetitionThreshold ⟨r₀, w₀, hw₀⟩)

/-- Universal pigeonhole lower bound `1 + 1 / n ≤ RT(n)` whenever the ordinary avoidance set on
`Fin n` is nonempty. -/
theorem one_add_inv_le_repetitiveThreshold {n : ℕ}
    (hne : { r : ℝ | ∃ w : ℕ → Fin n, AvoidsPowerAbove w r }.Nonempty) :
    1 + 1 / (n : ℝ) ≤ repetitiveThreshold n :=
  le_csInf hne fun _ ⟨_, hw⟩ ↦ one_add_inv_le_of_avoidsPowerAbove hw

/-- Strict lower bound `1 < RT(n)` whenever the ordinary avoidance set on `Fin n` is nonempty. -/
theorem one_lt_repetitiveThreshold {n : ℕ}
    (hne : { r : ℝ | ∃ w : ℕ → Fin n, AvoidsPowerAbove w r }.Nonempty) :
    1 < repetitiveThreshold n := by
  rcases hne with ⟨r₀, w₀, hw₀⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fin.pos (w₀ 0))
  exact (lt_add_of_pos_right _ (one_div_pos.mpr hn_pos)).trans_le
    (one_add_inv_le_repetitiveThreshold ⟨r₀, w₀, hw₀⟩)

/-- Whenever the Abelian avoidance set on `Fin n` is nonempty, `RT(n) ≤ ART(n)`. -/
theorem repetitiveThreshold_le_abelianRepetitionThreshold {n : ℕ}
    (hne : { r : ℝ | ∃ w : ℕ → Fin n, AvoidsAbelianPowerAbove w r }.Nonempty) :
    repetitiveThreshold n ≤ abelianRepetitionThreshold n :=
  le_csInf hne fun _ ⟨_, hw⟩ ↦ repetitiveThreshold_le_of_avoidsPowerAbove hw.avoidsPowerAbove

/-- Antitonicity of `ART(n)` in the alphabet size `m ≤ n` whenever the avoidance set on `Fin m` is
nonempty. -/
theorem abelianRepetitionThreshold_anti {m n : ℕ} (hmn : m ≤ n)
    (hne : { r : ℝ | ∃ w : ℕ → Fin m, AvoidsAbelianPowerAbove w r }.Nonempty) :
    abelianRepetitionThreshold n ≤ abelianRepetitionThreshold m := by
  refine le_csInf hne fun r ⟨w, hw⟩ ↦ ?_
  have hw' : AvoidsAbelianPowerAbove (Fin.castLE hmn ∘ w) r :=
    (avoidsAbelianPowerAbove_comp_iff (Fin.castLE_injective hmn) w r).mpr hw
  exact abelianRepetitionThreshold_le_of_avoidsAbelianPowerAbove hw'

end ThresholdBounds

section SmallAlphabetThresholds

/-- Every word of length `2` over `Fin 1` is an Abelian square (and an ordinary square). -/
lemma exists_infix_isAbelianSquare_fin_one {v : List (Fin 1)} (hv : v.length = 2) :
    ∃ u : List (Fin 1), u <:+: v ∧ IsAbelianSquare u := by
  rcases v with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;>
    try (simp only [length_nil, length_cons] at hv; omega)
  obtain rfl : a = b := Subsingleton.elim a b
  exact ⟨[a, a], infix_refl _, ⟨[a], [a], IsAnagram.refl _, Nat.one_pos, rfl⟩⟩

private lemma exists_infix_isSquare_fin_two {v : List (Fin 2)} (hv : v.length = 4) :
    ∃ x : List (Fin 2), 0 < x.length ∧ (x ++ x) <:+: v := by
  rcases v with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩⟩ <;>
    try (simp only [length_nil, length_cons] at hv; omega)
  by_cases hab : a = b
  · subst hab; exact ⟨[a], Nat.one_pos, ⟨[], [c, d], rfl⟩⟩
  · by_cases hbc : b = c
    · subst hbc; exact ⟨[b], Nat.one_pos, ⟨[a], [d], rfl⟩⟩
    · by_cases hcd : c = d
      · subst hcd; exact ⟨[c], Nat.one_pos, ⟨[a, b], [], rfl⟩⟩
      · obtain rfl : a = c := Fin.ext (by omega)
        obtain rfl : b = d := Fin.ext (by omega)
        exact ⟨[a, b], by simp, infix_refl _⟩

/-- Every word of length `4` over `Fin 2` contains an Abelian square as a contiguous infix. -/
lemma exists_infix_isAbelianSquare_fin_two {v : List (Fin 2)} (hv : v.length = 4) :
    ∃ u : List (Fin 2), u <:+: v ∧ IsAbelianSquare u := by
  obtain ⟨x, hx, hinf⟩ := exists_infix_isSquare_fin_two hv
  exact ⟨x ++ x, hinf, ⟨x, x, IsAnagram.refl _, hx, rfl⟩⟩

private lemma fin_three_injective_pair {a b : Fin 3} (hab : a ≠ b) :
    ∃ f : Fin 3 → Fin 3, Function.Injective f ∧ f a = 0 ∧ f b = 1 := by
  fin_cases a <;> fin_cases b
  · exact absurd rfl hab
  · exact ⟨id, Function.injective_id, rfl, rfl⟩
  · exact ⟨![0, 2, 1], by decide, rfl, rfl⟩
  · exact ⟨![1, 0, 2], by decide, rfl, rfl⟩
  · exact absurd rfl hab
  · exact ⟨![2, 0, 1], by decide, rfl, rfl⟩
  · exact ⟨![1, 2, 0], by decide, rfl, rfl⟩
  · exact ⟨![2, 1, 0], by decide, rfl, rfl⟩
  · exact absurd rfl hab

private lemma not_abelianSquareFree_fin_three_normalized {x₂ x₃ x₄ x₅ x₆ x₇ : Fin 3}
    (hfree : ∀ u : List (Fin 3), u <:+: [0, 1, x₂, x₃, x₄, x₅, x₆, x₇] → ¬ IsAbelianSquare u) :
    False := by
  have hsq2 : ∀ (p q : List (Fin 3)) (a : Fin 3),
      p ++ [a, a] ++ q = [0, 1, x₂, x₃, x₄, x₅, x₆, x₇] → False := fun p q a hpq ↦
    hfree [a, a] ⟨p, q, hpq⟩ ⟨[a], [a], IsAnagram.refl _, Nat.one_pos, rfl⟩
  have hsq4 : ∀ (p q : List (Fin 3)) (a b c d : Fin 3),
      [a, b].IsAnagram [c, d] → p ++ [a, b, c, d] ++ q = [0, 1, x₂, x₃, x₄, x₅, x₆, x₇] → False :=
    fun p q a b c d hab hpq ↦
      hfree [a, b, c, d] ⟨p, q, hpq⟩ ⟨[a, b], [c, d], hab, by simp, rfl⟩
  have hsq6 : ∀ (p q : List (Fin 3)) (a b c d e f : Fin 3),
      [a, b, c].IsAnagram [d, e, f] →
        p ++ [a, b, c, d, e, f] ++ q = [0, 1, x₂, x₃, x₄, x₅, x₆, x₇] → False :=
    fun p q a b c d e f habc hpq ↦
      hfree [a, b, c, d, e, f] ⟨p, q, hpq⟩ ⟨[a, b, c], [d, e, f], habc, by simp, rfl⟩
  have hsq8 : ∀ a b c d e f g h : Fin 3,
      [a, b, c, d].IsAnagram [e, f, g, h] →
        [a, b, c, d, e, f, g, h] = [0, 1, x₂, x₃, x₄, x₅, x₆, x₇] → False :=
    fun a b c d e f g h habcd hpq ↦
      hfree [a, b, c, d, e, f, g, h] (hpq ▸ infix_refl _)
        ⟨[a, b, c, d], [e, f, g, h], habcd, by simp, rfl⟩
  fin_cases x₂
  · fin_cases x₃
    · exact hsq2 [0, 1] [x₄, x₅, x₆, x₇] 0 rfl
    · exact hsq4 [] [x₄, x₅, x₆, x₇] 0 1 0 1 (by decide) rfl
    · fin_cases x₄
      · fin_cases x₅
        · exact hsq2 [0, 1, 0, 2] [x₆, x₇] 0 rfl
        · fin_cases x₆
          · fin_cases x₇
            · exact hsq2 [0, 1, 0, 2, 0, 1] [] 0 rfl
            · exact hsq4 [0, 1, 0, 2] [] 0 1 0 1 (by decide) rfl
            · exact hsq8 0 1 0 2 0 1 0 2 (by decide) rfl
          · exact hsq2 [0, 1, 0, 2, 0] [x₇] 1 rfl
          · exact hsq6 [0] [x₇] 1 0 2 0 1 2 (by decide) rfl
        · exact hsq4 [0, 1] [x₆, x₇] 0 2 0 2 (by decide) rfl
      · fin_cases x₅
        · fin_cases x₆
          · exact hsq2 [0, 1, 0, 2, 1] [x₇] 0 rfl
          · fin_cases x₇
            · exact hsq4 [0, 1, 0, 2] [] 1 0 1 0 (by decide) rfl
            · exact hsq2 [0, 1, 0, 2, 1, 0] [] 1 rfl
            · exact hsq6 [0, 1] [] 0 2 1 0 1 2 (by decide) rfl
          · exact hsq6 [0] [x₇] 1 0 2 1 0 2 (by decide) rfl
        · exact hsq2 [0, 1, 0, 2] [x₆, x₇] 1 rfl
        · fin_cases x₆
          · exact hsq6 [0] [x₇] 1 0 2 1 2 0 (by decide) rfl
          · exact hsq4 [0, 1, 0] [x₇] 2 1 2 1 (by decide) rfl
          · exact hsq2 [0, 1, 0, 2, 1] [x₇] 2 rfl
      · exact hsq2 [0, 1, 0] [x₅, x₆, x₇] 2 rfl
  · exact hsq2 [0] [x₃, x₄, x₅, x₆, x₇] 1 rfl
  · fin_cases x₃
    · fin_cases x₄
      · exact hsq2 [0, 1, 2] [x₅, x₆, x₇] 0 rfl
      · fin_cases x₅
        · fin_cases x₆
          · exact hsq2 [0, 1, 2, 0, 1] [x₇] 0 rfl
          · exact hsq4 [0, 1, 2] [x₇] 0 1 0 1 (by decide) rfl
          · exact hsq6 [0] [x₇] 1 2 0 1 0 2 (by decide) rfl
        · exact hsq2 [0, 1, 2, 0] [x₆, x₇] 1 rfl
        · exact hsq6 [] [x₆, x₇] 0 1 2 0 1 2 (by decide) rfl
      · fin_cases x₅
        · exact hsq4 [0, 1] [x₆, x₇] 2 0 2 0 (by decide) rfl
        · exact hsq6 [] [x₆, x₇] 0 1 2 0 2 1 (by decide) rfl
        · exact hsq2 [0, 1, 2, 0] [x₆, x₇] 2 rfl
    · fin_cases x₄
      · fin_cases x₅
        · exact hsq2 [0, 1, 2, 1] [x₆, x₇] 0 rfl
        · fin_cases x₆
          · exact hsq4 [0, 1, 2] [x₇] 1 0 1 0 (by decide) rfl
          · exact hsq2 [0, 1, 2, 1, 0] [x₇] 1 rfl
          · fin_cases x₇
            · exact hsq6 [0, 1] [] 2 1 0 1 2 0 (by decide) rfl
            · exact hsq8 0 1 2 1 0 1 2 1 (by decide) rfl
            · exact hsq2 [0, 1, 2, 1, 0, 1] [] 2 rfl
        · exact hsq6 [] [x₆, x₇] 0 1 2 1 0 2 (by decide) rfl
      · exact hsq2 [0, 1, 2] [x₅, x₆, x₇] 1 rfl
      · exact hsq4 [0] [x₅, x₆, x₇] 1 2 1 2 (by decide) rfl
    · exact hsq2 [0, 1] [x₄, x₅, x₆, x₇] 2 rfl

/-- Every word of length `8` over `Fin 3` contains an Abelian square as a contiguous infix. -/
theorem exists_infix_isAbelianSquare_fin_three {v : List (Fin 3)} (hv : v.length = 8) :
    ∃ u : List (Fin 3), u <:+: v ∧ IsAbelianSquare u := by
  rcases v with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | ⟨x₄, _ | ⟨x₅, _ | ⟨x₆, _ | ⟨x₇, _ |
      ⟨x₈, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp only [length_nil, length_cons] at hv; omega)
  by_contra hnot
  push Not at hnot
  have hne : x₀ ≠ x₁ := by
    rintro rfl
    exact hnot [x₀, x₀] ⟨[], [x₂, x₃, x₄, x₅, x₆, x₇], rfl⟩
      ⟨[x₀], [x₀], IsAnagram.refl _, Nat.one_pos, rfl⟩
  obtain ⟨f, hfinj, hf0, hf1⟩ := fin_three_injective_pair hne
  refine not_abelianSquareFree_fin_three_normalized (x₂ := f x₂) (x₃ := f x₃) (x₄ := f x₄)
    (x₅ := f x₅) (x₆ := f x₆) (x₇ := f x₇) fun u hu hsq ↦ ?_
  have heqv : [0, 1, f x₂, f x₃, f x₄, f x₅, f x₆, f x₇] =
      [x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇].map f := by simp only [map_cons, map_nil, hf0, hf1]
  rw [heqv] at hu
  rcases hu with ⟨l, r, hlr⟩
  let u₀ := ([x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇].drop l.length).take u.length
  have hu₀_infix : u₀ <:+: [x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇] :=
    (take_prefix _ _).isInfix.trans (drop_suffix _ _).isInfix
  have hu₀_map : u₀.map f = u := by
    have htd := congrArg (fun t ↦ (t.drop l.length).take u.length) hlr
    simpa only [u₀, ← map_drop, ← map_take, append_assoc, drop_left, take_left] using htd.symm
  exact hnot u₀ hu₀_infix ((isAbelianSquare_map_iff hfinj).mp (hu₀_map.symm ▸ hsq))

/-- Every right-infinite word over `Fin n` with `1 ≤ n ≤ 3` contains an Abelian square as a
factor. -/
theorem exists_isFactorOfInf_isAbelianSquare_of_le_three {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3)
    (w : ℕ → Fin n) : ∃ u : List (Fin n), IsFactorOfInf u w ∧ IsAbelianSquare u := by
  have hcas : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hcas with rfl | rfl | rfl
  · obtain ⟨u, hu, hsq⟩ := exists_infix_isAbelianSquare_fin_one (length_infPrefix w 2)
    exact ⟨u, isFactorOfInf_iff_exists_infix_infPrefix.mpr ⟨2, hu⟩, hsq⟩
  · obtain ⟨u, hu, hsq⟩ := exists_infix_isAbelianSquare_fin_two (length_infPrefix w 4)
    exact ⟨u, isFactorOfInf_iff_exists_infix_infPrefix.mpr ⟨4, hu⟩, hsq⟩
  · obtain ⟨u, hu, hsq⟩ := exists_infix_isAbelianSquare_fin_three (length_infPrefix w 8)
    exact ⟨u, isFactorOfInf_iff_exists_infix_infPrefix.mpr ⟨8, hu⟩, hsq⟩

/-- Over `Fin 1`, no right-infinite word avoids ordinary fractional powers above any `r : ℝ`. -/
theorem not_avoidsPowerAbove_fin_one (w : ℕ → Fin 1) (r : ℝ) : ¬ AvoidsPowerAbove w r := by
  intro hw
  obtain ⟨m, hm⟩ := exists_nat_gt r
  let u : List (Fin 1) := ([0] ++ []) ++ (replicate m ([0] ++ [])).flatten ++ [0]
  have hu_eq : u = infPrefix w u.length := by
    refine ext_getElem (length_infPrefix w u.length).symm fun i hi₁ hi₂ ↦ ?_
    exact Subsingleton.elim _ _
  have hfac : IsFactorOfInf u w :=
    isFactorOfInf_iff_exists_infix_infPrefix.mpr ⟨u.length, hu_eq ▸ infix_refl _⟩
  have hpf : IsPowerFactor ([0] : List (Fin 1)) [] := Nat.one_pos
  have hle := hw [0] [] m hfac hpf
  have hexp : multiPowerExponent ([0] : List (Fin 1)) [] m = ((m + 2 : ℕ) : ℝ) := by
    simp only [multiPowerExponent, length_singleton, length_nil, Nat.add_zero, Nat.mul_one,
      Nat.cast_one, div_one]
  rw [hexp] at hle
  have hm_lt : (m : ℝ) < ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : m < m + 2)
  linarith

/-- Over `Fin 1`, no right-infinite word avoids Abelian powers above any `r : ℝ`. -/
theorem not_avoidsAbelianPowerAbove_fin_one (w : ℕ → Fin 1) (r : ℝ) :
    ¬ AvoidsAbelianPowerAbove w r :=
  fun hw ↦ not_avoidsPowerAbove_fin_one w r hw.avoidsPowerAbove

/-- Over `Fin 2`, every right-infinite word avoiding ordinary fractional powers above `r` satisfies
`2 ≤ r`. -/
theorem two_le_of_avoidsPowerAbove_fin_two {w : ℕ → Fin 2} {r : ℝ}
    (hw : AvoidsPowerAbove w r) : 2 ≤ r := by
  obtain ⟨x, hx, hinf⟩ := exists_infix_isSquare_fin_two (length_infPrefix w 4)
  have hfac : IsFactorOfInf (x ++ [] ++ x) w :=
    isFactorOfInf_iff_exists_infix_infPrefix.mpr ⟨4, by simpa only [append_nil] using hinf⟩
  have hpf : IsPowerFactor x ([] : List (Fin 2)) := hx
  have hle := hw.le_of_isPowerFactor hfac hpf
  rwa [hpf.powerExponent_eq_two_iff.mpr rfl] at hle

/-- For `1 ≤ n ≤ 3`, every word `w : ℕ → Fin n` avoiding Abelian powers above `r` satisfies
`2 ≤ r`. -/
theorem two_le_of_avoidsAbelianPowerAbove_of_le_three {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3)
    {w : ℕ → Fin n} {r : ℝ} (hw : AvoidsAbelianPowerAbove w r) : 2 ≤ r := by
  obtain ⟨u, hu, hsq⟩ := exists_isFactorOfInf_isAbelianSquare_of_le_three hn1 hn3 w
  exact two_le_of_avoidsAbelianPowerAbove_of_isAbelianSquare hw hu hsq

/-- For `1 ≤ n ≤ 3` and `r < 2`, no right-infinite word over `Fin n` avoids Abelian powers above
`r` (since Abelian squares are unavoidable on `3` or fewer letters). -/
theorem not_exists_avoidsAbelianPowerAbove_of_le_three_of_lt_two {n : ℕ}
    (hn1 : 1 ≤ n) (hn3 : n ≤ 3) {r : ℝ} (hr : r < 2) :
    ¬ ∃ w : ℕ → Fin n, AvoidsAbelianPowerAbove w r :=
  fun ⟨_, hw⟩ ↦ not_le_of_gt hr (two_le_of_avoidsAbelianPowerAbove_of_le_three hn1 hn3 hw)

end SmallAlphabetThresholds

/-! ### 4. Concrete Separation and Sharpness Witnesses -/

section Witnesses

/-- `[0, 1]` and `[1, 0]` are anagrams over `Fin 2`. -/
lemma isAnagram_zero_one_one_zero : IsAnagram ([0, 1] : List (Fin 2)) [1, 0] := by decide

/-- `[0, 1]` and `[0, 0]` are not anagrams over `Fin 2`. -/
lemma not_isAnagram_zero_one_zero_zero : ¬ IsAnagram ([0, 1] : List (Fin 2)) [0, 0] := by decide

/-- `([0], [1], [0])` is an Abelian factor in `[0, 1, 0]` over `Fin 2`. -/
lemma isAbelianFactor_zero_one_zero : IsAbelianFactor ([0] : List (Fin 2)) [1] [0] :=
  ⟨IsAnagram.refl _, Nat.one_pos⟩

/-- The Abelian factor `([0], [1], [0])` of `[0, 1, 0]` has exponent `3 / 2`. -/
lemma abelianExponent_zero_one_zero : abelianExponent ([0] : List (Fin 2)) [1] [0] = 3 / 2 := by
  norm_num [abelianExponent]

/-- The rational Abelian exponent of `([0], [1], [0])` is `3 / 2`. -/
lemma abelianExponentRat_zero_one_zero :
    abelianExponentRat ([0] : List (Fin 2)) [1] [0] = 3 / 2 := by
  norm_num [abelianExponentRat]

/-- The ternary word `[0, 1, 2]` contains no Abelian factor `x₁ ++ y ++ x₂`. -/
lemma not_exists_isAbelianFactor_zero_one_two :
    ¬ ∃ x₁ y x₂ : List (Fin 3), x₁ ++ y ++ x₂ <:+: [0, 1, 2] ∧ IsAbelianFactor x₁ y x₂ :=
  fun ⟨_, _, _, hinf, hab⟩ ↦ (by decide : ([0, 1, 2] : List (Fin 3)).Nodup).not_isAbelianFactor
    hinf hab

/-- `[0, 1, 0, 1]` is an Abelian square over `Fin 2`. -/
lemma isAbelianSquare_zero_one_zero_one : IsAbelianSquare ([0, 1, 0, 1] : List (Fin 2)) := by decide

/-- `[0, 1, 1, 0]` is an Abelian square over `Fin 2`. -/
lemma isAbelianSquare_zero_one_one_zero : IsAbelianSquare ([0, 1, 1, 0] : List (Fin 2)) := by decide

/-- `[0, 1, 1, 0]` is not an ordinary square `u ++ u` (`0 < u.length`), separating Abelian squares
from ordinary squares. -/
lemma not_isSquare_zero_one_one_zero :
    ¬ ∃ u : List (Fin 2), 0 < u.length ∧ ([0, 1, 1, 0] : List (Fin 2)) = u ++ u := by
  rintro ⟨u, hu_pos, heq⟩
  have hlen : u.length = 2 := by
    have := congrArg length heq; simp only [length_append, length_cons, length_nil] at this; omega
  rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;>
    try (simp only [length_nil, length_cons] at hlen; omega)
  simp only [cons_append, nil_append, cons.injEq, and_true] at heq
  have h01 : (0 : Fin 2) = 1 := heq.1.trans heq.2.2.1.symm
  exact absurd h01 (by decide)

/-- Over `ℕ`, `id : ℕ → ℕ` contains no Abelian factors and thus satisfies
`AvoidsAbelianPowerAbove id r` for every `r : ℝ`. -/
lemma avoidsAbelianPowerAbove_id (r : ℝ) : AvoidsAbelianPowerAbove (id : ℕ → ℕ) r :=
  avoidsAbelianPowerAbove_of_injective Function.injective_id r

private lemma isInfix_eq_take_drop {α : Type*} {u v : List α} (h : u <:+: v) :
    ∃ k ≤ v.length - u.length, u = (v.drop k).take u.length := by
  rcases h with ⟨l, r, rfl⟩
  refine ⟨l.length, by simp only [length_append]; omega, by simp only [append_assoc, drop_left,
    take_left]⟩

private lemma not_isAbelianSquare_of_count_ne {α : Type*} [DecidableEq α] {v : List α}
    (h : IsAbelianSquare v) {a : α}
    (hne : (v.take (v.length / 2)).count a ≠ (v.drop (v.length / 2)).count a) : False :=
  hne ((isAbelianSquare_iff_take_drop.mp h).2.2.count_eq a)

/-- `[0, 1, 0]` over `Fin 2` contains no Abelian square, proving sharpness of length `4`. -/
lemma not_infix_isAbelianSquare_zero_one_zero :
    ∀ u : List (Fin 2), u <:+: [0, 1, 0] → ¬ IsAbelianSquare u := by
  intro u hu hsq
  obtain ⟨k, hk, heq⟩ := isInfix_eq_take_drop hu
  have hlen : u.length ≤ 3 := by simpa only [length_cons, length_nil] using hu.length_le
  have hmod : u.length = 2 := by
    rcases hsq.even_length with ⟨m, hm⟩; have hpos := hsq.length_pos; omega
  rw [hmod] at hk heq; subst heq
  have hk2 : k < 2 := by simp only [length_cons, length_nil] at hk; omega
  obtain ⟨a, ha⟩ := (by decide : ∀ j : Fin 2, ∃ a : Fin 2,
    let s := (([0, 1, 0] : List (Fin 2)).drop j.val).take 2
    (s.take (s.length / 2)).count a ≠ (s.drop (s.length / 2)).count a) ⟨k, hk2⟩
  exact not_isAbelianSquare_of_count_ne hsq ha

/-- `[0, 1, 0, 2, 0, 1, 0]` over `Fin 3` contains no Abelian square, proving sharpness of length
`8`. -/
lemma not_infix_isAbelianSquare_ternary_seven :
    ∀ u : List (Fin 3), u <:+: [0, 1, 0, 2, 0, 1, 0] → ¬ IsAbelianSquare u := by
  intro u hu hsq
  obtain ⟨k, hk, heq⟩ := isInfix_eq_take_drop hu
  have hlen : u.length ≤ 7 := by simpa only [length_cons, length_nil] using hu.length_le
  have hmod : u.length = 2 ∨ u.length = 4 ∨ u.length = 6 := by
    rcases hsq.even_length with ⟨m, hm⟩; have hpos := hsq.length_pos; omega
  rcases hmod with hu2 | hu4 | hu6
  · rw [hu2] at hk heq; subst heq
    have hk6 : k < 6 := by simp only [length_cons, length_nil] at hk; omega
    obtain ⟨a, ha⟩ := (by decide : ∀ j : Fin 6, ∃ a : Fin 3,
      let s := (([0, 1, 0, 2, 0, 1, 0] : List (Fin 3)).drop j.val).take 2
      (s.take (s.length / 2)).count a ≠ (s.drop (s.length / 2)).count a) ⟨k, hk6⟩
    exact not_isAbelianSquare_of_count_ne hsq ha
  · rw [hu4] at hk heq; subst heq
    have hk4 : k < 4 := by simp only [length_cons, length_nil] at hk; omega
    obtain ⟨a, ha⟩ := (by decide : ∀ j : Fin 4, ∃ a : Fin 3,
      let s := (([0, 1, 0, 2, 0, 1, 0] : List (Fin 3)).drop j.val).take 4
      (s.take (s.length / 2)).count a ≠ (s.drop (s.length / 2)).count a) ⟨k, hk4⟩
    exact not_isAbelianSquare_of_count_ne hsq ha
  · rw [hu6] at hk heq; subst heq
    have hk2 : k < 2 := by simp only [length_cons, length_nil] at hk; omega
    obtain ⟨a, ha⟩ := (by decide : ∀ j : Fin 2, ∃ a : Fin 3,
      let s := (([0, 1, 0, 2, 0, 1, 0] : List (Fin 3)).drop j.val).take 6
      (s.take (s.length / 2)).count a ≠ (s.drop (s.length / 2)).count a) ⟨k, hk2⟩
    exact not_isAbelianSquare_of_count_ne hsq ha
end Witnesses
end List
