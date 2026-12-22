module

public import PaperLib.GroupTheory.Coxeter.BruhatCover
public import Mathlib.Data.List.Lex
public import TauCeti.GroupTheory.Coxeter.Parabolic.Basic
public import TauCeti.GroupTheory.Coxeter.Parabolic.Product
public import TauCeti.GroupTheory.Coxeter.StrongExchange
public import TauCeti.GroupTheory.Perm.Coxeter

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.Coxeter.Geometric.Basic

/-!
# ShortLex and Inverse-ShortLex Normal Forms on Coxeter Systems

Let `cs : CoxeterSystem M W` be a Coxeter system whose simple reflection index type `B` carries a
finite linear order `[Fintype B] [LinearOrder B]`. This module develops the canonical greedy
normal forms on `W` following Björner–Brenti (*Combinatorics of Coxeter Groups*, §3.4):

1. **First right and left descents**: for every `w ≠ 1`, `cs.firstRightDescent w hw` and
   `cs.firstLeftDescent w hw` pick the least simple index in `B` that is a right (respectively left)
   descent of `w`, related by inversion (`w ↦ w⁻¹`).
2. **Inverse-ShortLex and ShortLex normal forms**: `cs.invShortLexNormalForm w` (right-greedy /
   reverse-lexicographically minimal reduced word) and `cs.shortLexNormalForm w` (left-greedy /
   lexicographically minimal reduced word) are defined by well-founded recursion on `cs.length w`.
   We establish their complete `@[simp]`/`_def`/`_iff` APIs, inversion duality
   `cs.invShortLexNormalForm w⁻¹ = (cs.shortLexNormalForm w).reverse`, prefix/suffix closure
   (`invShortLexNormalForm_take`, `shortLexNormalForm_drop`), and lexicographic minimality among
   all reduced words spelling `w`.
3. **Parabolic minimal coset representatives**: for `cs.IsMinimalCosetRep J w` with `w ≠ 1`, the
   first right descent — equivalently the last letter of `cs.invShortLexNormalForm w` — lies
   outside `J`.
4. **Björner–Brenti Theorem 3.4.8**: left multiplication of `cs.invShortLexNormalForm w` by a
   simple reflection `cs.simple i` deletes a unique letter (with explicit commuting prefix
   conjugation) when `i` is a left descent of `w`, and inserts a unique letter at a unique position
   when `i` is not a left descent of `w`.
5. **Concrete witness on `S₅`**: on `TauCeti.permCoxeterSystem 5`, we compute
   `invShortLexNormalForm` of `s₂ s₃ s₂ s₀` (the permutation `21543`) as `[2, 3, 2, 0]` and verify
   explicit descent and ascent applications of Björner–Brenti's normal-form multiplication theorem.

## Main declarations

* `CoxeterSystem.firstRightDescent`, `CoxeterSystem.firstLeftDescent`,
  `CoxeterSystem.isRightDescent_firstRightDescent`,
  `CoxeterSystem.firstRightDescent_le_of_isRightDescent`,
  `CoxeterSystem.firstRightDescent_eq_iff`,
  `CoxeterSystem.length_mul_simple_firstRightDescent`,
  `CoxeterSystem.isLeftDescent_firstLeftDescent`,
  `CoxeterSystem.firstLeftDescent_le_of_isLeftDescent`,
  `CoxeterSystem.firstLeftDescent_eq_iff`,
  `CoxeterSystem.firstLeftDescent_inv_eq_firstRightDescent`,
  `CoxeterSystem.firstRightDescent_inv_eq_firstLeftDescent`.
* `CoxeterSystem.invShortLexNormalForm`, `CoxeterSystem.shortLexNormalForm`,
  `CoxeterSystem.invShortLexNormalForm_one`, `CoxeterSystem.invShortLexNormalForm_simple`,
  `CoxeterSystem.invShortLexNormalForm_eq_nil_iff`,
  `CoxeterSystem.wordProd_invShortLexNormalForm`,
  `CoxeterSystem.isReduced_invShortLexNormalForm`,
  `CoxeterSystem.length_invShortLexNormalForm`,
  `CoxeterSystem.invShortLexNormalForm_ne_one`,
  `CoxeterSystem.shortLexNormalForm_one`, `CoxeterSystem.shortLexNormalForm_simple`,
  `CoxeterSystem.shortLexNormalForm_eq_nil_iff`,
  `CoxeterSystem.wordProd_shortLexNormalForm`,
  `CoxeterSystem.isReduced_shortLexNormalForm`,
  `CoxeterSystem.length_shortLexNormalForm`,
  `CoxeterSystem.shortLexNormalForm_ne_one`,
  `CoxeterSystem.invShortLexNormalForm_inv_eq_reverse_shortLexNormalForm`,
  `CoxeterSystem.shortLexNormalForm_inv_eq_reverse_invShortLexNormalForm`.
* `CoxeterSystem.invShortLexNormalForm_take`, `CoxeterSystem.shortLexNormalForm_drop`,
  `CoxeterSystem.invShortLexNormalForm_reverse_le_of_isReduced`,
  `CoxeterSystem.shortLexNormalForm_le_of_isReduced`,
  `CoxeterSystem.eq_invShortLexNormalForm_iff`,
  `CoxeterSystem.eq_shortLexNormalForm_iff`.
* `CoxeterSystem.firstRightDescent_not_mem_of_isMinimalCosetRep`,
  `CoxeterSystem.getLast_invShortLexNormalForm_not_mem_of_isMinimalCosetRep`.
* `CoxeterSystem.invShortLexNormalForm_simple_mul_of_isLeftDescent`,
  `CoxeterSystem.invShortLexNormalForm_simple_mul_of_not_isLeftDescent`.
-/

public section

namespace CoxeterSystem

section GeneralLemmas

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The unique right descent of a simple reflection `cs.simple i` is `i`. -/
@[simp]
theorem isRightDescent_simple_iff (i j : B) :
    cs.IsRightDescent (cs.simple i) j ↔ j = i := by
  constructor
  · intro h
    have h0 : cs.length (cs.simple i * cs.simple j) = 0 := by
      have hlen := cs.isRightDescent_iff.mp h
      rw [cs.length_simple] at hlen
      omega
    have heq := cs.length_eq_zero_iff.mp h0
    rw [mul_eq_one_iff_eq_inv, cs.inv_simple] at heq
    exact (cs.simple_injective heq).symm
  · rintro rfl
    rw [cs.isRightDescent_iff, cs.simple_mul_simple_self, cs.length_one, cs.length_simple]

/-- The unique left descent of a simple reflection `cs.simple i` is `i`. -/
@[simp]
theorem isLeftDescent_simple_iff (i j : B) :
    cs.IsLeftDescent (cs.simple i) j ↔ j = i := by
  rw [← cs.isRightDescent_inv_iff, cs.inv_simple, cs.isRightDescent_simple_iff]

/-- If `i` is a left descent of `w` and `b` is not a right descent of `w`, then `b` is not a right
descent of `s_i * w`. -/
private lemma not_isRightDescent_simple_mul_of_isLeftDescent {w : W} {i b : B}
    (hi : cs.IsLeftDescent w i) (hb : ¬ cs.IsRightDescent w b) :
    ¬ cs.IsRightDescent (cs.simple i * w) b := by
  intro hdesc
  have h1 := cs.isLeftDescent_iff.mp hi
  have h2 := cs.not_isRightDescent_iff.mp hb
  have h3 := cs.isRightDescent_iff.mp hdesc
  rcases cs.length_simple_mul (w * cs.simple b) i with h | h <;>
    rw [← mul_assoc] at h <;> omega

end GeneralLemmas

section DescentFinset

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) [Fintype B]

private lemma rightDescentFinset_nonempty {w : W} (hw : w ≠ 1) :
    (@Finset.filter B (fun i ↦ cs.IsRightDescent w i)
      (fun _ ↦ Classical.propDecidable _) Finset.univ).Nonempty := by
  classical
  obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hw
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

private lemma leftDescentFinset_nonempty {w : W} (hw : w ≠ 1) :
    (@Finset.filter B (fun i ↦ cs.IsLeftDescent w i)
      (fun _ ↦ Classical.propDecidable _) Finset.univ).Nonempty := by
  classical
  obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hw
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

end DescentFinset

section NormalForm

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  [Fintype B] [LinearOrder B]

/-! ### First right and left descents -/

/-- The first (least) right descent of a non-identity element `w : W` with respect to the linear
order on `B`. -/
noncomputable def firstRightDescent (w : W) (hw : w ≠ 1) : B :=
  (@Finset.filter B (fun i ↦ cs.IsRightDescent w i)
    (fun _ ↦ Classical.propDecidable _) Finset.univ).min'
    (cs.rightDescentFinset_nonempty hw)

/-- The first (least) left descent of a non-identity element `w : W` with respect to the linear
order on `B`. -/
noncomputable def firstLeftDescent (w : W) (hw : w ≠ 1) : B :=
  (@Finset.filter B (fun i ↦ cs.IsLeftDescent w i)
    (fun _ ↦ Classical.propDecidable _) Finset.univ).min'
    (cs.leftDescentFinset_nonempty hw)

/-- The first right descent of `w` is indeed a right descent of `w`. -/
theorem isRightDescent_firstRightDescent {w : W} (hw : w ≠ 1) :
    cs.IsRightDescent w (cs.firstRightDescent w hw) := by
  classical
  exact (Finset.mem_filter.mp (Finset.min'_mem _ (cs.rightDescentFinset_nonempty hw))).2

/-- Every right descent of `w` is at least `cs.firstRightDescent w hw`. -/
theorem firstRightDescent_le_of_isRightDescent {w : W} (hw : w ≠ 1) {i : B}
    (hi : cs.IsRightDescent w i) : cs.firstRightDescent w hw ≤ i := by
  classical
  exact Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

/-- An index `i` is the first right descent of `w` if and only if `i` is a right descent of `w`
and no strictly smaller index is a right descent of `w`. -/
theorem firstRightDescent_eq_iff {w : W} (hw : w ≠ 1) {i : B} :
    cs.firstRightDescent w hw = i ↔
      cs.IsRightDescent w i ∧ ∀ j < i, ¬ cs.IsRightDescent w j := by
  constructor
  · rintro rfl
    refine ⟨cs.isRightDescent_firstRightDescent hw, fun j hj hjd ↦ ?_⟩
    exact (cs.firstRightDescent_le_of_isRightDescent hw hjd).not_gt hj
  · rintro ⟨hi, hmin⟩
    apply le_antisymm (cs.firstRightDescent_le_of_isRightDescent hw hi)
    by_contra! hlt
    exact hmin _ hlt (cs.isRightDescent_firstRightDescent hw)

/-- Right-multiplying `w` by its first right descent lowers the Coxeter length by `1`. -/
theorem length_mul_simple_firstRightDescent {w : W} (hw : w ≠ 1) :
    cs.length (w * cs.simple (cs.firstRightDescent w hw)) + 1 = cs.length w :=
  cs.isRightDescent_iff.mp (cs.isRightDescent_firstRightDescent hw)

/-- The first left descent of `w` is indeed a left descent of `w`. -/
theorem isLeftDescent_firstLeftDescent {w : W} (hw : w ≠ 1) :
    cs.IsLeftDescent w (cs.firstLeftDescent w hw) := by
  classical
  exact (Finset.mem_filter.mp (Finset.min'_mem _ (cs.leftDescentFinset_nonempty hw))).2

/-- Every left descent of `w` is at least `cs.firstLeftDescent w hw`. -/
theorem firstLeftDescent_le_of_isLeftDescent {w : W} (hw : w ≠ 1) {i : B}
    (hi : cs.IsLeftDescent w i) : cs.firstLeftDescent w hw ≤ i := by
  classical
  exact Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

/-- An index `i` is the first left descent of `w` if and only if `i` is a left descent of `w`
and no strictly smaller index is a left descent of `w`. -/
theorem firstLeftDescent_eq_iff {w : W} (hw : w ≠ 1) {i : B} :
    cs.firstLeftDescent w hw = i ↔
      cs.IsLeftDescent w i ∧ ∀ j < i, ¬ cs.IsLeftDescent w j := by
  constructor
  · rintro rfl
    refine ⟨cs.isLeftDescent_firstLeftDescent hw, fun j hj hjd ↦ ?_⟩
    exact (cs.firstLeftDescent_le_of_isLeftDescent hw hjd).not_gt hj
  · rintro ⟨hi, hmin⟩
    apply le_antisymm (cs.firstLeftDescent_le_of_isLeftDescent hw hi)
    by_contra! hlt
    exact hmin _ hlt (cs.isLeftDescent_firstLeftDescent hw)

/-- Left-multiplying `w` by its first left descent lowers the Coxeter length by `1`. -/
theorem length_simple_mul_firstLeftDescent {w : W} (hw : w ≠ 1) :
    cs.length (cs.simple (cs.firstLeftDescent w hw) * w) + 1 = cs.length w :=
  cs.isLeftDescent_iff.mp (cs.isLeftDescent_firstLeftDescent hw)

/-- The first left descent of `w⁻¹` equals the first right descent of `w`. -/
theorem firstLeftDescent_inv_eq_firstRightDescent {w : W} (hw : w ≠ 1) :
    cs.firstLeftDescent w⁻¹ (inv_ne_one.mpr hw) = cs.firstRightDescent w hw := by
  rw [cs.firstLeftDescent_eq_iff]
  refine ⟨cs.isLeftDescent_inv_iff.mpr (cs.isRightDescent_firstRightDescent hw), fun j hj hjd ↦ ?_⟩
  exact ((cs.firstRightDescent_eq_iff hw).mp rfl).2 j hj (cs.isLeftDescent_inv_iff.mp hjd)

/-- The first right descent of `w⁻¹` equals the first left descent of `w`. -/
theorem firstRightDescent_inv_eq_firstLeftDescent {w : W} (hw : w ≠ 1) :
    cs.firstRightDescent w⁻¹ (inv_ne_one.mpr hw) = cs.firstLeftDescent w hw := by
  rw [cs.firstRightDescent_eq_iff]
  refine ⟨cs.isRightDescent_inv_iff.mpr (cs.isLeftDescent_firstLeftDescent hw), fun j hj hjd ↦ ?_⟩
  exact ((cs.firstLeftDescent_eq_iff hw).mp rfl).2 j hj (cs.isRightDescent_inv_iff.mp hjd)

@[simp]
theorem firstRightDescent_simple (i : B) :
    cs.firstRightDescent (cs.simple i) (cs.simple_ne_one i) = i := by
  rw [cs.firstRightDescent_eq_iff]
  refine ⟨(cs.isRightDescent_simple_iff i i).mpr rfl, fun j hj hjd ↦ ?_⟩
  exact hj.ne ((cs.isRightDescent_simple_iff i j).mp hjd)

@[simp]
theorem firstLeftDescent_simple (i : B) :
    cs.firstLeftDescent (cs.simple i) (cs.simple_ne_one i) = i := by
  rw [cs.firstLeftDescent_eq_iff]
  refine ⟨(cs.isLeftDescent_simple_iff i i).mpr rfl, fun j hj hjd ↦ ?_⟩
  exact hj.ne ((cs.isLeftDescent_simple_iff i j).mp hjd)

/-! ### Inverse-ShortLex and ShortLex normal forms -/

/-- The **Inverse-ShortLex** (right-greedy, reverse-lexicographically minimal) normal form of
`w : W`: recursively strips off the least right descent of `w` from the right. -/
noncomputable def invShortLexNormalForm (w : W) : List B :=
  @dite (List B) (w = 1) (Classical.propDecidable _)
    (fun _ ↦ [])
    (fun hw ↦
      let i := cs.firstRightDescent w hw
      invShortLexNormalForm (w * cs.simple i) ++ [i])
termination_by cs.length w
decreasing_by
  exact cs.isRightDescent_firstRightDescent hw

/-- The **ShortLex** (left-greedy, lexicographically minimal) normal form of `w : W`: recursively
strips off the least left descent of `w` from the left. -/
noncomputable def shortLexNormalForm (w : W) : List B :=
  @dite (List B) (w = 1) (Classical.propDecidable _)
    (fun _ ↦ [])
    (fun hw ↦
      let i := cs.firstLeftDescent w hw
      i :: shortLexNormalForm (cs.simple i * w))
termination_by cs.length w
decreasing_by
  exact cs.isLeftDescent_firstLeftDescent hw

@[simp]
theorem invShortLexNormalForm_one : cs.invShortLexNormalForm 1 = [] := by
  rw [invShortLexNormalForm]
  simp

/-- Unfolding equation for `cs.invShortLexNormalForm w` when `w ≠ 1`. -/
theorem invShortLexNormalForm_ne_one {w : W} (hw : w ≠ 1) :
    cs.invShortLexNormalForm w =
      cs.invShortLexNormalForm (w * cs.simple (cs.firstRightDescent w hw)) ++
        [cs.firstRightDescent w hw] := by
  conv_lhs => rw [invShortLexNormalForm]
  simp [hw]

@[simp]
theorem invShortLexNormalForm_simple (i : B) :
    cs.invShortLexNormalForm (cs.simple i) = [i] := by
  rw [cs.invShortLexNormalForm_ne_one (cs.simple_ne_one i), cs.firstRightDescent_simple,
    cs.simple_mul_simple_self, cs.invShortLexNormalForm_one, List.nil_append]

@[simp]
theorem shortLexNormalForm_one : cs.shortLexNormalForm 1 = [] := by
  rw [shortLexNormalForm]
  simp

/-- Unfolding equation for `cs.shortLexNormalForm w` when `w ≠ 1`. -/
theorem shortLexNormalForm_ne_one {w : W} (hw : w ≠ 1) :
    cs.shortLexNormalForm w =
      cs.firstLeftDescent w hw ::
        cs.shortLexNormalForm (cs.simple (cs.firstLeftDescent w hw) * w) := by
  conv_lhs => rw [shortLexNormalForm]
  simp [hw]

@[simp]
theorem shortLexNormalForm_simple (i : B) :
    cs.shortLexNormalForm (cs.simple i) = [i] := by
  rw [cs.shortLexNormalForm_ne_one (cs.simple_ne_one i), cs.firstLeftDescent_simple,
    cs.simple_mul_simple_self, cs.shortLexNormalForm_one]

/-- The Inverse-ShortLex normal form of `w` is empty if and only if `w = 1`. -/
@[simp]
theorem invShortLexNormalForm_eq_nil_iff {w : W} :
    cs.invShortLexNormalForm w = [] ↔ w = 1 := by
  constructor
  · intro h
    by_contra hw
    rw [cs.invShortLexNormalForm_ne_one hw] at h
    exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) h
  · rintro rfl
    exact cs.invShortLexNormalForm_one

/-- The ShortLex normal form of `w` is empty if and only if `w = 1`. -/
@[simp]
theorem shortLexNormalForm_eq_nil_iff {w : W} :
    cs.shortLexNormalForm w = [] ↔ w = 1 := by
  constructor
  · intro h
    by_contra hw
    rw [cs.shortLexNormalForm_ne_one hw] at h
    exact List.cons_ne_nil _ _ h
  · rintro rfl
    exact cs.shortLexNormalForm_one

/-- Evaluating `cs.invShortLexNormalForm w` recovers `w`. -/
@[simp]
theorem wordProd_invShortLexNormalForm (w : W) :
    cs.wordProd (cs.invShortLexNormalForm w) = w := by
  suffices H : ∀ n : ℕ, ∀ w : W, cs.length w = n →
      cs.wordProd (cs.invShortLexNormalForm w) = w from H (cs.length w) w rfl
  intro n
  induction n with
  | zero =>
    intro w hw
    rw [cs.length_eq_zero_iff.mp hw, cs.invShortLexNormalForm_one, cs.wordProd_nil]
  | succ n ih =>
    intro w hw
    have hne : w ≠ 1 := fun h ↦ by simp [h] at hw
    rw [cs.invShortLexNormalForm_ne_one hne, cs.wordProd_append, cs.wordProd_singleton]
    have hlen : cs.length (w * cs.simple (cs.firstRightDescent w hne)) = n := by
      have := cs.length_mul_simple_firstRightDescent hne
      omega
    rw [ih _ hlen, cs.simple_mul_simple_cancel_right]

/-- The length of `cs.invShortLexNormalForm w` equals the Coxeter length `cs.length w`. -/
@[simp]
theorem length_invShortLexNormalForm (w : W) :
    (cs.invShortLexNormalForm w).length = cs.length w := by
  suffices H : ∀ n : ℕ, ∀ w : W, cs.length w = n →
      (cs.invShortLexNormalForm w).length = cs.length w from H (cs.length w) w rfl
  intro n
  induction n with
  | zero =>
    intro w hw
    rw [cs.length_eq_zero_iff.mp hw, cs.invShortLexNormalForm_one, List.length_nil, cs.length_one]
  | succ n ih =>
    intro w hw
    have hne : w ≠ 1 := fun h ↦ by simp [h] at hw
    have hlen : cs.length (w * cs.simple (cs.firstRightDescent w hne)) = n := by
      have := cs.length_mul_simple_firstRightDescent hne
      omega
    rw [cs.invShortLexNormalForm_ne_one hne, List.length_append, List.length_singleton,
      ih _ hlen, hlen, hw]

/-- The Inverse-ShortLex normal form of `w` is a reduced word. -/
theorem isReduced_invShortLexNormalForm (w : W) :
    cs.IsReduced (cs.invShortLexNormalForm w) := by
  rw [IsReduced, cs.wordProd_invShortLexNormalForm, cs.length_invShortLexNormalForm]

/-- Inversion duality: the Inverse-ShortLex normal form of `w⁻¹` is the reverse of the ShortLex
normal form of `w`. -/
theorem invShortLexNormalForm_inv_eq_reverse_shortLexNormalForm (w : W) :
    cs.invShortLexNormalForm w⁻¹ = (cs.shortLexNormalForm w).reverse := by
  suffices H : ∀ n : ℕ, ∀ w : W, cs.length w = n →
      cs.invShortLexNormalForm w⁻¹ = (cs.shortLexNormalForm w).reverse from H (cs.length w) w rfl
  intro n
  induction n with
  | zero =>
    intro w hw
    rw [cs.length_eq_zero_iff.mp hw, inv_one, cs.invShortLexNormalForm_one,
      cs.shortLexNormalForm_one, List.reverse_nil]
  | succ n ih =>
    intro w hw
    have hne : w ≠ 1 := fun h ↦ by simp [h] at hw
    have hne' : w⁻¹ ≠ 1 := inv_ne_one.mpr hne
    rw [cs.invShortLexNormalForm_ne_one hne', cs.shortLexNormalForm_ne_one hne, List.reverse_cons,
      cs.firstRightDescent_inv_eq_firstLeftDescent hne]
    congr 1
    have hmul : w⁻¹ * cs.simple (cs.firstLeftDescent w hne) =
        (cs.simple (cs.firstLeftDescent w hne) * w)⁻¹ := by
      rw [mul_inv_rev, cs.inv_simple]
    have hlen : cs.length (cs.simple (cs.firstLeftDescent w hne) * w) = n := by
      have := cs.length_simple_mul_firstLeftDescent hne
      omega
    rw [hmul, ih _ hlen]

/-- Inversion duality: the ShortLex normal form of `w⁻¹` is the reverse of the Inverse-ShortLex
normal form of `w`. -/
theorem shortLexNormalForm_inv_eq_reverse_invShortLexNormalForm (w : W) :
    cs.shortLexNormalForm w⁻¹ = (cs.invShortLexNormalForm w).reverse := by
  have h := congrArg List.reverse (cs.invShortLexNormalForm_inv_eq_reverse_shortLexNormalForm w⁻¹)
  simpa only [inv_inv, List.reverse_reverse] using h.symm

/-- Evaluating `cs.shortLexNormalForm w` recovers `w`. -/
@[simp]
theorem wordProd_shortLexNormalForm (w : W) :
    cs.wordProd (cs.shortLexNormalForm w) = w := by
  have h := cs.wordProd_invShortLexNormalForm w⁻¹
  rw [cs.invShortLexNormalForm_inv_eq_reverse_shortLexNormalForm, cs.wordProd_reverse] at h
  exact inv_injective h

/-- The length of `cs.shortLexNormalForm w` equals the Coxeter length `cs.length w`. -/
@[simp]
theorem length_shortLexNormalForm (w : W) :
    (cs.shortLexNormalForm w).length = cs.length w := by
  have h := cs.length_invShortLexNormalForm w⁻¹
  rwa [cs.invShortLexNormalForm_inv_eq_reverse_shortLexNormalForm, List.length_reverse,
    cs.length_inv] at h

/-- The ShortLex normal form of `w` is a reduced word. -/
theorem isReduced_shortLexNormalForm (w : W) :
    cs.IsReduced (cs.shortLexNormalForm w) := by
  rw [IsReduced, cs.wordProd_shortLexNormalForm, cs.length_shortLexNormalForm]

/-! ### Prefix/suffix closure and lexicographic minimality -/

/-- Every prefix of an Inverse-ShortLex normal form is again an Inverse-ShortLex normal form. -/
theorem invShortLexNormalForm_take (w : W) (k : ℕ) :
    cs.invShortLexNormalForm (cs.wordProd ((cs.invShortLexNormalForm w).take k)) =
      (cs.invShortLexNormalForm w).take k := by
  suffices H : ∀ n : ℕ, ∀ w : W, cs.length w = n → ∀ k : ℕ,
      cs.invShortLexNormalForm (cs.wordProd ((cs.invShortLexNormalForm w).take k)) =
        (cs.invShortLexNormalForm w).take k from H (cs.length w) w rfl k
  intro n
  induction n with
  | zero =>
    intro w hw k
    rw [cs.length_eq_zero_iff.mp hw, cs.invShortLexNormalForm_one, List.take_nil, cs.wordProd_nil,
      cs.invShortLexNormalForm_one]
  | succ n ih =>
    intro w hw k
    by_cases hk : (cs.invShortLexNormalForm w).length ≤ k
    · rw [List.take_of_length_le hk, cs.wordProd_invShortLexNormalForm]
    · have hne : w ≠ 1 := fun h ↦ by simp [h] at hw
      have hlen : cs.length (w * cs.simple (cs.firstRightDescent w hne)) = n := by
        have := cs.length_mul_simple_firstRightDescent hne
        omega
      have hk_le :
          k ≤ (cs.invShortLexNormalForm (w * cs.simple (cs.firstRightDescent w hne))).length := by
        rw [cs.length_invShortLexNormalForm, hlen]
        rw [cs.length_invShortLexNormalForm, hw] at hk
        omega
      rw [cs.invShortLexNormalForm_ne_one hne, List.take_append_of_le_length hk_le]
      exact ih (w * cs.simple (cs.firstRightDescent w hne)) hlen k

/-- Every suffix of a ShortLex normal form is again a ShortLex normal form. -/
theorem shortLexNormalForm_drop (w : W) (k : ℕ) :
    cs.shortLexNormalForm (cs.wordProd ((cs.shortLexNormalForm w).drop k)) =
      (cs.shortLexNormalForm w).drop k := by
  by_cases hk : (cs.shortLexNormalForm w).length ≤ k
  · rw [List.drop_of_length_le hk, cs.wordProd_nil, cs.shortLexNormalForm_one]
  · set m := (cs.shortLexNormalForm w).length - k
    have hsub : (cs.shortLexNormalForm w).length - m = k := by omega
    have hrev :
        (cs.shortLexNormalForm w).drop k = ((cs.invShortLexNormalForm w⁻¹).take m).reverse := by
      rw [cs.invShortLexNormalForm_inv_eq_reverse_shortLexNormalForm, List.take_reverse,
        List.reverse_reverse, hsub]
    have htake := cs.invShortLexNormalForm_take w⁻¹ m
    rw [hrev, cs.wordProd_reverse,
      cs.shortLexNormalForm_inv_eq_reverse_invShortLexNormalForm, htake]

/-- The ShortLex normal form of `w` is lexicographically minimal among all reduced words spelling
`w`. -/
theorem shortLexNormalForm_le_of_isReduced {w : W} {ω : List B} (hω : cs.IsReduced ω)
    (hprod : cs.wordProd ω = w) : cs.shortLexNormalForm w ≤ ω := by
  suffices H : ∀ n : ℕ, ∀ w : W, cs.length w = n → ∀ ω : List B,
      cs.IsReduced ω → cs.wordProd ω = w → cs.shortLexNormalForm w ≤ ω from
    H (cs.length w) w rfl ω hω hprod
  intro n
  induction n with
  | zero =>
    intro w hw ω hω hprod
    have hnil : ω = [] := List.eq_nil_of_length_eq_zero (by rw [← hω.eq, hprod, hw])
    rw [cs.length_eq_zero_iff.mp hw, cs.shortLexNormalForm_one, hnil]
  | succ n ih =>
    intro w hw ω hω hprod
    have hne : w ≠ 1 := fun h ↦ by simp [h] at hw
    rcases ω with _ | ⟨b, τ⟩
    · simp only [cs.wordProd_nil] at hprod
      exact (hne hprod.symm).elim
    · have hb_desc : cs.IsLeftDescent w b := hprod ▸ hω.isLeftDescent_wordProd_cons
      have hab : cs.firstLeftDescent w hne ≤ b :=
        cs.firstLeftDescent_le_of_isLeftDescent hne hb_desc
      rw [cs.shortLexNormalForm_ne_one hne]
      rcases hab.lt_or_eq with hlt | heq
      · exact le_of_lt (List.Lex.rel hlt)
      · rw [heq]
        refine List.cons_le_cons b (ih (cs.simple b * w) ?_ τ ?_ ?_)
        · have := cs.length_simple_mul_firstLeftDescent hne
          rw [heq] at this
          omega
        · simpa using hω.drop 1
        · rw [← hprod, cs.wordProd_cons, cs.simple_mul_simple_cancel_left]

/-- The reverse of `cs.invShortLexNormalForm w` is lexicographically minimal among the reverses of
all reduced words spelling `w`. -/
theorem invShortLexNormalForm_reverse_le_of_isReduced {w : W} {ω : List B} (hω : cs.IsReduced ω)
    (hprod : cs.wordProd ω = w) : (cs.invShortLexNormalForm w).reverse ≤ ω.reverse := by
  have h := cs.shortLexNormalForm_le_of_isReduced hω.reverse
    (by rw [cs.wordProd_reverse, hprod])
  rwa [cs.shortLexNormalForm_inv_eq_reverse_invShortLexNormalForm] at h

/-- A word `ω` equals `cs.invShortLexNormalForm w` if and only if `ω` is a reduced word spelling
`w` whose reverse is lexicographically minimal among reverses of reduced words for `w`. -/
theorem eq_invShortLexNormalForm_iff {w : W} {ω : List B} :
    ω = cs.invShortLexNormalForm w ↔
      cs.IsReduced ω ∧ cs.wordProd ω = w ∧
        ∀ τ : List B, cs.IsReduced τ → cs.wordProd τ = w → ω.reverse ≤ τ.reverse := by
  constructor
  · rintro rfl
    exact ⟨cs.isReduced_invShortLexNormalForm w, cs.wordProd_invShortLexNormalForm w,
      fun _ hτ hτw ↦ cs.invShortLexNormalForm_reverse_le_of_isReduced hτ hτw⟩
  · rintro ⟨hω, hprod, hmin⟩
    have h1 := hmin (cs.invShortLexNormalForm w) (cs.isReduced_invShortLexNormalForm w)
      (cs.wordProd_invShortLexNormalForm w)
    have h2 := cs.invShortLexNormalForm_reverse_le_of_isReduced hω hprod
    exact List.reverse_injective (le_antisymm h1 h2)

/-- A word `ω` equals `cs.shortLexNormalForm w` if and only if `ω` is a reduced word spelling `w`
that is lexicographically minimal among all reduced words for `w`. -/
theorem eq_shortLexNormalForm_iff {w : W} {ω : List B} :
    ω = cs.shortLexNormalForm w ↔
      cs.IsReduced ω ∧ cs.wordProd ω = w ∧
        ∀ τ : List B, cs.IsReduced τ → cs.wordProd τ = w → ω ≤ τ := by
  constructor
  · rintro rfl
    exact ⟨cs.isReduced_shortLexNormalForm w, cs.wordProd_shortLexNormalForm w,
      fun _ hτ hτw ↦ cs.shortLexNormalForm_le_of_isReduced hτ hτw⟩
  · rintro ⟨hω, hprod, hmin⟩
    have h1 := hmin (cs.shortLexNormalForm w) (cs.isReduced_shortLexNormalForm w)
      (cs.wordProd_shortLexNormalForm w)
    have h2 := cs.shortLexNormalForm_le_of_isReduced hω hprod
    exact le_antisymm h1 h2

/-! ### Parabolic minimal coset representatives -/

/-- The first right descent of a non-identity `J`-minimal coset representative lies outside `J`. -/
theorem firstRightDescent_not_mem_of_isMinimalCosetRep {J : Set B} {w : W}
    (hwJ : cs.IsMinimalCosetRep J w) (hw : w ≠ 1) :
    cs.firstRightDescent w hw ∉ J := fun hmem ↦
  (cs.isMinimalCosetRep_iff.mp hwJ _ hmem) (cs.isRightDescent_firstRightDescent hw)

/-- The last letter of the Inverse-ShortLex normal form of a non-identity `J`-minimal coset
representative lies outside `J`. -/
theorem getLast_invShortLexNormalForm_not_mem_of_isMinimalCosetRep {J : Set B} {w : W}
    (hwJ : cs.IsMinimalCosetRep J w) (hw : w ≠ 1) :
    (cs.invShortLexNormalForm w).getLast (mt cs.invShortLexNormalForm_eq_nil_iff.mp hw) ∉ J := by
  have hlast :
      (cs.invShortLexNormalForm w).getLast (mt cs.invShortLexNormalForm_eq_nil_iff.mp hw) =
        cs.firstRightDescent w hw := by
    simp [cs.invShortLexNormalForm_ne_one hw]
  rw [hlast]
  exact cs.firstRightDescent_not_mem_of_isMinimalCosetRep hwJ hw

/-! ### Björner–Brenti Theorem 3.4.8 (left multiplication by a simple reflection) -/

/-- **Left multiplication of an Inverse-ShortLex normal form by a left descent.** If `i` is a left
descent of `w`, then left multiplication by `cs.simple i` deletes a unique letter from
`cs.invShortLexNormalForm w` to yield `cs.invShortLexNormalForm (cs.simple i * w)`. Moreover,
`cs.simple i` commutes past the prefix before the deleted position to become the deleted simple
reflection. -/
theorem invShortLexNormalForm_simple_mul_of_isLeftDescent {w : W} {i : B}
    (hi : cs.IsLeftDescent w i) :
    ∃! j : Fin (cs.invShortLexNormalForm w).length,
      cs.invShortLexNormalForm (cs.simple i * w) = (cs.invShortLexNormalForm w).eraseIdx j.val ∧
      cs.simple i * cs.wordProd ((cs.invShortLexNormalForm w).take j.val) =
        cs.wordProd ((cs.invShortLexNormalForm w).take j.val) *
          cs.simple (cs.invShortLexNormalForm w)[j.val] := by
  suffices hex : ∃ j : Fin (cs.invShortLexNormalForm w).length,
      cs.invShortLexNormalForm (cs.simple i * w) = (cs.invShortLexNormalForm w).eraseIdx j.val ∧
      cs.simple i * cs.wordProd ((cs.invShortLexNormalForm w).take j.val) =
        cs.wordProd ((cs.invShortLexNormalForm w).take j.val) *
          cs.simple (cs.invShortLexNormalForm w)[j.val] by
    obtain ⟨j, hj, hcomm⟩ := hex
    refine ⟨j, ⟨hj, hcomm⟩, fun k ⟨hk, _⟩ ↦ ?_⟩
    have hprod_eq :
        cs.wordProd ((cs.invShortLexNormalForm w).eraseIdx k.val) =
          cs.wordProd ((cs.invShortLexNormalForm w).eraseIdx j.val) := by
      rw [← hk, ← hj]
    exact cs.injective_wordProd_eraseIdx_of_isReduced
      (cs.isReduced_invShortLexNormalForm w) hprod_eq
  suffices H : ∀ n : ℕ, ∀ w : W, cs.length w = n → cs.IsLeftDescent w i →
      ∃ j : Fin (cs.invShortLexNormalForm w).length,
        cs.invShortLexNormalForm (cs.simple i * w) = (cs.invShortLexNormalForm w).eraseIdx j.val ∧
        cs.simple i * cs.wordProd ((cs.invShortLexNormalForm w).take j.val) =
          cs.wordProd ((cs.invShortLexNormalForm w).take j.val) *
            cs.simple (cs.invShortLexNormalForm w)[j.val] from H (cs.length w) w rfl hi
  intro n
  induction n with
  | zero =>
    intro w hw hdesc
    rw [cs.length_eq_zero_iff.mp hw] at hdesc
    exact (cs.not_isLeftDescent_one i hdesc).elim
  | succ n ih =>
    intro w hw hdesc
    have hne : w ≠ 1 := fun h ↦ by simp [h] at hw
    set a := cs.firstRightDescent w hne with ha_def
    set u := w * cs.simple a with hu_def
    have ha_desc : cs.IsRightDescent w a := cs.isRightDescent_firstRightDescent hne
    have hlen_u : cs.length u = n := by
      have hlen := cs.length_mul_simple_firstRightDescent hne
      rw [← ha_def, ← hu_def] at hlen
      omega
    have hnf_w : cs.invShortLexNormalForm w = cs.invShortLexNormalForm u ++ [a] :=
      cs.invShortLexNormalForm_ne_one hne
    have hlen_nf_u : (cs.invShortLexNormalForm u).length = n := by
      rw [cs.length_invShortLexNormalForm, hlen_u]
    have hlen_nf_w : (cs.invShortLexNormalForm w).length = n + 1 := by
      rw [cs.length_invShortLexNormalForm, hw]
    by_cases ha' : cs.IsRightDescent (cs.simple i * w) a
    · -- Case 1: `a` remains a right descent of `s_i * w`.
      have hne_sw : cs.simple i * w ≠ 1 := fun h ↦ by
        rw [h] at ha'
        exact cs.not_isRightDescent_one a ha'
      have hfirst_sw : cs.firstRightDescent (cs.simple i * w) hne_sw = a := by
        rw [cs.firstRightDescent_eq_iff]
        refine ⟨ha', fun b hb ↦ cs.not_isRightDescent_simple_mul_of_isLeftDescent hdesc ?_⟩
        exact ((cs.firstRightDescent_eq_iff hne).mp rfl).2 b hb
      have hdesc_u : cs.IsLeftDescent u i := by
        have h1 := cs.isLeftDescent_iff.mp hdesc
        have h2 := cs.isRightDescent_iff.mp ha'
        rw [mul_assoc, ← hu_def] at h2
        rw [cs.isLeftDescent_iff]
        omega
      obtain ⟨j0, hj0_nf, hj0_comm⟩ := ih u hlen_u hdesc_u
      have hj0_lt : j0.val < (cs.invShortLexNormalForm w).length := by
        have := j0.isLt; omega
      refine ⟨⟨j0.val, hj0_lt⟩, ?_, ?_⟩
      · change cs.invShortLexNormalForm (cs.simple i * w) =
            (cs.invShortLexNormalForm w).eraseIdx j0.val
        rw [cs.invShortLexNormalForm_ne_one hne_sw, hfirst_sw, mul_assoc, ← hu_def, hj0_nf, hnf_w,
          List.eraseIdx_append_of_lt_length j0.isLt]
      · have htake : (cs.invShortLexNormalForm w).take j0.val =
            (cs.invShortLexNormalForm u).take j0.val := by
          rw [hnf_w, List.take_append_of_le_length j0.isLt.le]
        have hget : (cs.invShortLexNormalForm w)[j0.val]'hj0_lt =
            (cs.invShortLexNormalForm u)[j0.val]'j0.isLt := by
          simp [hnf_w, List.getElem_append_left j0.isLt]
        change cs.simple i * cs.wordProd ((cs.invShortLexNormalForm w).take j0.val) =
          cs.wordProd ((cs.invShortLexNormalForm w).take j0.val) *
            cs.simple ((cs.invShortLexNormalForm w)[j0.val]'hj0_lt)
        rw [htake, hget]
        exact hj0_comm
    · -- Case 2: `a` is not a right descent of `s_i * w`, so `s_i * w = w * s_a = u`.
      have h1 := cs.isLeftDescent_iff.mp hdesc
      have h2 := cs.isRightDescent_iff.mp ha_desc
      have h3 := cs.not_isRightDescent_iff.mp ha'
      have hsw_eq : cs.simple i * w = u :=
        cs.simple_mul_eq_mul_simple_of_length_eq (by omega) (by omega)
      have hn_lt : n < (cs.invShortLexNormalForm w).length := by omega
      refine ⟨⟨n, hn_lt⟩, ?_, ?_⟩
      · change cs.invShortLexNormalForm (cs.simple i * w) = (cs.invShortLexNormalForm w).eraseIdx n
        rw [hsw_eq, hnf_w, List.eraseIdx_append_of_length_le (by rw [hlen_nf_u]), hlen_nf_u,
          Nat.sub_self, List.eraseIdx_cons_zero, List.append_nil]
      · have htake : (cs.invShortLexNormalForm w).take n = cs.invShortLexNormalForm u := by
          rw [hnf_w, List.take_append_of_le_length (by rw [hlen_nf_u]),
            List.take_of_length_le (by rw [hlen_nf_u])]
        have hget : (cs.invShortLexNormalForm w)[n]'hn_lt = a := by
          simp [hnf_w, hlen_nf_u]
        change cs.simple i * cs.wordProd ((cs.invShortLexNormalForm w).take n) =
          cs.wordProd ((cs.invShortLexNormalForm w).take n) *
            cs.simple ((cs.invShortLexNormalForm w)[n]'hn_lt)
        rw [htake, hget, cs.wordProd_invShortLexNormalForm]
        have hmul : cs.simple i * u = w := by
          rw [← hsw_eq, cs.simple_mul_simple_cancel_left]
        rw [hmul, hu_def, cs.simple_mul_simple_cancel_right]

/-- **Left multiplication of an Inverse-ShortLex normal form by a left ascent.** If `i` is not a
left descent of `w`, then there exist a unique position
`j : Fin ((cs.invShortLexNormalForm w).length + 1)` and a unique generator `r : B` such that
`cs.invShortLexNormalForm (cs.simple i * w)` is obtained by inserting `r` at position `j` of
`cs.invShortLexNormalForm w`. Moreover, `cs.simple i` commutes past the prefix of length `j` to
become `cs.simple r`. -/
theorem invShortLexNormalForm_simple_mul_of_not_isLeftDescent {w : W} {i : B}
    (hi : ¬ cs.IsLeftDescent w i) :
    ∃! p : Fin ((cs.invShortLexNormalForm w).length + 1) × B,
      cs.invShortLexNormalForm (cs.simple i * w) =
        (cs.invShortLexNormalForm w).take p.1.val ++ [p.2] ++
          (cs.invShortLexNormalForm w).drop p.1.val ∧
      cs.simple i * cs.wordProd ((cs.invShortLexNormalForm w).take p.1.val) =
        cs.wordProd ((cs.invShortLexNormalForm w).take p.1.val) * cs.simple p.2 := by
  set w' := cs.simple i * w
  have hi' : cs.IsLeftDescent w' i :=
    (cs.isLeftDescent_iff_not_isLeftDescent_mul).mpr (by
      simpa only [w', cs.simple_mul_simple_cancel_left] using hi)
  have hlen_w' :
      (cs.invShortLexNormalForm w').length = (cs.invShortLexNormalForm w).length + 1 := by
    rw [cs.length_invShortLexNormalForm, cs.length_invShortLexNormalForm,
      cs.not_isLeftDescent_iff.mp hi]
  obtain ⟨j0, ⟨hj0_eq, hj0_comm⟩, _⟩ := cs.invShortLexNormalForm_simple_mul_of_isLeftDescent hi'
  have hsw' : cs.simple i * w' = w := cs.simple_mul_simple_cancel_left (w := w) i
  rw [hsw'] at hj0_eq
  set r := (cs.invShortLexNormalForm w')[j0.val]'j0.isLt
  have hj0_bound : j0.val < (cs.invShortLexNormalForm w).length + 1 := by omega
  have htake_eq :
      (cs.invShortLexNormalForm w).take j0.val = (cs.invShortLexNormalForm w').take j0.val := by
    rw [hj0_eq, List.eraseIdx_eq_take_drop_succ,
      List.take_append_of_le_length (by rw [List.length_take]; omega),
      List.take_take, Nat.min_self]
  have hdrop_eq :
      (cs.invShortLexNormalForm w).drop j0.val =
        (cs.invShortLexNormalForm w').drop (j0.val + 1) := by
    have htake_len : ((cs.invShortLexNormalForm w').take j0.val).length = j0.val := by
      rw [List.length_take]; omega
    rw [hj0_eq, List.eraseIdx_eq_take_drop_succ, List.drop_append_of_le_length (by omega),
      List.drop_of_length_le (by omega), List.nil_append]
  have hinsert :
      cs.invShortLexNormalForm w' =
        (cs.invShortLexNormalForm w).take j0.val ++ [r] ++
          (cs.invShortLexNormalForm w).drop j0.val := by
    rw [htake_eq, hdrop_eq]
    conv_lhs => rw [← List.take_append_drop (j0.val + 1) (cs.invShortLexNormalForm w')]
    rw [List.take_add_one, List.getElem?_eq_getElem j0.isLt, Option.toList_some]
  refine ⟨(⟨j0.val, hj0_bound⟩, r), ⟨hinsert, by rw [htake_eq]; exact hj0_comm⟩, ?_⟩
  rintro ⟨j, s⟩ ⟨hjs_eq, _⟩
  dsimp only at hjs_eq
  have hj_lt_w' : j.val < (cs.invShortLexNormalForm w').length := by omega
  have herase_js :
      cs.invShortLexNormalForm w = (cs.invShortLexNormalForm w').eraseIdx j.val := by
    have htake_len : ((cs.invShortLexNormalForm w).take j.val).length = j.val := by
      rw [List.length_take]; omega
    rw [hjs_eq, List.append_assoc, List.eraseIdx_append_of_length_le (by omega), htake_len,
      Nat.sub_self, List.cons_append, List.nil_append, List.eraseIdx_cons_zero,
      List.take_append_drop]
  have hj_eq_fin : (⟨j.val, hj_lt_w'⟩ : Fin (cs.invShortLexNormalForm w').length) = j0 := by
    apply cs.injective_wordProd_eraseIdx_of_isReduced (cs.isReduced_invShortLexNormalForm w')
    dsimp only
    rw [← herase_js, ← hj0_eq]
  have hj_val : j.val = j0.val := congrArg Fin.val hj_eq_fin
  have hs_eq : s = r := by
    have hget := congrArg (fun l : List B ↦ l[j0.val]?) hjs_eq
    have htake_len : ((cs.invShortLexNormalForm w).take j0.val).length = j0.val := by
      rw [List.length_take]; omega
    rw [hj_val, List.getElem?_eq_getElem j0.isLt, List.append_assoc,
      List.getElem?_append_right (by omega), htake_len, Nat.sub_self,
      List.cons_append, List.nil_append, List.getElem?_cons_zero] at hget
    exact Option.some.inj hget.symm
  exact Prod.ext (Fin.ext hj_val) hs_eq

end NormalForm

/-! ### Concrete witness on `S₅` -/

private lemma permFive_firstRightDescent_eq {σ : Equiv.Perm (Fin 5)} (hσ : σ ≠ 1) {i : Fin 4}
    (hi : σ (TauCeti.BraidGroup.strandSucc i) < σ (TauCeti.BraidGroup.strand i))
    (hmin : ∀ j < i, ¬ σ (TauCeti.BraidGroup.strandSucc j) < σ (TauCeti.BraidGroup.strand j)) :
    (TauCeti.permCoxeterSystem 5).firstRightDescent σ hσ = i := by
  rw [(TauCeti.permCoxeterSystem 5).firstRightDescent_eq_iff hσ]
  exact ⟨TauCeti.isRightDescent_permCoxeterSystem_iff.mpr hi,
    fun j hj hjd ↦ hmin j hj (TauCeti.isRightDescent_permCoxeterSystem_iff.mp hjd)⟩

private lemma permFive_ne_one_of_apply_ne {σ : Equiv.Perm (Fin 5)} (x : Fin 5)
    (hx : (σ x : ℕ) ≠ x.val) : σ ≠ 1 := by
  rintro rfl
  exact hx rfl

private lemma permFive_wordProd_val_2320 (x : Fin 5) :
    (((TauCeti.permCoxeterSystem 5).wordProd [2, 3, 2, 0] x : Fin 5) : ℕ) =
      match x.val with | 0 => 1 | 1 => 0 | 2 => 4 | 3 => 3 | _ => 2 := by
  rw [TauCeti.permCoxeterSystem_wordProd]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    Equiv.Perm.mul_apply, TauCeti.BraidGroup.val_transposition_apply]
  fin_cases x <;> rfl

private lemma permFive_wordProd_val_232 (x : Fin 5) :
    (((TauCeti.permCoxeterSystem 5).wordProd [2, 3, 2] x : Fin 5) : ℕ) =
      match x.val with | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 3 | _ => 2 := by
  rw [TauCeti.permCoxeterSystem_wordProd]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    Equiv.Perm.mul_apply, TauCeti.BraidGroup.val_transposition_apply]
  fin_cases x <;> rfl

private lemma permFive_wordProd_val_23 (x : Fin 5) :
    (((TauCeti.permCoxeterSystem 5).wordProd [2, 3] x : Fin 5) : ℕ) =
      match x.val with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 4 | _ => 2 := by
  rw [TauCeti.permCoxeterSystem_wordProd]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    Equiv.Perm.mul_apply, TauCeti.BraidGroup.val_transposition_apply]
  fin_cases x <;> rfl

private lemma permFive_wordProd_append_cancel (ω : List (Fin 4)) (i : Fin 4) :
    (TauCeti.permCoxeterSystem 5).wordProd (ω ++ [i]) * (TauCeti.permCoxeterSystem 5).simple i =
      (TauCeti.permCoxeterSystem 5).wordProd ω := by
  rw [(TauCeti.permCoxeterSystem 5).wordProd_append,
    (TauCeti.permCoxeterSystem 5).wordProd_singleton,
    (TauCeti.permCoxeterSystem 5).simple_mul_simple_cancel_right]

/-- Concrete witness on `S₅` (`21543 = s₂ s₃ s₂ s₀` in 0-indexed `Fin 4`): the Inverse-ShortLex
normal form of `s₂ s₃ s₂ s₀` in `TauCeti.permCoxeterSystem 5` is `[2, 3, 2, 0]`. -/
theorem invShortLexNormalForm_permCoxeterSystem_five_example :
    (TauCeti.permCoxeterSystem 5).invShortLexNormalForm
      ((TauCeti.permCoxeterSystem 5).wordProd [2, 3, 2, 0]) = [2, 3, 2, 0] := by
  let cs := TauCeti.permCoxeterSystem 5
  have hw0_ne : cs.wordProd [2, 3, 2, 0] ≠ 1 :=
    permFive_ne_one_of_apply_ne 0 (by rw [permFive_wordProd_val_2320]; decide)
  have hw1_ne : cs.wordProd [2, 3, 2] ≠ 1 :=
    permFive_ne_one_of_apply_ne 2 (by rw [permFive_wordProd_val_232]; decide)
  have hw2_ne : cs.wordProd [2, 3] ≠ 1 :=
    permFive_ne_one_of_apply_ne 2 (by rw [permFive_wordProd_val_23]; decide)
  have hd0 : cs.firstRightDescent (cs.wordProd [2, 3, 2, 0]) hw0_ne = 0 := by
    refine permFive_firstRightDescent_eq hw0_ne ?_ (fun j hj ↦ absurd hj (Fin.not_lt_zero j))
    rw [Fin.lt_def, permFive_wordProd_val_2320, permFive_wordProd_val_2320]
    simp
  have hd1 : cs.firstRightDescent (cs.wordProd [2, 3, 2]) hw1_ne = 2 := by
    refine permFive_firstRightDescent_eq hw1_ne ?_ (fun j hj ↦ ?_)
    · rw [Fin.lt_def, permFive_wordProd_val_232, permFive_wordProd_val_232]; simp
    · rw [Fin.lt_def, permFive_wordProd_val_232, permFive_wordProd_val_232]
      fin_cases j <;> simp at hj ⊢
  have hd2 : cs.firstRightDescent (cs.wordProd [2, 3]) hw2_ne = 3 := by
    refine permFive_firstRightDescent_eq hw2_ne ?_ (fun j hj ↦ ?_)
    · rw [Fin.lt_def, permFive_wordProd_val_23, permFive_wordProd_val_23]; simp
    · rw [Fin.lt_def, permFive_wordProd_val_23, permFive_wordProd_val_23]
      fin_cases j <;> simp at hj ⊢
  have h0 : cs.wordProd [2, 3, 2, 0] * cs.simple 0 = cs.wordProd [2, 3, 2] :=
    permFive_wordProd_append_cancel [2, 3, 2] 0
  have h1 : cs.wordProd [2, 3, 2] * cs.simple 2 = cs.wordProd [2, 3] :=
    permFive_wordProd_append_cancel [2, 3] 2
  have h2 : cs.wordProd [2, 3] * cs.simple 3 = cs.simple 2 :=
    (permFive_wordProd_append_cancel [2] 3).trans (cs.wordProd_singleton 2)
  rw [cs.invShortLexNormalForm_ne_one hw0_ne, hd0, h0,
    cs.invShortLexNormalForm_ne_one hw1_ne, hd1, h1,
    cs.invShortLexNormalForm_ne_one hw2_ne, hd2, h2,
    cs.invShortLexNormalForm_simple]
  rfl

/-- Concrete descent witness on `S₅`: left-multiplying `w = s₂ s₃ s₂ s₀` (normal form
`[2, 3, 2, 0]`) by its left descent `s₀` deletes position `3` (the letter `0`), producing
`[2, 3, 2]`. -/
theorem invShortLexNormalForm_permCoxeterSystem_five_descent_witness :
    (TauCeti.permCoxeterSystem 5).invShortLexNormalForm
      ((TauCeti.permCoxeterSystem 5).simple 0 *
        (TauCeti.permCoxeterSystem 5).wordProd [2, 3, 2, 0]) = [2, 3, 2] := by
  have hcomm :
      (TauCeti.permCoxeterSystem 5).simple 0 *
          (TauCeti.permCoxeterSystem 5).wordProd [2, 3, 2, 0] =
        (TauCeti.permCoxeterSystem 5).wordProd [2, 3, 2] := by
    ext x
    rw [Equiv.Perm.mul_apply, TauCeti.permCoxeterSystem_simple,
      TauCeti.BraidGroup.val_transposition_apply,
      permFive_wordProd_val_2320, permFive_wordProd_val_232]
    fin_cases x <;> rfl
  have htake :=
    (TauCeti.permCoxeterSystem 5).invShortLexNormalForm_take
      ((TauCeti.permCoxeterSystem 5).wordProd [2, 3, 2, 0]) 3
  rw [invShortLexNormalForm_permCoxeterSystem_five_example] at htake
  rw [hcomm]
  simpa only [List.take_succ_cons, List.take_zero] using htake

/-- Concrete ascent witness on `S₅`: `s₀` is not a left descent of `u = s₂ s₃ s₂` (whose normal
form is `[2, 3, 2]`), and left-multiplying `u` by `s₀` inserts `0` at position `3` with `s₀`
commuting past `s₂ s₃ s₂`, yielding `[2, 3, 2, 0]`. -/
theorem invShortLexNormalForm_permCoxeterSystem_five_ascent_witness :
    ¬ (TauCeti.permCoxeterSystem 5).IsLeftDescent
        ((TauCeti.permCoxeterSystem 5).wordProd [2, 3, 2]) 0 ∧
      (TauCeti.permCoxeterSystem 5).invShortLexNormalForm
        ((TauCeti.permCoxeterSystem 5).wordProd [2, 3, 2]) = [2, 3, 2] ∧
      (TauCeti.permCoxeterSystem 5).invShortLexNormalForm
        ((TauCeti.permCoxeterSystem 5).simple 0 *
          (TauCeti.permCoxeterSystem 5).wordProd [2, 3, 2]) = [2, 3, 2, 0] ∧
      (TauCeti.permCoxeterSystem 5).simple 0 *
          (TauCeti.permCoxeterSystem 5).wordProd [2, 3, 2] =
        (TauCeti.permCoxeterSystem 5).wordProd [2, 3, 2] *
          (TauCeti.permCoxeterSystem 5).simple 0 := by
  have hnot_desc :
      ¬ (TauCeti.permCoxeterSystem 5).IsLeftDescent
        ((TauCeti.permCoxeterSystem 5).wordProd [2, 3, 2]) 0 := by
    rw [TauCeti.isLeftDescent_permCoxeterSystem_iff, Fin.lt_def]
    have hinv :
        ((TauCeti.permCoxeterSystem 5).wordProd [2, 3, 2])⁻¹ =
          (TauCeti.permCoxeterSystem 5).wordProd [2, 3, 2] := by
      rw [← (TauCeti.permCoxeterSystem 5).wordProd_reverse]; rfl
    rw [hinv, permFive_wordProd_val_232, permFive_wordProd_val_232]
    simp
  have hnf_u :
      (TauCeti.permCoxeterSystem 5).invShortLexNormalForm
        ((TauCeti.permCoxeterSystem 5).wordProd [2, 3, 2]) = [2, 3, 2] := by
    have htake :=
      (TauCeti.permCoxeterSystem 5).invShortLexNormalForm_take
        ((TauCeti.permCoxeterSystem 5).wordProd [2, 3, 2, 0]) 3
    rw [invShortLexNormalForm_permCoxeterSystem_five_example] at htake
    simpa only [List.take_succ_cons, List.take_zero] using htake
  have hcomm :
      (TauCeti.permCoxeterSystem 5).simple 0 *
          (TauCeti.permCoxeterSystem 5).wordProd [2, 3, 2] =
        (TauCeti.permCoxeterSystem 5).wordProd [2, 3, 2, 0] := by
    ext x
    rw [Equiv.Perm.mul_apply, TauCeti.permCoxeterSystem_simple,
      TauCeti.BraidGroup.val_transposition_apply,
      permFive_wordProd_val_232, permFive_wordProd_val_2320]
    fin_cases x <;> rfl
  have hcomm' :
      (TauCeti.permCoxeterSystem 5).simple 0 *
          (TauCeti.permCoxeterSystem 5).wordProd [2, 3, 2] =
        (TauCeti.permCoxeterSystem 5).wordProd [2, 3, 2] *
          (TauCeti.permCoxeterSystem 5).simple 0 := by
    rw [hcomm, show ([2, 3, 2, 0] : List (Fin 4)) = [2, 3, 2] ++ [0] from rfl,
      (TauCeti.permCoxeterSystem 5).wordProd_append,
      (TauCeti.permCoxeterSystem 5).wordProd_singleton]
  exact ⟨hnot_desc, hnf_u, hcomm ▸ invShortLexNormalForm_permCoxeterSystem_five_example, hcomm'⟩

end CoxeterSystem
