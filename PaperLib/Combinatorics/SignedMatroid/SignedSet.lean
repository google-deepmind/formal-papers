module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Set.Card

/-!
# Signed Sets, Sign Algebra, Orthogonality, Inner Products, and Signatures

This module defines signed sets `Matroid.SignedSet α` as disjoint pairs of positive and negative
subsets of a ground type `α` (equivalent to `{-1, 0, 1}`-valued functions on `α`), together with
their negation, restriction, difference, disjoint union, reorientation, sign predicates
(`IsPositive`, `IsNegative`, `IsDirected`, `IsBalanced`), orthogonality, integer inner product,
and set-family signatures (`IsSignature`).

## Main declarations

- `Matroid.SignedSet`: structure of disjoint positive and negative subsets `pos`, `neg : Set α`.
- `Matroid.SignedSet.supp`, `Matroid.SignedSet.instZero`, `Matroid.SignedSet.instNeg`,
  `Matroid.SignedSet.instInvolutiveNeg`, `Matroid.SignedSet.apply`,
  `Matroid.SignedSet.instCoeFun`: support, zero/negation algebra, and `ℤ`-valued evaluation.
- `Matroid.SignedSet.posOf`, `Matroid.SignedSet.negOf`, `Matroid.SignedSet.restrict`,
  `Matroid.SignedSet.sdiff`, `Matroid.SignedSet.disjUnion`, `Matroid.SignedSet.reorient`:
  constructors and operations on signed sets.
- `Matroid.SignedSet.IsPositive`, `Matroid.SignedSet.IsNegative`,
  `Matroid.SignedSet.IsDirected`, `Matroid.SignedSet.IsBalanced`:
  sign-pattern predicates and cardinal balance (`#X.pos = #X.neg`).
- `Matroid.SignedSet.Orthogonal`, `Matroid.SignedSet.orthogonal_iff_exists_same_and_opp`,
  `Matroid.SignedSet.orthogonal_pair_iff`:
  oriented-matroid orthogonality and its sign-agreement / two-point characterizations.
- `Matroid.SignedSet.innerSum`, `Matroid.SignedSet.innerSum_eq_sum_toFinset`,
  `Matroid.SignedSet.even_ncard_inter_of_innerSum_eq_zero`,
  `Matroid.SignedSet.orthogonal_of_innerSum_eq_zero`,
  `Matroid.SignedSet.innerSum_eq_zero_iff_ncard_eq_of_isPositive`:
  finitely supported integer inner product and parity/orthogonality consequences.
- `Matroid.SignedSet.IsSignature`, `Matroid.SignedSet.IsSignature.reorient`,
  `Matroid.SignedSet.isSignature_reorient_iff`:
  signatures of families of nonempty sets and reorientation invariance.

## References

* Nathan Bowler, Attila Joó, *Circuit-partition of infinite matroids*, arXiv:2406.12811 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set
open scoped Cardinal

namespace Matroid

/-- A signed set over `α`: a pair of disjoint subsets `pos` and `neg` of `α`, representing a
`±1`-signing of their union `pos ∪ neg`. -/
@[ext]
structure SignedSet (α : Type*) where
  /-- The positive part of the signed set. -/
  pos : Set α
  /-- The negative part of the signed set. -/
  neg : Set α
  /-- The positive and negative parts are disjoint. -/
  disjoint : Disjoint pos neg

namespace SignedSet

/-! ### 1. Support, Zero, Negation, and Integer Evaluation -/

section Basic

variable {α : Type*} {X Y : SignedSet α} {S : Set α} {e : α}

/-- The underlying support `X.pos ∪ X.neg` of a signed set `X`. -/
def supp (X : SignedSet α) : Set α := X.pos ∪ X.neg

/-- Unfolding equation for `Matroid.SignedSet.supp`. -/
theorem supp_def (X : SignedSet α) : X.supp = X.pos ∪ X.neg := rfl

@[simp, grind =]
theorem mem_supp_iff : e ∈ X.supp ↔ e ∈ X.pos ∨ e ∈ X.neg := Iff.rfl

/-- The positive part of `X` is contained in its support `X.supp`. -/
theorem pos_subset_supp (X : SignedSet α) : X.pos ⊆ X.supp := subset_union_left

/-- The negative part of `X` is contained in its support `X.supp`. -/
theorem neg_subset_supp (X : SignedSet α) : X.neg ⊆ X.supp := subset_union_right

/-- Elements of `X.pos` do not belong to `X.neg`. -/
theorem notMem_neg_of_mem_pos (he : e ∈ X.pos) : e ∉ X.neg :=
  disjoint_left.mp X.disjoint he

/-- Elements of `X.neg` do not belong to `X.pos`. -/
theorem notMem_pos_of_mem_neg (he : e ∈ X.neg) : e ∉ X.pos :=
  disjoint_right.mp X.disjoint he

@[simp, grind =]
theorem supp_subset_iff : X.supp ⊆ S ↔ X.pos ⊆ S ∧ X.neg ⊆ S := union_subset_iff

@[simp, grind =]
theorem disjoint_supp_left : Disjoint X.supp S ↔ Disjoint X.pos S ∧ Disjoint X.neg S :=
  disjoint_union_left

@[simp, grind =]
theorem disjoint_supp_right : Disjoint S X.supp ↔ Disjoint S X.pos ∧ Disjoint S X.neg :=
  disjoint_union_right

/-- The empty signed set `0`, with empty positive and negative parts. -/
instance instZero : Zero (SignedSet α) := ⟨⟨∅, ∅, empty_disjoint _⟩⟩

/-- Negation `-X` of a signed set `X`, swapping its positive and negative parts. -/
instance instNeg : Neg (SignedSet α) := ⟨fun X ↦ ⟨X.neg, X.pos, X.disjoint.symm⟩⟩

/-- Negation on `SignedSet α` is an involution. -/
instance instInvolutiveNeg : InvolutiveNeg (SignedSet α) where
  neg_neg _ := rfl

@[simp]
theorem zero_pos : (0 : SignedSet α).pos = ∅ := rfl

@[simp]
theorem zero_neg : (0 : SignedSet α).neg = ∅ := rfl

@[simp]
theorem supp_zero : (0 : SignedSet α).supp = ∅ := union_empty ∅

@[simp]
theorem neg_zero : -(0 : SignedSet α) = 0 := rfl

@[simp]
theorem neg_pos (X : SignedSet α) : (-X).pos = X.neg := rfl

@[simp]
theorem neg_neg_set (X : SignedSet α) : (-X).neg = X.pos := rfl

@[simp]
theorem supp_neg (X : SignedSet α) : (-X).supp = X.supp := union_comm _ _

@[simp]
theorem supp_eq_empty_iff : X.supp = ∅ ↔ X = 0 := by
  constructor
  · intro h
    exact SignedSet.ext (eq_empty_of_subset X.pos_subset_supp h)
      (eq_empty_of_subset X.neg_subset_supp h)
  · rintro rfl
    exact supp_zero

/-- A signed set equals its own negation if and only if it is `0`. -/
@[simp]
theorem neg_eq_self_iff : -X = X ↔ X = 0 := by
  constructor
  · intro h
    have hpn : X.pos = X.neg := (congr_arg SignedSet.pos h).symm
    have hpos : X.pos = ∅ := by
      have hd := X.disjoint
      rwa [← hpn, disjoint_self] at hd
    exact SignedSet.ext hpos (hpn ▸ hpos)
  · rintro rfl
    rfl

/-- Evaluation of a signed set `X` at `e : α`: `1` on `X.pos`, `-1` on `X.neg`, and `0` outside
`X.supp`. -/
noncomputable def apply (X : SignedSet α) (e : α) : ℤ := by
  classical
  exact if e ∈ X.pos then 1 else if e ∈ X.neg then -1 else 0

/-- Coercion of `X : SignedSet α` to its `{-1, 0, 1}`-valued sign function `α → ℤ`. -/
noncomputable instance instCoeFun : CoeFun (SignedSet α) (fun _ ↦ α → ℤ) where
  coe := apply

/-- Unfolding equation for `Matroid.SignedSet.apply`. -/
theorem apply_def (X : SignedSet α) (e : α) [Decidable (e ∈ X.pos)] [Decidable (e ∈ X.neg)] :
    X e = if e ∈ X.pos then 1 else if e ∈ X.neg then -1 else 0 := by
  unfold apply
  by_cases hp : e ∈ X.pos <;> by_cases hn : e ∈ X.neg <;> simp [hp, hn]

theorem apply_of_mem_pos (he : e ∈ X.pos) : X e = 1 := by
  classical simp [apply_def, he]

theorem apply_of_mem_neg (he : e ∈ X.neg) : X e = -1 := by
  classical simp [apply_def, notMem_pos_of_mem_neg he, he]

theorem apply_of_notMem_supp (he : e ∉ X.supp) : X e = 0 := by
  classical
  rw [mem_supp_iff, not_or] at he
  simp [apply_def, he.1, he.2]

@[simp]
theorem apply_eq_one_iff : X e = 1 ↔ e ∈ X.pos := by
  classical
  rw [apply_def]
  by_cases hp : e ∈ X.pos
  · simp [hp]
  · by_cases hn : e ∈ X.neg <;> simp [hp, hn]

@[simp]
theorem apply_eq_neg_one_iff : X e = -1 ↔ e ∈ X.neg := by
  classical
  rw [apply_def]
  by_cases hp : e ∈ X.pos
  · simp [hp, notMem_neg_of_mem_pos hp]
  · by_cases hn : e ∈ X.neg <;> simp [hp, hn]

@[simp]
theorem apply_eq_zero_iff : X e = 0 ↔ e ∉ X.supp := by
  classical
  rw [apply_def, mem_supp_iff, not_or]
  by_cases hp : e ∈ X.pos
  · simp [hp]
  · by_cases hn : e ∈ X.neg <;> simp [hp, hn]

theorem apply_ne_zero_iff : X e ≠ 0 ↔ e ∈ X.supp := by
  rw [ne_eq, apply_eq_zero_iff, not_not]

@[simp]
theorem apply_neg (X : SignedSet α) (e : α) : (-X) e = -X e := by
  classical
  rw [apply_def (-X) e, apply_def X e, neg_pos, neg_neg_set]
  by_cases hp : e ∈ X.pos
  · simp [hp, notMem_neg_of_mem_pos hp]
  · by_cases hn : e ∈ X.neg <;> simp [hp, hn]

@[simp]
theorem apply_zero (e : α) : (0 : SignedSet α) e = 0 :=
  apply_of_notMem_supp (by simp)

/-- Every value of a signed set lies in `{-1, 0, 1}`, hence has absolute value at most `1`. -/
@[simp]
theorem abs_apply_le_one (X : SignedSet α) (e : α) : |X e| ≤ 1 := by
  classical
  rw [apply_def]
  split_ifs <;> decide

/-- On its support, a signed set takes value `1` or `-1`. -/
theorem apply_eq_one_or_neg_one_of_mem_supp (he : e ∈ X.supp) : X e = 1 ∨ X e = -1 := by
  rcases he with hp | hn
  · exact Or.inl (apply_of_mem_pos hp)
  · exact Or.inr (apply_of_mem_neg hn)

/-- On its support, the square of a signed set's evaluation is `1`. -/
theorem apply_mul_self_of_mem_supp (he : e ∈ X.supp) : X e * X e = 1 := by
  rcases apply_eq_one_or_neg_one_of_mem_supp he with h | h <;> simp [h]

/-- Extensionality for signed sets via their `ℤ`-valued sign functions. -/
theorem ext_apply (h : ∀ e, X e = Y e) : X = Y := by
  ext e
  · rw [← apply_eq_one_iff, ← apply_eq_one_iff, h e]
  · rw [← apply_eq_neg_one_iff, ← apply_eq_neg_one_iff, h e]

end Basic

/-! ### 2. Constructors and Operations -/

section Operations

variable {α : Type*} {X Y : SignedSet α} {S T : Set α} {e : α}

/-- The purely positive signed set supported on `S`. -/
def posOf (S : Set α) : SignedSet α := ⟨S, ∅, disjoint_empty _⟩

/-- Unfolding equation for `Matroid.SignedSet.posOf`. -/
theorem posOf_def (S : Set α) : posOf S = ⟨S, ∅, disjoint_empty _⟩ := rfl

@[simp]
theorem posOf_pos (S : Set α) : (posOf S).pos = S := rfl

@[simp]
theorem posOf_neg_set (S : Set α) : (posOf S).neg = ∅ := rfl

@[simp]
theorem supp_posOf (S : Set α) : (posOf S).supp = S := union_empty S

@[simp]
theorem posOf_empty : posOf (∅ : Set α) = 0 := rfl

/-- The purely negative signed set supported on `S`. -/
def negOf (S : Set α) : SignedSet α := ⟨∅, S, empty_disjoint _⟩

/-- Unfolding equation for `Matroid.SignedSet.negOf`. -/
theorem negOf_def (S : Set α) : negOf S = ⟨∅, S, empty_disjoint _⟩ := rfl

@[simp]
theorem negOf_pos (S : Set α) : (negOf S).pos = ∅ := rfl

@[simp]
theorem negOf_neg_set (S : Set α) : (negOf S).neg = S := rfl

@[simp]
theorem supp_negOf (S : Set α) : (negOf S).supp = S := empty_union S

@[simp]
theorem negOf_empty : negOf (∅ : Set α) = 0 := rfl

@[simp]
theorem neg_posOf (S : Set α) : -(posOf S) = negOf S := rfl

@[simp]
theorem neg_negOf (S : Set α) : -(negOf S) = posOf S := rfl

/-- Restriction of a signed set `X` to a subset `S : Set α`. -/
def restrict (X : SignedSet α) (S : Set α) : SignedSet α :=
  ⟨X.pos ∩ S, X.neg ∩ S, X.disjoint.mono inter_subset_left inter_subset_left⟩

/-- Unfolding equation for `Matroid.SignedSet.restrict`. -/
theorem restrict_def (X : SignedSet α) (S : Set α) :
    X.restrict S = ⟨X.pos ∩ S, X.neg ∩ S, X.disjoint.mono inter_subset_left inter_subset_left⟩ :=
  rfl

@[simp]
theorem restrict_pos (X : SignedSet α) (S : Set α) : (X.restrict S).pos = X.pos ∩ S := rfl

@[simp]
theorem restrict_neg_set (X : SignedSet α) (S : Set α) : (X.restrict S).neg = X.neg ∩ S := rfl

@[simp]
theorem supp_restrict (X : SignedSet α) (S : Set α) : (X.restrict S).supp = X.supp ∩ S := by
  rw [supp_def, restrict_pos, restrict_neg_set, ← union_inter_distrib_right, supp_def]

@[simp]
theorem restrict_neg (X : SignedSet α) (S : Set α) : (-X).restrict S = -(X.restrict S) := rfl

@[simp]
theorem restrict_zero (S : Set α) : (0 : SignedSet α).restrict S = 0 := by
  ext e <;> simp

@[simp]
theorem restrict_empty (X : SignedSet α) : X.restrict ∅ = 0 := by
  ext e <;> simp

@[simp]
theorem restrict_restrict (X : SignedSet α) (S T : Set α) :
    (X.restrict S).restrict T = X.restrict (S ∩ T) := by
  ext e <;> simp [inter_assoc]

@[simp]
theorem restrict_eq_self_iff : X.restrict S = X ↔ X.supp ⊆ S := by
  rw [SignedSet.ext_iff, restrict_pos, restrict_neg_set, inter_eq_left, inter_eq_left,
    supp_subset_iff]

@[simp]
theorem restrict_supp (X : SignedSet α) : X.restrict X.supp = X :=
  restrict_eq_self_iff.mpr Subset.rfl

@[simp]
theorem restrict_apply_of_mem (he : e ∈ S) : (X.restrict S) e = X e := by
  classical
  rw [apply_def (X.restrict S) e, apply_def X e, restrict_pos, restrict_neg_set]
  simp [he]

@[simp]
theorem restrict_apply_of_notMem (he : e ∉ S) : (X.restrict S) e = 0 :=
  apply_of_notMem_supp (by simp [he])

theorem restrict_apply (X : SignedSet α) (S : Set α) (e : α) [Decidable (e ∈ S)] :
    (X.restrict S) e = if e ∈ S then X e else 0 := by
  by_cases he : e ∈ S <;> simp [he]

/-- Removal of a subset `S` from the support of a signed set `X`. -/
def sdiff (X : SignedSet α) (S : Set α) : SignedSet α :=
  ⟨X.pos \ S, X.neg \ S, X.disjoint.mono sdiff_subset sdiff_subset⟩

/-- Unfolding equation for `Matroid.SignedSet.sdiff`. -/
theorem sdiff_def (X : SignedSet α) (S : Set α) :
    X.sdiff S = ⟨X.pos \ S, X.neg \ S, X.disjoint.mono sdiff_subset sdiff_subset⟩ := rfl

@[simp]
theorem sdiff_pos (X : SignedSet α) (S : Set α) : (X.sdiff S).pos = X.pos \ S := rfl

@[simp]
theorem sdiff_neg_set (X : SignedSet α) (S : Set α) : (X.sdiff S).neg = X.neg \ S := rfl

@[simp]
theorem supp_sdiff (X : SignedSet α) (S : Set α) : (X.sdiff S).supp = X.supp \ S := by
  rw [supp_def, sdiff_pos, sdiff_neg_set, ← union_sdiff_distrib, supp_def]

@[simp]
theorem sdiff_neg (X : SignedSet α) (S : Set α) : (-X).sdiff S = -(X.sdiff S) := rfl

@[simp]
theorem sdiff_zero (S : Set α) : (0 : SignedSet α).sdiff S = 0 := by
  ext e <;> simp

@[simp]
theorem sdiff_empty (X : SignedSet α) : X.sdiff ∅ = X := by
  ext e <;> simp

/-- Removing `S` from `X` is the same as restricting `X` to `Sᶜ`. -/
theorem sdiff_eq_restrict_compl (X : SignedSet α) (S : Set α) : X.sdiff S = X.restrict Sᶜ := rfl

@[simp]
theorem sdiff_apply_of_mem (he : e ∈ S) : (X.sdiff S) e = 0 :=
  apply_of_notMem_supp (by simp [he])

@[simp]
theorem sdiff_apply_of_notMem (he : e ∉ S) : (X.sdiff S) e = X e := by
  rw [sdiff_eq_restrict_compl, restrict_apply_of_mem he]

theorem sdiff_apply (X : SignedSet α) (S : Set α) (e : α) [Decidable (e ∈ S)] :
    (X.sdiff S) e = if e ∈ S then 0 else X e := by
  by_cases he : e ∈ S <;> simp [he]

/-- Union of two signed sets `X` and `Y` with disjoint supports. -/
def disjUnion (X Y : SignedSet α) (h : Disjoint X.supp Y.supp) : SignedSet α where
  pos := X.pos ∪ Y.pos
  neg := X.neg ∪ Y.neg
  disjoint := by
    rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    exact ⟨⟨X.disjoint, h.mono X.pos_subset_supp Y.neg_subset_supp⟩,
      ⟨h.symm.mono Y.pos_subset_supp X.neg_subset_supp, Y.disjoint⟩⟩

/-- Unfolding equation for `Matroid.SignedSet.disjUnion`. -/
theorem disjUnion_def (X Y : SignedSet α) (h : Disjoint X.supp Y.supp) :
    (X.disjUnion Y h).pos = X.pos ∪ Y.pos ∧ (X.disjUnion Y h).neg = X.neg ∪ Y.neg :=
  ⟨rfl, rfl⟩

@[simp]
theorem disjUnion_pos (X Y : SignedSet α) (h : Disjoint X.supp Y.supp) :
    (X.disjUnion Y h).pos = X.pos ∪ Y.pos := rfl

@[simp]
theorem disjUnion_neg_set (X Y : SignedSet α) (h : Disjoint X.supp Y.supp) :
    (X.disjUnion Y h).neg = X.neg ∪ Y.neg := rfl

@[simp]
theorem supp_disjUnion (X Y : SignedSet α) (h : Disjoint X.supp Y.supp) :
    (X.disjUnion Y h).supp = X.supp ∪ Y.supp := by
  ext e; simp only [mem_supp_iff, disjUnion_pos, disjUnion_neg_set, mem_union]; tauto

@[simp]
theorem disjUnion_apply (X Y : SignedSet α) (h : Disjoint X.supp Y.supp) (e : α) :
    (X.disjUnion Y h) e = X e + Y e := by
  by_cases hX : e ∈ X.supp
  · have hY : e ∉ Y.supp := disjoint_left.mp h hX
    rw [apply_of_notMem_supp hY, add_zero]
    rcases hX with hp | hn
    · rw [apply_of_mem_pos (Or.inl hp), apply_of_mem_pos hp]
    · rw [apply_of_mem_neg (Or.inl hn), apply_of_mem_neg hn]
  · rw [apply_of_notMem_supp hX, zero_add]
    by_cases hY : e ∈ Y.supp
    · rcases hY with hp | hn
      · rw [apply_of_mem_pos (Or.inr hp), apply_of_mem_pos hp]
      · rw [apply_of_mem_neg (Or.inr hn), apply_of_mem_neg hn]
    · rw [apply_of_notMem_supp (by simp [hX, hY]), apply_of_notMem_supp hY]

@[simp]
theorem disjUnion_restrict_left (X Y : SignedSet α) (h : Disjoint X.supp Y.supp) :
    (X.disjUnion Y h).restrict X.supp = X := by
  apply ext_apply; intro e
  by_cases hX : e ∈ X.supp
  · rw [restrict_apply_of_mem hX, disjUnion_apply,
      apply_of_notMem_supp (disjoint_left.mp h hX), add_zero]
  · rw [restrict_apply_of_notMem hX, apply_of_notMem_supp hX]

@[simp]
theorem disjUnion_restrict_right (X Y : SignedSet α) (h : Disjoint X.supp Y.supp) :
    (X.disjUnion Y h).restrict Y.supp = Y := by
  apply ext_apply; intro e
  by_cases hY : e ∈ Y.supp
  · rw [restrict_apply_of_mem hY, disjUnion_apply,
      apply_of_notMem_supp (disjoint_right.mp h hY), zero_add]
  · rw [restrict_apply_of_notMem hY, apply_of_notMem_supp hY]

/-- Reorientation of a signed set `X` along a subset `T : Set α`, reversing signs on `T` and
preserving signs outside `T`. -/
def reorient (X : SignedSet α) (T : Set α) : SignedSet α where
  pos := (X.pos \ T) ∪ (X.neg ∩ T)
  neg := (X.neg \ T) ∪ (X.pos ∩ T)
  disjoint := by
    rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    exact ⟨⟨X.disjoint.mono sdiff_subset sdiff_subset,
        disjoint_sdiff_left.mono_right inter_subset_right⟩,
      ⟨disjoint_sdiff_right.mono_left inter_subset_right,
        X.disjoint.symm.mono inter_subset_left inter_subset_left⟩⟩

/-- Unfolding equation for `Matroid.SignedSet.reorient`. -/
theorem reorient_def (X : SignedSet α) (T : Set α) :
    (X.reorient T).pos = (X.pos \ T) ∪ (X.neg ∩ T) ∧
      (X.reorient T).neg = (X.neg \ T) ∪ (X.pos ∩ T) :=
  ⟨rfl, rfl⟩

@[simp]
theorem reorient_pos (X : SignedSet α) (T : Set α) :
    (X.reorient T).pos = (X.pos \ T) ∪ (X.neg ∩ T) := rfl

@[simp]
theorem reorient_neg_set (X : SignedSet α) (T : Set α) :
    (X.reorient T).neg = (X.neg \ T) ∪ (X.pos ∩ T) := rfl

@[simp]
theorem reorient_supp (X : SignedSet α) (T : Set α) : (X.reorient T).supp = X.supp := by
  ext e
  simp only [mem_supp_iff, reorient_pos, reorient_neg_set, mem_union, mem_sdiff, mem_inter_iff]
  tauto

@[simp]
theorem reorient_neg (X : SignedSet α) (T : Set α) : (-X).reorient T = -(X.reorient T) := rfl

@[simp]
theorem reorient_zero (T : Set α) : (0 : SignedSet α).reorient T = 0 := by
  ext e <;> simp

@[simp]
theorem reorient_empty (X : SignedSet α) : X.reorient ∅ = X := by
  ext e <;> simp

@[simp]
theorem reorient_univ (X : SignedSet α) : X.reorient univ = -X := by
  ext e <;> simp

@[simp]
theorem reorient_apply_of_mem (he : e ∈ T) : (X.reorient T) e = -X e := by
  classical
  rw [apply_def (X.reorient T) e, apply_def X e, reorient_pos, reorient_neg_set]
  by_cases hp : e ∈ X.pos
  · simp [he, hp, notMem_neg_of_mem_pos hp]
  · by_cases hn : e ∈ X.neg <;> simp [he, hp, hn]

@[simp]
theorem reorient_apply_of_notMem (he : e ∉ T) : (X.reorient T) e = X e := by
  classical
  rw [apply_def (X.reorient T) e, apply_def X e, reorient_pos, reorient_neg_set]
  by_cases hp : e ∈ X.pos
  · simp [he, hp, notMem_neg_of_mem_pos hp]
  · by_cases hn : e ∈ X.neg <;> simp [he, hp, hn]

theorem reorient_apply (X : SignedSet α) (T : Set α) (e : α) [Decidable (e ∈ T)] :
    (X.reorient T) e = if e ∈ T then -X e else X e := by
  by_cases he : e ∈ T <;> simp [he]

/-- Reorienting `X` twice along the same set `T` recovers `X`. -/
@[simp]
theorem reorient_reorient (X : SignedSet α) (T : Set α) : (X.reorient T).reorient T = X := by
  apply ext_apply; intro e
  by_cases he : e ∈ T <;> simp [he]

@[simp]
theorem reorient_restrict (X : SignedSet α) (T S : Set α) :
    (X.reorient T).restrict S = (X.restrict S).reorient T := by
  apply ext_apply; intro e
  by_cases heS : e ∈ S <;> by_cases heT : e ∈ T <;> simp [heS, heT]

/-- Reorientation preserves pointwise products of signed-set evaluations. -/
@[simp]
theorem reorient_apply_mul (X Y : SignedSet α) (T : Set α) (e : α) :
    (X.reorient T) e * (Y.reorient T) e = X e * Y e := by
  by_cases he : e ∈ T <;> simp [he]

end Operations

/-! ### 3. Sign Predicates and Cardinal Balance -/

section Predicates

variable {α : Type*} {X Y : SignedSet α} {S T : Set α}

/-- A signed set `X` is *positive* if its negative part is empty. -/
def IsPositive (X : SignedSet α) : Prop := X.neg = ∅

/-- Unfolding equation for `Matroid.SignedSet.IsPositive`. -/
theorem isPositive_def (X : SignedSet α) : X.IsPositive ↔ X.neg = ∅ := Iff.rfl

@[simp, grind =]
theorem isPositive_iff : X.IsPositive ↔ X.neg = ∅ := Iff.rfl

/-- `X` is positive if and only if its positive part equals its support. -/
theorem isPositive_iff_pos_eq_supp : X.IsPositive ↔ X.pos = X.supp := by
  rw [isPositive_iff, supp_def]
  constructor
  · intro h; rw [h, union_empty]
  · intro h
    ext e
    simp only [mem_empty_iff_false, iff_false]
    intro hn
    have hp : e ∈ X.pos := h ▸ Or.inr hn
    exact notMem_neg_of_mem_pos hp hn

/-- `X` is positive if and only if it evaluates to `1` at every element of its support. -/
theorem isPositive_iff_forall_mem_supp : X.IsPositive ↔ ∀ e ∈ X.supp, X e = 1 := by
  rw [isPositive_iff]
  constructor
  · intro h e he
    rw [mem_supp_iff, h, mem_empty_iff_false, or_false] at he
    exact apply_of_mem_pos he
  · intro h
    ext e
    simp only [mem_empty_iff_false, iff_false]
    intro hn
    have h1 : X e = 1 := h e (Or.inr hn)
    have hneg1 : X e = -1 := apply_of_mem_neg hn
    omega

/-- For any `S : Set α`, `posOf S` is positive. -/
theorem isPositive_posOf (S : Set α) : (posOf S).IsPositive := rfl

/-- The empty signed set `0` is positive. -/
theorem isPositive_zero : (0 : SignedSet α).IsPositive := rfl

/-- Restricting a positive signed set yields a positive signed set. -/
theorem IsPositive.restrict (hX : X.IsPositive) (S : Set α) : (X.restrict S).IsPositive := by
  rw [isPositive_iff, restrict_neg_set, isPositive_iff.mp hX, empty_inter]

/-- Removing elements from a positive signed set preserves positivity. -/
theorem IsPositive.sdiff (hX : X.IsPositive) (S : Set α) : (X.sdiff S).IsPositive := by
  rw [isPositive_iff, sdiff_neg_set, isPositive_iff.mp hX, empty_sdiff]

/-- A signed set `X` is *negative* if its positive part is empty. -/
def IsNegative (X : SignedSet α) : Prop := X.pos = ∅

/-- Unfolding equation for `Matroid.SignedSet.IsNegative`. -/
theorem isNegative_def (X : SignedSet α) : X.IsNegative ↔ X.pos = ∅ := Iff.rfl

@[simp, grind =]
theorem isNegative_iff : X.IsNegative ↔ X.pos = ∅ := Iff.rfl

/-- `X` is negative if and only if `-X` is positive. -/
theorem isNegative_iff_neg_isPositive : X.IsNegative ↔ (-X).IsPositive := Iff.rfl

/-- `X` is positive if and only if `-X` is negative. -/
theorem isPositive_iff_neg_isNegative : X.IsPositive ↔ (-X).IsNegative := Iff.rfl

/-- `X` is negative if and only if it evaluates to `-1` at every element of its support. -/
theorem isNegative_iff_forall_mem_supp : X.IsNegative ↔ ∀ e ∈ X.supp, X e = -1 := by
  rw [isNegative_iff_neg_isPositive, isPositive_iff_forall_mem_supp, supp_neg]
  refine forall₂_congr fun e _ ↦ ?_
  rw [apply_neg, neg_eq_iff_eq_neg]

/-- For any `S : Set α`, `negOf S` is negative. -/
theorem isNegative_negOf (S : Set α) : (negOf S).IsNegative := rfl

/-- The empty signed set `0` is negative. -/
theorem isNegative_zero : (0 : SignedSet α).IsNegative := rfl

/-- A signed set `X` is *directed* if it is either positive or negative. -/
def IsDirected (X : SignedSet α) : Prop := X.IsPositive ∨ X.IsNegative

/-- Unfolding equation for `Matroid.SignedSet.IsDirected`. -/
theorem isDirected_def (X : SignedSet α) : X.IsDirected ↔ X.IsPositive ∨ X.IsNegative := Iff.rfl

@[grind =]
theorem isDirected_iff : X.IsDirected ↔ X.IsPositive ∨ X.IsNegative := Iff.rfl

/-- Every positive signed set is directed. -/
theorem IsPositive.isDirected (hX : X.IsPositive) : X.IsDirected := Or.inl hX

/-- Every negative signed set is directed. -/
theorem IsNegative.isDirected (hX : X.IsNegative) : X.IsDirected := Or.inr hX

@[simp]
theorem isDirected_neg_iff : (-X).IsDirected ↔ X.IsDirected := by
  rw [isDirected_iff, isDirected_iff, ← isNegative_iff_neg_isPositive,
    ← isPositive_iff_neg_isNegative, or_comm]

/-- Negating a directed signed set yields a directed signed set. -/
theorem IsDirected.neg (hX : X.IsDirected) : (-X).IsDirected := isDirected_neg_iff.mpr hX

/-- A signed set `X` is *balanced* if its positive and negative parts have equal cardinality
(`#X.pos = #X.neg`). -/
def IsBalanced (X : SignedSet α) : Prop := #X.pos = #X.neg

/-- Unfolding equation for `Matroid.SignedSet.IsBalanced`. -/
theorem isBalanced_def (X : SignedSet α) : X.IsBalanced ↔ #X.pos = #X.neg := Iff.rfl

@[grind =]
theorem isBalanced_iff : X.IsBalanced ↔ #X.pos = #X.neg := Iff.rfl

@[simp]
theorem isBalanced_neg_iff : (-X).IsBalanced ↔ X.IsBalanced := by
  rw [isBalanced_iff, isBalanced_iff, neg_pos, neg_neg_set, eq_comm]

/-- Negating a balanced signed set preserves cardinal balance. -/
theorem IsBalanced.neg (hX : X.IsBalanced) : (-X).IsBalanced := isBalanced_neg_iff.mpr hX

/-- The empty signed set `0` is balanced. -/
theorem isBalanced_zero : (0 : SignedSet α).IsBalanced := rfl

/-- A nonempty positive signed set is never balanced. -/
theorem not_isBalanced_of_isPositive_of_nonempty (hpos : X.IsPositive) (hne : X.supp.Nonempty) :
    ¬ X.IsBalanced := by
  intro hbal
  rw [isBalanced_iff, isPositive_iff.mp hpos] at hbal
  simp only [Cardinal.mk_eq_zero (∅ : Set α)] at hbal
  have hpos_ne : X.pos.Nonempty := by rwa [isPositive_iff_pos_eq_supp.mp hpos]
  have : Nonempty X.pos := hpos_ne.to_subtype
  exact Cardinal.mk_ne_zero X.pos hbal

/-- A nonempty directed signed set is never balanced. -/
theorem not_isBalanced_of_isDirected_of_nonempty (hdir : X.IsDirected) (hne : X.supp.Nonempty) :
    ¬ X.IsBalanced := by
  rcases hdir with hpos | hneg
  · exact not_isBalanced_of_isPositive_of_nonempty hpos hne
  · exact fun hbal ↦ not_isBalanced_of_isPositive_of_nonempty
      (isNegative_iff_neg_isPositive.mp hneg) (by rwa [supp_neg]) hbal.neg

/-- For a signed set with finite support, cardinal balance coincides with `ncard` equality. -/
theorem isBalanced_iff_ncard_eq_of_finite (hfin : X.supp.Finite) :
    X.IsBalanced ↔ X.pos.ncard = X.neg.ncard := by
  have hp : X.pos.Finite := hfin.subset X.pos_subset_supp
  have hn : X.neg.Finite := hfin.subset X.neg_subset_supp
  have hcp : #X.pos = (X.pos.ncard : Cardinal) := by
    rw [ncard_eq_toFinset_card X.pos hp, ← Cardinal.mk_coe_finset]
    exact Cardinal.mk_congr ⟨fun x ↦ ⟨x.val, hp.mem_toFinset.mpr x.property⟩,
      fun x ↦ ⟨x.val, hp.mem_toFinset.mp x.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hcn : #X.neg = (X.neg.ncard : Cardinal) := by
    rw [ncard_eq_toFinset_card X.neg hn, ← Cardinal.mk_coe_finset]
    exact Cardinal.mk_congr ⟨fun x ↦ ⟨x.val, hn.mem_toFinset.mpr x.property⟩,
      fun x ↦ ⟨x.val, hn.mem_toFinset.mp x.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [isBalanced_iff, hcp, hcn, Nat.cast_inj]

end Predicates

/-! ### 4. Orthogonality and Finitely Supported Integer Inner Product -/

section OrthogonalityAndInnerSum

variable {α : Type*} {X Y : SignedSet α} {T : Set α}

/-- **Oriented-Matroid Orthogonality** of signed sets: whenever `X` and `Y` have nonempty common
support `S = X.supp ∩ Y.supp`, their restrictions to `S` are neither equal nor opposite. -/
def Orthogonal (X Y : SignedSet α) : Prop :=
  (X.supp ∩ Y.supp).Nonempty →
    X.restrict (X.supp ∩ Y.supp) ≠ Y.restrict (X.supp ∩ Y.supp) ∧
      X.restrict (X.supp ∩ Y.supp) ≠ -(Y.restrict (X.supp ∩ Y.supp))

/-- Unfolding equation for `Matroid.SignedSet.Orthogonal`. -/
theorem orthogonal_def (X Y : SignedSet α) :
    X.Orthogonal Y ↔
      ((X.supp ∩ Y.supp).Nonempty →
        X.restrict (X.supp ∩ Y.supp) ≠ Y.restrict (X.supp ∩ Y.supp) ∧
          X.restrict (X.supp ∩ Y.supp) ≠ -(Y.restrict (X.supp ∩ Y.supp))) := Iff.rfl

private lemma apply_ne_iff_eq_neg_of_mem_inter {e : α} (he : e ∈ X.supp ∩ Y.supp) :
    X e ≠ Y e ↔ X e = -Y e := by
  rcases apply_eq_one_or_neg_one_of_mem_supp he.1 with hX | hX <;>
    rcases apply_eq_one_or_neg_one_of_mem_supp he.2 with hY | hY <;>
    simp [hX, hY]

private lemma apply_ne_neg_iff_eq_of_mem_inter {e : α} (he : e ∈ X.supp ∩ Y.supp) :
    X e ≠ -Y e ↔ X e = Y e := by
  rcases apply_eq_one_or_neg_one_of_mem_supp he.1 with hX | hX <;>
    rcases apply_eq_one_or_neg_one_of_mem_supp he.2 with hY | hY <;>
    simp [hX, hY]

/-- Sign-agreement characterization of orthogonality: `X` and `Y` are orthogonal if and only if,
whenever `X.supp ∩ Y.supp` is nonempty, it contains both an element where `X` and `Y` have the
same sign and an element where they have opposite signs. -/
theorem orthogonal_iff_exists_same_and_opp :
    X.Orthogonal Y ↔
      ((X.supp ∩ Y.supp).Nonempty →
        (∃ e ∈ X.supp ∩ Y.supp, X e = Y e) ∧ (∃ f ∈ X.supp ∩ Y.supp, X f = -Y f)) := by
  rw [orthogonal_def]
  refine imp_congr_right fun _ ↦ ?_
  have h1 : X.restrict (X.supp ∩ Y.supp) ≠ Y.restrict (X.supp ∩ Y.supp) ↔
      ∃ f ∈ X.supp ∩ Y.supp, X f = -Y f := by
    rw [ne_eq]
    constructor
    · intro hne
      by_contra hall
      push Not at hall
      refine hne (ext_apply fun e ↦ ?_)
      by_cases he : e ∈ X.supp ∩ Y.supp
      · rw [restrict_apply_of_mem he, restrict_apply_of_mem he]
        exact (apply_ne_neg_iff_eq_of_mem_inter he).mp (hall e he)
      · rw [restrict_apply_of_notMem he, restrict_apply_of_notMem he]
    · rintro ⟨f, hf, hfeq⟩ heq
      have hval := congr_arg (fun Z : SignedSet α ↦ Z f) heq
      rw [restrict_apply_of_mem hf, restrict_apply_of_mem hf] at hval
      exact ((apply_ne_iff_eq_neg_of_mem_inter hf).mpr hfeq) hval
  have h2 : X.restrict (X.supp ∩ Y.supp) ≠ -(Y.restrict (X.supp ∩ Y.supp)) ↔
      ∃ e ∈ X.supp ∩ Y.supp, X e = Y e := by
    rw [ne_eq]
    constructor
    · intro hne
      by_contra hall
      push Not at hall
      refine hne (ext_apply fun e ↦ ?_)
      by_cases he : e ∈ X.supp ∩ Y.supp
      · rw [restrict_apply_of_mem he, apply_neg, restrict_apply_of_mem he]
        exact (apply_ne_iff_eq_neg_of_mem_inter he).mp (hall e he)
      · rw [restrict_apply_of_notMem he, apply_neg, restrict_apply_of_notMem he, _root_.neg_zero]
    · rintro ⟨e, he, heeq⟩ heq
      have hval := congr_arg (fun Z : SignedSet α ↦ Z e) heq
      rw [restrict_apply_of_mem he, apply_neg, restrict_apply_of_mem he] at hval
      exact ((apply_ne_neg_iff_eq_of_mem_inter he).mpr heeq) hval
  rw [h1, h2, and_comm]

/-- Signed sets with disjoint supports are vacuously orthogonal. -/
theorem Orthogonal.of_disjoint (h : Disjoint X.supp Y.supp) : X.Orthogonal Y := by
  intro hne
  exact (not_disjoint_iff_nonempty_inter.mpr hne h).elim

/-- Orthogonality of signed sets is symmetric. -/
theorem Orthogonal.symm (h : X.Orthogonal Y) : Y.Orthogonal X := by
  rw [orthogonal_iff_exists_same_and_opp] at h ⊢
  intro hne
  rw [inter_comm] at hne ⊢
  obtain ⟨⟨e, he, heq⟩, ⟨f, hf, hfeq⟩⟩ := h hne
  exact ⟨⟨e, he, heq.symm⟩, ⟨f, hf, by omega⟩⟩

/-- Symmetric equivalence for `Matroid.SignedSet.Orthogonal`. -/
theorem orthogonal_comm : X.Orthogonal Y ↔ Y.Orthogonal X :=
  ⟨Orthogonal.symm, Orthogonal.symm⟩

/-- Orthogonality is preserved under negating the left signed set. -/
theorem Orthogonal.neg_left (h : X.Orthogonal Y) : (-X).Orthogonal Y := by
  rw [orthogonal_iff_exists_same_and_opp] at h ⊢
  intro hne
  rw [supp_neg] at hne ⊢
  obtain ⟨⟨e, he, heq⟩, ⟨f, hf, hfeq⟩⟩ := h hne
  exact ⟨⟨f, hf, by rw [apply_neg, hfeq, neg_neg]⟩, ⟨e, he, by rw [apply_neg, heq]⟩⟩

/-- Orthogonality is preserved under negating the right signed set. -/
theorem Orthogonal.neg_right (h : X.Orthogonal Y) : X.Orthogonal (-Y) :=
  (h.symm.neg_left).symm

@[simp]
theorem orthogonal_neg_left_iff : (-X).Orthogonal Y ↔ X.Orthogonal Y :=
  ⟨fun h ↦ neg_neg X ▸ h.neg_left, Orthogonal.neg_left⟩

@[simp]
theorem orthogonal_neg_right_iff : X.Orthogonal (-Y) ↔ X.Orthogonal Y :=
  ⟨fun h ↦ neg_neg Y ▸ h.neg_right, Orthogonal.neg_right⟩

/-- Simultaneous reorientation along `T` preserves orthogonality. -/
theorem Orthogonal.reorient (h : X.Orthogonal Y) (T : Set α) :
    (X.reorient T).Orthogonal (Y.reorient T) := by
  rw [orthogonal_iff_exists_same_and_opp] at h ⊢
  intro hne
  rw [reorient_supp, reorient_supp] at hne ⊢
  obtain ⟨⟨e, he, heq⟩, ⟨f, hf, hfeq⟩⟩ := h hne
  refine ⟨⟨e, he, ?_⟩, ⟨f, hf, ?_⟩⟩
  · by_cases heT : e ∈ T <;> simp [heT, heq]
  · by_cases hfT : f ∈ T <;> simp [hfT, hfeq]

@[simp]
theorem orthogonal_reorient_iff (X Y : SignedSet α) (T : Set α) :
    (X.reorient T).Orthogonal (Y.reorient T) ↔ X.Orthogonal Y :=
  ⟨fun h ↦ by simpa only [reorient_reorient] using h.reorient T, fun h ↦ h.reorient T⟩

/-- Orthogonal signed sets cannot meet in a single element. -/
theorem Orthogonal.inter_ne_singleton (h : X.Orthogonal Y) (e : α) :
    X.supp ∩ Y.supp ≠ {e} := by
  intro hEq
  rw [orthogonal_iff_exists_same_and_opp] at h
  obtain ⟨⟨a, ha, haeq⟩, ⟨b, hb, hbeq⟩⟩ := h (by rw [hEq]; exact singleton_nonempty e)
  rw [hEq, mem_singleton_iff] at ha hb
  rw [ha] at haeq
  rw [hb] at hbeq
  have he_supp : e ∈ X.supp := (hEq.symm.subset rfl).1
  rcases apply_eq_one_or_neg_one_of_mem_supp he_supp with h1 | h1 <;> omega

/-- Two-point orthogonality criterion: when `X.supp ∩ Y.supp = {e, f}`, `X` and `Y` are orthogonal
if and only if `X e * Y e = -(X f * Y f)`. -/
theorem orthogonal_pair_iff {e f : α} (hinter : X.supp ∩ Y.supp = {e, f}) :
    X.Orthogonal Y ↔ X e * Y e = -(X f * Y f) := by
  have heS : e ∈ X.supp ∩ Y.supp := hinter.symm.subset (mem_insert e {f})
  have hfS : f ∈ X.supp ∩ Y.supp := hinter.symm.subset (mem_insert_of_mem e (mem_singleton f))
  rw [orthogonal_iff_exists_same_and_opp]
  have hneS : (X.supp ∩ Y.supp).Nonempty := ⟨e, heS⟩
  rw [imp_iff_right hneS]
  rcases apply_eq_one_or_neg_one_of_mem_supp heS.1 with hXe | hXe <;>
    rcases apply_eq_one_or_neg_one_of_mem_supp heS.2 with hYe | hYe <;>
    rcases apply_eq_one_or_neg_one_of_mem_supp hfS.1 with hXf | hXf <;>
    rcases apply_eq_one_or_neg_one_of_mem_supp hfS.2 with hYf | hYf <;>
    simp [hinter, hXe, hYe, hXf, hYf]

/-- The finitely supported integer inner product `∑ᶠ e, X e * Y e` of two signed sets. -/
noncomputable def innerSum (X Y : SignedSet α) : ℤ := ∑ᶠ e : α, X e * Y e

/-- Unfolding equation for `Matroid.SignedSet.innerSum`. -/
theorem innerSum_def (X Y : SignedSet α) : X.innerSum Y = ∑ᶠ e : α, X e * Y e := rfl

/-- The support of the pointwise product `fun e ↦ X e * Y e` is `X.supp ∩ Y.supp`. -/
theorem support_mul_apply (X Y : SignedSet α) :
    Function.support (fun e ↦ X e * Y e) = X.supp ∩ Y.supp := by
  ext e
  simp only [Function.mem_support, mul_ne_zero_iff, mem_inter_iff, apply_ne_zero_iff]

/-- When `X.supp ∩ Y.supp` is finite, `X.innerSum Y` equals the finite sum over
`h.toFinset`. -/
theorem innerSum_eq_sum_toFinset (h : (X.supp ∩ Y.supp).Finite) :
    X.innerSum Y = ∑ e ∈ h.toFinset, X e * Y e := by
  rw [innerSum_def]
  exact finsum_eq_sum_of_support_subset_of_finite _ (by rw [support_mul_apply]) h

/-- The integer inner product of signed sets is commutative. -/
theorem innerSum_comm (X Y : SignedSet α) : X.innerSum Y = Y.innerSum X :=
  finsum_congr fun _ ↦ mul_comm _ _

@[simp]
theorem innerSum_neg_left (X Y : SignedSet α) : (-X).innerSum Y = -X.innerSum Y := by
  rw [innerSum_def, innerSum_def, ← finsum_neg_distrib]
  exact finsum_congr fun e ↦ by rw [apply_neg, neg_mul]

@[simp]
theorem innerSum_neg_right (X Y : SignedSet α) : X.innerSum (-Y) = -X.innerSum Y := by
  rw [innerSum_comm, innerSum_neg_left, innerSum_comm]

@[simp]
theorem innerSum_reorient (X Y : SignedSet α) (T : Set α) :
    (X.reorient T).innerSum (Y.reorient T) = X.innerSum Y :=
  finsum_congr fun e ↦ reorient_apply_mul X Y T e

@[simp]
theorem innerSum_zero_left (Y : SignedSet α) : (0 : SignedSet α).innerSum Y = 0 := by
  rw [innerSum_def]
  simp

@[simp]
theorem innerSum_zero_right (X : SignedSet α) : X.innerSum 0 = 0 := by
  rw [innerSum_comm, innerSum_zero_left]

/-- Disjointly supported signed sets have zero inner product. -/
theorem innerSum_eq_zero_of_disjoint (h : Disjoint X.supp Y.supp) : X.innerSum Y = 0 := by
  rw [innerSum_def]
  have h0 : ∀ e, X e * Y e = 0 := fun e ↦ by
    by_cases hX : e ∈ X.supp
    · rw [apply_of_notMem_supp (disjoint_left.mp h hX), mul_zero]
    · rw [apply_of_notMem_supp hX, zero_mul]
  simp [h0]

private lemma innerSum_partition_eq (h : (X.supp ∩ Y.supp).Finite) :
    X.innerSum Y =
        (({e ∈ X.supp ∩ Y.supp | X e = Y e}).ncard : ℤ) -
          (({e ∈ X.supp ∩ Y.supp | X e = -Y e}).ncard : ℤ) ∧
      (X.supp ∩ Y.supp).ncard =
        ({e ∈ X.supp ∩ Y.supp | X e = Y e}).ncard +
          ({e ∈ X.supp ∩ Y.supp | X e = -Y e}).ncard := by
  classical
  let S := X.supp ∩ Y.supp
  let Spos := {e ∈ S | X e = Y e}
  let Sneg := {e ∈ S | X e = -Y e}
  have hSpos_fin : Spos.Finite := h.subset fun _ hx ↦ hx.1
  have hSneg_fin : Sneg.Finite := h.subset fun _ hx ↦ hx.1
  have hSpos_eq : h.toFinset.filter (fun e ↦ X e = Y e) = hSpos_fin.toFinset := by
    ext e; simp [Spos, S]
  have hSneg_eq : h.toFinset.filter (fun e ↦ ¬ X e = Y e) = hSneg_fin.toFinset := by
    ext e
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Sneg, S, mem_ofPred_eq]
    exact and_congr_right fun he ↦ apply_ne_iff_eq_neg_of_mem_inter he
  constructor
  · rw [innerSum_eq_sum_toFinset h,
      ← Finset.sum_filter_add_sum_filter_not h.toFinset (fun e ↦ X e = Y e),
      hSpos_eq, hSneg_eq]
    have hsum_pos : ∑ e ∈ hSpos_fin.toFinset, X e * Y e = (Spos.ncard : ℤ) := by
      have hc : ∑ e ∈ hSpos_fin.toFinset, X e * Y e = ∑ _e ∈ hSpos_fin.toFinset, (1 : ℤ) :=
        Finset.sum_congr rfl fun e he ↦ by
          have hmem : e ∈ Spos := hSpos_fin.mem_toFinset.mp he
          rw [← hmem.2, apply_mul_self_of_mem_supp hmem.1.1]
      rw [hc, Finset.sum_const, nsmul_eq_mul, mul_one, ncard_eq_toFinset_card Spos hSpos_fin]
    have hsum_neg : ∑ e ∈ hSneg_fin.toFinset, X e * Y e = -(Sneg.ncard : ℤ) := by
      have hc : ∑ e ∈ hSneg_fin.toFinset, X e * Y e = ∑ _e ∈ hSneg_fin.toFinset, (-1 : ℤ) :=
        Finset.sum_congr rfl fun e he ↦ by
          have hmem : e ∈ Sneg := hSneg_fin.mem_toFinset.mp he
          rw [hmem.2, neg_mul, apply_mul_self_of_mem_supp hmem.1.2]
      rw [hc, Finset.sum_const, nsmul_eq_mul, mul_neg_one, ncard_eq_toFinset_card Sneg hSneg_fin]
    rw [hsum_pos, hsum_neg, sub_eq_add_neg]
  · rw [ncard_eq_toFinset_card S h, ncard_eq_toFinset_card Spos hSpos_fin,
      ncard_eq_toFinset_card Sneg hSneg_fin, ← hSpos_eq, ← hSneg_eq,
      Finset.card_filter_add_card_filter_not]

/-- If `X.supp ∩ Y.supp` is finite and `X.innerSum Y = 0`, then `(X.supp ∩ Y.supp).ncard` is
even. -/
theorem even_ncard_inter_of_innerSum_eq_zero (h : (X.supp ∩ Y.supp).Finite)
    (h0 : X.innerSum Y = 0) : Even (X.supp ∩ Y.supp).ncard := by
  obtain ⟨hsub, hadd⟩ := innerSum_partition_eq h
  rw [h0] at hsub
  have heq : ({e ∈ X.supp ∩ Y.supp | X e = Y e}).ncard =
      ({e ∈ X.supp ∩ Y.supp | X e = -Y e}).ncard := by omega
  rw [hadd, heq]
  exact ⟨_, rfl⟩

/-- If `X.supp ∩ Y.supp` is finite and `X.innerSum Y = 0`, then `X` and `Y` are orthogonal. -/
theorem orthogonal_of_innerSum_eq_zero (h : (X.supp ∩ Y.supp).Finite)
    (h0 : X.innerSum Y = 0) : X.Orthogonal Y := by
  rw [orthogonal_iff_exists_same_and_opp]
  intro hne
  obtain ⟨hsub, hadd⟩ := innerSum_partition_eq h
  rw [h0] at hsub
  have heq : ({e ∈ X.supp ∩ Y.supp | X e = Y e}).ncard =
      ({e ∈ X.supp ∩ Y.supp | X e = -Y e}).ncard := by omega
  have hpos_tot : 0 < (X.supp ∩ Y.supp).ncard := (ncard_pos h).mpr hne
  have hpos1 : 0 < ({e ∈ X.supp ∩ Y.supp | X e = Y e}).ncard := by omega
  have hpos2 : 0 < ({e ∈ X.supp ∩ Y.supp | X e = -Y e}).ncard := by omega
  have hfin1 : {e ∈ X.supp ∩ Y.supp | X e = Y e}.Finite := h.subset fun _ hx ↦ hx.1
  have hfin2 : {e ∈ X.supp ∩ Y.supp | X e = -Y e}.Finite := h.subset fun _ hx ↦ hx.1
  exact ⟨(ncard_pos hfin1).mp hpos1, (ncard_pos hfin2).mp hpos2⟩

/-- For a positive signed set `X` with `(X.supp ∩ Y.supp).Finite`, `X.innerSum Y = 0` holds if and
only if `X.supp` meets `Y.pos` and `Y.neg` in equally many elements. -/
theorem innerSum_eq_zero_iff_ncard_eq_of_isPositive (hpos : X.IsPositive)
    (h : (X.supp ∩ Y.supp).Finite) :
    X.innerSum Y = 0 ↔ (X.supp ∩ Y.pos).ncard = (X.supp ∩ Y.neg).ncard := by
  obtain ⟨hsub, -⟩ := innerSum_partition_eq h
  have h1 : {e ∈ X.supp ∩ Y.supp | X e = Y e} = X.supp ∩ Y.pos := by
    ext e
    simp only [mem_ofPred_eq, mem_inter_iff]
    constructor
    · rintro ⟨⟨heX, _⟩, heq⟩
      have hXe : X e = 1 := isPositive_iff_forall_mem_supp.mp hpos e heX
      exact ⟨heX, apply_eq_one_iff.mp (heq.symm.trans hXe)⟩
    · rintro ⟨heX, heYp⟩
      exact ⟨⟨heX, Y.pos_subset_supp heYp⟩,
        (isPositive_iff_forall_mem_supp.mp hpos e heX).trans (apply_of_mem_pos heYp).symm⟩
  have h2 : {e ∈ X.supp ∩ Y.supp | X e = -Y e} = X.supp ∩ Y.neg := by
    ext e
    simp only [mem_ofPred_eq, mem_inter_iff]
    constructor
    · rintro ⟨⟨heX, _⟩, heq⟩
      have hXe : X e = 1 := isPositive_iff_forall_mem_supp.mp hpos e heX
      exact ⟨heX, apply_eq_neg_one_iff.mp (by omega)⟩
    · rintro ⟨heX, heYn⟩
      rw [isPositive_iff_forall_mem_supp.mp hpos e heX, apply_of_mem_neg heYn]
      exact ⟨⟨heX, Y.neg_subset_supp heYn⟩, rfl⟩
  rw [h1, h2] at hsub
  rw [hsub]
  omega

end OrthogonalityAndInnerSum

/-! ### 5. Signatures of Set Families -/

section Signature

variable {α : Type*} {ℱ : Set (Set α)} {𝒪 : Set (SignedSet α)} {X Y : SignedSet α} {F T : Set α}

/-- A collection `𝒪` of signed sets is a *signature* of a family `ℱ` of sets if:
1. every `X ∈ 𝒪` has support in `ℱ` and satisfies `-X ∈ 𝒪`;
2. every `F ∈ ℱ` is nonempty and is the support of some `X ∈ 𝒪`;
3. any two elements `X, Y ∈ 𝒪` with the same support satisfy `Y = X` or `Y = -X`. -/
def IsSignature (ℱ : Set (Set α)) (𝒪 : Set (SignedSet α)) : Prop :=
  (∀ X ∈ 𝒪, X.supp ∈ ℱ ∧ -X ∈ 𝒪) ∧
    (∀ F ∈ ℱ, F.Nonempty ∧ ∃ X ∈ 𝒪, X.supp = F) ∧
    (∀ X ∈ 𝒪, ∀ Y ∈ 𝒪, X.supp = Y.supp → Y = X ∨ Y = -X)

/-- Unfolding equation for `Matroid.SignedSet.IsSignature`. -/
theorem isSignature_def (ℱ : Set (Set α)) (𝒪 : Set (SignedSet α)) :
    IsSignature ℱ 𝒪 ↔
      (∀ X ∈ 𝒪, X.supp ∈ ℱ ∧ -X ∈ 𝒪) ∧
        (∀ F ∈ ℱ, F.Nonempty ∧ ∃ X ∈ 𝒪, X.supp = F) ∧
        (∀ X ∈ 𝒪, ∀ Y ∈ 𝒪, X.supp = Y.supp → Y = X ∨ Y = -X) := Iff.rfl

@[grind =]
theorem isSignature_iff :
    IsSignature ℱ 𝒪 ↔
      (∀ X ∈ 𝒪, X.supp ∈ ℱ ∧ -X ∈ 𝒪) ∧
        (∀ F ∈ ℱ, F.Nonempty ∧ ∃ X ∈ 𝒪, X.supp = F) ∧
        (∀ X ∈ 𝒪, ∀ Y ∈ 𝒪, X.supp = Y.supp → Y = X ∨ Y = -X) := Iff.rfl

/-- Every signed set in a signature `𝒪` of `ℱ` has support in `ℱ`. -/
theorem IsSignature.supp_mem (h : IsSignature ℱ 𝒪) (hX : X ∈ 𝒪) : X.supp ∈ ℱ :=
  (h.1 X hX).1

/-- Every signature `𝒪` is closed under negation. -/
theorem IsSignature.neg_mem (h : IsSignature ℱ 𝒪) (hX : X ∈ 𝒪) : -X ∈ 𝒪 :=
  (h.1 X hX).2

/-- Every set in `ℱ` admitting a signature `𝒪` is nonempty. -/
theorem IsSignature.nonempty_of_mem (h : IsSignature ℱ 𝒪) (hF : F ∈ ℱ) : F.Nonempty :=
  (h.2.1 F hF).1

/-- Every signed set in a signature has nonempty support. -/
theorem IsSignature.supp_nonempty (h : IsSignature ℱ 𝒪) (hX : X ∈ 𝒪) : X.supp.Nonempty :=
  h.nonempty_of_mem (h.supp_mem hX)

/-- No signed set in a signature equals its own negation. -/
theorem IsSignature.ne_neg (h : IsSignature ℱ 𝒪) (hX : X ∈ 𝒪) : X ≠ -X := by
  intro heq
  have hzero : X = 0 := neg_eq_self_iff.mp heq.symm
  exact (h.supp_nonempty hX).ne_empty (by simp [hzero])

/-- Every set `F ∈ ℱ` is the support of some signed set in `𝒪`. -/
theorem IsSignature.exists_mem_supp_eq (h : IsSignature ℱ 𝒪) (hF : F ∈ ℱ) :
    ∃ X ∈ 𝒪, X.supp = F :=
  (h.2.1 F hF).2

/-- Any two signed sets in a signature `𝒪` with equal support are equal or opposite. -/
theorem IsSignature.eq_or_eq_neg_of_supp_eq (h : IsSignature ℱ 𝒪) (hX : X ∈ 𝒪) (hY : Y ∈ 𝒪)
    (heq : X.supp = Y.supp) : Y = X ∨ Y = -X :=
  h.2.2 X hX Y hY heq

/-- Taking supports maps a signature `𝒪` of `ℱ` onto `ℱ`. -/
theorem IsSignature.image_supp (h : IsSignature ℱ 𝒪) : SignedSet.supp '' 𝒪 = ℱ := by
  ext F
  simp only [mem_image]
  exact ⟨fun ⟨X, hX, hEq⟩ ↦ hEq ▸ h.supp_mem hX, fun hF ↦ h.exists_mem_supp_eq hF⟩

/-- Reorienting every signed set in a signature `𝒪` of `ℱ` along `T` yields a signature of `ℱ`. -/
theorem IsSignature.reorient (h : IsSignature ℱ 𝒪) (T : Set α) :
    IsSignature ℱ ((fun X ↦ X.reorient T) '' 𝒪) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨X, hX, rfl⟩
    exact ⟨by rw [reorient_supp]; exact h.supp_mem hX,
      ⟨-X, h.neg_mem hX, reorient_neg X T⟩⟩
  · intro F hF
    obtain ⟨X, hX, hEq⟩ := h.exists_mem_supp_eq hF
    exact ⟨h.nonempty_of_mem hF, X.reorient T, ⟨X, hX, rfl⟩, by rw [reorient_supp, hEq]⟩
  · rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩ hsupp
    rw [reorient_supp, reorient_supp] at hsupp
    rcases h.eq_or_eq_neg_of_supp_eq hX hY hsupp with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (reorient_neg X T)

/-- Reorientation along `T` preserves the `IsSignature` property in both directions. -/
@[simp]
theorem isSignature_reorient_iff (ℱ : Set (Set α)) (𝒪 : Set (SignedSet α)) (T : Set α) :
    IsSignature ℱ ((fun X ↦ X.reorient T) '' 𝒪) ↔ IsSignature ℱ 𝒪 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.reorient T⟩
  have himg : (fun X : SignedSet α ↦ X.reorient T) '' ((fun X ↦ X.reorient T) '' 𝒪) = 𝒪 := by
    rw [← image_comp]
    have hcomp : (fun X : SignedSet α ↦ (X.reorient T).reorient T) = id :=
      funext fun X ↦ reorient_reorient X T
    change (fun X : SignedSet α ↦ (X.reorient T).reorient T) '' 𝒪 = 𝒪
    rw [hcomp, image_id]
  simpa only [himg] using h.reorient T

end Signature

/-! ### 6. Concrete Positive and Negative Benchmarks -/

section Benchmarks

private def benchPos : SignedSet (Fin 3) := posOf ({0, 1} : Set (Fin 3))

private def benchBal : SignedSet (Fin 3) where
  pos := {(0 : Fin 3)}
  neg := {(1 : Fin 3)}
  disjoint := disjoint_singleton.mpr (by decide)

/-- Positive benchmark on `Fin 3`: `benchPos` (positive on `{0, 1}`) and `benchBal` (`+1` on `0`,
`-1` on `1`) satisfy positivity, cardinal balance, vanishing inner product, and orthogonality,
while `benchPos` itself is not balanced and not self-orthogonal. -/
theorem exists_benchmark_orthogonal_and_not_orthogonal :
    ∃ X Y : SignedSet (Fin 3),
      X.IsPositive ∧ Y.IsBalanced ∧ ¬ X.IsBalanced ∧
        X.innerSum Y = 0 ∧ X.Orthogonal Y ∧ ¬ X.Orthogonal X := by
  refine ⟨benchPos, benchBal, isPositive_posOf _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isBalanced_iff]
    change #({(0 : Fin 3)} : Set (Fin 3)) = #({(1 : Fin 3)} : Set (Fin 3))
    simp
  · exact not_isBalanced_of_isPositive_of_nonempty (isPositive_posOf _)
      ⟨0, by simp [benchPos]⟩
  · have hfin : (benchPos.supp ∩ benchBal.supp).Finite := Set.toFinite _
    have hpos_bench : benchPos.IsPositive := isPositive_posOf _
    rw [innerSum_eq_zero_iff_ncard_eq_of_isPositive hpos_bench hfin]
    have h1 : benchPos.supp ∩ benchBal.pos = {(0 : Fin 3)} := by
      ext x; simp only [benchPos, benchBal, supp_posOf, mem_inter_iff, mem_insert_iff,
        mem_singleton_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨Or.inl h, h⟩⟩
    have h2 : benchPos.supp ∩ benchBal.neg = {(1 : Fin 3)} := by
      ext x; simp only [benchPos, benchBal, supp_posOf, mem_inter_iff, mem_insert_iff,
        mem_singleton_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨Or.inr h, h⟩⟩
    rw [h1, h2, ncard_singleton, ncard_singleton]
  · refine orthogonal_of_innerSum_eq_zero (Set.toFinite _) ?_
    have hfin : (benchPos.supp ∩ benchBal.supp).Finite := Set.toFinite _
    have hpos_bench : benchPos.IsPositive := isPositive_posOf _
    rw [innerSum_eq_zero_iff_ncard_eq_of_isPositive hpos_bench hfin]
    have h1 : benchPos.supp ∩ benchBal.pos = {(0 : Fin 3)} := by
      ext x; simp only [benchPos, benchBal, supp_posOf, mem_inter_iff, mem_insert_iff,
        mem_singleton_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨Or.inl h, h⟩⟩
    have h2 : benchPos.supp ∩ benchBal.neg = {(1 : Fin 3)} := by
      ext x; simp only [benchPos, benchBal, supp_posOf, mem_inter_iff, mem_insert_iff,
        mem_singleton_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨Or.inr h, h⟩⟩
    rw [h1, h2, ncard_singleton, ncard_singleton]
  · intro horth
    have hne : (benchPos.supp ∩ benchPos.supp).Nonempty := ⟨0, by simp [benchPos]⟩
    exact (horth hne).1 rfl

/-- Positive and negative signature benchmark on `Fin 3`: `{benchPos, -benchPos}` is a signature of
`{{0, 1}}`, whereas the singleton `{benchPos}` is not (missing `-benchPos`). -/
theorem exists_benchmark_isSignature_and_not_isSignature :
    ∃ (ℱ : Set (Set (Fin 3))) (𝒪₁ 𝒪₂ : Set (SignedSet (Fin 3))),
      IsSignature ℱ 𝒪₁ ∧ ¬ IsSignature ℱ 𝒪₂ := by
  refine ⟨{({0, 1} : Set (Fin 3))}, {benchPos, -benchPos}, {benchPos}, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · rintro X (rfl | rfl)
      · exact ⟨by simp [benchPos], Or.inr rfl⟩
      · exact ⟨by simp [benchPos], Or.inl (neg_neg benchPos)⟩
    · rintro F rfl
      exact ⟨⟨0, mem_insert 0 _⟩, benchPos, Or.inl rfl, by simp [benchPos]⟩
    · rintro X (rfl | rfl) Y (rfl | rfl) _
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr (neg_neg benchPos).symm
      · exact Or.inl rfl
  · intro hsig
    have hneg : -benchPos ∈ ({benchPos} : Set (SignedSet (Fin 3))) := hsig.neg_mem rfl
    rw [mem_singleton_iff] at hneg
    have h0 : benchPos = 0 := neg_eq_self_iff.mp hneg
    have h0mem : (0 : Fin 3) ∈ (0 : SignedSet (Fin 3)).supp := h0 ▸ (by simp [benchPos])
    simp at h0mem

end Benchmarks

end SignedSet

end Matroid
