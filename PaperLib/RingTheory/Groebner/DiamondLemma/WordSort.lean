module

public import PaperLib.RingTheory.Groebner.WordReduction

/-!
# Canonical Non-Decreasing Word Sorting and Degree-Lexicographic Minimality

This module defines the canonical non-decreasing permutation `FreeMonoid.sortWord` of a word in
`FreeMonoid X` over a linearly ordered alphabet `X` and establishes its algebraic and
degree-lexicographic (`FreeMonoid.DegLex`) properties:

1. **Canonical non-decreasing word sorting**: `FreeMonoid.sortWord` sorts the underlying letter
   list `u.toList` via `List.mergeSort (· ≤ ·)`, preserving permutation class, word length, letter
   multiplicities, letter membership, and `FreeMonoid.lift` into any commutative monoid, while
   collapsing permutation classes canonically (`FreeMonoid.sortWord_eq_iff_perm`), fixing
   non-decreasing words (`FreeMonoid.sortWord_eq_self_iff`), and factoring out trailing maxima and
   leading minima (`FreeMonoid.sortWord_mul_of`, `FreeMonoid.sortWord_of_mul`).
2. **Degree-lexicographic minimality**: under `FreeMonoid.DegLex`, every word `u` is greater than
   or equal to its sorted permutation (`FreeMonoid.sortWord_le_self`), with strict inequality if
   and only if `u` is not already non-decreasing (`FreeMonoid.sortWord_lt_self_iff_not_pairwise`),
   which forces `2 ≤ u.toList.length` (`FreeMonoid.two_le_length_of_sortWord_lt_self`).

## Main declarations

- `FreeMonoid.sortWord`, `FreeMonoid.perm_toList_sortWord`,
  `FreeMonoid.pairwise_le_toList_sortWord`, `FreeMonoid.sortedLE_toList_sortWord`: canonical
  non-decreasing permutation of a free-monoid word.
- `FreeMonoid.sortWord_eq_of_perm`, `FreeMonoid.sortWord_eq_iff_perm`,
  `FreeMonoid.sortWord_eq_self_iff`, `FreeMonoid.sortWord_idem`,
  `FreeMonoid.sortWord_mul_sortWord_left`, `FreeMonoid.sortWord_mul_sortWord_right`,
  `FreeMonoid.sortWord_mul_comm`, `FreeMonoid.sortWord_mul_of`, `FreeMonoid.sortWord_of_mul`,
  `FreeMonoid.lift_sortWord`: permutation invariance, idempotence, multiplicative absorption,
  extremal-letter factorization, and commutative-monoid `lift` invariance.
- `FreeMonoid.sortWord_le_self`, `FreeMonoid.sortWord_lt_self_iff`,
  `FreeMonoid.sortWord_lt_self_iff_not_pairwise`, `FreeMonoid.two_le_length_of_sortWord_lt_self`:
  degree-lexicographic minimality of `FreeMonoid.sortWord`.

## References

* Jianjun Qiu, Yuqun Chen, *Gröbner-Shirshov basis for the finitely presented algebras defined
  by permutation relations of symmetric type*, arXiv:1403.8076 (2014) (source licensed under CC
  BY 3.0).
-/

public section

namespace FreeMonoid

section SortWord

variable {X : Type*} [LinearOrder X]

/-- Canonical non-decreasing permutation of a word $u \in \mathrm{FreeMonoid}\, X$, obtained by
sorting its underlying letter list `u.toList` with respect to `(· ≤ ·)`. -/
def sortWord (u : FreeMonoid X) : FreeMonoid X :=
  ofList (u.toList.mergeSort (· ≤ ·))

/-- Definitional unfolding of `FreeMonoid.sortWord`. -/
lemma sortWord_def (u : FreeMonoid X) :
    sortWord u = ofList (u.toList.mergeSort (· ≤ ·)) := by
  rfl

/-- The underlying letter list of `FreeMonoid.sortWord u` is `u.toList.mergeSort (· ≤ ·)`. -/
@[grind =]
lemma toList_sortWord (u : FreeMonoid X) :
    (sortWord u).toList = u.toList.mergeSort (· ≤ ·) := by
  rfl

/-- Sorting the empty word `1` yields `1`. -/
@[simp, grind =]
lemma sortWord_one : sortWord (1 : FreeMonoid X) = 1 := by
  ext
  simp [sortWord_def]

/-- Sorting a single-letter word `of x` yields `of x`. -/
@[simp, grind =]
lemma sortWord_of (x : X) : sortWord (of x) = of x := by
  ext
  simp [sortWord_def]

/-- The underlying letter list of `sortWord u` is a permutation of `u.toList`. -/
theorem perm_toList_sortWord (u : FreeMonoid X) :
    (sortWord u).toList.Perm u.toList :=
  List.mergeSort_perm u.toList (· ≤ ·)

/-- Sorting preserves word length. -/
@[simp, grind =]
lemma length_toList_sortWord (u : FreeMonoid X) :
    (sortWord u).toList.length = u.toList.length :=
  (perm_toList_sortWord u).length_eq

/-- Sorting preserves the multiplicity of every letter `x : X`. -/
@[simp, grind =]
lemma count_toList_sortWord (u : FreeMonoid X) (x : X) :
    (sortWord u).toList.count x = u.toList.count x :=
  (perm_toList_sortWord u).count_eq x

/-- Sorting preserves letter membership. -/
@[simp, grind =]
lemma mem_toList_sortWord_iff {u : FreeMonoid X} {x : X} :
    x ∈ (sortWord u).toList ↔ x ∈ u.toList :=
  (perm_toList_sortWord u).mem_iff

/-- The underlying letter list of `sortWord u` is pairwise non-decreasing. -/
theorem pairwise_le_toList_sortWord (u : FreeMonoid X) :
    List.Pairwise (· ≤ ·) (sortWord u).toList :=
  List.pairwise_mergeSort' (· ≤ ·) u.toList

/-- The underlying letter list of `sortWord u` satisfies `List.SortedLE`. -/
theorem sortedLE_toList_sortWord (u : FreeMonoid X) :
    (sortWord u).toList.SortedLE :=
  List.sortedLE_mergeSort

/-- Two words with permutation-equivalent letter lists have identical sorted words. -/
theorem sortWord_eq_of_perm {u v : FreeMonoid X} (h : u.toList.Perm v.toList) :
    sortWord u = sortWord v :=
  FreeMonoid.ext <|
    ((perm_toList_sortWord u).trans (h.trans (perm_toList_sortWord v).symm)).eq_of_sortedLE
      (sortedLE_toList_sortWord u) (sortedLE_toList_sortWord v)

/-- Two words have the same `sortWord` if and only if their letter lists are permutations of each
other. -/
@[grind =]
theorem sortWord_eq_iff_perm {u v : FreeMonoid X} :
    sortWord u = sortWord v ↔ u.toList.Perm v.toList := by
  refine ⟨fun h ↦ ?_, sortWord_eq_of_perm⟩
  have hlist : (sortWord u).toList = (sortWord v).toList := congr_arg toList h
  exact (perm_toList_sortWord u).symm.trans (hlist ▸ perm_toList_sortWord v)

/-- A word `u` equals its sorted word `sortWord u` if and only if `u.toList` is pairwise
non-decreasing. -/
theorem sortWord_eq_self_iff {u : FreeMonoid X} :
    sortWord u = u ↔ List.Pairwise (· ≤ ·) u.toList := by
  refine ⟨fun h ↦ ?_, fun h ↦ FreeMonoid.ext (List.mergeSort_eq_self (· ≤ ·) h)⟩
  rw [← h]
  exact pairwise_le_toList_sortWord u

/-- `sortWord u` equals `1` if and only if `u = 1`. -/
@[simp, grind =]
lemma sortWord_eq_one_iff {u : FreeMonoid X} :
    sortWord u = 1 ↔ u = 1 := by
  refine ⟨fun h ↦ FreeMonoid.ext ?_, ?_⟩
  · have hlen : u.toList.length = 0 := by
      rw [← length_toList_sortWord u, h, toList_one, List.length_nil]
    exact List.length_eq_zero_iff.mp hlen
  · rintro rfl
    exact sortWord_one

/-- Word sorting is idempotent. -/
@[simp, grind =]
lemma sortWord_idem (u : FreeMonoid X) :
    sortWord (sortWord u) = sortWord u :=
  sortWord_eq_self_iff.mpr (pairwise_le_toList_sortWord u)

/-- Pre-sorting the left factor does not change the sorted product. -/
@[simp, grind =]
lemma sortWord_mul_sortWord_left (u v : FreeMonoid X) :
    sortWord (sortWord u * v) = sortWord (u * v) :=
  sortWord_eq_of_perm ((perm_toList_sortWord u).append_right v.toList)

/-- Pre-sorting the right factor does not change the sorted product. -/
@[simp, grind =]
lemma sortWord_mul_sortWord_right (u v : FreeMonoid X) :
    sortWord (u * sortWord v) = sortWord (u * v) :=
  sortWord_eq_of_perm ((perm_toList_sortWord v).append_left u.toList)

/-- Sorting commutes with reversing the order of multiplication of two words. -/
theorem sortWord_mul_comm (u v : FreeMonoid X) :
    sortWord (u * v) = sortWord (v * u) :=
  sortWord_eq_of_perm List.perm_append_comm

/-- Appending a letter `x` that upper-bounds every letter of `u` commutes with `sortWord`. -/
theorem sortWord_mul_of {u : FreeMonoid X} {x : X} (h : ∀ y ∈ u.toList, y ≤ x) :
    sortWord (u * of x) = sortWord u * of x := by
  rw [← sortWord_mul_sortWord_left, sortWord_eq_self_iff, toList_mul, toList_of,
    List.pairwise_append]
  refine ⟨pairwise_le_toList_sortWord u, List.pairwise_singleton _ x, fun y hy z hz ↦ ?_⟩
  rw [List.mem_singleton.mp hz]
  exact h y ((mem_toList_sortWord_iff).mp hy)

/-- Prepending a letter `x` that lower-bounds every letter of `u` commutes with `sortWord`. -/
theorem sortWord_of_mul {u : FreeMonoid X} {x : X} (h : ∀ y ∈ u.toList, x ≤ y) :
    sortWord (of x * u) = of x * sortWord u := by
  rw [← sortWord_mul_sortWord_right, sortWord_eq_self_iff, toList_of_mul, List.pairwise_cons]
  exact ⟨fun y hy ↦ h y ((mem_toList_sortWord_iff).mp hy), pairwise_le_toList_sortWord u⟩

/-- Any monoid homomorphism `FreeMonoid.lift f` into a commutative monoid `M` is invariant under
`sortWord`. -/
@[simp, grind =]
theorem lift_sortWord {M : Type*} [CommMonoid M] (f : X → M) (u : FreeMonoid X) :
    lift f (sortWord u) = lift f u := by
  rw [lift_apply, lift_apply]
  exact ((perm_toList_sortWord u).map f).prod_eq

end SortWord

section DegLexMinimality

open scoped FreeMonoid.DegLex

variable {X : Type*} [LinearOrder X]

private lemma lex_or_eq_of_pairwise_of_perm :
    ∀ {s t : List X}, List.Pairwise (· ≤ ·) s → s.Perm t → List.Lex (· < ·) s t ∨ s = t
  | [], t, _, hp => Or.inr (List.nil_perm.mp hp).symm
  | a :: s, [], _, hp => by
    have hlen := hp.length_eq
    simp at hlen
  | a :: s, b :: t, hs, hp => by
    obtain ⟨ha, hs'⟩ := List.pairwise_cons.mp hs
    have hab : a ≤ b := by
      rcases List.mem_cons.mp (hp.mem_iff.mpr List.mem_cons_self) with rfl | hb
      · exact le_rfl
      · exact ha b hb
    rcases lt_or_eq_of_le hab with hlt | rfl
    · exact Or.inl (List.Lex.rel hlt)
    · exact (lex_or_eq_of_pairwise_of_perm hs' hp.cons_inv).imp List.Lex.cons (congr_arg (a :: ·))

/-- Under `FreeMonoid.DegLex`, every word `u` is greater than or equal to its sorted permutation
`sortWord u`. -/
theorem sortWord_le_self (u : FreeMonoid X) :
    sortWord u ≤ u := by
  rw [le_iff_lt_or_eq]
  rcases lex_or_eq_of_pairwise_of_perm (pairwise_le_toList_sortWord u)
    (perm_toList_sortWord u) with hlex | heq
  · exact Or.inl (DegLex.freeMonoid_lt_iff.mpr (Or.inr ⟨length_toList_sortWord u, hlex⟩))
  · exact Or.inr (FreeMonoid.ext heq)

/-- Under `FreeMonoid.DegLex`, `sortWord u < u` holds if and only if `sortWord u ≠ u`. -/
@[grind =]
theorem sortWord_lt_self_iff {u : FreeMonoid X} :
    sortWord u < u ↔ sortWord u ≠ u :=
  ⟨ne_of_lt, fun hne ↦ lt_of_le_of_ne (sortWord_le_self u) hne⟩

/-- Under `FreeMonoid.DegLex`, `sortWord u < u` holds if and only if `u.toList` is not pairwise
non-decreasing. -/
@[grind =]
theorem sortWord_lt_self_iff_not_pairwise {u : FreeMonoid X} :
    sortWord u < u ↔ ¬ List.Pairwise (· ≤ ·) u.toList := by
  rw [sortWord_lt_self_iff, not_iff_not, sortWord_eq_self_iff]

/-- Any word `u` satisfying `sortWord u < u` under `FreeMonoid.DegLex` has length at least `2`. -/
theorem two_le_length_of_sortWord_lt_self {u : FreeMonoid X} (h : sortWord u < u) :
    2 ≤ u.toList.length := by
  have hnp := sortWord_lt_self_iff_not_pairwise.mp h
  match hl : u.toList with
  | [] => exact absurd (hl ▸ List.Pairwise.nil) hnp
  | [x] => exact absurd (hl ▸ List.pairwise_singleton _ x) hnp
  | _ :: _ :: _ => simp

end DegLexMinimality

end FreeMonoid
