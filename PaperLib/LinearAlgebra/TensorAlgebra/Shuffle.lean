module

public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Word Shuffles, Deconcatenation Convolution, and Multi-Letter Matrix Actions

This module develops the combinatorics and linear-algebraic duality of finite words (`List α`),
their shuffle product, their prefix-suffix deconcatenation coproduct, and the multi-letter linear
action of matrices on word functionals:

1. **Word shuffles and deconcatenation splittings (`namespace List`)**: recursive definition of the
   word shuffle product `List.shuffleWords` and prefix-suffix splitting list `List.wordSplits`,
   length homogeneity, non-emptiness, permutation commutativity, right-append permutation
   recursion, concatenation recovery, and `Fin`-indexed splitting summation.
2. **Shuffle sums, deconcatenation convolution, Hopf compatibility, and antipode telescoping
   (`namespace List`)**: evaluation of word functionals along shuffles (`List.shufSum`) over
   commutative additive monoids, additivity and additive-homomorphism naturality, right-append and
   word-reversal laws, deconcatenation convolution (`List.wordConv`), the Hopf compatibility
   identity `List.shufSum_wordConv_eq` relating `List.shufSum` and `List.wordConv` via
   `List.shufConvDoubleSum`, and the signed antipode cancellation sum `List.rightAntipodeSum` with
   its telescoping closed form `List.rightAntipodeSum_append_singleton`.
3. **Multi-letter matrix action on word functionals (`namespace Matrix`)**: recursive multi-letter
   action `Matrix.mapWordFun` of a matrix `A : Matrix ι κ R` on word functionals `List κ → R`,
   identity and multiplication functoriality (`Matrix.mapWordFun_one`, `Matrix.mapWordFun_mul`),
   and shuffle intertwining (`Matrix.shufSum_mapWordFun`).
4. **Concrete non-vacuity witness**: explicit evaluation of `List.shuffleWords [0] [1]` on `Fin 2`
   and a nontrivial `ℤ`-valued word functional with nonzero shuffle sum.

## Main declarations

- `List.shuffleWords`, `List.length_mem_shuffleWords`, `List.shuffleWords_ne_nil`,
  `List.shuffleWords_perm_comm`, `List.shuffleWords_append_singleton_perm`.
- `List.wordSplits`, `List.append_eq_of_mem_wordSplits`, `List.sum_map_wordSplits`.
- `List.shufSum`, `List.shufSum_comm`, `List.map_shufSum`, `List.shufSum_smul`,
  `List.shufSum_append_singleton`, `List.shufSum_reverse`.
- `List.wordConv`, `List.shufConvDoubleSum`, `List.shufSum_wordConv_eq`.
- `List.rightAntipodeSum`, `List.rightAntipodeSum_append_singleton`.
- `Matrix.mapWordFun`, `Matrix.mapWordFun_one`, `Matrix.mapWordFun_mul`,
  `Matrix.shufSum_mapWordFun`.
- `List.shuffleWords_fin_two_zero_one`, `List.shufSum_fin_two_indicator_ne_zero`,
  `List.exists_shufSum_fin_two_int_ne_zero`.

## References

* Pierre J. Clavier, Dorian Perrot, *Generalisations of multiple zeta values to rooted forests*,
  arXiv:2202.00611 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace List

/-! ### Word Shuffle Product and Deconcatenation Splittings -/

section Combinatorics

variable {α : Type*}

/-- The shuffle product of two words `u, v : List α`, represented as the list of all interleaved
words counting multiplicity. -/
def shuffleWords : List α → List α → List (List α)
  | [], v => [v]
  | a :: u, [] => [a :: u]
  | a :: u, b :: v =>
      (shuffleWords u (b :: v)).map (a :: ·) ++
        (shuffleWords (a :: u) v).map (b :: ·)
termination_by u v => u.length + v.length

/-- Shuffling the empty word on the left returns the singleton list `[v]`. -/
@[simp, grind =]
lemma shuffleWords_nil_left (v : List α) :
    shuffleWords [] v = [v] := by
  simp [shuffleWords]

/-- Shuffling the empty word on the right returns the singleton list `[u]`. -/
@[simp, grind =]
lemma shuffleWords_nil_right (u : List α) :
    shuffleWords u [] = [u] := by
  rcases u with _ | ⟨a, u'⟩ <;> simp [shuffleWords]

/-- Recursive step for `shuffleWords` on two non-empty words `a :: u` and `b :: v`. -/
@[simp, grind =]
lemma shuffleWords_cons_cons (a b : α) (u v : List α) :
    shuffleWords (a :: u) (b :: v) =
      (shuffleWords u (b :: v)).map (a :: ·) ++
        (shuffleWords (a :: u) v).map (b :: ·) := by
  rw [shuffleWords]

/-- Length homogeneity of the shuffle product: every word `z` in `shuffleWords u v` has length
`u.length + v.length`. -/
theorem length_mem_shuffleWords {u v z : List α} (hz : z ∈ shuffleWords u v) :
    z.length = u.length + v.length := by
  induction u generalizing v z with
  | nil =>
    simp only [shuffleWords_nil_left, mem_singleton] at hz
    simp [hz]
  | cons a u ihu =>
    induction v generalizing z with
    | nil =>
      simp only [shuffleWords_nil_right, mem_singleton] at hz
      simp [hz]
    | cons b v ihv =>
      rw [shuffleWords_cons_cons, mem_append, mem_map, mem_map] at hz
      rcases hz with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
      · have hlen := ihu hw
        simp only [length_cons] at hlen ⊢
        omega
      · have hlen := ihv hw
        simp only [length_cons] at hlen ⊢
        omega

/-- The shuffle list `shuffleWords u v` of any two words `u` and `v` is non-empty. -/
theorem shuffleWords_ne_nil (u v : List α) : shuffleWords u v ≠ [] := by
  induction u generalizing v with
  | nil => simp
  | cons a u ih =>
    cases v with
    | nil => simp
    | cons b v => simp [ih (b :: v)]

/-- Commutativity up to list permutation of `shuffleWords`: `shuffleWords u v` is a permutation of
`shuffleWords v u`. -/
theorem shuffleWords_perm_comm (u v : List α) :
    (shuffleWords u v).Perm (shuffleWords v u) := by
  induction u generalizing v with
  | nil => simp
  | cons a u ihu =>
    induction v with
    | nil => simp
    | cons b v ihv =>
      rw [shuffleWords_cons_cons, shuffleWords_cons_cons]
      exact (((ihu (b :: v)).map (a :: ·)).append (ihv.map (b :: ·))).trans perm_append_comm

private lemma map_cons_append_singleton (x a : α) (L : List (List α)) :
    (L.map (· ++ [a])).map (x :: ·) = (L.map (x :: ·)).map (· ++ [a]) := by
  simp [List.map_map, Function.comp_def]

/-- Right-append permutation recursion for `shuffleWords`: `shuffleWords (u ++ [a]) (v ++ [b])` is
a permutation of `(shuffleWords u (v ++ [b])).map (· ++ [a])` concatenated with
`(shuffleWords (u ++ [a]) v).map (· ++ [b])`. -/
theorem shuffleWords_append_singleton_perm (u v : List α) (a b : α) :
    (shuffleWords (u ++ [a]) (v ++ [b])).Perm
      ((shuffleWords u (v ++ [b])).map (· ++ [a]) ++
        (shuffleWords (u ++ [a]) v).map (· ++ [b])) := by
  induction u generalizing v with
  | nil =>
    induction v with
    | nil =>
      simp only [nil_append, shuffleWords_cons_cons, shuffleWords_nil_left, shuffleWords_nil_right,
        map_cons, map_nil]
      exact perm_append_comm
    | cons y v ihv =>
      simp only [nil_append]
      rw [cons_append, shuffleWords_cons_cons, shuffleWords_nil_left, map_singleton,
        shuffleWords_cons_cons a y [] v, shuffleWords_nil_left, map_singleton, map_append]
      have ih_map := ihv.map (y :: ·)
      simp only [nil_append, shuffleWords_nil_left, map_append, map_singleton,
        map_cons_append_singleton] at ih_map
      refine (Perm.append_left _ ih_map).trans ?_
      simp only [cons_append]
      exact Perm.swap _ _ _
  | cons x u ihu =>
    induction v with
    | nil =>
      simp only [nil_append]
      rw [cons_append, shuffleWords_cons_cons, shuffleWords_nil_right, map_singleton,
        shuffleWords_cons_cons x b u [], shuffleWords_nil_right, map_singleton, map_append]
      have ih_map := (ihu []).map (x :: ·)
      simp only [nil_append, shuffleWords_nil_right, map_append, map_singleton,
        map_cons_append_singleton] at ih_map
      refine (Perm.append_right _ ih_map).trans ?_
      simp only [map_singleton, cons_append, append_assoc]
      exact Perm.append_left _ (Perm.swap _ _ _)
    | cons y v ihv =>
      simp only [cons_append]
      rw [shuffleWords_cons_cons]
      have ih₁ := (ihu (y :: v)).map (x :: ·)
      have ih₂ := ihv.map (y :: ·)
      simp only [cons_append, map_append, map_cons_append_singleton] at ih₁ ih₂
      refine (ih₁.append ih₂).trans ?_
      rw [shuffleWords_cons_cons x y u (v ++ [b]), shuffleWords_cons_cons x y (u ++ [a]) v,
        map_append, map_append]
      simp only [append_assoc]
      refine Perm.append_left _ ?_
      rw [← append_assoc, ← append_assoc]
      exact perm_append_comm.append_right _

/-- The list of all prefix-suffix splittings `(w.take i, w.drop i)` of a word `w : List α` for
`0 ≤ i ≤ w.length`, realizing the deconcatenation coproduct on words. -/
def wordSplits : List α → List (List α × List α)
  | [] => [([], [])]
  | a :: w => ([], a :: w) :: (wordSplits w).map (fun p ↦ (a :: p.1, p.2))

/-- Deconcatenation splitting list of the empty word. -/
@[simp, grind =]
lemma wordSplits_nil : wordSplits ([] : List α) = [([], [])] := rfl

/-- Recursive step for `wordSplits` on a non-empty word `a :: w`. -/
@[simp, grind =]
lemma wordSplits_cons (a : α) (w : List α) :
    wordSplits (a :: w) = ([], a :: w) :: (wordSplits w).map (fun p ↦ (a :: p.1, p.2)) := rfl

/-- Every prefix-suffix pair `(u, v)` in `wordSplits w` concatenates back to `w`. -/
theorem append_eq_of_mem_wordSplits {w u v : List α} (h : (u, v) ∈ wordSplits w) :
    u ++ v = w := by
  induction w generalizing u v with
  | nil =>
    simp only [wordSplits_nil, mem_singleton, Prod.mk.injEq] at h
    rw [h.1, h.2, nil_append]
  | cons a w ih =>
    simp only [wordSplits_cons, mem_cons, mem_map] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨⟨u', v'⟩, hmem, hpair⟩
    · rfl
    · injection hpair with hu hv
      subst hu hv
      simp [ih hmem]

/-- Summing a function over `wordSplits w` in a commutative additive monoid `M` agrees with summing
over `(w.take i.val, w.drop i.val)` for `i : Fin (w.length + 1)`. -/
theorem sum_map_wordSplits {M : Type*} [AddCommMonoid M] (w : List α)
    (f : List α × List α → M) :
    ((wordSplits w).map f).sum =
      ∑ i : Fin (w.length + 1), f (w.take i.val, w.drop i.val) := by
  induction w generalizing f with
  | nil => simp [wordSplits]
  | cons a w ih =>
    rw [wordSplits_cons, map_cons, sum_cons, map_map, ih]
    symm
    rw [Fin.sum_univ_succ]
    simp

end Combinatorics

/-! ### Shuffle Sums, Deconcatenation Convolution, Hopf Compatibility, and Antipode Telescoping -/

section AddCommMonoid

variable {α R : Type*} [AddCommMonoid R]

/-- The shuffle sum $\sum_{w \in u \mathbin{\sqcup} v} f(w)$ of a word functional `f : List α → R`
over `shuffleWords u v` with values in a commutative additive monoid `R`. -/
def shufSum (f : List α → R) (u v : List α) : R :=
  ((shuffleWords u v).map f).sum

/-- Explicit sum-over-`shuffleWords` formula for `shufSum f u v`. -/
lemma shufSum_def (f : List α → R) (u v : List α) :
    shufSum f u v = ((shuffleWords u v).map f).sum := rfl

/-- The shuffle sum of the identically zero word functional is zero. -/
@[simp]
lemma shufSum_zero (u v : List α) :
    shufSum (fun _ ↦ (0 : R)) u v = 0 := by
  simp [shufSum_def]

/-- Shuffle sum with the empty word on the left evaluates `f` at `v`. -/
@[simp, grind =]
lemma shufSum_nil_left (f : List α → R) (v : List α) :
    shufSum f [] v = f v := by
  simp [shufSum_def]

/-- Shuffle sum with the empty word on the right evaluates `f` at `u`. -/
@[simp, grind =]
lemma shufSum_nil_right (f : List α → R) (u : List α) :
    shufSum f u [] = f u := by
  simp [shufSum_def]

/-- Left-cons recursive step for `shufSum` on two non-empty words `a :: u` and `b :: v`. -/
@[grind =]
lemma shufSum_cons_cons (f : List α → R) (a b : α) (u v : List α) :
    shufSum f (a :: u) (b :: v) =
      shufSum (fun w ↦ f (a :: w)) u (b :: v) +
        shufSum (fun w ↦ f (b :: w)) (a :: u) v := by
  simp [shufSum_def, shuffleWords_cons_cons, List.map_map, Function.comp_def]

/-- Pointwise addition of word functionals distributes through `shufSum`. -/
lemma shufSum_add (f₁ f₂ : List α → R) (u v : List α) :
    shufSum (fun w ↦ f₁ w + f₂ w) u v = shufSum f₁ u v + shufSum f₂ u v := by
  rw [shufSum_def, sum_map_add]
  rfl

/-- Symmetry of `shufSum` in its two word arguments over any commutative additive monoid `R`. -/
theorem shufSum_comm (f : List α → R) (u v : List α) :
    shufSum f u v = shufSum f v u :=
  ((shuffleWords_perm_comm u v).map f).sum_eq

/-- Word shuffle summation commutes with finite sums of word functionals. -/
lemma shufSum_finset_sum {ι : Type*} (s : Finset ι) (g : ι → List α → R) (u v : List α) :
    shufSum (fun w ↦ ∑ x ∈ s, g x w) u v = ∑ x ∈ s, shufSum (g x) u v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [shufSum_add, ih]

/-- Additive monoid homomorphisms commute with `shufSum`. -/
theorem map_shufSum {R' : Type*} [AddCommMonoid R'] {F : Type*} [FunLike F R R']
    [AddMonoidHomClass F R R'] (φ : F) (f : List α → R) (u v : List α) :
    φ (shufSum f u v) = shufSum (fun w ↦ φ (f w)) u v := by
  simp [shufSum_def, map_list_sum, Function.comp_def]

/-- Right-append recursion for `shufSum`: shuffling `u ++ [a]` with `v ++ [b]` decomposes according
to whether the final letter is `a` or `b`. -/
theorem shufSum_append_singleton (f : List α → R) (u v : List α) (a b : α) :
    shufSum f (u ++ [a]) (v ++ [b]) =
      shufSum (fun w ↦ f (w ++ [a])) u (v ++ [b]) +
        shufSum (fun w ↦ f (w ++ [b])) (u ++ [a]) v := by
  simp only [shufSum_def]
  rw [((shuffleWords_append_singleton_perm u v a b).map f).sum_eq]
  simp [List.map_map, Function.comp_def]

/-- Word reversal commutes with `shufSum`: summing `f w.reverse` over `shuffleWords u v` equals
summing `f` over `shuffleWords u.reverse v.reverse`. -/
theorem shufSum_reverse (f : List α → R) (u v : List α) :
    shufSum (fun w ↦ f w.reverse) u v = shufSum f u.reverse v.reverse := by
  induction u using List.reverseRecOn generalizing v f with
  | nil => simp
  | append_singleton u a ihu =>
    induction v using List.reverseRecOn generalizing f with
    | nil => simp
    | append_singleton v b ihv =>
      rw [shufSum_append_singleton]
      simp only [reverse_append, reverse_singleton, singleton_append, shufSum_cons_cons]
      rw [ihu (fun z ↦ f (a :: z)) (v ++ [b]), ihv (fun z ↦ f (b :: z))]
      simp [reverse_append]

end AddCommMonoid

/-- Scalar multiplication distributes over `shufSum` for functionals valued in any additive
commutative monoid `M` with a distributive `R`-action (in particular any left `R`-module). -/
theorem shufSum_smul {α R M : Type*} [AddCommMonoid M] [DistribSMul R M] (c : R)
    (f : List α → M) (u v : List α) :
    shufSum (fun w ↦ c • f w) u v = c • shufSum f u v :=
  (map_shufSum (DistribSMul.toAddMonoidHom M c) f u v).symm

section Semiring

variable {α R : Type*} [Semiring R]

/-- Left multiplication by a constant scalar commutes with `shufSum` over a semiring `R`. -/
lemma shufSum_const_mul (c : R) (f : List α → R) (u v : List α) :
    shufSum (fun w ↦ c * f w) u v = c * shufSum f u v := by
  rw [shufSum_def, shufSum_def]
  induction shuffleWords u v with
  | nil => simp
  | cons _ _ ih => simp [ih, mul_add]

/-- The deconcatenation convolution
`(wordConv f g) w = ∑_{(w₁, w₂) ∈ wordSplits w} f w₁ * g w₂` of two word functionals
`f g : List α → R` over a semiring `R`. -/
def wordConv (f g : List α → R) (w : List α) : R :=
  ((wordSplits w).map (fun p ↦ f p.1 * g p.2)).sum

/-- Explicit sum-over-`wordSplits` formula for `wordConv f g w`. -/
lemma wordConv_def (f g : List α → R) (w : List α) :
    wordConv f g w = ((wordSplits w).map (fun p ↦ f p.1 * g p.2)).sum := rfl

/-- Deconcatenation convolution at the empty word equals `f [] * g []`. -/
@[simp]
lemma wordConv_nil (f g : List α → R) :
    wordConv f g [] = f [] * g [] := by
  simp [wordConv_def]

/-- Recursive step for `wordConv` on a non-empty word `a :: w`. -/
@[simp, grind =]
lemma wordConv_cons (f g : List α → R) (a : α) (w : List α) :
    wordConv f g (a :: w) = f [] * g (a :: w) + wordConv (fun u ↦ f (a :: u)) g w := by
  simp [wordConv_def, List.map_map, Function.comp_def]

/-- The double deconcatenation-shuffle sum
`∑_{(u₁, u₂) ∈ wordSplits u} ∑_{(v₁, v₂) ∈ wordSplits v} shufSum f u₁ v₁ * shufSum g u₂ v₂`
appearing on the right-hand side of the shuffle-deconcatenation Hopf compatibility law. -/
def shufConvDoubleSum (f g : List α → R) (u v : List α) : R :=
  ((wordSplits u).map (fun pu ↦
    ((wordSplits v).map (fun pv ↦ shufSum f pu.1 pv.1 * shufSum g pu.2 pv.2)).sum)).sum

/-- Explicit double-splitting sum formula for `shufConvDoubleSum f g u v`. -/
lemma shufConvDoubleSum_def (f g : List α → R) (u v : List α) :
    shufConvDoubleSum f g u v =
      ((wordSplits u).map (fun pu ↦
        ((wordSplits v).map (fun pv ↦ shufSum f pu.1 pv.1 * shufSum g pu.2 pv.2)).sum)).sum := rfl

/-- At `u = []`, `shufConvDoubleSum f g [] v` reduces to `wordConv f g v`. -/
@[simp]
lemma shufConvDoubleSum_nil_left (f g : List α → R) (v : List α) :
    shufConvDoubleSum f g [] v = wordConv f g v := by
  simp [shufConvDoubleSum_def, wordConv_def]

/-- At `v = []`, `shufConvDoubleSum f g u []` reduces to `wordConv f g u`. -/
@[simp]
lemma shufConvDoubleSum_nil_right (f g : List α → R) (u : List α) :
    shufConvDoubleSum f g u [] = wordConv f g u := by
  simp [shufConvDoubleSum_def, wordConv_def]

end Semiring

section CommSemiring

variable {α R : Type*} [CommSemiring R]

/-- Hopf compatibility between the shuffle product and the deconcatenation coproduct over a
commutative semiring `R`: the shuffle sum of `wordConv f g` over `u` and `v` equals the double
deconcatenation-shuffle sum `shufConvDoubleSum f g u v`. -/
theorem shufSum_wordConv_eq (f g : List α → R) (u v : List α) :
    shufSum (wordConv f g) u v = shufConvDoubleSum f g u v := by
  induction u generalizing v f with
  | nil => simp
  | cons a u ihu =>
    induction v generalizing f with
    | nil => simp
    | cons b v ihv =>
      rw [shufSum_cons_cons]
      simp only [wordConv_cons, shufSum_add, shufSum_const_mul]
      rw [ihu (fun x ↦ f (a :: x)) (b :: v), ihv (fun x ↦ f (b :: x))]
      have h_comb : f [] * shufSum (fun w ↦ g (a :: w)) u (b :: v) +
          f [] * shufSum (fun w ↦ g (b :: w)) (a :: u) v =
          f [] * shufSum g (a :: u) (b :: v) := by
        rw [← mul_add, ← shufSum_cons_cons]
      simp only [shufConvDoubleSum_def, wordSplits_cons, map_cons, sum_cons, map_map,
        Function.comp_def, shufSum_nil_left, shufSum_nil_right]
      have h_split : ∀ pu : List α × List α,
          ((wordSplits v).map (fun pv ↦
            shufSum f (a :: pu.1) (b :: pv.1) * shufSum g pu.2 pv.2)).sum =
          ((wordSplits v).map (fun pv ↦
            shufSum (fun x ↦ f (a :: x)) pu.1 (b :: pv.1) * shufSum g pu.2 pv.2)).sum +
          ((wordSplits v).map (fun pv ↦
            shufSum (fun x ↦ f (b :: x)) (a :: pu.1) pv.1 * shufSum g pu.2 pv.2)).sum := by
        intro pu
        rw [← sum_map_add]
        refine congrArg List.sum (List.map_congr_left fun pv _ ↦ ?_)
        rw [shufSum_cons_cons, add_mul]
      simp only [h_split, sum_map_add]
      rw [← h_comb]
      ring

end CommSemiring

section Ring

variable {α R : Type*} [Ring R]

/-- Alternating prefix-shuffle sum
`∑_{(w₁, w₂) ∈ wordSplits w} (-1) ^ w₂.length * shufSum f (u ++ w₁) w₂.reverse` governing right
antipode cancellation in the shuffle Hopf algebra over a ring `R`. -/
def rightAntipodeSum (f : List α → R) (u w : List α) : R :=
  ((wordSplits w).map (fun p ↦ (-1 : R) ^ p.2.length * shufSum f (u ++ p.1) p.2.reverse)).sum

/-- Explicit sum-over-`wordSplits` formula for `rightAntipodeSum f u w`. -/
lemma rightAntipodeSum_def (f : List α → R) (u w : List α) :
    rightAntipodeSum f u w =
      ((wordSplits w).map
        (fun p ↦ (-1 : R) ^ p.2.length * shufSum f (u ++ p.1) p.2.reverse)).sum := rfl

/-- Evaluating `rightAntipodeSum f u` on the empty word returns `f u`. -/
@[simp, grind =]
lemma rightAntipodeSum_nil (f : List α → R) (u : List α) :
    rightAntipodeSum f u [] = f u := by
  simp [rightAntipodeSum_def]

/-- Left-cons recursion for `rightAntipodeSum` on a non-empty word `x :: w`. -/
@[grind =]
lemma rightAntipodeSum_cons (f : List α → R) (u : List α) (x : α) (w : List α) :
    rightAntipodeSum f u (x :: w) =
      (-1 : R) ^ (x :: w).length * shufSum f u (w.reverse ++ [x]) +
        rightAntipodeSum f (u ++ [x]) w := by
  simp [rightAntipodeSum_def, List.map_map, Function.comp_def]

/-- Telescoping closed form for `rightAntipodeSum` on a right-appended prefix `u ++ [a]`:
`rightAntipodeSum f (u ++ [a]) w = (-1) ^ w.length * shufSum (fun z ↦ f (z ++ [a])) u w.reverse`. -/
theorem rightAntipodeSum_append_singleton (f : List α → R) (u : List α) (a : α) (w : List α) :
    rightAntipodeSum f (u ++ [a]) w =
      (-1 : R) ^ w.length * shufSum (fun z ↦ f (z ++ [a])) u w.reverse := by
  induction w generalizing u a with
  | nil => simp [rightAntipodeSum_nil]
  | cons x w ih =>
    rw [rightAntipodeSum_cons, ih (u ++ [a]) x, shufSum_append_singleton]
    simp only [length_cons, reverse_cons, pow_succ, mul_neg, mul_one, neg_mul, mul_add,
      add_assoc, neg_add_cancel, add_zero]

end Ring

end List

namespace Matrix

/-! ### Multi-Letter Matrix Action on Word Functionals -/

section Semiring

variable {ι κ R : Type*} [Fintype κ] [Semiring R]

/-- Multi-letter linear action of a matrix `A : Matrix ι κ R` on a word functional `g : List κ → R`
over a semiring `R`, mapping a word `[i₁, …, iₚ]` to
`∑_{m₁, …, mₚ : κ} A i₁ m₁ * ⋯ * A iₚ mₚ * g [m₁, …, mₚ]`. -/
def mapWordFun (A : Matrix ι κ R) (g : List κ → R) : List ι → R
  | [] => g []
  | i :: w => ∑ m : κ, A i m * mapWordFun A (fun α ↦ g (m :: α)) w

/-- Evaluating `A.mapWordFun g` on the empty word returns `g []`. -/
@[simp, grind =]
lemma mapWordFun_nil (A : Matrix ι κ R) (g : List κ → R) :
    A.mapWordFun g [] = g [] := rfl

/-- Recursive step of `A.mapWordFun g` on a non-empty word `i :: w`. -/
@[simp, grind =]
lemma mapWordFun_cons (A : Matrix ι κ R) (g : List κ → R) (i : ι) (w : List ι) :
    A.mapWordFun g (i :: w) = ∑ m : κ, A i m * A.mapWordFun (fun α ↦ g (m :: α)) w := rfl

/-- `A.mapWordFun g w` depends on `g` only through words of length `w.length`. -/
lemma mapWordFun_congr_length (A : Matrix ι κ R) {g₁ g₂ : List κ → R} (w : List ι)
    (hg : ∀ α : List κ, α.length = w.length → g₁ α = g₂ α) :
    A.mapWordFun g₁ w = A.mapWordFun g₂ w := by
  induction w generalizing g₁ g₂ with
  | nil => exact hg [] rfl
  | cons i w ih =>
    exact Finset.sum_congr rfl fun m _ ↦ congrArg (A i m * ·)
      (ih fun α hα ↦ hg (m :: α) (by simp [hα]))

/-- `A.mapWordFun` maps the identically zero word functional to zero. -/
@[simp, grind =]
lemma mapWordFun_zero (A : Matrix ι κ R) (w : List ι) :
    A.mapWordFun (fun _ ↦ (0 : R)) w = 0 := by
  induction w with
  | nil => rfl
  | cons _ w ih => simp [ih]

/-- Additivity of `A.mapWordFun` in the word functional. -/
lemma mapWordFun_add (A : Matrix ι κ R) (g₁ g₂ : List κ → R) (w : List ι) :
    A.mapWordFun (fun α ↦ g₁ α + g₂ α) w = A.mapWordFun g₁ w + A.mapWordFun g₂ w := by
  induction w generalizing g₁ g₂ with
  | nil => rfl
  | cons i w ih =>
    simp only [mapWordFun_cons, ← Finset.sum_add_distrib, ← mul_add]
    exact Finset.sum_congr rfl fun m _ ↦ congrArg (A i m * ·)
      (ih (fun α ↦ g₁ (m :: α)) (fun α ↦ g₂ (m :: α)))

/-- `A.mapWordFun` commutes with finite sums of word functionals. -/
lemma mapWordFun_finset_sum {σ : Type*} (A : Matrix ι κ R) (s : Finset σ)
    (g : σ → List κ → R) (w : List ι) :
    A.mapWordFun (fun α ↦ ∑ x ∈ s, g x α) w = ∑ x ∈ s, A.mapWordFun (g x) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [mapWordFun_add, ih]

end Semiring

section Identity

/-- The identity matrix acts as the identity on word functionals via `Matrix.mapWordFun`. -/
@[simp, grind =]
theorem mapWordFun_one {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (g : List ι → R) (w : List ι) :
    mapWordFun (1 : Matrix ι ι R) g w = g w := by
  induction w generalizing g with
  | nil => rfl
  | cons i w ih => simp [Matrix.one_apply, ih]

end Identity

section CommSemiring

variable {ι κ R : Type*} [Fintype κ] [CommSemiring R]

/-- Scalar homogeneity of `A.mapWordFun` over a commutative semiring `R`. -/
lemma mapWordFun_const_mul (A : Matrix ι κ R) (c : R) (g : List κ → R) (w : List ι) :
    A.mapWordFun (fun α ↦ c * g α) w = c * A.mapWordFun g w := by
  induction w generalizing g with
  | nil => rfl
  | cons i w ih =>
    simp only [mapWordFun_cons, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [ih (fun α ↦ g (m :: α)), mul_left_comm]

end CommSemiring

section Mul

/-- Functoriality of `Matrix.mapWordFun` under matrix multiplication over a commutative semiring
`R`: `(A * B).mapWordFun g w = A.mapWordFun (B.mapWordFun g) w`. -/
theorem mapWordFun_mul {ι ν κ R : Type*} [Fintype ν] [Fintype κ] [CommSemiring R]
    (A : Matrix ι ν R) (B : Matrix ν κ R) (g : List κ → R) (w : List ι) :
    mapWordFun (A * B) g w = mapWordFun A (mapWordFun B g) w := by
  induction w generalizing g with
  | nil => rfl
  | cons i w ih =>
    simp only [mapWordFun_cons, Matrix.mul_apply]
    calc
      ∑ m : κ, (∑ j : ν, A i j * B j m) * (A * B).mapWordFun (fun α ↦ g (m :: α)) w
        = ∑ m : κ, (∑ j : ν, A i j * B j m) *
            A.mapWordFun (B.mapWordFun (fun α ↦ g (m :: α))) w := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [ih (fun α ↦ g (m :: α))]
      _ = ∑ j : ν, A i j * ∑ m : κ, B j m *
            A.mapWordFun (B.mapWordFun (fun α ↦ g (m :: α))) w := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
      _ = ∑ j : ν, A i j * A.mapWordFun
            (fun β ↦ ∑ m : κ, B j m * B.mapWordFun (fun α ↦ g (m :: α)) β) w := by
          refine Finset.sum_congr rfl fun j _ ↦ congrArg (A i j * ·) ?_
          rw [mapWordFun_finset_sum]
          exact Finset.sum_congr rfl fun m _ ↦
            (mapWordFun_const_mul A (B j m) (B.mapWordFun (fun α ↦ g (m :: α))) w).symm
      _ = ∑ j : ν, A i j * A.mapWordFun (fun β ↦ B.mapWordFun g (j :: β)) w := rfl

end Mul

section Intertwining

variable {ι κ R : Type*} [Fintype κ] [CommSemiring R]

/-- The multi-letter matrix action `A.mapWordFun` intertwines word shuffle sums on `List ι` with
iterated matrix-weighted word shuffle sums on `List κ` over a commutative semiring `R`. -/
theorem shufSum_mapWordFun (A : Matrix ι κ R) (g : List κ → R) (u v : List ι) :
    List.shufSum (A.mapWordFun g) u v =
      A.mapWordFun (fun α ↦ A.mapWordFun (fun β ↦ List.shufSum g α β) v) u := by
  induction u generalizing v g with
  | nil => simp only [List.shufSum_nil_left, mapWordFun_nil]
  | cons a u ihu =>
    induction v generalizing g with
    | nil => simp only [List.shufSum_nil_right, mapWordFun_nil]
    | cons b v ihv =>
      rw [List.shufSum_cons_cons]
      simp only [mapWordFun_cons]
      rw [List.shufSum_finset_sum, List.shufSum_finset_sum]
      have h1 : ∑ m : κ, List.shufSum (fun z ↦ A a m * A.mapWordFun (fun α ↦ g (m :: α)) z)
          u (b :: v) = ∑ m : κ, A a m * A.mapWordFun (fun α ↦ ∑ r : κ, A b r *
            A.mapWordFun (fun β ↦ List.shufSum (fun γ ↦ g (m :: γ)) α (r :: β)) v) u :=
        Finset.sum_congr rfl fun m _ ↦ by
          rw [List.shufSum_const_mul, ihu (fun α ↦ g (m :: α)) (b :: v)]
          rfl
      have h2 : ∑ r : κ, List.shufSum (fun z ↦ A b r * A.mapWordFun (fun α ↦ g (r :: α)) z)
          (a :: u) v = ∑ m : κ, A a m * A.mapWordFun (fun α ↦ ∑ r : κ, A b r *
            A.mapWordFun (fun β ↦ List.shufSum (fun γ ↦ g (r :: γ)) (m :: α) β) v) u := by
        calc
          ∑ r : κ, List.shufSum (fun z ↦ A b r * A.mapWordFun (fun α ↦ g (r :: α)) z) (a :: u) v
            = ∑ r : κ, A b r * ∑ m : κ, A a m * A.mapWordFun
                (fun α ↦ A.mapWordFun
                  (fun β ↦ List.shufSum (fun γ ↦ g (r :: γ)) (m :: α) β) v) u :=
              Finset.sum_congr rfl fun r _ ↦ by
                rw [List.shufSum_const_mul, ihv (fun α ↦ g (r :: α))]
                rfl
          _ = ∑ m : κ, A a m * ∑ r : κ, A b r * A.mapWordFun
                (fun α ↦ A.mapWordFun
                  (fun β ↦ List.shufSum (fun γ ↦ g (r :: γ)) (m :: α) β) v) u := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
          _ = ∑ m : κ, A a m * A.mapWordFun (fun α ↦ ∑ r : κ, A b r *
                A.mapWordFun (fun β ↦ List.shufSum (fun γ ↦ g (r :: γ)) (m :: α) β) v) u :=
              Finset.sum_congr rfl fun m _ ↦ congrArg (A a m * ·) <|
                (Finset.sum_congr rfl fun r _ ↦
                  (mapWordFun_const_mul A (A b r) _ u).symm).trans
                  (mapWordFun_finset_sum A _ _ u).symm
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← mul_add, ← mapWordFun_add]
      refine congrArg (A a m * ·) (mapWordFun_congr_length A u fun α _ ↦ ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← mul_add, ← mapWordFun_add]
      refine congrArg (A b r * ·) (mapWordFun_congr_length A v fun β _ ↦ ?_)
      exact (List.shufSum_cons_cons g m r α β).symm

end Intertwining

end Matrix

namespace List

/-! ### Concrete Nontrivial Witness on `Fin 2` over `ℤ` -/

/-- Concrete shuffle evaluation on `Fin 2`: shuffling `[0]` with `[1]` yields the two interleaved
length-`2` words `[0, 1]` and `[1, 0]`. -/
theorem shuffleWords_fin_two_zero_one :
    List.shuffleWords ([0] : List (Fin 2)) [1] = [[0, 1], [1, 0]] := by
  simp

/-- The indicator word functional `fun w : List (Fin 2) ↦ if w = [0, 1] then (1 : ℤ) else 0` has
shuffle sum `1 ≠ 0` on `[0]` and `[1]`. -/
theorem shufSum_fin_two_indicator_ne_zero :
    List.shufSum (fun w : List (Fin 2) ↦ if w = [0, 1] then (1 : ℤ) else 0) [0] [1] ≠ 0 := by
  rw [shufSum_def, shuffleWords_fin_two_zero_one]
  decide

/-- Concrete non-vacuity witness on `Fin 2` over `ℤ`: `List.shuffleWords [0] [1] = [[0, 1], [1, 0]]`
and there exists a word functional `f : List (Fin 2) → ℤ` with `List.shufSum f [0] [1] ≠ 0`. -/
theorem exists_shufSum_fin_two_int_ne_zero :
    List.shuffleWords ([0] : List (Fin 2)) [1] = [[0, 1], [1, 0]] ∧
      ∃ f : List (Fin 2) → ℤ, List.shufSum f [0] [1] ≠ 0 :=
  ⟨shuffleWords_fin_two_zero_one, _, shufSum_fin_two_indicator_ne_zero⟩

end List
