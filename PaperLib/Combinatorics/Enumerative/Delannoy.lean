module

public import Mathlib.Algebra.Polynomial.Monic

/-!
# Delannoy Numbers, Lattice Paths, and Delannoy Polynomials

This module develops the basic enumerative and polynomial theory of Delannoy numbers:

1. **Delannoy numbers**: For `a b : ℕ`, `PaperLib.Nat.delannoyNumber a b` is defined by the
   closed-form sum `∑ k ∈ Finset.range (min a b + 1), 2 ^ k * a.choose k * b.choose k`. We prove
   boundary values, symmetry, positivity, small evaluations, and the Pascal-type recurrence
   `delannoyNumber (a + 1) (b + 1) = delannoyNumber (a + 1) b + delannoyNumber a (b + 1) +
   delannoyNumber a b`.
2. **Delannoy lattice paths**: Using the three-element step alphabet
   `PaperLib.Combinatorics.DelannoyStep` (East, North, North-East), we define the finite set
   `PaperLib.Combinatorics.delannoyPaths a b` of lattice paths from `(0, 0)` to `(b, a)` taking
   East, North, and North-East steps, establish its membership characterization and
   step-decomposition recurrence, and prove that its cardinality equals
   `PaperLib.Nat.delannoyNumber a b`.
3. **Delannoy polynomials**: Over any commutative semiring `R`, we define the `n`-th Delannoy
   polynomial `PaperLib.Polynomial.delannoyPoly R n := ∑ i ∈ Finset.range (n + 1),
   C (PaperLib.Nat.delannoyNumber (n - i) i : R) * X ^ i`, compute its coefficients and
   small-degree values (`n = 0, 1, 2`), prove the three-term recurrence
   `delannoyPoly R (n + 2) = (X + 1) * delannoyPoly R (n + 1) + X * delannoyPoly R n`, and
   establish monicity, degree `n` over nontrivial rings, and functoriality under ring
   homomorphisms.

## Main definitions

- `PaperLib.Nat.delannoyNumber`: the Delannoy number `D(a, b)` defined via binomial sums.
- `PaperLib.Combinatorics.DelannoyStep`: the three-step alphabet (East, North, North-East).
- `PaperLib.Combinatorics.delannoyPaths`: finite set of Delannoy lattice paths from `(0, 0)` to
  `(b, a)`.
- `PaperLib.Polynomial.delannoyPoly`: the `n`-th Delannoy polynomial over a commutative semiring.

## Main results

- `PaperLib.Nat.delannoyNumber_def`, `PaperLib.Nat.delannoyNumber_zero_left`,
  `PaperLib.Nat.delannoyNumber_zero_right`, `PaperLib.Nat.delannoyNumber_comm`,
  `PaperLib.Nat.delannoyNumber_one_right`, `PaperLib.Nat.delannoyNumber_one_left`,
  `PaperLib.Nat.delannoyNumber_pos`, `PaperLib.Nat.delannoyNumber_succ_succ`,
  `PaperLib.Nat.delannoyNumber_one_two`, `PaperLib.Nat.delannoyNumber_two_two`: Delannoy numbers
  and their fundamental algebraic identities.
- `PaperLib.Combinatorics.mem_delannoyPaths`, `PaperLib.Combinatorics.delannoyPaths_zero_left`,
  `PaperLib.Combinatorics.delannoyPaths_zero_right`,
  `PaperLib.Combinatorics.card_delannoyPaths_zero_left`,
  `PaperLib.Combinatorics.card_delannoyPaths_zero_right`,
  `PaperLib.Combinatorics.card_delannoyPaths_succ_succ`,
  `PaperLib.Combinatorics.card_delannoyPaths_eq_delannoyNumber`: lattice path interpretation of
  Delannoy numbers.
- `PaperLib.Polynomial.delannoyPoly_def`, `PaperLib.Polynomial.coeff_delannoyPoly`,
  `PaperLib.Polynomial.delannoyPoly_zero`, `PaperLib.Polynomial.delannoyPoly_one`,
  `PaperLib.Polynomial.delannoyPoly_two`, `PaperLib.Polynomial.delannoyPoly_add_two`,
  `PaperLib.Polynomial.delannoyPoly_eq_of_two_le`, `PaperLib.Polynomial.natDegree_delannoyPoly`,
  `PaperLib.Polynomial.monic_delannoyPoly`, `PaperLib.Polynomial.map_delannoyPoly`: Delannoy
  polynomials and their structural properties.

## References

- C. Banderier and S. Schwer, *Why Delannoy numbers?*, Journal of Statistical Planning and Inference
  (2005), DOI `10.1016/j.jspi.2005.02.004`.
- R. P. Stanley and S. Fomin, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press
  (1999), DOI `10.1017/cbo9780511609589`.
- P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press (2009),
  DOI `10.1017/cbo9780511801655`.
* Jishe Feng, *Matrices about the lattice paths*, arXiv:1609.06976 (2016) (source licensed under
  CC BY 4.0).
-/

public section

namespace PaperLib.Nat

/-- The Delannoy number `D(a, b)`, given by the closed-form sum
`∑ k ∈ Finset.range (min a b + 1), 2 ^ k * a.choose k * b.choose k`. It counts lattice paths
from `(0, 0)` to `(b, a)` using East, North, and North-East steps. -/
@[expose]
def delannoyNumber (a b : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (min a b + 1), 2 ^ k * a.choose k * b.choose k

/-- Definitional unfolding lemma for `PaperLib.Nat.delannoyNumber`. -/
theorem delannoyNumber_def (a b : ℕ) :
    delannoyNumber a b = ∑ k ∈ Finset.range (min a b + 1), 2 ^ k * a.choose k * b.choose k :=
  rfl

@[simp, grind =]
theorem delannoyNumber_zero_left (b : ℕ) : delannoyNumber 0 b = 1 := by
  simp [delannoyNumber_def]

@[simp, grind =]
theorem delannoyNumber_zero_right (a : ℕ) : delannoyNumber a 0 = 1 := by
  simp [delannoyNumber_def]

/-- Delannoy numbers are symmetric in their two arguments: `D(a, b) = D(b, a)`. -/
theorem delannoyNumber_comm (a b : ℕ) : delannoyNumber a b = delannoyNumber b a := by
  rw [delannoyNumber_def, delannoyNumber_def, min_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

@[simp, grind =]
theorem delannoyNumber_one_right (a : ℕ) : delannoyNumber a 1 = 2 * a + 1 := by
  cases a with
  | zero => simp
  | succ a =>
    have hmin : min (a + 1) 1 = 1 := min_eq_right (_root_.Nat.succ_le_succ (_root_.Nat.zero_le a))
    rw [delannoyNumber_def, hmin, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, _root_.Nat.choose_zero_right, mul_one, pow_one,
      _root_.Nat.choose_one_right]
    ring

@[simp, grind =]
theorem delannoyNumber_one_left (b : ℕ) : delannoyNumber 1 b = 2 * b + 1 := by
  rw [delannoyNumber_comm, delannoyNumber_one_right]

/-- Every Delannoy number is strictly positive. -/
theorem delannoyNumber_pos (a b : ℕ) : 0 < delannoyNumber a b := by
  rw [delannoyNumber_def, Finset.sum_range_succ']
  simp

private lemma delannoyNumber_eq_sum_of_le {a b N : ℕ} (h : min a b ≤ N) :
    delannoyNumber a b = ∑ k ∈ Finset.range (N + 1), 2 ^ k * a.choose k * b.choose k := by
  rw [delannoyNumber_def]
  refine Finset.sum_subset (Finset.range_mono (_root_.Nat.succ_le_succ h)) ?_
  intro k hk hnot
  simp only [Finset.mem_range, not_lt] at hk hnot
  by_cases hka : a < k
  · simp [_root_.Nat.choose_eq_zero_of_lt hka]
  · have hkb : b < k := by omega
    simp [_root_.Nat.choose_eq_zero_of_lt hkb]

/-- Pascal-type recurrence for Delannoy numbers:
`D(a + 1, b + 1) = D(a + 1, b) + D(a, b + 1) + D(a, b)`. -/
theorem delannoyNumber_succ_succ (a b : ℕ) :
    delannoyNumber (a + 1) (b + 1) =
      delannoyNumber (a + 1) b + delannoyNumber a (b + 1) + delannoyNumber a b := by
  let M : ℕ := min a b + 1
  have h1 : delannoyNumber (a + 1) (b + 1) =
      1 + ∑ k ∈ Finset.range M, 2 ^ (k + 1) * (a + 1).choose (k + 1) * (b + 1).choose (k + 1) := by
    rw [delannoyNumber_eq_sum_of_le (N := M) (by omega), Finset.sum_range_succ']
    simp [add_comm]
  have h2 : delannoyNumber (a + 1) b =
      1 + ∑ k ∈ Finset.range M, 2 ^ (k + 1) * (a + 1).choose (k + 1) * b.choose (k + 1) := by
    rw [delannoyNumber_eq_sum_of_le (N := M) (by omega), Finset.sum_range_succ']
    simp [add_comm]
  have h3 : delannoyNumber a (b + 1) =
      1 + ∑ k ∈ Finset.range M, 2 ^ (k + 1) * a.choose (k + 1) * (b + 1).choose (k + 1) := by
    rw [delannoyNumber_eq_sum_of_le (N := M) (by omega), Finset.sum_range_succ']
    simp [add_comm]
  have h4 : delannoyNumber a b =
      1 + ∑ k ∈ Finset.range M, 2 ^ (k + 1) * a.choose (k + 1) * b.choose (k + 1) := by
    rw [delannoyNumber_eq_sum_of_le (N := M) (by omega), Finset.sum_range_succ']
    simp [add_comm]
  have h5 : delannoyNumber a b = ∑ k ∈ Finset.range M, 2 ^ k * a.choose k * b.choose k :=
    delannoyNumber_def a b
  have hterm : ∀ k : ℕ,
      2 ^ (k + 1) * (a + 1).choose (k + 1) * (b + 1).choose (k + 1) +
        2 ^ (k + 1) * a.choose (k + 1) * b.choose (k + 1) =
      2 ^ (k + 1) * (a + 1).choose (k + 1) * b.choose (k + 1) +
        2 ^ (k + 1) * a.choose (k + 1) * (b + 1).choose (k + 1) +
        2 * (2 ^ k * a.choose k * b.choose k) := by
    intro k
    rw [_root_.Nat.choose_succ_succ a k, _root_.Nat.choose_succ_succ b k, pow_succ]
    ring
  have hsum :
      (∑ k ∈ Finset.range M, 2 ^ (k + 1) * (a + 1).choose (k + 1) * (b + 1).choose (k + 1)) +
        (∑ k ∈ Finset.range M, 2 ^ (k + 1) * a.choose (k + 1) * b.choose (k + 1)) =
      (∑ k ∈ Finset.range M, 2 ^ (k + 1) * (a + 1).choose (k + 1) * b.choose (k + 1)) +
        (∑ k ∈ Finset.range M, 2 ^ (k + 1) * a.choose (k + 1) * (b + 1).choose (k + 1)) +
        2 * ∑ k ∈ Finset.range M, 2 ^ k * a.choose k * b.choose k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ hterm k
  omega

/-- Concrete evaluation witness: `D(1, 2) = 5`. -/
theorem delannoyNumber_one_two : delannoyNumber 1 2 = 5 := by
  simp

/-- Concrete evaluation witness: `D(2, 2) = 13`. -/
theorem delannoyNumber_two_two : delannoyNumber 2 2 = 13 := by
  rw [delannoyNumber_succ_succ, delannoyNumber_one_two, delannoyNumber_comm 2 1,
    delannoyNumber_one_two, delannoyNumber_one_right]

end PaperLib.Nat

namespace PaperLib.Combinatorics

/-- The three allowed step directions of a Delannoy lattice path: East `(1, 0)`, North `(0, 1)`,
and North-East `(1, 1)`. -/
inductive DelannoyStep
  /-- Step East by `(1, 0)`. -/
  | east
  /-- Step North by `(0, 1)`. -/
  | north
  /-- Step North-East by `(1, 1)`. -/
  | northEast
  deriving DecidableEq, Repr

/-- `Fintype` instance for `DelannoyStep` with its three constructors. -/
instance instFintypeDelannoyStep : Fintype DelannoyStep where
  elems := {.east, .north, .northEast}
  complete := fun s ↦ by cases s <;> simp

private lemma length_eq_count_delannoyStep (p : List DelannoyStep) :
    p.length = p.count .east + p.count .north + p.count .northEast := by
  induction p with
  | nil => simp
  | cons s t ih =>
    cases s <;>
      simp only [List.length_cons, List.count_cons, beq_iff_eq, ↓reduceIte, reduceCtorEq, ih] <;>
      omega

/-- The finite set of Delannoy lattice paths from `(0, 0)` to `(b, a)`, represented as lists of
steps with total vertical displacement `#north + #northEast = a` and total horizontal displacement
`#east + #northEast = b`. -/
@[expose]
def delannoyPaths (a b : ℕ) : Finset (List DelannoyStep) :=
  ((Finset.range (a + b + 1)).biUnion fun l ↦
    (Finset.univ : Finset (Fin l → DelannoyStep)).image List.ofFn).filter fun p ↦
      p.count .north + p.count .northEast = a ∧ p.count .east + p.count .northEast = b

/-- Membership characterization for `PaperLib.Combinatorics.delannoyPaths`. -/
@[simp, grind =]
theorem mem_delannoyPaths {a b : ℕ} {p : List DelannoyStep} :
    p ∈ delannoyPaths a b ↔
      p.count .north + p.count .northEast = a ∧ p.count .east + p.count .northEast = b := by
  unfold delannoyPaths
  rw [Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨hN, hE⟩
  rw [Finset.mem_biUnion]
  refine ⟨p.length, Finset.mem_range.mpr ?_, Finset.mem_image.mpr ?_⟩
  · have hlen := length_eq_count_delannoyStep p
    omega
  · exact ⟨fun i ↦ p[i], Finset.mem_univ _, List.ofFn_getElem⟩

/-- The unique Delannoy path of height `0` and width `b` consists of `b` East steps. -/
theorem delannoyPaths_zero_left (b : ℕ) : delannoyPaths 0 b = {List.replicate b .east} := by
  ext p
  rw [mem_delannoyPaths, Finset.mem_singleton]
  constructor
  · rintro ⟨hN, hE⟩
    rw [List.eq_replicate_iff]
    refine ⟨by have := length_eq_count_delannoyStep p; omega, fun s hs ↦ ?_⟩
    have hpos : 0 < p.count s := List.count_pos_iff.mpr hs
    cases s with
    | east => rfl
    | north | northEast => omega
  · rintro rfl
    simp [List.count_replicate]

/-- The unique Delannoy path of height `a` and width `0` consists of `a` North steps. -/
theorem delannoyPaths_zero_right (a : ℕ) : delannoyPaths a 0 = {List.replicate a .north} := by
  ext p
  rw [mem_delannoyPaths, Finset.mem_singleton]
  constructor
  · rintro ⟨hN, hE⟩
    rw [List.eq_replicate_iff]
    refine ⟨by have := length_eq_count_delannoyStep p; omega, fun s hs ↦ ?_⟩
    have hpos : 0 < p.count s := List.count_pos_iff.mpr hs
    cases s with
    | north => rfl
    | east | northEast => omega
  · rintro rfl
    simp [List.count_replicate]

/-- There is a unique Delannoy path of height `0` and width `b`. -/
@[simp, grind =]
theorem card_delannoyPaths_zero_left (b : ℕ) : (delannoyPaths 0 b).card = 1 := by
  rw [delannoyPaths_zero_left, Finset.card_singleton]

/-- There is a unique Delannoy path of height `a` and width `0`. -/
@[simp, grind =]
theorem card_delannoyPaths_zero_right (a : ℕ) : (delannoyPaths a 0).card = 1 := by
  rw [delannoyPaths_zero_right, Finset.card_singleton]

/-- Partitioning Delannoy paths from `(0, 0)` to `(b + 1, a + 1)` by their first step yields the
Pascal-type cardinality recurrence. -/
theorem card_delannoyPaths_succ_succ (a b : ℕ) :
    (delannoyPaths (a + 1) (b + 1)).card =
      (delannoyPaths (a + 1) b).card + (delannoyPaths a (b + 1)).card +
        (delannoyPaths a b).card := by
  let sE : Finset (List DelannoyStep) := (delannoyPaths (a + 1) b).image (DelannoyStep.east :: ·)
  let sN : Finset (List DelannoyStep) := (delannoyPaths a (b + 1)).image (DelannoyStep.north :: ·)
  let sNE : Finset (List DelannoyStep) := (delannoyPaths a b).image (DelannoyStep.northEast :: ·)
  have hunion : delannoyPaths (a + 1) (b + 1) = (sE ∪ sN) ∪ sNE := by
    ext p
    simp only [sE, sN, sNE, Finset.mem_union, Finset.mem_image, mem_delannoyPaths]
    cases p with
    | nil => simp
    | cons s t =>
      cases s with
      | east =>
        simp only [List.count_cons, beq_iff_eq, ↓reduceIte, reduceCtorEq, List.cons.injEq,
          true_and, false_and, and_false, exists_eq_right, exists_false, or_false]
        omega
      | north =>
        simp only [List.count_cons, beq_iff_eq, ↓reduceIte, reduceCtorEq, List.cons.injEq,
          true_and, false_and, and_false, exists_eq_right, exists_false, false_or, or_false]
        omega
      | northEast =>
        simp only [List.count_cons, beq_iff_eq, ↓reduceIte, reduceCtorEq, List.cons.injEq,
          true_and, false_and, and_false, exists_eq_right, exists_false, or_self, false_or]
        omega
  have hdEN : Disjoint sE sN := by
    rw [Finset.disjoint_left]
    intro p hpE hpN
    rcases Finset.mem_image.mp hpE with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hpN with ⟨_, _, h⟩
    cases h
  have hdENE : Disjoint (sE ∪ sN) sNE := by
    rw [Finset.disjoint_left]
    intro p hp hpNE
    rcases Finset.mem_image.mp hpNE with ⟨_, _, rfl⟩
    rcases Finset.mem_union.mp hp with hpE | hpN
    · rcases Finset.mem_image.mp hpE with ⟨_, _, h⟩
      cases h
    · rcases Finset.mem_image.mp hpN with ⟨_, _, h⟩
      cases h
  have hinj : ∀ s : DelannoyStep, Function.Injective (fun t : List DelannoyStep ↦ s :: t) :=
    fun _ _ _ h ↦ List.cons.inj h |>.2
  rw [hunion, Finset.card_union_of_disjoint hdENE, Finset.card_union_of_disjoint hdEN,
    Finset.card_image_of_injective _ (hinj .east),
    Finset.card_image_of_injective _ (hinj .north),
    Finset.card_image_of_injective _ (hinj .northEast)]

/-- The number of Delannoy lattice paths from `(0, 0)` to `(b, a)` equals
`PaperLib.Nat.delannoyNumber a b`. -/
theorem card_delannoyPaths_eq_delannoyNumber (a b : ℕ) :
    (delannoyPaths a b).card = PaperLib.Nat.delannoyNumber a b := by
  induction a generalizing b with
  | zero => simp
  | succ a iha =>
    induction b with
    | zero => simp
    | succ b ihb =>
      rw [card_delannoyPaths_succ_succ, PaperLib.Nat.delannoyNumber_succ_succ, ihb, iha (b + 1),
        iha b]

end PaperLib.Combinatorics

namespace PaperLib.Polynomial

open _root_.Polynomial

/-- The `n`-th Delannoy polynomial over a commutative semiring `R`, defined by
`dₙ(X) = ∑ i ∈ Finset.range (n + 1), C (PaperLib.Nat.delannoyNumber (n - i) i : R) * X ^ i`. -/
@[expose]
noncomputable def delannoyPoly (R : Type*) [CommSemiring R] (n : ℕ) : R[X] :=
  ∑ i ∈ Finset.range (n + 1), C (PaperLib.Nat.delannoyNumber (n - i) i : R) * X ^ i

/-- Definitional unfolding lemma for `PaperLib.Polynomial.delannoyPoly`. -/
theorem delannoyPoly_def (R : Type*) [CommSemiring R] (n : ℕ) :
    delannoyPoly R n =
      ∑ i ∈ Finset.range (n + 1), C (PaperLib.Nat.delannoyNumber (n - i) i : R) * X ^ i :=
  rfl

/-- Explicit formula for the `i`-th coefficient of `PaperLib.Polynomial.delannoyPoly R n`. -/
@[simp, grind =]
theorem coeff_delannoyPoly (R : Type*) [CommSemiring R] (n i : ℕ) :
    (delannoyPoly R n).coeff i =
      if i ≤ n then (PaperLib.Nat.delannoyNumber (n - i) i : R) else 0 := by
  rw [delannoyPoly_def, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

/-- The `0`-th Delannoy polynomial is `1`. -/
@[simp]
theorem delannoyPoly_zero (R : Type*) [CommSemiring R] : delannoyPoly R 0 = 1 := by
  simp [delannoyPoly_def]

/-- The `1`-st Delannoy polynomial is `X + 1`. -/
@[simp]
theorem delannoyPoly_one (R : Type*) [CommSemiring R] : delannoyPoly R 1 = X + 1 := by
  rw [delannoyPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp [add_comm]

/-- The `2`-nd Delannoy polynomial is `X ^ 2 + 3 * X + 1`. -/
theorem delannoyPoly_two (R : Type*) [CommSemiring R] :
    delannoyPoly R 2 = X ^ 2 + 3 * X + 1 := by
  rw [delannoyPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, PaperLib.Nat.delannoyNumber_zero_right, Nat.cast_one, map_one, pow_zero,
    mul_one, Nat.reduceSub, PaperLib.Nat.delannoyNumber_one_right, Nat.reduceAdd,
    Nat.cast_ofNat, map_ofNat, pow_one, Nat.sub_self, PaperLib.Nat.delannoyNumber_zero_left,
    one_mul]
  ring

/-- Three-term linear recurrence for Delannoy polynomials:
`d_{n + 2}(X) = (X + 1) * d_{n + 1}(X) + X * d_n(X)`. -/
theorem delannoyPoly_add_two (R : Type*) [CommSemiring R] (n : ℕ) :
    delannoyPoly R (n + 2) = (X + 1) * delannoyPoly R (n + 1) + X * delannoyPoly R n := by
  ext i
  have hmul : (X + 1) * delannoyPoly R (n + 1) =
      X * delannoyPoly R (n + 1) + delannoyPoly R (n + 1) := by
    ring
  rw [hmul, coeff_add, coeff_add]
  cases i with
  | zero =>
    simp
  | succ j =>
    simp only [coeff_X_mul, coeff_delannoyPoly]
    by_cases hj : j ≤ n
    · have h1 : j + 1 ≤ n + 2 := by omega
      have h2 : j ≤ n + 1 := by omega
      have h3 : j + 1 ≤ n + 1 := by omega
      have hs1 : n + 2 - (j + 1) = (n - j) + 1 := by omega
      have hs2 : n + 1 - j = (n - j) + 1 := by omega
      have hs3 : n + 1 - (j + 1) = n - j := by omega
      simp only [h1, h2, h3, hj, ↓reduceIte, hs1, hs2, hs3,
        PaperLib.Nat.delannoyNumber_succ_succ, Nat.cast_add]
    · by_cases hj1 : j = n + 1
      · subst hj1
        simp
      · have h1 : ¬ j + 1 ≤ n + 2 := by omega
        have h2 : ¬ j ≤ n + 1 := by omega
        have h3 : ¬ j + 1 ≤ n + 1 := by omega
        simp [h1, h2, h3, hj]

/-- Index-shifted form of the Delannoy polynomial recurrence for `2 ≤ n`:
`d_n(X) = (X + 1) * d_{n - 1}(X) + X * d_{n - 2}(X)`. -/
theorem delannoyPoly_eq_of_two_le (R : Type*) [CommSemiring R] {n : ℕ} (hn : 2 ≤ n) :
    delannoyPoly R n = (X + 1) * delannoyPoly R (n - 1) + X * delannoyPoly R (n - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using delannoyPoly_add_two R m

private lemma natDegree_delannoyPoly_le (R : Type*) [CommSemiring R] (n : ℕ) :
    (delannoyPoly R n).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  rw [coeff_delannoyPoly, ite_eq_right (not_le.mpr hk)]

/-- Over a nontrivial commutative semiring `R`, the `n`-th Delannoy polynomial has degree `n`. -/
@[simp]
theorem natDegree_delannoyPoly (R : Type*) [CommSemiring R] [Nontrivial R] (n : ℕ) :
    (delannoyPoly R n).natDegree = n := by
  refine le_antisymm (natDegree_delannoyPoly_le R n) (le_natDegree_of_ne_zero ?_)
  simp

/-- The `n`-th Delannoy polynomial is monic over every commutative semiring `R`. -/
theorem monic_delannoyPoly (R : Type*) [CommSemiring R] (n : ℕ) :
    (delannoyPoly R n).Monic := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · rw [Monic, leadingCoeff, natDegree_delannoyPoly]
    simp

/-- Delannoy polynomials commute with ring homomorphisms `f : R →+* S`. -/
@[simp]
theorem map_delannoyPoly {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (n : ℕ) :
    (delannoyPoly R n).map f = delannoyPoly S n := by
  simp [delannoyPoly_def, _root_.Polynomial.map_sum, _root_.Polynomial.map_mul,
    _root_.Polynomial.map_pow, _root_.Polynomial.map_X]

end PaperLib.Polynomial

end
