module

public import PaperLib.Combinatorics.SignedPermutation.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Data.Fintype.BigOperators

/-!
# Type-$B$ Coxeter Descents and Eulerian Numbers for Signed Permutations

This module defines type-$B$ Coxeter descents for signed permutations `SignedPerm n` (elements of
the hyperoctahedral group $B_n \cong C_2 \wr S_n$), the global sign-flip involution `negAll`
complementing the descent set, and the type-$B$ Eulerian numbers $E^B_{n, k}$ (OEIS A060187),
together with their boundary values, row sum $2^n n!$, and palindromic symmetry.

## Main declarations

- `SignedPerm.valZero`: extended signed value sequence $v_0(\pi) = 0$ and
  $v_{j+1}(\pi) = \pi(j) \in \{\pm 1, \dots, \pm n\}$ for $j \in \mathrm{Fin}\, n$.
- `SignedPerm.IsTypeBDescent`, `SignedPerm.typeBDescentSet`, `SignedPerm.typeBDes`: Coxeter
  type-$B$ descent predicate, descent set in `Fin n`, and descent count
  $\mathrm{des}_B(\pi) \in \{0, \dots, n\}$.
- `SignedPerm.negAll`, `SignedPerm.typeBDescentSet_negAll`, `SignedPerm.typeBDes_negAll`: global
  coordinate sign-flip involution complementing the type-$B$ descent set and sending
  $\mathrm{des}_B(\pi)$ to $n - \mathrm{des}_B(\pi)$.
- `SignedPerm.eulerianB`: the type-$B$ Eulerian number $E^B_{n, k}$, defined as the cardinality
  of `{a : SignedPerm n | a.typeBDes = k}`.
- `SignedPerm.eulerianB_zero_zero`, `SignedPerm.eulerianB_zero_succ`,
  `SignedPerm.eulerianB_eq_zero_of_lt`, `SignedPerm.sum_eulerianB`, `SignedPerm.eulerianB_symm`:
  base row $n = 0$, vanishing for $k > n$, row sum $2^n n!$, palindromic symmetry
  $E^B_{n, n - k} = E^B_{n, k}$, and small explicit examples on `SignedPerm 2`.

## References

* Eli Bagno, David Garber, *Type-B analogue of Bell numbers using Rota's Umbral calculus
  approach*, arXiv:2406.16393 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace SignedPerm

section TypeBDes

variable {n : ℕ}

/-- Extended signed value sequence of `a : SignedPerm n` indexed by `Fin (n + 1)`: index `0`
maps to `0`, and index `j.succ` maps to `a.signedVal j ∈ {±1, ..., ±n}`. -/
def valZero (a : SignedPerm n) (i : Fin (n + 1)) : ℤ :=
  Fin.cases 0 (fun j ↦ a.signedVal j) i

lemma valZero_def (a : SignedPerm n) (i : Fin (n + 1)) :
    a.valZero i = Fin.cases 0 (fun j ↦ a.signedVal j) i := by rfl

@[simp, grind =] lemma valZero_zero (a : SignedPerm n) : a.valZero 0 = 0 := by rfl

@[simp, grind =] lemma valZero_succ (a : SignedPerm n) (j : Fin n) :
    a.valZero j.succ = a.signedVal j := by rfl

/-- Position `i : Fin n` is a type-$B$ Coxeter descent of `a : SignedPerm n` if
`a.valZero i.succ < a.valZero i.castSucc`. At `i = 0`, this holds iff `a.signedVal 0 < 0`. -/
def IsTypeBDescent (a : SignedPerm n) (i : Fin n) : Prop :=
  a.valZero i.succ < a.valZero i.castSucc

lemma isTypeBDescent_def (a : SignedPerm n) (i : Fin n) :
    a.IsTypeBDescent i = (a.valZero i.succ < a.valZero i.castSucc) := by rfl

@[simp, grind =] lemma isTypeBDescent_iff (a : SignedPerm n) (i : Fin n) :
    a.IsTypeBDescent i ↔ a.valZero i.succ < a.valZero i.castSucc := by rfl

/-- Decidability of the type-$B$ Coxeter descent predicate `IsTypeBDescent`. -/
instance instDecidableIsTypeBDescent (a : SignedPerm n) (i : Fin n) :
    Decidable (a.IsTypeBDescent i) :=
  decidable_of_iff (a.valZero i.succ < a.valZero i.castSucc) (isTypeBDescent_iff a i).symm

/-- Position `0` is a type-$B$ descent of `a : SignedPerm (n + 1)` iff coordinate `0` carries a
negative sign. -/
theorem isTypeBDescent_zero_iff (a : SignedPerm (n + 1)) :
    a.IsTypeBDescent 0 ↔ a.IsNegative 0 := by
  rw [isTypeBDescent_iff, Fin.castSucc_zero, valZero_zero, valZero_succ,
    isNegative_iff_signedVal_lt_zero]

/-- Position `j.succ` is a type-$B$ descent of `a : SignedPerm (n + 1)` iff
`a.signedVal j.succ < a.signedVal j.castSucc`. -/
theorem isTypeBDescent_succ_iff (a : SignedPerm (n + 1)) (j : Fin n) :
    a.IsTypeBDescent j.succ ↔ a.signedVal j.succ < a.signedVal j.castSucc := by
  rw [isTypeBDescent_iff, Fin.castSucc_succ, valZero_succ, valZero_succ]

/-- The finite set of type-$B$ descent positions of `a : SignedPerm n` in `Fin n`. -/
def typeBDescentSet (a : SignedPerm n) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ a.IsTypeBDescent i)

lemma typeBDescentSet_def (a : SignedPerm n) :
    a.typeBDescentSet = Finset.univ.filter (fun i ↦ a.IsTypeBDescent i) := by rfl

@[simp, grind =] lemma mem_typeBDescentSet_iff (a : SignedPerm n) (i : Fin n) :
    i ∈ a.typeBDescentSet ↔ a.IsTypeBDescent i := by
  simp [typeBDescentSet_def]

/-- The identity signed permutation has empty type-$B$ descent set. -/
@[simp, grind =] theorem typeBDescentSet_one (n : ℕ) :
    (1 : SignedPerm n).typeBDescentSet = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro i hi
  rw [mem_typeBDescentSet_iff] at hi
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    revert hi
    refine Fin.cases ?_ ?_ i
    · rw [isTypeBDescent_zero_iff]
      exact not_isNegative_one (m + 1) 0
    · intro j
      rw [isTypeBDescent_succ_iff, signedVal_one, signedVal_one]
      have hj : j.castSucc.val < j.succ.val := by simp
      omega

/-- The number of type-$B$ Coxeter descents $\mathrm{des}_B(a)$ of `a : SignedPerm n`. -/
def typeBDes (a : SignedPerm n) : ℕ :=
  #a.typeBDescentSet

lemma typeBDes_def (a : SignedPerm n) : a.typeBDes = #a.typeBDescentSet := by rfl

/-- Every signed permutation on `n` elements has at most `n` type-$B$ descents. -/
theorem typeBDes_le (a : SignedPerm n) : a.typeBDes ≤ n := by
  rw [typeBDes_def]
  exact (Finset.card_le_univ a.typeBDescentSet).trans_eq (Fintype.card_fin n)

/-- The identity signed permutation has zero type-$B$ descents. -/
@[simp, grind =] theorem typeBDes_one (n : ℕ) : (1 : SignedPerm n).typeBDes = 0 := by
  rw [typeBDes_def, typeBDescentSet_one, Finset.card_empty]

/-- Global sign-flip involution on `SignedPerm n`: preserves `perm` and negates every sign bit. -/
def negAll (a : SignedPerm n) : SignedPerm n :=
  ⟨a.perm, fun k ↦ !(a.sign k)⟩

lemma negAll_def (a : SignedPerm n) : a.negAll = ⟨a.perm, fun k ↦ !(a.sign k)⟩ := by rfl

@[simp, grind =] lemma negAll_perm (a : SignedPerm n) : a.negAll.perm = a.perm := by rfl

@[simp, grind =] lemma negAll_sign (a : SignedPerm n) (k : Fin n) :
    a.negAll.sign k = !(a.sign k) := by rfl

/-- Global sign flip `negAll` is self-inverse. -/
@[simp, grind =] theorem negAll_negAll (a : SignedPerm n) : a.negAll.negAll = a := by
  ext k <;> simp

/-- `negAll` is an involution on `SignedPerm n`. -/
theorem negAll_involutive (n : ℕ) : Function.Involutive (negAll (n := n)) :=
  negAll_negAll

/-- `negAll` negates every signed entry `signedVal k`. -/
@[simp, grind =] theorem signedVal_negAll (a : SignedPerm n) (k : Fin n) :
    a.negAll.signedVal k = -a.signedVal k := by
  rw [signedVal_def, signedVal_def, negAll_perm, negAll_sign]
  cases a.sign k <;> simp

/-- `negAll` negates every entry of the extended sequence `valZero`. -/
@[simp, grind =] theorem valZero_negAll (a : SignedPerm n) (i : Fin (n + 1)) :
    a.negAll.valZero i = -a.valZero i := by
  refine Fin.cases ?_ ?_ i
  · simp
  · intro j; simp

/-- All adjacent entries of `a.valZero` are distinct. -/
theorem valZero_succ_ne_castSucc (a : SignedPerm n) (i : Fin n) :
    a.valZero i.succ ≠ a.valZero i.castSucc := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    refine Fin.cases ?_ ?_ i
    · rw [valZero_succ, Fin.castSucc_zero, valZero_zero]
      exact a.signedVal_ne_zero 0
    · intro j h
      rw [Fin.castSucc_succ, valZero_succ, valZero_succ] at h
      have habs : (a.signedVal j.succ).natAbs = (a.signedVal j.castSucc).natAbs :=
        congrArg Int.natAbs h
      simp only [natAbs_signedVal, Nat.add_right_cancel_iff] at habs
      have hperm : j.succ = j.castSucc := a.perm.injective (Fin.ext habs)
      have hval := congrArg Fin.val hperm
      simp at hval

/-- Global sign flip complements type-$B$ descents: `i` is a descent of `a.negAll` iff `i` is not
a descent of `a`. -/
theorem isTypeBDescent_negAll_iff (a : SignedPerm n) (i : Fin n) :
    a.negAll.IsTypeBDescent i ↔ ¬ a.IsTypeBDescent i := by
  rw [isTypeBDescent_iff, isTypeBDescent_iff, valZero_negAll, valZero_negAll, neg_lt_neg_iff]
  have hne := a.valZero_succ_ne_castSucc i
  omega

/-- Global sign flip complements the type-$B$ descent set in `Fin n`. -/
theorem typeBDescentSet_negAll (a : SignedPerm n) :
    a.negAll.typeBDescentSet = a.typeBDescentSetᶜ := by
  ext i
  rw [mem_typeBDescentSet_iff, Finset.mem_compl, mem_typeBDescentSet_iff,
    isTypeBDescent_negAll_iff]

/-- Global sign flip sends `typeBDes a` to `n - typeBDes a`. -/
theorem typeBDes_negAll (a : SignedPerm n) : a.negAll.typeBDes = n - a.typeBDes := by
  rw [typeBDes_def, typeBDescentSet_negAll, Finset.card_compl, Fintype.card_fin, ← typeBDes_def]

/-- The globally negated identity permutation `(1 : SignedPerm n).negAll` achieves the maximum
descent count `n`. -/
@[simp, grind =] theorem typeBDes_negAll_one (n : ℕ) :
    (1 : SignedPerm n).negAll.typeBDes = n := by
  rw [typeBDes_negAll, typeBDes_one, Nat.sub_zero]

end TypeBDes

section EulerianBasic

/-- The type-$B$ Eulerian number $E^B_{n, k}$, defined as the number of signed permutations in
the hyperoctahedral group `SignedPerm n` with exactly `k` type-$B$ Coxeter descents
(OEIS A060187). -/
def eulerianB (n k : ℕ) : ℕ :=
  #{a : SignedPerm n | a.typeBDes = k}

lemma eulerianB_def (n k : ℕ) :
    eulerianB n k = #{a : SignedPerm n | a.typeBDes = k} := by rfl

/-- Base evaluation $E^B_{0, 0} = 1$. -/
@[grind =] theorem eulerianB_zero_zero : eulerianB 0 0 = 1 := by
  rw [eulerianB_def]
  have h : (Finset.univ.filter (fun a : SignedPerm 0 ↦ a.typeBDes = 0)) = Finset.univ := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Nat.le_zero.mp a.typeBDes_le
  rw [h, Finset.card_univ, card_eq]
  rfl

/-- The type-$B$ Eulerian number $E^B_{n, k}$ vanishes whenever $n < k$. -/
theorem eulerianB_eq_zero_of_lt {n k : ℕ} (h : n < k) : eulerianB n k = 0 := by
  rw [eulerianB_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
  have hle := a.typeBDes_le
  omega

/-- Base vanishing $E^B_{0, k + 1} = 0$. -/
@[simp, grind =] theorem eulerianB_zero_succ (k : ℕ) : eulerianB 0 (k + 1) = 0 :=
  eulerianB_eq_zero_of_lt (Nat.zero_lt_succ k)

/-- Row sum of type-$B$ Eulerian numbers: $\sum_{k=0}^{n} E^B_{n, k} = 2^n n!$. -/
theorem sum_eulerianB (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), eulerianB n k = 2 ^ n * n.factorial := by
  have hmaps :
      ∀ a ∈ (Finset.univ : Finset (SignedPerm n)), a.typeBDes ∈ Finset.range (n + 1) :=
    fun a _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le a.typeBDes_le)
  have h := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.card_univ, card_eq] at h
  exact h.symm

/-- Palindromic symmetry of type-$B$ Eulerian numbers: $E^B_{n, n - k} = E^B_{n, k}$ for
$k \le n$. -/
theorem eulerianB_symm {n k : ℕ} (hk : k ≤ n) : eulerianB n (n - k) = eulerianB n k := by
  rw [eulerianB_def, eulerianB_def]
  refine Finset.card_bij (fun a _ ↦ a.negAll) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rw [typeBDes_negAll, ha]
    omega
  · intro a₁ _ a₂ _ h
    have := congrArg negAll h
    simpa only [negAll_negAll] using this
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨b.negAll, ?_, negAll_negAll b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [typeBDes_negAll, hb]

/-- There exists a signed permutation in `SignedPerm 2` with a type-$B$ descent. -/
theorem exists_isTypeBDescent_finTwo :
    ∃ (a : SignedPerm 2) (i : Fin 2), a.IsTypeBDescent i :=
  ⟨(1 : SignedPerm 2).negAll, 0, by rw [isTypeBDescent_zero_iff, isNegative_iff]; simp⟩

/-- There exists a signed permutation in `SignedPerm 2` and a position that is not a type-$B$
descent. -/
theorem exists_not_isTypeBDescent_finTwo :
    ∃ (a : SignedPerm 2) (i : Fin 2), ¬ a.IsTypeBDescent i :=
  ⟨1, 0, by rw [isTypeBDescent_zero_iff]; exact not_isNegative_one 2 0⟩

/-- Flipping the sign at coordinate `0` of `(1 : SignedPerm 2)` gives the signed sequence
`(-1, +2)`, which has exactly `1` type-$B$ descent. -/
theorem typeBDes_finTwo_flipZero :
    (⟨1, fun k ↦ k == 0⟩ : SignedPerm 2).typeBDes = 1 := by
  let a : SignedPerm 2 := ⟨1, fun k ↦ k == 0⟩
  have hset : a.typeBDescentSet = {0} := by
    ext i
    rw [mem_typeBDescentSet_iff, Finset.mem_singleton]
    refine Fin.cases ?_ ?_ i
    · rw [isTypeBDescent_zero_iff, isNegative_iff]
      simp [a]
    · intro j
      fin_cases j
      rw [isTypeBDescent_succ_iff, signedVal_def, signedVal_def]
      simp [a]
  change a.typeBDes = 1
  rw [typeBDes_def, hset, Finset.card_singleton]

/-- In `SignedPerm 2`, the all-negative identity `(-1, -2)` has `2` type-$B$ descents and
the identity `(1 : SignedPerm 2)` has `0` type-$B$ descents. -/
theorem typeBDes_finTwo_allNeg :
    (⟨1, fun _ ↦ true⟩ : SignedPerm 2).typeBDes = 2 ∧ (1 : SignedPerm 2).typeBDes = 0 := by
  refine ⟨?_, typeBDes_one 2⟩
  have heq : (⟨1, fun _ ↦ true⟩ : SignedPerm 2) = (1 : SignedPerm 2).negAll := by
    ext k <;> simp
  rw [heq, typeBDes_negAll_one]

end EulerianBasic

end SignedPerm
