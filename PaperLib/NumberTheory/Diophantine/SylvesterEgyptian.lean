module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Sylvester–Znám Egyptian Fraction Equation

This module develops the arithmetic theory of the **Sylvester–Znám Egyptian fraction equation**
$$\sum_{i = 1}^{n} \frac{1}{y_i} + \frac{1}{\prod_{i = 1}^{n} y_i} = 1$$
for tuples $y : \mathrm{Fin}\, n \to \mathbb{N}$. To avoid totalized-division artifacts (such as
$y = (1, 0)$ satisfying $1/1 + 1/0 + 1/(1 \cdot 0) = 1$ via `/ 0 = 0`), the canonical predicate
`Nat.IsSylvesterEgyptian` is defined in pure natural-number arithmetic:
$(\forall i,\, 0 < y_i) \wedge \prod_i y_i = \sum_i \prod_{j \ne i} y_j + 1$.

## Main declarations

- `Nat.IsSylvesterEgyptian`, `Nat.isSylvesterEgyptian_def`: canonical integer-equation predicate.
- `Nat.isSylvesterEgyptian_iff_prod_eq`, `Nat.isSylvesterEgyptian_iff_int`,
  `Nat.isSylvesterEgyptian_iff_field`, `Nat.isSylvesterEgyptian_iff_rat`,
  `Nat.isSylvesterEgyptian_comp_equiv`, `Nat.isSylvesterEgyptian_fin_zero`,
  `Nat.isSylvesterEgyptian_fin_one_iff`: equivalences across $\mathbb{N}$, $\mathbb{Z}$,
  characteristic-zero fields, $\mathbb{Q}$, reindexing invariance, and small-$n$ cases.
- `Nat.IsSylvesterEgyptian.pos`, `Nat.IsSylvesterEgyptian.eq`, `Nat.IsSylvesterEgyptian.two_le`,
  `Nat.IsSylvesterEgyptian.dvd_prod_erase_add_one`, `Nat.IsSylvesterEgyptian.pairwise_coprime`,
  `Nat.IsSylvesterEgyptian.injective`, `Nat.IsSylvesterEgyptian.exists_strictMono_perm`,
  `Nat.IsSylvesterEgyptian.exists_even_of_odd`: core arithmetic invariants.
- `Nat.IsSylvesterEgyptian.snoc_prod_add_one`, `Nat.le_snoc_prod_add_one`,
  `Nat.exists_isSylvesterEgyptian`: Sylvester extension $y \mapsto \mathrm{snoc}(y, 1 + \prod y)$
  and unrestricted existence for every $n \in \mathbb{N}$.
- `Nat.isSylvesterEgyptian_of_stepwise`: stepwise prefix-product and remainder certificate.
- `Nat.not_isSylvesterEgyptian_of_three_le`: Brenton–Hill impossibility for $1 \le n \le 7$ with
  $y_i \ge 3$ via a sound, kernel-checked branch-and-bound procedure (pure `decide`).
- `Nat.sylvesterWitness13`, `Nat.sylvesterWitness13_def`, `Nat.three_le_sylvesterWitness13`,
  `Nat.strictMono_sylvesterWitness13`, `Nat.isSylvesterEgyptian_sylvesterWitness13`,
  `Nat.exists_isSylvesterEgyptian_three_le`: explicit $13$-term strictly increasing witness
  ($115$-digit maximum entry) with $y_i \ge 3$, and existence for all $n \ge 13$.
- `Nat.isSylvesterEgyptian_singleton_two`, `Nat.isSylvesterEgyptian_two_three_seven`,
  `Nat.not_isSylvesterEgyptian_three_four_five`,
  `Nat.not_isSylvesterEgyptian_one_zero_and_rat_eq`: positive, sharpness, negative, and
  totalized-division guard witnesses.

## References

* Melvyn B. Nathanson, *Underapproximation by Egyptian fractions*, arXiv:2202.00191 (2022)
  (source licensed under CC BY 4.0).
-/

public section

namespace Nat

open Finset

/-! ### Definition and equivalent formulations -/

/-- A tuple `y : Fin n → ℕ` solves the **Sylvester–Znám Egyptian fraction equation** if every
entry is positive and $\prod_i y_i = \sum_i \prod_{j \ne i} y_j + 1$, equivalently
$\sum_i 1/y_i + 1/\prod_i y_i = 1$ in any characteristic-zero field. -/
def IsSylvesterEgyptian {n : ℕ} (y : Fin n → ℕ) : Prop :=
  (∀ i, 0 < y i) ∧ ∏ i, y i = (∑ i, ∏ j ∈ univ.erase i, y j) + 1

/-- Definitional unfolding lemma for `Nat.IsSylvesterEgyptian`. -/
theorem isSylvesterEgyptian_def {n : ℕ} {y : Fin n → ℕ} :
    IsSylvesterEgyptian y ↔
      (∀ i, 0 < y i) ∧ ∏ i, y i = (∑ i, ∏ j ∈ univ.erase i, y j) + 1 :=
  (Iff.rfl)

/-- Every coordinate of a Sylvester–Znám solution is strictly positive. -/
theorem IsSylvesterEgyptian.pos {n : ℕ} {y : Fin n → ℕ} (h : IsSylvesterEgyptian y)
    (i : Fin n) : 0 < y i :=
  h.1 i

/-- The defining integer product-sum identity of a Sylvester–Znám solution. -/
theorem IsSylvesterEgyptian.eq {n : ℕ} {y : Fin n → ℕ} (h : IsSylvesterEgyptian y) :
    ∏ i, y i = (∑ i, ∏ j ∈ univ.erase i, y j) + 1 :=
  h.2

/-- Strict positivity of every entry follows automatically from the natural-number product-sum
identity $\prod_i y_i = \sum_i \prod_{j \ne i} y_j + 1$. -/
theorem isSylvesterEgyptian_iff_prod_eq {n : ℕ} {y : Fin n → ℕ} :
    IsSylvesterEgyptian y ↔ ∏ i, y i = (∑ i, ∏ j ∈ univ.erase i, y j) + 1 := by
  refine ⟨fun h ↦ h.eq, fun h ↦ ⟨fun i ↦ ?_, h⟩⟩
  by_contra h0
  have hprod0 : ∏ j, y j = 0 := prod_eq_zero (mem_univ i) (Nat.eq_zero_of_not_pos h0)
  omega

/-- The empty tuple vacuously solves the Sylvester–Znám equation ($1 = 0 + 1$). -/
@[simp]
theorem isSylvesterEgyptian_fin_zero (y : Fin 0 → ℕ) : IsSylvesterEgyptian y := by
  simp [isSylvesterEgyptian_iff_prod_eq]

/-- A $1$-tuple solves the Sylvester–Znám equation if and only if its sole entry is $2$. -/
@[simp]
theorem isSylvesterEgyptian_fin_one_iff (y : Fin 1 → ℕ) :
    IsSylvesterEgyptian y ↔ y 0 = 2 := by
  simp [isSylvesterEgyptian_iff_prod_eq]

/-- Equivalence with the integer difference equation
$\prod_i y_i - \sum_i \prod_{j \ne i} y_j = 1$ in $\mathbb{Z}$. -/
theorem isSylvesterEgyptian_iff_int {n : ℕ} {y : Fin n → ℕ} :
    IsSylvesterEgyptian y ↔
      (∏ i, (y i : ℤ)) - ∑ i, ∏ j ∈ univ.erase i, (y j : ℤ) = 1 := by
  rw [isSylvesterEgyptian_iff_prod_eq]
  have h1 : (∏ i, (y i : ℤ)) = ((∏ i, y i : ℕ) : ℤ) := by push_cast; rfl
  have h2 : (∑ i, ∏ j ∈ univ.erase i, (y j : ℤ)) =
      ((∑ i, ∏ j ∈ univ.erase i, y j : ℕ) : ℤ) := by push_cast; rfl
  rw [h1, h2]
  omega

/-- Equivalence with the Egyptian fraction equation
$\sum_i 1/y_i + 1/\prod_i y_i = 1$ in any field `K` of characteristic zero,
explicitly guarded by coordinate positivity to exclude totalized division by zero. -/
theorem isSylvesterEgyptian_iff_field (K : Type*) [Field K] [CharZero K]
    {n : ℕ} {y : Fin n → ℕ} :
    IsSylvesterEgyptian y ↔
      (∀ i, 0 < y i) ∧ ∑ i, (1 : K) / (y i : K) + 1 / (∏ i, (y i : K)) = 1 := by
  rw [isSylvesterEgyptian_def]
  refine and_congr_right fun hpos ↦ ?_
  have hy_ne : ∀ i : Fin n, (y i : K) ≠ 0 := fun i ↦ Nat.cast_ne_zero.mpr (hpos i).ne'
  have hP_ne : (∏ i, (y i : K)) ≠ 0 := prod_ne_zero_iff.mpr fun i _ ↦ hy_ne i
  have hmul :
      (∑ i, (1 : K) / (y i : K) + 1 / (∏ i, (y i : K))) * (∏ i, (y i : K)) =
        (∑ i, ∏ j ∈ univ.erase i, (y j : K)) + 1 := by
    rw [add_mul, sum_mul, one_div_mul_cancel hP_ne]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← mul_prod_erase univ (fun j ↦ (y j : K)) (mem_univ i), one_div,
      inv_mul_cancel_left₀ (hy_ne i)]
  constructor
  · intro heq
    have hK : (∏ i, (y i : K)) = (∑ i, ∏ j ∈ univ.erase i, (y j : K)) + 1 := by
      exact_mod_cast heq
    apply mul_right_cancel₀ hP_ne
    rw [hmul, one_mul, hK]
  · intro heq
    have hK := congrArg (· * (∏ i, (y i : K))) heq
    rw [hmul, one_mul] at hK
    have hK' : ((∏ i, y i : ℕ) : K) = (((∑ i, ∏ j ∈ univ.erase i, y j) + 1 : ℕ) : K) := by
      push_cast; exact hK.symm
    exact Nat.cast_injective hK'

/-- Equivalence with the Egyptian fraction equation over $\mathbb{Q}$. -/
theorem isSylvesterEgyptian_iff_rat {n : ℕ} {y : Fin n → ℕ} :
    IsSylvesterEgyptian y ↔
      (∀ i, 0 < y i) ∧ ∑ i, (1 : ℚ) / (y i : ℚ) + 1 / (∏ i, (y i : ℚ)) = 1 :=
  isSylvesterEgyptian_iff_field ℚ

private lemma prod_comp_equiv {m n : ℕ} (y : Fin n → ℕ) (e : Fin m ≃ Fin n) :
    ∏ i, y (e i) = ∏ i, y i :=
  Fintype.prod_equiv e (fun i ↦ y (e i)) y fun _ ↦ rfl

private lemma sum_prod_erase_comp_equiv {m n : ℕ} (y : Fin n → ℕ) (e : Fin m ≃ Fin n) :
    ∑ i, ∏ j ∈ univ.erase i, y (e j) = ∑ i, ∏ j ∈ univ.erase i, y j := by
  refine Fintype.sum_equiv e _ _ fun i ↦ ?_
  refine prod_nbij e (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ e.injective h) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [mem_erase, mem_univ, and_true] at hj ⊢
    exact fun h ↦ hj (e.injective h)
  · simp only [mem_coe, mem_erase, mem_univ, and_true] at hj
    refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
    simp only [mem_coe, mem_erase, mem_univ, and_true]
    exact fun h ↦ hj (by simpa [h] using (e.apply_symm_apply j).symm)

/-- Reindexing invariance: `IsSylvesterEgyptian` is invariant under precomposition by any
equivalence `e : Fin m ≃ Fin n` (in particular, any permutation `σ : Equiv.Perm (Fin n)`). -/
@[simp]
theorem isSylvesterEgyptian_comp_equiv {m n : ℕ} {y : Fin n → ℕ} (e : Fin m ≃ Fin n) :
    IsSylvesterEgyptian (y ∘ e) ↔ IsSylvesterEgyptian y := by
  simp only [isSylvesterEgyptian_iff_prod_eq, Function.comp_apply, prod_comp_equiv,
    sum_prod_erase_comp_equiv]

/-! ### Core arithmetic properties -/

/-- Every entry of a Sylvester–Znám solution satisfies $y_i \ge 2$. -/
theorem IsSylvesterEgyptian.two_le {n : ℕ} {y : Fin n → ℕ} (h : IsSylvesterEgyptian y)
    (i : Fin n) : 2 ≤ y i := by
  by_contra hlt
  have hpos := h.pos i
  have hy1 : y i = 1 := by omega
  have hprod : ∏ j, y j = ∏ j ∈ univ.erase i, y j := by
    rw [← mul_prod_erase univ y (mem_univ i), hy1, one_mul]
  have hle : ∏ j ∈ univ.erase i, y j ≤ ∑ k, ∏ j ∈ univ.erase k, y j :=
    single_le_sum (f := fun k ↦ ∏ j ∈ univ.erase k, y j) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
  have := h.eq
  omega

/-- Znám divisibility: for every coordinate $i$, $y_i$ divides $(\prod_{j \ne i} y_j) + 1$. -/
theorem IsSylvesterEgyptian.dvd_prod_erase_add_one {n : ℕ} {y : Fin n → ℕ}
    (h : IsSylvesterEgyptian y) (i : Fin n) :
    y i ∣ (∏ j ∈ univ.erase i, y j) + 1 := by
  have hdvd_prod : y i ∣ ∏ j, y j := dvd_prod_of_mem y (mem_univ i)
  have hdvd_rest : y i ∣ ∑ k ∈ univ.erase i, ∏ j ∈ univ.erase k, y j :=
    dvd_sum fun k hk ↦
      dvd_prod_of_mem y (mem_erase.mpr ⟨(mem_erase.mp hk).1.symm, mem_univ i⟩)
  have hsplit :
      ∏ j, y j =
        (∑ k ∈ univ.erase i, ∏ j ∈ univ.erase k, y j) + ((∏ j ∈ univ.erase i, y j) + 1) := by
    rw [h.eq, ← add_sum_erase univ (fun k ↦ ∏ j ∈ univ.erase k, y j) (mem_univ i)]
    omega
  rw [hsplit] at hdvd_prod
  exact (Nat.dvd_add_right hdvd_rest).mp hdvd_prod

/-- Distinct entries of a Sylvester–Znám solution are pairwise coprime. -/
theorem IsSylvesterEgyptian.pairwise_coprime {n : ℕ} {y : Fin n → ℕ}
    (h : IsSylvesterEgyptian y) :
    Pairwise fun i j ↦ Nat.Coprime (y i) (y j) := by
  intro i j hij
  rw [Nat.coprime_iff_gcd_eq_one]
  set d := Nat.gcd (y i) (y j)
  have hd_prod : d ∣ ∏ k ∈ univ.erase i, y k :=
    dvd_trans (Nat.gcd_dvd_right _ _)
      (dvd_prod_of_mem y (mem_erase.mpr ⟨hij.symm, mem_univ j⟩))
  have hd_succ : d ∣ (∏ k ∈ univ.erase i, y k) + 1 :=
    dvd_trans (Nat.gcd_dvd_left _ _) (h.dvd_prod_erase_add_one i)
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hd_prod).mp hd_succ)

/-- All entries of a Sylvester–Znám solution are pairwise distinct. -/
theorem IsSylvesterEgyptian.injective {n : ℕ} {y : Fin n → ℕ} (h : IsSylvesterEgyptian y) :
    Function.Injective y := by
  intro i j hij
  by_contra hne
  have hcop : Nat.Coprime (y i) (y i) := by simpa [hij] using h.pairwise_coprime hne
  have h1 : y i = 1 := by simpa [Nat.gcd_self] using hcop.gcd_eq_one
  have := h.two_le i
  omega

/-- Every Sylvester–Znám solution can be permuted into a strictly increasing solution. -/
theorem IsSylvesterEgyptian.exists_strictMono_perm {n : ℕ} {y : Fin n → ℕ}
    (h : IsSylvesterEgyptian y) :
    ∃ σ : Equiv.Perm (Fin n), StrictMono (y ∘ σ) ∧ IsSylvesterEgyptian (y ∘ σ) :=
  ⟨Tuple.sort y,
    (Tuple.monotone_sort y).strictMono_of_injective (h.injective.comp (Tuple.sort y).injective),
    (isSylvesterEgyptian_comp_equiv (Tuple.sort y)).mpr h⟩

/-- Parity obstruction: every Sylvester–Znám solution of odd length $n$ contains at least one
even entry. -/
theorem IsSylvesterEgyptian.exists_even_of_odd {n : ℕ} {y : Fin n → ℕ}
    (hn : Odd n) (h : IsSylvesterEgyptian y) : ∃ i, Even (y i) := by
  by_contra hno
  push Not at hno
  have hodd : ∀ i, Odd (y i) := hno
  have hmod1 : ∀ s : Finset (Fin n), (∏ j ∈ s, y j) % 2 = 1 := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih => rw [prod_insert ha, Nat.mul_mod, ih, Nat.odd_iff.mp (hodd a)]
  have hsum_mod : (∑ i, ∏ j ∈ univ.erase i, y j) % 2 = n % 2 := by
    rw [Finset.sum_nat_mod]
    simp [hmod1]
  have heq_mod := congrArg (· % 2) h.eq
  rw [hmod1 univ, Nat.add_mod, hsum_mod, Nat.odd_iff.mp hn] at heq_mod
  omega

/-! ### `Fin.cons` / `Fin.snoc` recurrences and the Sylvester extension -/

private lemma prod_cons {n : ℕ} (z : ℕ) (t : Fin n → ℕ) :
    ∏ i : Fin (n + 1), Fin.cons z t i = z * ∏ i, t i := by
  rw [Fin.prod_univ_succ]; simp

private lemma prod_erase_cons_zero {n : ℕ} (z : ℕ) (t : Fin n → ℕ) :
    ∏ j ∈ univ.erase (0 : Fin (n + 1)), Fin.cons z t j = ∏ j, t j := by
  symm
  refine prod_nbij Fin.succ (fun j _ ↦ by simp [Fin.succ_ne_zero])
    (fun _ _ _ _ h ↦ Fin.succ_injective _ h) (fun j hj ↦ ?_) (fun _ _ ↦ by simp)
  simp only [mem_coe, mem_erase, mem_univ, and_true] at hj
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
  · exact (hj rfl).elim
  · exact ⟨k, mem_coe.mpr (mem_univ k), rfl⟩

private lemma prod_erase_cons_succ {n : ℕ} (z : ℕ) (t : Fin n → ℕ) (k : Fin n) :
    ∏ j ∈ univ.erase k.succ, Fin.cons z t j = z * ∏ j ∈ univ.erase k, t j := by
  have h0 : (0 : Fin (n + 1)) ∈ univ.erase k.succ :=
    mem_erase.mpr ⟨(Fin.succ_ne_zero k).symm, mem_univ 0⟩
  rw [← mul_prod_erase _ _ h0, Fin.cons_zero]
  congr 1; symm
  refine prod_nbij Fin.succ (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
    (fun j hj ↦ ?_) (fun _ _ ↦ by simp)
  · simp only [mem_erase, mem_univ, and_true] at hj ⊢
    exact ⟨Fin.succ_ne_zero j, fun h ↦ hj (Fin.succ_injective _ h)⟩
  · simp only [mem_coe, mem_erase, mem_univ, and_true] at hj
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨m, rfl⟩
    · exact (hj.1 rfl).elim
    · refine ⟨m, ?_, rfl⟩
      simp only [mem_coe, mem_erase, mem_univ, and_true]
      exact fun h ↦ hj.2 (congrArg Fin.succ h)

private lemma sum_prod_erase_cons {n : ℕ} (z : ℕ) (t : Fin n → ℕ) :
    ∑ i : Fin (n + 1), ∏ j ∈ univ.erase i, Fin.cons z t j =
      (∏ i, t i) + z * ∑ i, ∏ j ∈ univ.erase i, t j := by
  rw [Fin.sum_univ_succ, prod_erase_cons_zero]
  congr 1; simp_rw [prod_erase_cons_succ, ← mul_sum]

private def rotateLastEquiv (n : ℕ) : Fin (n + 1) ≃ Fin (n + 1) where
  toFun := Fin.cases (Fin.last n) Fin.castSucc
  invFun := Fin.lastCases 0 Fin.succ
  left_inv i := by refine Fin.cases ?_ (fun k ↦ ?_) i <;> simp
  right_inv i := by refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> simp

private lemma snoc_comp_rotateLastEquiv {n : ℕ} (y : Fin n → ℕ) (z : ℕ) :
    Fin.snoc y z ∘ rotateLastEquiv n = Fin.cons z y := by
  ext i; refine Fin.cases ?_ (fun k ↦ ?_) i <;> simp [rotateLastEquiv]

private lemma prod_snoc {n : ℕ} (y : Fin n → ℕ) (z : ℕ) :
    ∏ i : Fin (n + 1), Fin.snoc y z i = (∏ i, y i) * z := by
  rw [← prod_comp_equiv (Fin.snoc y z) (rotateLastEquiv n)]
  change ∏ i, (Fin.snoc y z ∘ rotateLastEquiv n) i = _
  rw [snoc_comp_rotateLastEquiv, prod_cons, mul_comm]

private lemma sum_prod_erase_snoc {n : ℕ} (y : Fin n → ℕ) (z : ℕ) :
    ∑ i : Fin (n + 1), ∏ j ∈ univ.erase i, Fin.snoc y z j =
      (∑ i, ∏ j ∈ univ.erase i, y j) * z + ∏ i, y i := by
  rw [← sum_prod_erase_comp_equiv (Fin.snoc y z) (rotateLastEquiv n)]
  change ∑ i, ∏ j ∈ univ.erase i, (Fin.snoc y z ∘ rotateLastEquiv n) j = _
  rw [snoc_comp_rotateLastEquiv, sum_prod_erase_cons]; ring

/-- **Sylvester extension step**: appending $1 + \prod_i y_i$ to any Sylvester–Znám solution yields
a Sylvester–Znám solution of length $n + 1$. -/
theorem IsSylvesterEgyptian.snoc_prod_add_one {n : ℕ} {y : Fin n → ℕ}
    (h : IsSylvesterEgyptian y) :
    IsSylvesterEgyptian (Fin.snoc y ((∏ i, y i) + 1)) := by
  rw [isSylvesterEgyptian_iff_prod_eq, prod_snoc, sum_prod_erase_snoc, h.eq]
  ring

/-- For $n \ge 1$, the Sylvester extension preserves any uniform coordinate lower bound
$c \le y_i$. -/
theorem le_snoc_prod_add_one {n c : ℕ} (hn : 1 ≤ n) {y : Fin n → ℕ}
    (hc : ∀ i, c ≤ y i) (i : Fin (n + 1)) :
    c ≤ Fin.snoc (α := fun _ ↦ ℕ) y ((∏ j, y j) + 1) i := by
  refine Fin.lastCases (motive := fun i ↦ c ≤ Fin.snoc (α := fun _ ↦ ℕ) y ((∏ j, y j) + 1) i)
    ?_ (fun k ↦ by simpa using hc k) i
  simp only [Fin.snoc_last]
  rcases Nat.eq_zero_or_pos c with rfl | hcpos
  · exact Nat.zero_le _
  · let i0 : Fin n := ⟨0, hn⟩
    have hle_prod : y i0 ≤ ∏ j, y j :=
      single_le_prod (fun j _ ↦ le_trans hcpos (hc j)) (mem_univ i0)
    exact le_trans (hc i0) (le_trans hle_prod (Nat.le_succ _))

/-- Unrestricted existence: for every $n \in \mathbb{N}$, there exists a Sylvester–Znám solution
of length $n$ (generated iteratively by the Sylvester sequence $2, 3, 7, 43, \dots$). -/
theorem exists_isSylvesterEgyptian (n : ℕ) :
    ∃ y : Fin n → ℕ, IsSylvesterEgyptian y := by
  induction n with
  | zero => exact ⟨Fin.elim0, isSylvesterEgyptian_fin_zero _⟩
  | succ n ih =>
    rcases ih with ⟨y, hy⟩
    exact ⟨Fin.snoc y ((∏ i, y i) + 1), hy.snoc_prod_add_one⟩

/-! ### Stepwise prefix-product and remainder certificate -/

/-- **Stepwise remainder criterion**: given `y : Fin n → ℕ` and auxiliary prefix-product and
remainder sequences `P r : Fin (n + 1) → ℕ` satisfying $P_0 = 1$, $r_0 = 1$, $r_n = 1$,
$P_{k+1} = P_k y_k$, and $r_k y_k = P_k + r_{k+1}$ for all $k < n$, the tuple `y` solves the
Sylvester–Znám equation. -/
theorem isSylvesterEgyptian_of_stepwise {n : ℕ} {y : Fin n → ℕ}
    {P r : Fin (n + 1) → ℕ} (hP0 : P 0 = 1) (hr0 : r 0 = 1) (hrn : r (Fin.last n) = 1)
    (hPstep : ∀ k : Fin n, P k.succ = P k.castSucc * y k)
    (hrstep : ∀ k : Fin n, r k.castSucc * y k = P k.castSucc + r k.succ) :
    IsSylvesterEgyptian y := by
  suffices hinv :
      ∀ (m : ℕ) (hm : m ≤ n),
        P ⟨m, Nat.lt_succ_of_le hm⟩ = ∏ i : Fin m, y (Fin.castLE hm i) ∧
          P ⟨m, Nat.lt_succ_of_le hm⟩ =
            (∑ i : Fin m, ∏ j ∈ univ.erase i, y (Fin.castLE hm j)) +
              r ⟨m, Nat.lt_succ_of_le hm⟩ by
    obtain ⟨hP, hS⟩ := hinv n le_rfl
    rw [isSylvesterEgyptian_iff_prod_eq]
    have hlast : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := rfl
    rw [hP, hlast, hrn] at hS
    simpa using hS
  intro m hm
  induction m with
  | zero => simp [hP0, hr0]
  | succ m ih =>
    have hm' : m ≤ n := Nat.le_of_succ_le hm
    obtain ⟨hPm, hSm⟩ := ih hm'
    let k : Fin n := ⟨m, hm⟩
    let ym : Fin m → ℕ := fun i ↦ y (Fin.castLE hm' i)
    let ym1 : Fin (m + 1) → ℕ := fun i ↦ y (Fin.castLE hm i)
    have hsnoc : ym1 = Fin.snoc ym (y k) := by
      ext i
      refine Fin.lastCases (motive := fun i ↦ ym1 i = Fin.snoc (α := fun _ ↦ ℕ) ym (y k) i)
        ?_ (fun j ↦ ?_) i
      · rw [Fin.snoc_last]; rfl
      · rw [Fin.snoc_castSucc]; rfl
    have hPs : P ⟨m + 1, Nat.lt_succ_of_le hm⟩ = P ⟨m, Nat.lt_succ_of_le hm'⟩ * y k := hPstep k
    have hrs : r ⟨m, Nat.lt_succ_of_le hm'⟩ * y k =
        P ⟨m, Nat.lt_succ_of_le hm'⟩ + r ⟨m + 1, Nat.lt_succ_of_le hm⟩ := hrstep k
    refine ⟨?_, ?_⟩
    · change P ⟨m + 1, Nat.lt_succ_of_le hm⟩ = ∏ i, ym1 i
      rw [hsnoc, prod_snoc, ← hPm, hPs]
    · change P ⟨m + 1, Nat.lt_succ_of_le hm⟩ =
        (∑ i, ∏ j ∈ univ.erase i, ym1 j) + r ⟨m + 1, Nat.lt_succ_of_le hm⟩
      rw [hsnoc, sum_prod_erase_snoc, hPs, hSm, add_mul, hrs, ← hPm]
      dsimp only [ym]
      ring

/-! ### Brenton–Hill impossibility for `1 ≤ n ≤ 7` with `y i ≥ 3` -/

private def checkRange (f : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => f lo && checkRange f (lo + 1) k

private lemma checkRange_eq_true {f : ℕ → Bool} {lo len : ℕ}
    (h : checkRange f lo len = true) {z : ℕ} (hlo : lo ≤ z) (hhi : z < lo + len) :
    f z = true := by
  induction len generalizing lo with
  | zero => omega
  | succ k ih =>
    simp only [checkRange, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
    · exact h.1
    · exact ih h.2 (Nat.succ_le_of_lt hlt) (by omega)

/-- Structurally recursive branch-and-bound certificate asserting that no strictly increasing,
pairwise-coprime tuple `t : Fin rem → ℕ` with `last < t i`, `Nat.Coprime (t i) P`, and
`r * ∏ i, t i = P * (∑ i, ∏ j ≠ i, t j) + 1` exists. -/
private def noSolFrom : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, r => decide (r ≠ 1)
  | 1, last, P, r =>
    if r == 0 then true
    else !((P + 1) % r == 0 && last < (P + 1) / r)
  | m + 2, last, P, r =>
    if r == 0 then true
    else
      let lo := max (last + 1) (P / r + 1)
      let hi := ((m + 2) * P) / r
      checkRange (fun z ↦
        if Nat.gcd z P == 1 then
          noSolFrom (m + 1) z (P * z) (r * z - P)
        else true) lo (hi + 1 - lo)

private lemma nat_prod_pos {α : Type*} {s : Finset α} {f : α → ℕ}
    (hf : ∀ i ∈ s, 0 < f i) : 0 < ∏ i ∈ s, f i :=
  Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun i hi ↦ (hf i hi).ne')

private lemma upper_bound_first {m P r : ℕ} {t : Fin (m + 2) → ℕ}
    (hP : 0 < P) (ht : StrictMono t) (hpos : ∀ i, 0 < t i)
    (heq : r * (∏ i, t i) = P * (∑ i, ∏ j ∈ univ.erase i, t j) + 1) :
    r * t 0 ≤ (m + 2) * P := by
  set z := t 0
  set Q := ∏ i, t i
  set T := ∑ i, ∏ j ∈ univ.erase i, t j
  have hQ_pos : 0 < Q := nat_prod_pos fun i _ ↦ hpos i
  let i1 : Fin (m + 2) := ⟨1, by omega⟩
  have h0_lt_1 : (0 : Fin (m + 2)) < i1 := by simp [i1]
  have h0_mem : (0 : Fin (m + 2)) ∈ univ.erase i1 :=
    mem_erase.mpr ⟨Fin.ne_of_lt h0_lt_1, mem_univ 0⟩
  have hz_le_p1 : z ≤ ∏ j ∈ univ.erase i1, t j :=
    single_le_prod (fun j _ ↦ hpos j) h0_mem
  have hterm_le : ∀ i : Fin (m + 2), z * (∏ j ∈ univ.erase i, t j) ≤ Q := fun i ↦
    (Nat.mul_le_mul_right _ (ht.monotone (Fin.zero_le i))).trans_eq
      (mul_prod_erase univ t (mem_univ i))
  have hterm1_le : z * (∏ j ∈ univ.erase i1, t j) + z ≤ Q := calc
    z * (∏ j ∈ univ.erase i1, t j) + z
        ≤ (z + 1) * (∏ j ∈ univ.erase i1, t j) := by
          have := Nat.add_le_add_left hz_le_p1 (z * (∏ j ∈ univ.erase i1, t j))
          linarith
      _ ≤ t i1 * (∏ j ∈ univ.erase i1, t j) :=
          Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (ht h0_lt_1))
      _ = Q := mul_prod_erase univ t (mem_univ i1)
  have hzT_le : z * T + z ≤ (m + 2) * Q := by
    have hsplit : z * T + z =
        (z * (∏ j ∈ univ.erase i1, t j) + z) +
          ∑ i ∈ univ.erase i1, z * (∏ j ∈ univ.erase i, t j) := by
      rw [mul_sum, ← add_sum_erase univ (fun i ↦ z * (∏ j ∈ univ.erase i, t j)) (mem_univ i1)]
      ring
    rw [hsplit]
    calc _ ≤ Q + ∑ _i ∈ univ.erase i1, Q :=
            Nat.add_le_add hterm1_le (sum_le_sum fun i _ ↦ hterm_le i)
      _ = Q + (m + 1) * Q := by
            simp [card_erase_of_mem (mem_univ i1)]
      _ = (m + 2) * Q := by ring
  have hmulQ : (r * z) * Q ≤ ((m + 2) * P) * Q := by
    have h1 : (r * z) * Q = P * (z * T) + z := by have := congrArg (· * z) heq; linarith
    have h2 : z ≤ P * z := Nat.le_mul_of_pos_left z hP
    calc (r * z) * Q = P * (z * T) + z := h1
      _ ≤ P * (z * T + z) := by linarith
      _ ≤ P * ((m + 2) * Q) := Nat.mul_le_mul_left P hzT_le
      _ = ((m + 2) * P) * Q := by ring
  exact Nat.le_of_mul_le_mul_right hmulQ hQ_pos

private lemma noSolFrom_sound :
    ∀ (rem last P r : ℕ) (t : Fin rem → ℕ),
      0 < P →
      StrictMono t →
      (∀ i, last < t i) →
      (∀ i, Nat.Coprime (t i) P) →
      Pairwise (fun i j ↦ Nat.Coprime (t i) (t j)) →
      r * (∏ i, t i) = P * (∑ i, ∏ j ∈ univ.erase i, t j) + 1 →
      noSolFrom rem last P r = true → False
  | 0, last, P, r, t, _, _, _, _, _, heq, hchk => by
    simp only [Fin.prod_univ_zero, Fin.sum_univ_zero, mul_one, mul_zero, zero_add] at heq
    simp only [noSolFrom, decide_eq_true_eq] at hchk
    exact hchk heq
  | 1, last, P, r, t, _, _, hlast, _, _, heq, hchk => by
    have herase : univ.erase (0 : Fin 1) = ∅ := by decide
    simp only [Fin.prod_univ_one, Fin.sum_univ_one, herase, prod_empty, mul_one] at heq
    have hr_ne : r ≠ 0 := fun hr0 ↦ by simp [hr0] at heq
    have hmod : (P + 1) % r = 0 := by rw [← heq, Nat.mul_mod_right]
    have hdiv : (P + 1) / r = t 0 := by
      rw [← heq, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hr_ne)]
    simp only [noSolFrom, beq_iff_eq, hr_ne, ↓reduceIte, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    rcases hchk with h1 | h2
    · exact h1 hmod
    · exact h2 (by rw [hdiv]; exact hlast 0)
  | m + 2, last, P, r, t, hP, ht, hlast, hcopP, hpair, heq, hchk => by
    have hr_ne : r ≠ 0 := fun hr0 ↦ by simp [hr0] at heq
    have hr_pos : 0 < r := Nat.pos_of_ne_zero hr_ne
    have hpos : ∀ i, 0 < t i := fun i ↦ Nat.lt_of_le_of_lt (Nat.zero_le last) (hlast i)
    set z := t 0
    let t' : Fin (m + 1) → ℕ := Fin.tail t
    have ht_eq : t = Fin.cons z t' := by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
    set Q' := ∏ i, t' i
    set T' := ∑ i, ∏ j ∈ univ.erase i, t' j
    have hQ'_pos : 0 < Q' := nat_prod_pos fun i _ ↦ hpos i.succ
    have heq' : (r * z) * Q' = P * Q' + (P * z) * T' + 1 := by
      have h1 : r * (z * Q') = P * (Q' + z * T') + 1 := by
        simpa [ht_eq, prod_cons, sum_prod_erase_cons] using heq
      linarith
    have hP_lt_rz : P < r * z :=
      Nat.lt_of_mul_lt_mul_right (show P * Q' < (r * z) * Q' by omega)
    have hdiv_lt : P / r < z :=
      (Nat.div_lt_iff_lt_mul hr_pos).mpr (by simpa [mul_comm] using hP_lt_rz)
    have hlo : max (last + 1) (P / r + 1) ≤ z :=
      max_le (Nat.succ_le_of_lt (hlast 0)) (Nat.succ_le_of_lt hdiv_lt)
    have hhi : z ≤ ((m + 2) * P) / r :=
      (Nat.le_div_iff_mul_le hr_pos).mpr
        (by simpa [mul_comm] using upper_bound_first hP ht hpos heq)
    simp only [noSolFrom, beq_iff_eq, hr_ne, ↓reduceIte] at hchk
    have hfz := checkRange_eq_true hchk hlo (by omega)
    have hcop_z : Nat.gcd z P = 1 := hcopP 0
    simp only [hcop_z, ↓reduceIte] at hfz
    have heq_next : (r * z - P) * Q' = (P * z) * T' + 1 := by
      have hsub : (r * z - P) * Q' + P * Q' = (r * z) * Q' := by
        rw [← add_mul, Nat.sub_add_cancel (Nat.le_of_lt hP_lt_rz)]
      omega
    exact noSolFrom_sound (m + 1) z (P * z) (r * z - P) t'
      (Nat.mul_pos hP (hpos 0))
      (ht.comp fun _ _ h ↦ Fin.succ_lt_succ_iff.mpr h)
      (fun i ↦ ht (Fin.succ_pos i))
      (fun i ↦ (hcopP i.succ).mul_right (hpair (Fin.succ_ne_zero i)))
      (fun _ _ hij ↦ hpair fun h ↦ hij (Fin.succ_injective _ h))
      heq_next hfz

/-- **Brenton–Hill impossibility theorem**: for $1 \le n \le 7$, there is no solution
$y : \mathrm{Fin}\, n \to \mathbb{N}$ to the Sylvester–Znám equation with $y_i \ge 3$ for
every $i$. -/
theorem not_isSylvesterEgyptian_of_three_le {n : ℕ} (h1 : 1 ≤ n) (h7 : n ≤ 7)
    {y : Fin n → ℕ} (h3 : ∀ i, 3 ≤ y i) : ¬ IsSylvesterEgyptian y := by
  intro hy
  obtain ⟨σ, hmono, hy'⟩ := hy.exists_strictMono_perm
  have hgt2 : ∀ i, 2 < (y ∘ σ) i := fun i ↦ Nat.lt_of_lt_of_le (by decide) (h3 (σ i))
  have heq : 1 * (∏ i, (y ∘ σ) i) = 1 * (∑ i, ∏ j ∈ univ.erase i, (y ∘ σ) j) + 1 := by
    simpa using hy'.eq
  have hchk : noSolFrom n 2 1 1 = true := by interval_cases n <;> decide
  exact noSolFrom_sound n 2 1 1 (y ∘ σ) Nat.one_pos hmono hgt2
    (fun _ ↦ Nat.coprime_one_right _) hy'.pairwise_coprime heq hchk

/-! ### Verified `n = 13` solution with `y i ≥ 3` and existence for `n ≥ 13` -/

private def listProd : List ℕ → ℕ
  | [] => 1
  | z :: zs => z * listProd zs

private def listCoSum : List ℕ → ℕ
  | [] => 0
  | z :: zs => listProd zs + z * listCoSum zs

private lemma listProd_ofFn {n : ℕ} (y : Fin n → ℕ) :
    listProd (List.ofFn y) = ∏ i, y i := by
  induction n with
  | zero => simp [listProd]
  | succ n ih => rw [List.ofFn_succ, listProd, ih, Fin.prod_univ_succ]

private lemma listCoSum_ofFn {n : ℕ} (y : Fin n → ℕ) :
    listCoSum (List.ofFn y) = ∑ i, ∏ j ∈ univ.erase i, y j := by
  induction n with
  | zero => simp [listCoSum]
  | succ n ih =>
    have hy : y = Fin.cons (y 0) (fun i ↦ y i.succ) := by
      ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
    rw [List.ofFn_succ, listCoSum, listProd_ofFn, ih]
    conv_rhs => rw [hy]
    rw [sum_prod_erase_cons]

private def sylvesterCheckAux (P r : ℕ) : List ℕ → Bool
  | [] => r == 1
  | [z] => r * z == P + 1
  | z :: z' :: zs =>
    decide (P < r * z) && sylvesterCheckAux (P * z) (r * z - P) (z' :: zs)

private lemma sylvesterCheckAux_sound :
    ∀ (l : List ℕ) (P r : ℕ),
      sylvesterCheckAux P r l = true → r * listProd l = P * listCoSum l + 1
  | [], P, r, h => by
    simp only [sylvesterCheckAux, beq_iff_eq] at h; simp [listProd, listCoSum, h]
  | [z], P, r, h => by
    simp only [sylvesterCheckAux, beq_iff_eq] at h; simpa [listProd, listCoSum] using h
  | z :: z' :: zs, P, r, h => by
    simp only [sylvesterCheckAux, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := sylvesterCheckAux_sound (z' :: zs) (P * z) (r * z - P) h.2
    have hsub : (r * z - P) * listProd (z' :: zs) + P * listProd (z' :: zs) =
        (r * z) * listProd (z' :: zs) := by
      rw [← add_mul, Nat.sub_add_cancel (Nat.le_of_lt h.1)]
    change r * (z * listProd (z' :: zs)) =
      P * (listProd (z' :: zs) + z * listCoSum (z' :: zs)) + 1
    nlinarith

private lemma isSylvesterEgyptian_of_check {n : ℕ} {y : Fin n → ℕ}
    (h : sylvesterCheckAux 1 1 (List.ofFn y) = true) : IsSylvesterEgyptian y := by
  rw [isSylvesterEgyptian_iff_prod_eq, ← listProd_ofFn, ← listCoSum_ofFn]
  simpa using sylvesterCheckAux_sound (List.ofFn y) 1 1 h

/-- Explicit strictly increasing $13$-term solution to the Sylvester–Znám equation with all
entries $\ge 3$ (largest entry $115$ decimal digits). -/
def sylvesterWitness13 : Fin 13 → ℕ :=
  ![3, 4, 5, 7, 17, 79, 487, 3649, 3023203, 393707738348003,
    75746270939023259377371541871,
    894765585009464366844829540663229818885646083288173304448153,
    3409556339538329595501738661349222274519487262245757754 * 10 ^ 60 +
      952523689542342713958218787008592770938905086886980088161917]

/-- Definitional unfolding of `sylvesterWitness13`. -/
theorem sylvesterWitness13_def :
    sylvesterWitness13 =
      ![3, 4, 5, 7, 17, 79, 487, 3649, 3023203, 393707738348003,
        75746270939023259377371541871,
        894765585009464366844829540663229818885646083288173304448153,
        3409556339538329595501738661349222274519487262245757754 * 10 ^ 60 +
          952523689542342713958218787008592770938905086886980088161917] :=
  (rfl)

/-- Every coordinate of `sylvesterWitness13` is at least $3$. -/
theorem three_le_sylvesterWitness13 (i : Fin 13) : 3 ≤ sylvesterWitness13 i := by
  fin_cases i <;> decide

/-- `sylvesterWitness13` is strictly increasing. -/
theorem strictMono_sylvesterWitness13 : StrictMono sylvesterWitness13 := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
  fin_cases i <;> decide

/-- `sylvesterWitness13` solves the Sylvester–Znám Egyptian fraction equation. -/
theorem isSylvesterEgyptian_sylvesterWitness13 :
    IsSylvesterEgyptian sylvesterWitness13 :=
  isSylvesterEgyptian_of_check (by decide)

/-- Existence of solutions with all entries $\ge 3$ for every length $n \ge 13$. -/
theorem exists_isSylvesterEgyptian_three_le {n : ℕ} (hn : 13 ≤ n) :
    ∃ y : Fin n → ℕ, (∀ i, 3 ≤ y i) ∧ IsSylvesterEgyptian y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero =>
    exact ⟨sylvesterWitness13, three_le_sylvesterWitness13, isSylvesterEgyptian_sylvesterWitness13⟩
  | succ k ih =>
    rcases ih with ⟨y, h3, hy⟩
    exact ⟨Fin.snoc y ((∏ i, y i) + 1),
      le_snoc_prod_add_one (n := 13 + k) (by omega) h3, hy.snoc_prod_add_one⟩

/-! ### Non-vacuity, sharpness, and totalized-division guard witnesses -/

/-- The singleton tuple `![2]` solves the Sylvester–Znám equation ($1/2 + 1/2 = 1$). -/
theorem isSylvesterEgyptian_singleton_two : IsSylvesterEgyptian ![2] := by
  rw [isSylvesterEgyptian_fin_one_iff]; rfl

/-- The tuple `![2, 3, 7]` solves the Sylvester–Znám equation ($1/2 + 1/3 + 1/7 + 1/42 = 1$),
showing that the hypothesis $y_i \ge 3$ in `not_isSylvesterEgyptian_of_three_le` is sharp. -/
theorem isSylvesterEgyptian_two_three_seven : IsSylvesterEgyptian ![2, 3, 7] :=
  isSylvesterEgyptian_of_check (by decide)

/-- Negative witness: `![3, 4, 5]` does not solve the Sylvester–Znám equation
($3 \cdot 4 \cdot 5 = 60 \ne 47 + 1$). -/
theorem not_isSylvesterEgyptian_three_four_five : ¬ IsSylvesterEgyptian ![3, 4, 5] := by
  rw [isSylvesterEgyptian_iff_prod_eq]; decide

/-- Totalized-division guard witness: `![1, 0]` satisfies the raw rational fraction sum
$\sum_i 1/y_i + 1/\prod_i y_i = 1$ in $\mathbb{Q}$ solely because `1 / 0 = 0`, yet does not satisfy
`IsSylvesterEgyptian`. -/
theorem not_isSylvesterEgyptian_one_zero_and_rat_eq :
    ¬ IsSylvesterEgyptian ![1, 0] ∧
      ∑ i : Fin 2, (1 : ℚ) / (![1, 0] i : ℚ) + 1 / (∏ i : Fin 2, (![1, 0] i : ℚ)) = 1 := by
  constructor
  · intro h; have := h.pos 1; simp at this
  · norm_num [Fin.sum_univ_two, Fin.prod_univ_two]

end Nat
