module

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.Data.Int.Interval

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Oriented Integer Sums and Two-Sided Lucas Sequences

This file develops oriented finite sums over integer intervals together with their unconditional
telescoping and interval-splitting laws, and extends the Lucas sequences `lucasU p q` and
`lucasV p q` from `ℕ` to all integer indices `ℤ` over an arbitrary field `K`, working under
standard Lean axioms.

## Main definitions

* `Int.orientedSum`: oriented integer sum of `f : ℤ → M` from `c` to `n`, equal to
  `∑ k ∈ Finset.Icc c n, f k` when `c ≤ n` and `-∑ k ∈ Finset.Icc (n + 1) (c - 1), f k` otherwise.
* `LinearRecurrence.lucasUZ`, `LinearRecurrence.lucasVZ`: the two-sided Lucas sequences of the
  first and second kinds indexed by `ℤ` over a field `K`.

## Main results

* `Finset.sum_Icc_succ_sub`, `Finset.sum_Icc_negOnePow_smul_succ_add`,
  `Finset.sum_Icc_neg_one_zpow_mul_succ_add`: closed-interval telescoping and alternating
  telescoping sums on `ℤ` for `c - 1 ≤ n`.
* `Int.orientedSum_add_orientedSum`, `Int.orientedSum_succ_sub`,
  `Int.orientedSum_negOnePow_smul_succ_add`, `Int.orientedSum_neg_one_zpow_mul_succ_add`:
  Chasles's interval-splitting relation and unconditional oriented telescoping identities on `ℤ`.
* `LinearRecurrence.lucasUZ_neg`, `LinearRecurrence.lucasVZ_neg`,
  `LinearRecurrence.lucasUZ_add_one`, `LinearRecurrence.lucasUZ_add_two`,
  `LinearRecurrence.lucasVZ_add_one`, `LinearRecurrence.lucasVZ_add_two`,
  `LinearRecurrence.lucasVZ_eq_sub`, `LinearRecurrence.lucasVZ_eq_mul_sub`,
  `LinearRecurrence.two_mul_lucasUZ_add_one`,
  `LinearRecurrence.discriminant_mul_lucasUZ_eq_sub`,
  `LinearRecurrence.discriminant_mul_lucasUZ_eq_mul_sub`,
  `LinearRecurrence.lucasVZ_sq_sub_discriminant_mul_lucasUZ_sq`: negative-index reflection,
  two-sided recurrences, companion relations, and discriminant identities.
* `LinearRecurrence.sub_mul_lucasUZ_eq_sub_zpow`, `LinearRecurrence.lucasUZ_eq_div_zpow`,
  `LinearRecurrence.lucasVZ_eq_add_zpow`: two-sided Binet formulas over a field.
* `LinearRecurrence.lucasUZ_add_add_zpow_mul_sub`,
  `LinearRecurrence.lucasVZ_add_add_zpow_mul_sub`,
  `LinearRecurrence.lucasUZ_add_sub_zpow_mul_sub`,
  `LinearRecurrence.lucasVZ_add_sub_zpow_mul_sub`: two-sided addition and subtraction laws on `ℤ`.
* `LinearRecurrence.lucasUZ_mul_eq`, `LinearRecurrence.lucasVZ_mul_eq`,
  `LinearRecurrence.lucasUZ_twist_sq_eq_neg_one`,
  `LinearRecurrence.lucasVZ_twist_sq_eq_neg_one`: index-multiplication and square-root-of-`-1`
  twist laws on `ℤ`.

## References

* G. Everest, A. van der Poorten, I. Shparlinski, and T. Ward, *Recurrence Sequences*,
  Mathematical Surveys and Monographs, vol. 104, American Mathematical Society, 2003,
  DOI:10.1090/surv/104.
* A. F. Horadam, *Basic Properties of a Certain Generalized Sequence of Numbers*, The Fibonacci
  Quarterly **3** (1965), no. 3, 161--176, DOI:10.1080/00150517.1965.12431416.
* T. Koshy, *Fibonacci and Lucas Numbers with Applications*, Wiley, 2001,
  DOI:10.1002/9781118033067.
* Kunle Adegoke, Robert Frontczak, Taras Goy, *Some notes on a Fibonacci-Lucas identity*,
  arXiv:2212.06761 (2022) (source licensed under CC BY 4.0).

## Tags

oriented sum, telescoping sum, Chasles relation, Lucas sequence, Binet formula, linear recurrence
-/

public section

private lemma neg_one_zpow_mul_eq_negOnePow_smul {K : Type*} [DivisionRing K] (k : ℤ) (x : K) :
    (-1 : K) ^ k * x = (k.negOnePow : ℤ) • x := by
  rw [← Int.cast_smul_eq_zsmul K, smul_eq_mul]
  congr 1
  cases k with
  | ofNat n =>
    change (-1 : K) ^ (n : ℤ) = ((((-1 : ℤˣ) ^ n : ℤˣ) : ℤ) : K)
    rw [zpow_natCast, Units.val_pow_eq_pow_val]
    simp
  | negSucc n =>
    change (-1 : K) ^ Int.negSucc n = ((((-1 : ℤˣ) ^ Int.negSucc n : ℤˣ) : ℤ) : K)
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, inv_neg, inv_one, ← inv_pow]
    have hinv : (-1 : ℤˣ)⁻¹ = -1 := by decide
    rw [hinv, Units.val_pow_eq_pow_val]
    simp

/-! ### Closed-interval telescoping sums on `ℤ` -/

namespace Finset

section AddCommGroup

variable {M : Type*} [AddCommGroup M]

/-- Telescoping sum of forward differences `f (k + 1) - f k` over `Finset.Icc c n` for integers
satisfying `c - 1 ≤ n` (including the empty interval `n = c - 1`). -/
theorem sum_Icc_succ_sub {c n : ℤ} (hcn : c - 1 ≤ n) (f : ℤ → M) :
    ∑ k ∈ Finset.Icc c n, (f (k + 1) - f k) = f (n + 1) - f c := by
  induction n, hcn using Int.leInduction with
  | base =>
    have hempty : Finset.Icc c (c - 1) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty, sub_add_cancel, sub_self]
  | succ n hn ih =>
    have hins : Finset.Icc c (n + 1) = insert (n + 1) (Finset.Icc c n) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : n + 1 ∉ Finset.Icc c n := by simp
    rw [hins, Finset.sum_insert hnotmem, ih]
    abel

/-- Alternating telescoping sum of consecutive sums `(k.negOnePow : ℤ) • (f (k + 1) + f k)` over
`Finset.Icc c n` for integers satisfying `c - 1 ≤ n`. -/
theorem sum_Icc_negOnePow_smul_succ_add {c n : ℤ} (hcn : c - 1 ≤ n) (f : ℤ → M) :
    ∑ k ∈ Finset.Icc c n, (k.negOnePow : ℤ) • (f (k + 1) + f k) =
      (n.negOnePow : ℤ) • f (n + 1) + (c.negOnePow : ℤ) • f c := by
  let g : ℤ → M := fun k ↦ -((k.negOnePow : ℤ) • f k)
  have hterm (k : ℤ) : (k.negOnePow : ℤ) • (f (k + 1) + f k) = g (k + 1) - g k := by
    simp only [g, Int.negOnePow_succ, Units.val_neg, neg_smul, neg_neg, smul_add, sub_neg_eq_add]
  simp_rw [hterm]
  rw [Finset.sum_Icc_succ_sub hcn g]
  simp only [g, Int.negOnePow_succ, Units.val_neg, neg_smul, neg_neg, sub_neg_eq_add]

end AddCommGroup

section DivisionRing

variable {K : Type*} [DivisionRing K]

/-- Alternating telescoping sum of `(-1 : K) ^ k * (f (k + 1) + f k)` over `Finset.Icc c n` in any
division ring `K` for `c - 1 ≤ n`. -/
theorem sum_Icc_neg_one_zpow_mul_succ_add {c n : ℤ} (hcn : c - 1 ≤ n) (f : ℤ → K) :
    ∑ k ∈ Finset.Icc c n, (-1 : K) ^ k * (f (k + 1) + f k) =
      (-1 : K) ^ n * f (n + 1) + (-1 : K) ^ c * f c := by
  simp_rw [neg_one_zpow_mul_eq_negOnePow_smul]
  exact Finset.sum_Icc_negOnePow_smul_succ_add hcn f

end DivisionRing

end Finset

/-! ### Oriented integer sums -/

namespace Int

section AddCommGroup

variable {M : Type*} [AddCommGroup M]

/-- The oriented integer sum of `f : ℤ → M` from `c` to `n`: equal to `∑ k ∈ Finset.Icc c n, f k`
when `c ≤ n`, and `-∑ k ∈ Finset.Icc (n + 1) (c - 1), f k` when `n < c`. -/
@[expose]
def orientedSum (c n : ℤ) (f : ℤ → M) : M :=
  if c ≤ n then ∑ k ∈ Finset.Icc c n, f k else -∑ k ∈ Finset.Icc (n + 1) (c - 1), f k

/-- Explicit conditional formula for `Int.orientedSum`. -/
theorem orientedSum_def (c n : ℤ) (f : ℤ → M) :
    Int.orientedSum c n f =
      if c ≤ n then ∑ k ∈ Finset.Icc c n, f k else -∑ k ∈ Finset.Icc (n + 1) (c - 1), f k :=
  rfl

@[simp, grind =]
theorem orientedSum_of_le {c n : ℤ} (h : c ≤ n) (f : ℤ → M) :
    Int.orientedSum c n f = ∑ k ∈ Finset.Icc c n, f k := by
  rw [orientedSum_def]
  split_ifs
  rfl

/-- When `c - 1 ≤ n` (including the empty-interval boundary `n = c - 1`), `Int.orientedSum c n f`
agrees with the standard closed-interval sum `∑ k ∈ Finset.Icc c n, f k`. -/
theorem orientedSum_of_sub_one_le {c n : ℤ} (hcn : c - 1 ≤ n) (f : ℤ → M) :
    Int.orientedSum c n f = ∑ k ∈ Finset.Icc c n, f k := by
  by_cases h : c ≤ n
  · exact orientedSum_of_le h f
  · have hEq : n = c - 1 := by omega
    subst hEq
    have hempty : Finset.Icc c (c - 1) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [orientedSum_def]
    split_ifs
    rw [sub_add_cancel, hempty, Finset.sum_empty, neg_zero]

@[simp, grind =]
theorem orientedSum_sub_one (c : ℤ) (f : ℤ → M) :
    Int.orientedSum c (c - 1) f = 0 := by
  rw [orientedSum_of_sub_one_le le_rfl, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- Singleton oriented sum `Int.orientedSum c c f = f c`. -/
@[grind =]
theorem orientedSum_self (c : ℤ) (f : ℤ → M) :
    Int.orientedSum c c f = f c := by
  rw [orientedSum_of_le le_rfl, Finset.Icc_self, Finset.sum_singleton]

/-- When `n < c - 1`, `Int.orientedSum c n f` equals the negated sum over
`Finset.Icc (n + 1) (c - 1)`. -/
theorem orientedSum_of_lt_sub_one {c n : ℤ} (h : n < c - 1) (f : ℤ → M) :
    Int.orientedSum c n f = -∑ k ∈ Finset.Icc (n + 1) (c - 1), f k := by
  rw [orientedSum_def]
  split_ifs with hc
  · omega
  · rfl

/-- `Int.orientedSum` distributes over pointwise addition. -/
theorem orientedSum_add_distrib (c n : ℤ) (f g : ℤ → M) :
    Int.orientedSum c n (fun k ↦ f k + g k) =
      Int.orientedSum c n f + Int.orientedSum c n g := by
  rw [orientedSum_def, orientedSum_def, orientedSum_def]
  split_ifs
  · exact Finset.sum_add_distrib
  · rw [Finset.sum_add_distrib]
    abel

/-- `Int.orientedSum` commutes with pointwise negation. -/
theorem orientedSum_neg (c n : ℤ) (f : ℤ → M) :
    Int.orientedSum c n (fun k ↦ -f k) = -Int.orientedSum c n f := by
  rw [orientedSum_def, orientedSum_def]
  split_ifs
  · rw [Finset.sum_neg_distrib]
  · rw [Finset.sum_neg_distrib]

/-- `Int.orientedSum` distributes over pointwise subtraction. -/
theorem orientedSum_sub_distrib (c n : ℤ) (f g : ℤ → M) :
    Int.orientedSum c n (fun k ↦ f k - g k) =
      Int.orientedSum c n f - Int.orientedSum c n g := by
  simp only [sub_eq_add_neg, orientedSum_add_distrib, orientedSum_neg]

/-- `Int.orientedSum c n f` depends only on the values of `f` on the active integer interval
`Finset.Icc (min c (n + 1)) (max n (c - 1))`. -/
theorem orientedSum_congr {c n : ℤ} {f g : ℤ → M}
    (h : ∀ k ∈ Finset.Icc (min c (n + 1)) (max n (c - 1)), f k = g k) :
    Int.orientedSum c n f = Int.orientedSum c n g := by
  rw [orientedSum_def, orientedSum_def]
  split_ifs with hcn
  · refine Finset.sum_congr rfl fun k hk ↦ h k ?_
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  · congr 1
    refine Finset.sum_congr rfl fun k hk ↦ h k ?_
    simp only [Finset.mem_Icc] at hk ⊢
    omega

/-- **Unconditional oriented telescoping.** For any `c, n : ℤ` (regardless of order) and any
`f : ℤ → M`, the oriented sum of `f (k + 1) - f k` from `c` to `n` equals `f (n + 1) - f c`. -/
theorem orientedSum_succ_sub (c n : ℤ) (f : ℤ → M) :
    Int.orientedSum c n (fun k ↦ f (k + 1) - f k) = f (n + 1) - f c := by
  by_cases hcn : c - 1 ≤ n
  · rw [orientedSum_of_sub_one_le hcn, Finset.sum_Icc_succ_sub hcn]
  · have hlt : n < c - 1 := by omega
    have hrev : (n + 1) - 1 ≤ c - 1 := by omega
    rw [orientedSum_of_lt_sub_one hlt, Finset.sum_Icc_succ_sub hrev, sub_add_cancel, neg_sub]

private lemma orientedSum_add_one (c n : ℤ) (f : ℤ → M) :
    Int.orientedSum c (n + 1) f = Int.orientedSum c n f + f (n + 1) := by
  by_cases hle : c ≤ n
  · have hins : Finset.Icc c (n + 1) = insert (n + 1) (Finset.Icc c n) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : n + 1 ∉ Finset.Icc c n := by simp
    rw [orientedSum_of_le (by omega), orientedSum_of_le hle, hins, Finset.sum_insert hnotmem,
      add_comm]
  · by_cases hEq : n = c - 1
    · subst hEq
      rw [sub_add_cancel, orientedSum_self, orientedSum_sub_one, zero_add]
    · have hlt : n < c - 1 := by omega
      have hins : Finset.Icc (n + 1) (c - 1) = insert (n + 1) (Finset.Icc (n + 2) (c - 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : n + 1 ∉ Finset.Icc (n + 2) (c - 1) := by simp
      rw [orientedSum_def, orientedSum_of_lt_sub_one hlt]
      split_ifs with hc
      · omega
      · have hidx : n + 1 + 1 = n + 2 := by ring
        rw [hidx, hins, Finset.sum_insert hnotmem]
        abel

/-- **Chasles's interval-splitting relation.** For all integers `c, m, n : ℤ`, splitting an
oriented integer sum at `m` satisfies
`Int.orientedSum c m f + Int.orientedSum (m + 1) n f = Int.orientedSum c n f`. -/
theorem orientedSum_add_orientedSum (c m n : ℤ) (f : ℤ → M) :
    Int.orientedSum c m f + Int.orientedSum (m + 1) n f = Int.orientedSum c n f := by
  let F : ℤ → M := fun k ↦ Int.orientedSum 0 (k - 1) f
  have hF (k : ℤ) : f k = F (k + 1) - F k := by
    dsimp only [F]
    have hk : k + 1 - 1 = (k - 1) + 1 := by ring
    rw [hk, orientedSum_add_one, sub_add_cancel]
    abel
  have heval (a b : ℤ) : Int.orientedSum a b f = F (b + 1) - F a := by
    rw [orientedSum_congr (g := fun k ↦ F (k + 1) - F k) (fun k _ ↦ hF k),
      orientedSum_succ_sub]
  rw [heval c m, heval (m + 1) n, heval c n]
  abel

/-- **Unconditional alternating oriented telescoping.** For any `c, n : ℤ` and `f : ℤ → M`,
`Int.orientedSum c n (fun k ↦ (k.negOnePow : ℤ) • (f (k + 1) + f k))` evaluates to
`(n.negOnePow : ℤ) • f (n + 1) + (c.negOnePow : ℤ) • f c`. -/
theorem orientedSum_negOnePow_smul_succ_add (c n : ℤ) (f : ℤ → M) :
    Int.orientedSum c n (fun k ↦ (k.negOnePow : ℤ) • (f (k + 1) + f k)) =
      (n.negOnePow : ℤ) • f (n + 1) + (c.negOnePow : ℤ) • f c := by
  let g : ℤ → M := fun k ↦ -((k.negOnePow : ℤ) • f k)
  have hterm (k : ℤ) : (k.negOnePow : ℤ) • (f (k + 1) + f k) = g (k + 1) - g k := by
    simp only [g, Int.negOnePow_succ, Units.val_neg, neg_smul, neg_neg, smul_add, sub_neg_eq_add]
  simp_rw [hterm]
  rw [orientedSum_succ_sub c n g]
  simp only [g, Int.negOnePow_succ, Units.val_neg, neg_smul, neg_neg, sub_neg_eq_add]

end AddCommGroup

section DistribSMul

variable {R M : Type*} [AddCommGroup M] [DistribSMul R M]

/-- `Int.orientedSum` commutes with any distributive scalar action. -/
theorem orientedSum_smul (c n : ℤ) (r : R) (f : ℤ → M) :
    Int.orientedSum c n (fun k ↦ r • f k) = r • Int.orientedSum c n f := by
  rw [orientedSum_def, orientedSum_def]
  split_ifs
  · exact Finset.smul_sum.symm
  · rw [smul_neg, Finset.smul_sum]

end DistribSMul

section Ring

variable {R : Type*} [Ring R]

/-- Left multiplication distributes over `Int.orientedSum` in any ring `R`. -/
theorem mul_orientedSum (c n : ℤ) (a : R) (f : ℤ → R) :
    a * Int.orientedSum c n f = Int.orientedSum c n (fun k ↦ a * f k) := by
  rw [orientedSum_def, orientedSum_def]
  split_ifs
  · rw [Finset.mul_sum]
  · rw [mul_neg, Finset.mul_sum]

/-- Right multiplication distributes over `Int.orientedSum` in any ring `R`. -/
theorem orientedSum_mul (c n : ℤ) (f : ℤ → R) (a : R) :
    Int.orientedSum c n f * a = Int.orientedSum c n (fun k ↦ f k * a) := by
  rw [orientedSum_def, orientedSum_def]
  split_ifs
  · rw [Finset.sum_mul]
  · rw [neg_mul, Finset.sum_mul]

end Ring

section DivisionRing

variable {K : Type*} [DivisionRing K]

/-- **Unconditional alternating oriented telescoping in a division ring.** For any `c, n : ℤ` and
`f : ℤ → K`, `Int.orientedSum c n (fun k ↦ (-1 : K) ^ k * (f (k + 1) + f k))` equals
`(-1 : K) ^ n * f (n + 1) + (-1 : K) ^ c * f c`. -/
theorem orientedSum_neg_one_zpow_mul_succ_add (c n : ℤ) (f : ℤ → K) :
    Int.orientedSum c n (fun k ↦ (-1 : K) ^ k * (f (k + 1) + f k)) =
      (-1 : K) ^ n * f (n + 1) + (-1 : K) ^ c * f c := by
  simp_rw [neg_one_zpow_mul_eq_negOnePow_smul]
  exact orientedSum_negOnePow_smul_succ_add c n f

end DivisionRing

end Int

/-! ### Two-sided Lucas sequences over a field -/

namespace LinearRecurrence

variable {K : Type*} [Field K]

/-- The two-sided Lucas sequence of the first kind `U_k(p, q)` indexed by `ℤ` over a field `K`,
agreeing with `lucasU p q n` for `n : ℕ` and equal to `-lucasU p q (n + 1) / q ^ (n + 1)` at
`Int.negSucc n = -(n + 1)`. -/
@[expose]
def lucasUZ (p q : K) : ℤ → K
  | Int.ofNat n => lucasU p q n
  | Int.negSucc n => -lucasU p q (n + 1) / q ^ (n + 1)

/-- The two-sided Lucas sequence of the second kind `V_k(p, q)` indexed by `ℤ` over a field `K`,
agreeing with `lucasV p q n` for `n : ℕ` and equal to `lucasV p q (n + 1) / q ^ (n + 1)` at
`Int.negSucc n = -(n + 1)`. -/
@[expose]
def lucasVZ (p q : K) : ℤ → K
  | Int.ofNat n => lucasV p q n
  | Int.negSucc n => lucasV p q (n + 1) / q ^ (n + 1)

/-- Explicit `Int` constructor case-split formula for `lucasUZ`. -/
theorem lucasUZ_def (p q : K) (k : ℤ) :
    lucasUZ p q k = match k with
      | Int.ofNat n => lucasU p q n
      | Int.negSucc n => -lucasU p q (n + 1) / q ^ (n + 1) := by
  cases k <;> rfl

/-- Explicit `Int` constructor case-split formula for `lucasVZ`. -/
theorem lucasVZ_def (p q : K) (k : ℤ) :
    lucasVZ p q k = match k with
      | Int.ofNat n => lucasV p q n
      | Int.negSucc n => lucasV p q (n + 1) / q ^ (n + 1) := by
  cases k <;> rfl

@[simp, grind =]
theorem lucasUZ_natCast (p q : K) (n : ℕ) : lucasUZ p q n = lucasU p q n :=
  rfl

@[simp, grind =]
theorem lucasVZ_natCast (p q : K) (n : ℕ) : lucasVZ p q n = lucasV p q n :=
  rfl

@[simp, grind =]
theorem lucasUZ_zero (p q : K) : lucasUZ p q 0 = 0 :=
  rfl

@[simp, grind =]
theorem lucasUZ_one (p q : K) : lucasUZ p q 1 = 1 :=
  rfl

@[simp, grind =]
theorem lucasVZ_zero (p q : K) : lucasVZ p q 0 = 2 :=
  rfl

@[simp, grind =]
theorem lucasVZ_one (p q : K) : lucasVZ p q 1 = p :=
  rfl

/-- Evaluation of `lucasUZ` at a negated natural index `-n` (`n : ℕ`). -/
theorem lucasUZ_neg_natCast (p q : K) (n : ℕ) :
    lucasUZ p q (-n) = -lucasU p q n / q ^ n := by
  cases n with
  | zero => simp
  | succ m => rfl

/-- Evaluation of `lucasVZ` at a negated natural index `-n` (`n : ℕ`). -/
theorem lucasVZ_neg_natCast (p q : K) (n : ℕ) :
    lucasVZ p q (-n) = lucasV p q n / q ^ n := by
  cases n with
  | zero => simp
  | succ m => rfl

/-- **Negative-index reflection for `lucasUZ`.** When `q ≠ 0`,
`lucasUZ p q (-k) = -lucasUZ p q k / q ^ k` for all `k : ℤ`. -/
theorem lucasUZ_neg {p q : K} (hq : q ≠ 0) (k : ℤ) :
    lucasUZ p q (-k) = -lucasUZ p q k / q ^ k := by
  cases k with
  | ofNat n =>
    change lucasUZ p q (-(n : ℤ)) = -lucasUZ p q (n : ℤ) / q ^ (n : ℤ)
    rw [lucasUZ_neg_natCast, lucasUZ_natCast, zpow_natCast]
  | negSucc n =>
    have hpow : q ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hq
    change lucasU p q (n + 1) = -(-lucasU p q (n + 1) / q ^ (n + 1)) / q ^ Int.negSucc n
    rw [zpow_negSucc, div_inv_eq_mul, neg_div, neg_neg, div_mul_cancel₀ _ hpow]

/-- **Negative-index reflection for `lucasVZ`.** When `q ≠ 0`,
`lucasVZ p q (-k) = lucasVZ p q k / q ^ k` for all `k : ℤ`. -/
theorem lucasVZ_neg {p q : K} (hq : q ≠ 0) (k : ℤ) :
    lucasVZ p q (-k) = lucasVZ p q k / q ^ k := by
  cases k with
  | ofNat n =>
    change lucasVZ p q (-(n : ℤ)) = lucasVZ p q (n : ℤ) / q ^ (n : ℤ)
    rw [lucasVZ_neg_natCast, lucasVZ_natCast, zpow_natCast]
  | negSucc n =>
    have hpow : q ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hq
    change lucasV p q (n + 1) = (lucasV p q (n + 1) / q ^ (n + 1)) / q ^ Int.negSucc n
    rw [zpow_negSucc, div_inv_eq_mul, div_mul_cancel₀ _ hpow]

/-- **Two-sided recurrence for `lucasUZ` (two-step form).** When `q ≠ 0`,
`lucasUZ p q (k + 2) = p * lucasUZ p q (k + 1) - q * lucasUZ p q k` for all `k : ℤ`. -/
theorem lucasUZ_add_two {p q : K} (hq : q ≠ 0) (k : ℤ) :
    lucasUZ p q (k + 2) = p * lucasUZ p q (k + 1) - q * lucasUZ p q k := by
  cases k with
  | ofNat n =>
    exact lucasU_add_two p q n
  | negSucc m =>
    rcases m with _ | _ | n
    · change lucasUZ p q 1 = p * lucasUZ p q 0 - q * (-lucasU p q 1 / q ^ 1)
      simp only [lucasUZ_one, lucasUZ_zero, lucasU_one, pow_one, mul_zero, zero_sub]
      field_simp
    · change lucasUZ p q 0 = p * (-lucasU p q 1 / q ^ 1) - q * (-lucasU p q (0 + 2) / q ^ 2)
      rw [lucasUZ_zero, lucasU_add_two, lucasU_zero, lucasU_one]
      field_simp
      ring
    · have hk2 : Int.negSucc (n + 2) + 2 = -((n + 1 : ℕ) : ℤ) := by omega
      have hk1 : Int.negSucc (n + 2) + 1 = -((n + 2 : ℕ) : ℤ) := by omega
      have hk0 : Int.negSucc (n + 2) = -((n + 3 : ℕ) : ℤ) := by omega
      rw [hk2, hk1, hk0, lucasUZ_neg_natCast, lucasUZ_neg_natCast, lucasUZ_neg_natCast,
        lucasU_add_two p q (n + 1)]
      have hpow : q ^ n ≠ 0 := pow_ne_zero n hq
      field_simp
      ring

/-- **Two-sided recurrence for `lucasUZ` (one-step shifted form).** When `q ≠ 0`,
`lucasUZ p q (k + 1) = p * lucasUZ p q k - q * lucasUZ p q (k - 1)` for all `k : ℤ`. -/
theorem lucasUZ_add_one {p q : K} (hq : q ≠ 0) (k : ℤ) :
    lucasUZ p q (k + 1) = p * lucasUZ p q k - q * lucasUZ p q (k - 1) := by
  simpa only [sub_add_cancel, show k - 1 + 2 = k + 1 by ring] using
    lucasUZ_add_two (p := p) hq (k - 1)

/-- **Two-sided recurrence for `lucasVZ` (two-step form).** When `q ≠ 0`,
`lucasVZ p q (k + 2) = p * lucasVZ p q (k + 1) - q * lucasVZ p q k` for all `k : ℤ`. -/
theorem lucasVZ_add_two {p q : K} (hq : q ≠ 0) (k : ℤ) :
    lucasVZ p q (k + 2) = p * lucasVZ p q (k + 1) - q * lucasVZ p q k := by
  cases k with
  | ofNat n =>
    exact lucasV_add_two p q n
  | negSucc m =>
    rcases m with _ | _ | n
    · change lucasVZ p q 1 = p * lucasVZ p q 0 - q * (lucasV p q 1 / q ^ 1)
      simp only [lucasVZ_one, lucasVZ_zero, lucasV_one, pow_one]
      field_simp
      ring
    · change lucasVZ p q 0 = p * (lucasV p q 1 / q ^ 1) - q * (lucasV p q (0 + 2) / q ^ 2)
      rw [lucasVZ_zero, lucasV_add_two, lucasV_zero, lucasV_one]
      field_simp
      ring
    · have hk2 : Int.negSucc (n + 2) + 2 = -((n + 1 : ℕ) : ℤ) := by omega
      have hk1 : Int.negSucc (n + 2) + 1 = -((n + 2 : ℕ) : ℤ) := by omega
      have hk0 : Int.negSucc (n + 2) = -((n + 3 : ℕ) : ℤ) := by omega
      rw [hk2, hk1, hk0, lucasVZ_neg_natCast, lucasVZ_neg_natCast, lucasVZ_neg_natCast,
        lucasV_add_two p q (n + 1)]
      have hpow : q ^ n ≠ 0 := pow_ne_zero n hq
      field_simp
      ring

/-- **Two-sided recurrence for `lucasVZ` (one-step shifted form).** When `q ≠ 0`,
`lucasVZ p q (k + 1) = p * lucasVZ p q k - q * lucasVZ p q (k - 1)` for all `k : ℤ`. -/
theorem lucasVZ_add_one {p q : K} (hq : q ≠ 0) (k : ℤ) :
    lucasVZ p q (k + 1) = p * lucasVZ p q k - q * lucasVZ p q (k - 1) := by
  simpa only [sub_add_cancel, show k - 1 + 2 = k + 1 by ring] using
    lucasVZ_add_two (p := p) hq (k - 1)

/-- Two-sided uniqueness principle: when `q ≠ 0`, any two integer sequences satisfying
`u (k + 2) = p * u (k + 1) - q * u k` for all `k : ℤ` that agree at `0` and `1` agree everywhere
on `ℤ`. -/
private theorem eq_of_twoSided_orderTwo (p : K) {q : K} (hq : q ≠ 0) (u v : ℤ → K)
    (hu : ∀ k : ℤ, u (k + 2) = p * u (k + 1) - q * u k)
    (hv : ∀ k : ℤ, v (k + 2) = p * v (k + 1) - q * v k)
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) : ∀ k : ℤ, u k = v k := by
  let d : ℤ → K := fun k ↦ u k - v k
  have hd (k : ℤ) : d (k + 2) = p * d (k + 1) - q * d k := by
    simp only [d, hu k, hv k]
    ring
  have hd0 : d 0 = 0 := sub_eq_zero.mpr h0
  have hd1 : d 1 = 0 := sub_eq_zero.mpr h1
  have hfwd : ∀ n : ℕ, d n = 0 ∧ d ((n : ℤ) + 1) = 0 := by
    intro n
    induction n with
    | zero => exact ⟨hd0, by simpa using hd1⟩
    | succ n ih =>
      refine ⟨by simpa [Nat.cast_add] using ih.2, ?_⟩
      have hstep := hd n
      have hidx : ((n + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 2 := by push_cast; ring
      rw [hidx, hstep, ih.1, ih.2]
      ring
  have hbwd : ∀ n : ℕ, d (-n) = 0 ∧ d (-(n : ℤ) + 1) = 0 := by
    intro n
    induction n with
    | zero => exact ⟨by simpa using hd0, by simpa using hd1⟩
    | succ n ih =>
      have hmid : d (-(n + 1 : ℕ) + 1) = 0 := by
        have hidx : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by push_cast; ring
        rw [hidx, ih.1]
      refine ⟨?_, hmid⟩
      have hstep := hd (-(n + 1 : ℕ))
      have hidx2 : -((n + 1 : ℕ) : ℤ) + 2 = -(n : ℤ) + 1 := by push_cast; ring
      rw [hidx2, hmid, ih.2, mul_zero, zero_sub, zero_eq_neg, mul_eq_zero] at hstep
      exact hstep.resolve_left hq
  intro k
  refine sub_eq_zero.mp ?_
  cases k with
  | ofNat n => exact (hfwd n).1
  | negSucc n => exact (hbwd (n + 1)).1

/-- **Symmetric companion expression for `lucasVZ`.** When `q ≠ 0`,
`lucasVZ p q k = lucasUZ p q (k + 1) - q * lucasUZ p q (k - 1)` for all `k : ℤ`. -/
theorem lucasVZ_eq_sub {p q : K} (hq : q ≠ 0) (k : ℤ) :
    lucasVZ p q k = lucasUZ p q (k + 1) - q * lucasUZ p q (k - 1) := by
  refine eq_of_twoSided_orderTwo p hq (lucasVZ p q)
    (fun j ↦ lucasUZ p q (j + 1) - q * lucasUZ p q (j - 1))
    (lucasVZ_add_two hq) (fun j ↦ ?_) ?_ ?_ k
  · have h1 := lucasUZ_add_two (p := p) hq (j + 1)
    have h2 := lucasUZ_add_two (p := p) hq (j - 1)
    have i1 : j + 1 + 2 = j + 2 + 1 := by ring
    have i2 : j - 1 + 2 = j + 2 - 1 := by ring
    have i3 : j - 1 + 1 = j + 1 - 1 := by ring
    rw [i1] at h1
    rw [i2, i3] at h2
    linear_combination h1 - q * h2
  · have hm1 : (0 : ℤ) - 1 = -((1 : ℕ) : ℤ) := by norm_num
    rw [zero_add, hm1, lucasVZ_zero, lucasUZ_one, lucasUZ_neg_natCast, lucasU_one, pow_one]
    field_simp
    ring
  · have h2 : (1 : ℤ) + 1 = ((0 + 2 : ℕ) : ℤ) := by norm_num
    rw [sub_self, h2, lucasVZ_one, lucasUZ_natCast, lucasU_add_two, lucasU_zero, lucasU_one,
      lucasUZ_zero]
    ring

/-- **One-step companion expression for `lucasVZ`.** When `q ≠ 0`,
`lucasVZ p q k = p * lucasUZ p q k - 2 * q * lucasUZ p q (k - 1)` for all `k : ℤ`. -/
theorem lucasVZ_eq_mul_sub {p q : K} (hq : q ≠ 0) (k : ℤ) :
    lucasVZ p q k = p * lucasUZ p q k - 2 * q * lucasUZ p q (k - 1) := by
  rw [lucasVZ_eq_sub hq k, lucasUZ_add_one hq k]
  ring

/-- **Companion linear relation for `2 * U_{k + 1}`.** When `q ≠ 0`,
`2 * lucasUZ p q (k + 1) = p * lucasUZ p q k + lucasVZ p q k` for all `k : ℤ`. -/
theorem two_mul_lucasUZ_add_one {p q : K} (hq : q ≠ 0) (k : ℤ) :
    2 * lucasUZ p q (k + 1) = p * lucasUZ p q k + lucasVZ p q k := by
  rw [lucasVZ_eq_mul_sub hq k, lucasUZ_add_one hq k]
  ring

/-- **Symmetric discriminant-linear relation for `lucasUZ`.** When `q ≠ 0`,
`(p ^ 2 - 4 * q) * lucasUZ p q k = lucasVZ p q (k + 1) - q * lucasVZ p q (k - 1)` for all
`k : ℤ`. -/
theorem discriminant_mul_lucasUZ_eq_sub {p q : K} (hq : q ≠ 0) (k : ℤ) :
    (p ^ 2 - 4 * q) * lucasUZ p q k = lucasVZ p q (k + 1) - q * lucasVZ p q (k - 1) := by
  have hV1 := lucasVZ_eq_mul_sub (p := p) hq (k + 1)
  have hVm1 := lucasVZ_eq_sub (p := p) hq (k - 1)
  have hU1 := lucasUZ_add_one (p := p) hq k
  have hUm1 := lucasUZ_add_one (p := p) hq (k - 1)
  have i1 : k + 1 - 1 = k := by ring
  have i2 : k - 1 + 1 = k := by ring
  rw [i1] at hV1
  rw [i2] at hVm1 hUm1
  linear_combination -hV1 + q * hVm1 - p * hU1 - q * hUm1

/-- **One-step discriminant-linear relation for `lucasUZ`.** When `q ≠ 0`,
`(p ^ 2 - 4 * q) * lucasUZ p q k = 2 * lucasVZ p q (k + 1) - p * lucasVZ p q k` for all `k : ℤ`. -/
theorem discriminant_mul_lucasUZ_eq_mul_sub {p q : K} (hq : q ≠ 0) (k : ℤ) :
    (p ^ 2 - 4 * q) * lucasUZ p q k = 2 * lucasVZ p q (k + 1) - p * lucasVZ p q k := by
  have h1 := discriminant_mul_lucasUZ_eq_sub (p := p) hq k
  have h2 := lucasVZ_add_one (p := p) hq k
  linear_combination h1 - h2

/-- **Two-sided quadratic discriminant identity.** When `q ≠ 0`,
`lucasVZ p q k ^ 2 - (p ^ 2 - 4 * q) * lucasUZ p q k ^ 2 = 4 * q ^ k` for all `k : ℤ`. -/
theorem lucasVZ_sq_sub_discriminant_mul_lucasUZ_sq {p q : K} (hq : q ≠ 0) (k : ℤ) :
    lucasVZ p q k ^ 2 - (p ^ 2 - 4 * q) * lucasUZ p q k ^ 2 = 4 * q ^ k := by
  cases k with
  | ofNat n =>
    change lucasVZ p q (n : ℤ) ^ 2 - (p ^ 2 - 4 * q) * lucasUZ p q (n : ℤ) ^ 2 = 4 * q ^ (n : ℤ)
    rw [lucasVZ_natCast, lucasUZ_natCast, zpow_natCast]
    exact lucasV_sq_sub_discriminant_mul_lucasU_sq p q n
  | negSucc n =>
    change (lucasV p q (n + 1) / q ^ (n + 1)) ^ 2 -
        (p ^ 2 - 4 * q) * (-lucasU p q (n + 1) / q ^ (n + 1)) ^ 2 =
      4 * q ^ Int.negSucc n
    have hdisc := lucasV_sq_sub_discriminant_mul_lucasU_sq p q (n + 1)
    have hpow : q ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hq
    rw [zpow_negSucc, div_pow, neg_div, neg_sq, div_pow, mul_div_assoc', ← sub_div, hdisc]
    field_simp

/-! ### Two-sided Binet formulas -/

private theorem zpow_add_two_eq {τ : K} (σ : K) (hτ : τ ≠ 0) (k : ℤ) :
    τ ^ (k + 2) = (τ + σ) * τ ^ (k + 1) - τ * σ * τ ^ k := by
  rw [zpow_add₀ hτ k 2, zpow_add₀ hτ k 1, zpow_two, zpow_one]
  ring

/-- **Division-free two-sided Binet formula for `lucasUZ`.** For nonzero `τ, σ : K` and all
`k : ℤ`, `(τ - σ) * lucasUZ (τ + σ) (τ * σ) k = τ ^ k - σ ^ k`. -/
theorem sub_mul_lucasUZ_eq_sub_zpow {τ σ : K} (hτ : τ ≠ 0) (hσ : σ ≠ 0) (k : ℤ) :
    (τ - σ) * lucasUZ (τ + σ) (τ * σ) k = τ ^ k - σ ^ k := by
  have hq : τ * σ ≠ 0 := mul_ne_zero hτ hσ
  refine eq_of_twoSided_orderTwo (τ + σ) hq
    (fun j ↦ (τ - σ) * lucasUZ (τ + σ) (τ * σ) j)
    (fun j ↦ τ ^ j - σ ^ j)
    (fun j ↦ by rw [lucasUZ_add_two hq j]; ring)
    (fun j ↦ by rw [zpow_add_two_eq σ hτ j, zpow_add_two_eq τ hσ j]; ring)
    (by simp) (by simp) k

/-- **Two-sided Binet formula for `lucasUZ` with distinct nonzero roots.** For nonzero `τ, σ : K`
with `τ ≠ σ` and all `k : ℤ`, `lucasUZ (τ + σ) (τ * σ) k = (τ ^ k - σ ^ k) / (τ - σ)`. -/
theorem lucasUZ_eq_div_zpow {τ σ : K} (hτ : τ ≠ 0) (hσ : σ ≠ 0) (hne : τ ≠ σ) (k : ℤ) :
    lucasUZ (τ + σ) (τ * σ) k = (τ ^ k - σ ^ k) / (τ - σ) := by
  rw [eq_div_iff (sub_ne_zero.mpr hne), mul_comm, sub_mul_lucasUZ_eq_sub_zpow hτ hσ k]

/-- **Two-sided Binet formula for `lucasVZ`.** For nonzero `τ, σ : K` and all `k : ℤ`,
`lucasVZ (τ + σ) (τ * σ) k = τ ^ k + σ ^ k`. -/
theorem lucasVZ_eq_add_zpow {τ σ : K} (hτ : τ ≠ 0) (hσ : σ ≠ 0) (k : ℤ) :
    lucasVZ (τ + σ) (τ * σ) k = τ ^ k + σ ^ k := by
  have hq : τ * σ ≠ 0 := mul_ne_zero hτ hσ
  refine eq_of_twoSided_orderTwo (τ + σ) hq
    (lucasVZ (τ + σ) (τ * σ))
    (fun j ↦ τ ^ j + σ ^ j)
    (lucasVZ_add_two hq)
    (fun j ↦ by rw [zpow_add_two_eq σ hτ j, zpow_add_two_eq τ hσ j]; ring)
    (by norm_num) (by simp) k

/-! ### Two-sided addition and subtraction laws -/

/-- Any two-sided solution `u` of `u (j + 2) = p * u (j + 1) - q * u j` (`q ≠ 0`) satisfies the
symmetric step relation `u (n + m) = lucasVZ p q m * u n - q ^ m * u (n - m)` for all `n, m : ℤ`. -/
private theorem add_step_eq_lucasVZ_mul_sub {p q : K} (hq : q ≠ 0) {u : ℤ → K}
    (hu : ∀ j : ℤ, u (j + 2) = p * u (j + 1) - q * u j) (n m : ℤ) :
    u (n + m) = lucasVZ p q m * u n - q ^ m * u (n - m) := by
  suffices h : u (n + m) + q ^ m * u (n - m) = lucasVZ p q m * u n by
    linear_combination h
  refine eq_of_twoSided_orderTwo p hq
    (fun j ↦ u (n + j) + q ^ j * u (n - j))
    (fun j ↦ lucasVZ p q j * u n)
    (fun j ↦ ?_)
    (fun j ↦ by rw [lucasVZ_add_two hq j]; ring)
    ?_ ?_ m
  · have hfwd : u (n + (j + 2)) = p * u (n + (j + 1)) - q * u (n + j) := by
      simpa only [← add_assoc] using hu (n + j)
    have hbwd := hu (n - j - 2)
    have idx1 : n - j - 2 + 2 = n - j := by ring
    have idx2 : n - j - 2 + 1 = n - (j + 1) := by ring
    have idx3 : n - j - 2 = n - (j + 2) := by ring
    rw [idx1, idx2, idx3] at hbwd
    have hq1 : q ^ (j + 1) = q ^ j * q := zpow_add_one₀ hq j
    have hq2 : q ^ (j + 2) = q ^ j * (q * q) := by rw [zpow_add₀ hq j 2, zpow_two]
    rw [hq1, hq2, hfwd]
    linear_combination q ^ j * q * hbwd
  · simp [two_mul]
  · have hu1 := hu (n - 1)
    have idx1 : n - 1 + 2 = n + 1 := by ring
    have idx2 : n - 1 + 1 = n := by ring
    rw [idx1, idx2] at hu1
    rw [zpow_one, lucasVZ_one]
    linear_combination hu1

/-- Any two-sided solution `u` of `u (j + 2) = p * u (j + 1) - q * u j` (`q ≠ 0`) satisfies the
symmetric difference relation
`u (n + m) - q ^ m * u (n - m) = lucasUZ p q m * (u (n + 1) - q * u (n - 1))` for all
`n, m : ℤ`. -/
private theorem sub_step_eq {p q : K} (hq : q ≠ 0) {u : ℤ → K}
    (hu : ∀ j : ℤ, u (j + 2) = p * u (j + 1) - q * u j) (n m : ℤ) :
    u (n + m) - q ^ m * u (n - m) = lucasUZ p q m * (u (n + 1) - q * u (n - 1)) := by
  refine eq_of_twoSided_orderTwo p hq
    (fun j ↦ u (n + j) - q ^ j * u (n - j))
    (fun j ↦ lucasUZ p q j * (u (n + 1) - q * u (n - 1)))
    (fun j ↦ ?_)
    (fun j ↦ by rw [lucasUZ_add_two hq j]; ring)
    (by simp) (by simp) m
  have hfwd : u (n + (j + 2)) = p * u (n + (j + 1)) - q * u (n + j) := by
    simpa only [← add_assoc] using hu (n + j)
  have hbwd := hu (n - j - 2)
  have idx1 : n - j - 2 + 2 = n - j := by ring
  have idx2 : n - j - 2 + 1 = n - (j + 1) := by ring
  have idx3 : n - j - 2 = n - (j + 2) := by ring
  rw [idx1, idx2, idx3] at hbwd
  have hq1 : q ^ (j + 1) = q ^ j * q := zpow_add_one₀ hq j
  have hq2 : q ^ (j + 2) = q ^ j * (q * q) := by rw [zpow_add₀ hq j 2, zpow_two]
  rw [hq1, hq2, hfwd]
  linear_combination -q ^ j * q * hbwd

/-- **Two-sided addition identity for `lucasUZ`.** When `q ≠ 0`,
`lucasUZ p q (n + m) + q ^ m * lucasUZ p q (n - m) = lucasVZ p q m * lucasUZ p q n` for all
`n, m : ℤ`. -/
theorem lucasUZ_add_add_zpow_mul_sub {p q : K} (hq : q ≠ 0) (n m : ℤ) :
    lucasUZ p q (n + m) + q ^ m * lucasUZ p q (n - m) = lucasVZ p q m * lucasUZ p q n := by
  have h := add_step_eq_lucasVZ_mul_sub (p := p) hq (lucasUZ_add_two hq) n m
  linear_combination h

/-- **Two-sided addition identity for `lucasVZ`.** When `q ≠ 0`,
`lucasVZ p q (n + m) + q ^ m * lucasVZ p q (n - m) = lucasVZ p q m * lucasVZ p q n` for all
`n, m : ℤ`. -/
theorem lucasVZ_add_add_zpow_mul_sub {p q : K} (hq : q ≠ 0) (n m : ℤ) :
    lucasVZ p q (n + m) + q ^ m * lucasVZ p q (n - m) = lucasVZ p q m * lucasVZ p q n := by
  have h := add_step_eq_lucasVZ_mul_sub (p := p) hq (lucasVZ_add_two hq) n m
  linear_combination h

/-- **Two-sided subtraction identity for `lucasUZ`.** When `q ≠ 0`,
`lucasUZ p q (n + m) - q ^ m * lucasUZ p q (n - m) = lucasUZ p q m * lucasVZ p q n` for all
`n, m : ℤ`. -/
theorem lucasUZ_add_sub_zpow_mul_sub {p q : K} (hq : q ≠ 0) (n m : ℤ) :
    lucasUZ p q (n + m) - q ^ m * lucasUZ p q (n - m) = lucasUZ p q m * lucasVZ p q n := by
  rw [sub_step_eq hq (lucasUZ_add_two hq) n m, ← lucasVZ_eq_sub hq n]

/-- **Two-sided subtraction identity for `lucasVZ`.** When `q ≠ 0`,
`lucasVZ p q (n + m) - q ^ m * lucasVZ p q (n - m)` equals
`(p ^ 2 - 4 * q) * lucasUZ p q m * lucasUZ p q n` for all `n, m : ℤ`. -/
theorem lucasVZ_add_sub_zpow_mul_sub {p q : K} (hq : q ≠ 0) (n m : ℤ) :
    lucasVZ p q (n + m) - q ^ m * lucasVZ p q (n - m) =
      (p ^ 2 - 4 * q) * lucasUZ p q m * lucasUZ p q n := by
  rw [sub_step_eq hq (lucasVZ_add_two hq) n m, ← discriminant_mul_lucasUZ_eq_sub hq n]
  ring

/-! ### Index-multiplication and square-root-of-`-1` twist laws -/

private theorem mul_index_recurrence {p q : K} (hq : q ≠ 0) {u : ℤ → K}
    (hu : ∀ j : ℤ, u (j + 2) = p * u (j + 1) - q * u j) (m k : ℤ) :
    u (m * (k + 2)) = lucasVZ p q m * u (m * (k + 1)) - q ^ m * u (m * k) := by
  have h := add_step_eq_lucasVZ_mul_sub (p := p) hq hu (m * (k + 1)) m
  have idx1 : m * (k + 1) + m = m * (k + 2) := by ring
  have idx2 : m * (k + 1) - m = m * k := by ring
  rwa [idx1, idx2] at h

/-- **Index-multiplication law for `lucasUZ`.** When `q ≠ 0`,
`lucasUZ p q m * lucasUZ (lucasVZ p q m) (q ^ m) k = lucasUZ p q (m * k)` for all `m, k : ℤ`. -/
theorem lucasUZ_mul_eq {p q : K} (hq : q ≠ 0) (m k : ℤ) :
    lucasUZ p q m * lucasUZ (lucasVZ p q m) (q ^ m) k = lucasUZ p q (m * k) := by
  have hqm : q ^ m ≠ 0 := zpow_ne_zero m hq
  refine eq_of_twoSided_orderTwo (lucasVZ p q m) hqm
    (fun j ↦ lucasUZ p q m * lucasUZ (lucasVZ p q m) (q ^ m) j)
    (fun j ↦ lucasUZ p q (m * j))
    (fun j ↦ by rw [lucasUZ_add_two hqm j]; ring)
    (mul_index_recurrence (p := p) hq (lucasUZ_add_two hq) m)
    (by simp) (by simp) k

/-- **Index-multiplication law for `lucasVZ`.** When `q ≠ 0`,
`lucasVZ (lucasVZ p q m) (q ^ m) k = lucasVZ p q (m * k)` for all `m, k : ℤ`. -/
theorem lucasVZ_mul_eq {p q : K} (hq : q ≠ 0) (m k : ℤ) :
    lucasVZ (lucasVZ p q m) (q ^ m) k = lucasVZ p q (m * k) := by
  have hqm : q ^ m ≠ 0 := zpow_ne_zero m hq
  refine eq_of_twoSided_orderTwo (lucasVZ p q m) hqm
    (lucasVZ (lucasVZ p q m) (q ^ m))
    (fun j ↦ lucasVZ p q (m * j))
    (lucasVZ_add_two hqm)
    (mul_index_recurrence (p := p) hq (lucasVZ_add_two hq) m)
    (by simp) (by simp) k

private theorem twist_sq_eq_neg_one_recurrence {s w : K} (hs : s ^ 2 = -1) {v : ℤ → K}
    (hv : ∀ j : ℤ, v (j + 2) = w * v (j + 1) - 1 * v j) (c j : ℤ) :
    s ^ (j + 2 + c) * v (j + 2) =
      s * w * (s ^ (j + 1 + c) * v (j + 1)) - (-1) * (s ^ (j + c) * v j) := by
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hs
    exact one_ne_zero (neg_eq_zero.mp hs.symm)
  have hss : s * s = -1 := by simpa [sq] using hs
  have h1 : s ^ (j + 1 + c) = s ^ (j + c) * s := by
    rw [show j + 1 + c = j + c + 1 by ring, zpow_add_one₀ hs0]
  have h2 : s ^ (j + 2 + c) = s ^ (j + c) * -1 := by
    rw [show j + 2 + c = j + c + 2 by ring, zpow_add₀ hs0 (j + c) 2, zpow_two, hss]
  rw [h1, h2, hv j]
  linear_combination s ^ (j + c) * w * v (j + 1) * (-hss)

/-- **Square-root-of-`-1` twist law for `lucasUZ`.** If `s ^ 2 = -1` in `K`, then
`lucasUZ (s * w) (-1) k = s ^ (k - 1) * lucasUZ w 1 k` for all `k : ℤ`. -/
theorem lucasUZ_twist_sq_eq_neg_one {s w : K} (hs : s ^ 2 = -1) (k : ℤ) :
    lucasUZ (s * w) (-1) k = s ^ (k - 1) * lucasUZ w 1 k := by
  have hneg1 : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  refine eq_of_twoSided_orderTwo (s * w) hneg1
    (lucasUZ (s * w) (-1))
    (fun j ↦ s ^ (j - 1) * lucasUZ w 1 j)
    (lucasUZ_add_two hneg1)
    (fun j ↦ by
      simpa only [sub_eq_add_neg] using
        twist_sq_eq_neg_one_recurrence (w := w) hs (lucasUZ_add_two one_ne_zero) (-1) j)
    (by simp) (by simp) k

/-- **Square-root-of-`-1` twist law for `lucasVZ`.** If `s ^ 2 = -1` in `K`, then
`lucasVZ (s * w) (-1) k = s ^ k * lucasVZ w 1 k` for all `k : ℤ`. -/
theorem lucasVZ_twist_sq_eq_neg_one {s w : K} (hs : s ^ 2 = -1) (k : ℤ) :
    lucasVZ (s * w) (-1) k = s ^ k * lucasVZ w 1 k := by
  have hneg1 : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  refine eq_of_twoSided_orderTwo (s * w) hneg1
    (lucasVZ (s * w) (-1))
    (fun j ↦ s ^ j * lucasVZ w 1 j)
    (lucasVZ_add_two hneg1)
    (fun j ↦ by
      simpa only [add_zero] using
        twist_sq_eq_neg_one_recurrence (w := w) hs (lucasVZ_add_two one_ne_zero) 0 j)
    (by simp) (by simp) k

/-! ### Benchmark evaluations on `ℚ` at negative indices -/

/-- Negative-direction oriented sum benchmark: summing `k ↦ (k : ℚ)` from `c = 0` to `n = -3`
evaluates `-((-2) + (-1)) = 3`. -/
example : Int.orientedSum 0 (-3) (fun k : ℤ ↦ (k : ℚ)) = 3 := by
  rw [Int.orientedSum_of_lt_sub_one (by decide : (-3 : ℤ) < 0 - 1)]
  have hIcc : Finset.Icc (-3 + 1 : ℤ) (0 - 1 : ℤ) = {-2, -1} := by decide
  rw [hIcc]
  norm_num

/-- Negative-direction oriented telescoping benchmark at `c = 0, n = -3` on `ℚ`. -/
example :
    Int.orientedSum 0 (-3) (fun k : ℤ ↦ ((k + 1 : ℤ) : ℚ) ^ 2 - (k : ℚ) ^ 2) = 4 := by
  have h := Int.orientedSum_succ_sub 0 (-3) (fun k : ℤ ↦ (k : ℚ) ^ 2)
  push_cast at h ⊢
  norm_num at h
  exact h

/-- Negative-index evaluation benchmark for `lucasUZ` and `lucasVZ` at `(p, q) = (1, -2)` and
`k = -2` on `ℚ`. -/
example : lucasUZ (1 : ℚ) (-2) (-2) = -1 / 4 ∧ lucasVZ (1 : ℚ) (-2) (-2) = 5 / 4 := by
  rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by norm_num, lucasUZ_neg_natCast, lucasVZ_neg_natCast]
  have hU2 : lucasU (1 : ℚ) (-2) 2 = 1 := by simp [lucasU_add_two]
  have hV2 : lucasV (1 : ℚ) (-2) 2 = 5 := by norm_num [lucasV_add_two]
  rw [hU2, hV2]
  norm_num

/-- Sharpness witness for `q ≠ 0` in `lucasUZ_add_two`: over `ℚ` at `(p, q) = (1, 0)`,
`U_1 = 1` whereas `p * U_0 - q * U_{-1} = 0`. -/
example :
    lucasUZ (1 : ℚ) 0 (-1 + 2) ≠
      1 * lucasUZ (1 : ℚ) 0 (-1 + 1) - 0 * lucasUZ (1 : ℚ) 0 (-1) := by
  norm_num

end LinearRecurrence
