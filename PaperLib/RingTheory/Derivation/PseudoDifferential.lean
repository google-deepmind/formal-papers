module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Derivation.Lie

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Formal Pseudo-Differential Operators over a Differential Ring

This module constructs the non-commutative associative `ℚ`-algebra `D.PseudoDiffOperator`
of formal pseudo-differential operators `∑ i ≤ N, p_i ∂^i` over a commutative `ℚ`-algebra `A`
equipped with a `ℚ`-linear derivation `D : Derivation ℚ A A`.

## Main declarations

- `Derivation.PseudoDiffOperator`: Formal pseudo-differential operators with upper-bounded support.
- `Derivation.PseudoDiffOperator.genBinom`: Generalized binomial coefficients `(m choose j) ∈ ℚ`.
- `Derivation.PseudoDiffOperator.iterDeriv`: Iterated derivation `D^[n]` and higher Leibniz rule.
- `Derivation.PseudoDiffOperator.ofCoeff`, `single`, `del`, `delInv`: Multiplication operators,
  monomials `a ∂^n`, `∂`, and `∂⁻¹`.
- `Derivation.PseudoDiffOperator.instRing`, `instAlgebraRat`: Non-commutative `ℚ`-algebra
  structure under the generalized Leibniz product.

## References

* Kelei Tian, Jingsong He, Jipeng Cheng, Yi Cheng, *Additional symmetries of constrained CKP and
  BKP hierarchies*, arXiv:1007.2701 (2010) (source licensed under CC BY 3.0).
-/

public section

universe u

/-- A formal pseudo-differential operator `∑ i ≤ N, p_i ∂^i` with coefficients in a differential
commutative `ℚ`-algebra `(A, D)`. -/
@[ext]
structure Derivation.PseudoDiffOperator {A : Type u} [CommRing A] [Algebra ℚ A]
    (D : Derivation ℚ A A) where
  /-- Coefficient of `∂^i` for `i : ℤ`. -/
  coeff : ℤ → A
  /-- Upper bound on the order of non-zero terms. -/
  bddAbove : ∃ N : ℤ, ∀ i : ℤ, N < i → coeff i = 0

namespace Derivation.PseudoDiffOperator

section GenBinom

/-- Generalized binomial coefficient `m * (m - 1) * ... * (m - j + 1) / j!` in `ℚ`. -/
def genBinom (m : ℤ) (j : ℕ) : ℚ :=
  (∏ r ∈ Finset.range j, ((m : ℚ) - r)) / (j.factorial : ℚ)

@[simp]
theorem genBinom_zero (m : ℤ) : genBinom m 0 = 1 := by
  simp [genBinom]

/-- Recurrence relating `genBinom m (j + 1)` to `genBinom m j`. -/
theorem genBinom_succ (m : ℤ) (j : ℕ) :
    genBinom m (j + 1) = genBinom m j * ((m : ℚ) - j) / ((j + 1 : ℕ) : ℚ) := by
  simp only [genBinom, Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  field_simp

/-- Cleared-denominator recurrence `(j + 1) * genBinom m (j + 1) = (m - j) * genBinom m j`. -/
theorem succ_mul_genBinom_succ (m : ℤ) (j : ℕ) :
    ((j + 1 : ℕ) : ℚ) * genBinom m (j + 1) = ((m : ℚ) - j) * genBinom m j := by
  rw [genBinom_succ]
  have hj : ((j + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  field_simp [hj]

/-- Agreement of `genBinom` on natural numbers with `Nat.choose`. -/
theorem genBinom_natCast (n j : ℕ) : genBinom n j = (Nat.choose n j : ℚ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj : ((j + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    apply mul_left_cancel₀ hj
    rw [succ_mul_genBinom_succ, ih]
    by_cases hjn : j ≤ n
    · have hch : Nat.choose n (j + 1) * (j + 1) = Nat.choose n j * (n - j) :=
        Nat.choose_succ_right_eq n j
      have hchQ : (Nat.choose n (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) =
          (Nat.choose n j : ℚ) * ((n : ℚ) - j) := by
        have h1 : ((Nat.choose n (j + 1) * (j + 1) : ℕ) : ℚ) =
            ((Nat.choose n j * (n - j) : ℕ) : ℚ) := congrArg Nat.cast hch
        simpa [Nat.cast_sub hjn] using h1
      push_cast at hchQ ⊢
      linear_combination -hchQ
    · push Not at hjn
      have h1 : Nat.choose n j = 0 := Nat.choose_eq_zero_of_lt hjn
      have h2 : Nat.choose n (j + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt hjn)
      simp [h1, h2]

/-- Generalized binomial identity `genBinom (-(n + 1)) j = (-1)^j * choose (n + j) j`. -/
theorem genBinom_neg_succ (n j : ℕ) :
    genBinom (-(n + 1 : ℤ)) j = (-1 : ℚ) ^ j * (Nat.choose (n + j) j : ℚ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj : ((j + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    apply mul_left_cancel₀ hj
    rw [succ_mul_genBinom_succ, ih]
    have hch : (n + j + 1) * Nat.choose (n + j) j =
        Nat.choose (n + j + 1) (j + 1) * (j + 1) := by
      simpa [Nat.add_comm] using Nat.add_one_mul_choose_eq (n + j) j
    have hchQ : ((n : ℚ) + j + 1) * (Nat.choose (n + j) j : ℚ) =
        (Nat.choose (n + j + 1) (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) := by
      exact_mod_cast congrArg (Nat.cast : ℕ → ℚ) hch
    have hpow : (-1 : ℚ) ^ (j + 1) = -((-1 : ℚ) ^ j) := by ring
    push_cast at hchQ ⊢
    rw [hpow]
    linear_combination -((-1 : ℚ) ^ j) * hchQ

/-- Splitting identity `binom x v * binom v s = binom x s * binom (x - s) (v - s)` for `s ≤ v`. -/
theorem genBinom_mul_choose {x : ℤ} {s v : ℕ} (hsv : s ≤ v) :
    genBinom x v * (Nat.choose v s : ℚ) = genBinom x s * genBinom (x - s) (v - s) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hsv
  rw [Nat.add_sub_cancel_left]
  simp only [genBinom]
  have hprod : (∏ r ∈ Finset.range (s + d), ((x : ℚ) - r)) =
      (∏ r ∈ Finset.range s, ((x : ℚ) - r)) *
        (∏ r ∈ Finset.range d, (((x - s : ℤ) : ℚ) - r)) := by
    rw [Finset.prod_range_add]
    congr 1
    refine Finset.prod_congr rfl fun r _ => ?_
    push_cast
    ring
  have hfac : ((s + d).factorial : ℚ) =
      (Nat.choose (s + d) s : ℚ) * (s.factorial : ℚ) * (d.factorial : ℚ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right s d)
    rw [Nat.add_sub_cancel_left] at h
    exact_mod_cast h.symm
  have hs_ne : (s.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  have hd_ne : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hch_ne : (Nat.choose (s + d) s : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (Nat.le_add_right s d)))
  rw [hprod, hfac]
  field_simp [hs_ne, hd_ne, hch_ne]

/-- Chu-Vandermonde identity `∑_{w=0}^t binom x w * binom y (t - w) = binom (x + y) t`. -/
theorem sum_genBinom_mul_genBinom (x y : ℤ) (t : ℕ) :
    ∑ w ∈ Finset.range (t + 1), genBinom x w * genBinom y (t - w) = genBinom (x + y) t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht : ((t + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero t)
    apply mul_left_cancel₀ ht
    rw [succ_mul_genBinom_succ, ← ih, Finset.mul_sum, Finset.mul_sum]
    have hsplit : ∑ w ∈ Finset.range (t + 2),
        ((t + 1 : ℕ) : ℚ) * (genBinom x w * genBinom y (t + 1 - w)) =
        (∑ w ∈ Finset.range (t + 2),
          ((w : ℚ) * genBinom x w) * genBinom y (t + 1 - w)) +
        (∑ w ∈ Finset.range (t + 2),
          genBinom x w * (((t + 1 - w : ℕ) : ℚ) * genBinom y (t + 1 - w))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w hw => ?_
      have hw_le : w ≤ t + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
      rw [Nat.cast_sub hw_le]
      ring
    rw [hsplit]
    have hsum1 : (∑ w ∈ Finset.range (t + 2),
        ((w : ℚ) * genBinom x w) * genBinom y (t + 1 - w)) =
        ∑ w ∈ Finset.range (t + 1),
          ((x : ℚ) - w) * genBinom x w * genBinom y (t - w) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero, Nat.succ_sub_succ_eq_sub]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [succ_mul_genBinom_succ]
    have hsum2 : (∑ w ∈ Finset.range (t + 2),
        genBinom x w * (((t + 1 - w : ℕ) : ℚ) * genBinom y (t + 1 - w))) =
        ∑ w ∈ Finset.range (t + 1),
          genBinom x w * (((y : ℚ) - (t - w)) * genBinom y (t - w)) := by
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun w hw => ?_
      have hw_le : w ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
      have hsub : t + 1 - w = (t - w) + 1 := by omega
      rw [hsub, succ_mul_genBinom_succ, Nat.cast_sub hw_le]
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    push_cast
    ring

/-- Alternating binomial inversion sum vanishes for `j > 0`. -/
theorem sum_neg_one_pow_mul_genBinom (x : ℤ) {j : ℕ} (hj : 0 < j) :
    ∑ r ∈ Finset.range (j + 1),
      (-1 : ℚ) ^ r * genBinom x r * genBinom (x - r) (j - r) = 0 := by
  have hrewrite : ∀ r ∈ Finset.range (j + 1),
      (-1 : ℚ) ^ r * genBinom x r * genBinom (x - r) (j - r) =
        genBinom x j * ((-1 : ℚ) ^ r * (Nat.choose j r : ℚ)) := by
    intro r hr
    have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have h := genBinom_mul_choose (x := x) hrj
    linear_combination -((-1 : ℚ) ^ r) * h
  rw [Finset.sum_congr rfl hrewrite, ← Finset.mul_sum]
  have halt : ∑ r ∈ Finset.range (j + 1), (-1 : ℚ) ^ r * (Nat.choose j r : ℚ) =
      ((-1 : ℚ) + 1) ^ j := by
    rw [add_pow]
    simp
  rw [halt, neg_add_cancel, zero_pow (Nat.ne_of_gt hj), mul_zero]

end GenBinom

section IteratedDeriv

variable {A : Type u} [CommRing A] [Algebra ℚ A] (D : Derivation ℚ A A)

/-- Iterated derivation `D^[n] : A → A`. -/
def iterDeriv (n : ℕ) (a : A) : A := Nat.iterate D n a

@[simp]
theorem iterDeriv_zero (a : A) : iterDeriv D 0 a = a := by simp [iterDeriv]

theorem iterDeriv_one (a : A) : iterDeriv D 1 a = D a := by simp [iterDeriv]

@[simp]
theorem iterDeriv_succ (n : ℕ) (a : A) : iterDeriv D (n + 1) a = D (iterDeriv D n a) :=
  Function.iterate_succ_apply' D n a

/-- Additive composition law `iterDeriv D (m + n) a = iterDeriv D m (iterDeriv D n a)`. -/
theorem iterDeriv_add (m n : ℕ) (a : A) :
    iterDeriv D (m + n) a = iterDeriv D m (iterDeriv D n a) :=
  Function.iterate_add_apply D m n a

@[simp]
theorem iterDeriv_map_add (n : ℕ) (a b : A) :
    iterDeriv D n (a + b) = iterDeriv D n a + iterDeriv D n b := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

@[simp]
theorem iterDeriv_map_zero (n : ℕ) : iterDeriv D n 0 = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

@[simp]
theorem iterDeriv_map_neg (n : ℕ) (a : A) : iterDeriv D n (-a) = -iterDeriv D n a := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

@[simp]
theorem iterDeriv_map_sub (n : ℕ) (a b : A) :
    iterDeriv D n (a - b) = iterDeriv D n a - iterDeriv D n b := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

@[simp]
theorem iterDeriv_map_smul (n : ℕ) (q : ℚ) (a : A) :
    iterDeriv D n (q • a) = q • iterDeriv D n a := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

/-- Iterated derivation commutes with finite sums. -/
theorem iterDeriv_map_sum {ι : Type*} (s : Finset ι) (n : ℕ) (f : ι → A) :
    iterDeriv D n (∑ i ∈ s, f i) = ∑ i ∈ s, iterDeriv D n (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih => simp [Finset.sum_insert hx, ih]

/-- Iterated derivation of any `ℚ`-scalar `algebraMap ℚ A q` vanishes for positive orders. -/
theorem iterDeriv_algebraMap_succ (n : ℕ) (q : ℚ) :
    iterDeriv D (n + 1) (algebraMap ℚ A q) = 0 := by
  induction n with
  | zero => simp [Algebra.algebraMap_eq_smul_one]
  | succ n ih => rw [iterDeriv_succ, ih, map_zero]

/-- Higher Leibniz product rule `D^[n] (a * b) = ∑_{r=0}^n (n choose r) • (D^[r] a * D^[n-r] b)`. -/
theorem iterDeriv_mul (n : ℕ) (a b : A) :
    iterDeriv D n (a * b) =
      ∑ r ∈ Finset.range (n + 1),
        (Nat.choose n r : ℚ) • (iterDeriv D r a * iterDeriv D (n - r) b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterDeriv_succ, ih, map_sum]
    have hterm : ∀ r ∈ Finset.range (n + 1),
        D ((Nat.choose n r : ℚ) • (iterDeriv D r a * iterDeriv D (n - r) b)) =
          (Nat.choose n r : ℚ) • (iterDeriv D (r + 1) a * iterDeriv D (n - r) b) +
          (Nat.choose n r : ℚ) • (iterDeriv D r a * iterDeriv D (n - r + 1) b) := by
      intro r _
      rw [map_smul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, iterDeriv_succ, iterDeriv_succ,
        smul_add]
      simp only [Algebra.smul_def]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have h1 : (∑ r ∈ Finset.range (n + 1),
        (Nat.choose n r : ℚ) • (iterDeriv D (r + 1) a * iterDeriv D (n - r) b)) =
        (∑ r ∈ Finset.Ico 1 (n + 1),
          (Nat.choose n (r - 1) : ℚ) • (iterDeriv D r a * iterDeriv D (n + 1 - r) b)) +
        (Nat.choose n n : ℚ) • (iterDeriv D (n + 1) a * iterDeriv D 0 b) := by
      rw [Finset.sum_range_succ, Nat.sub_self]
      congr 1
      refine Finset.sum_bij (fun r _ => r + 1) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_Ico]; have := Finset.mem_range.mp hr; omega
      · intro r₁ _ r₂ _ h; omega
      · intro r hr; rw [Finset.mem_Ico] at hr
        exact ⟨r - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro r _; simp [Nat.succ_sub_succ_eq_sub]
    have h2 : (∑ r ∈ Finset.range (n + 1),
        (Nat.choose n r : ℚ) • (iterDeriv D r a * iterDeriv D (n - r + 1) b)) =
        (Nat.choose n 0 : ℚ) • (iterDeriv D 0 a * iterDeriv D (n + 1) b) +
        ∑ r ∈ Finset.Ico 1 (n + 1),
          (Nat.choose n r : ℚ) • (iterDeriv D r a * iterDeriv D (n + 1 - r) b) := by
      rw [Finset.sum_range_succ', Nat.sub_zero, add_comm]
      congr 1
      refine Finset.sum_bij (fun r _ => r + 1) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_Ico]; have := Finset.mem_range.mp hr; omega
      · intro r₁ _ r₂ _ h; omega
      · intro r hr; rw [Finset.mem_Ico] at hr
        exact ⟨r - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro r hr
        have hrn : r < n := Finset.mem_range.mp hr
        have hsub : n - (r + 1) + 1 = n + 1 - (r + 1) := by omega
        rw [hsub]
    rw [h1, h2]
    have h_ico : (∑ r ∈ Finset.Ico 1 (n + 1),
        (Nat.choose n (r - 1) : ℚ) • (iterDeriv D r a * iterDeriv D (n + 1 - r) b)) +
        (∑ r ∈ Finset.Ico 1 (n + 1),
          (Nat.choose n r : ℚ) • (iterDeriv D r a * iterDeriv D (n + 1 - r) b)) =
        ∑ r ∈ Finset.Ico 1 (n + 1),
          (Nat.choose (n + 1) r : ℚ) • (iterDeriv D r a * iterDeriv D (n + 1 - r) b) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_Ico] at hr
      obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.cast_add, add_smul, add_comm]
    have h_rhs : (∑ r ∈ Finset.range (n + 2),
        (Nat.choose (n + 1) r : ℚ) • (iterDeriv D r a * iterDeriv D (n + 1 - r) b)) =
        (Nat.choose (n + 1) 0 : ℚ) • (iterDeriv D 0 a * iterDeriv D (n + 1) b) +
        (∑ r ∈ Finset.Ico 1 (n + 1),
          (Nat.choose (n + 1) r : ℚ) • (iterDeriv D r a * iterDeriv D (n + 1 - r) b)) +
        (Nat.choose (n + 1) (n + 1) : ℚ) • (iterDeriv D (n + 1) a * iterDeriv D 0 b) := by
      rw [Finset.sum_range_succ, Nat.sub_self, Finset.sum_range_succ', Nat.sub_zero]
      have h_shift : (∑ r ∈ Finset.Ico 1 (n + 1),
          (Nat.choose (n + 1) r : ℚ) • (iterDeriv D r a * iterDeriv D (n + 1 - r) b)) =
          ∑ x ∈ Finset.range n,
            (Nat.choose (n + 1) (x + 1) : ℚ) •
              (iterDeriv D (x + 1) a * iterDeriv D (n + 1 - (x + 1)) b) := by
        refine Finset.sum_bij (fun r _ => r - 1) ?_ ?_ ?_ ?_
        · intro r hr; rw [Finset.mem_Ico] at hr; exact Finset.mem_range.mpr (by omega)
        · intro r₁ hr₁ r₂ hr₂ h; rw [Finset.mem_Ico] at hr₁ hr₂; omega
        · intro x hx; have := Finset.mem_range.mp hx
          exact ⟨x + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro r hr; rw [Finset.mem_Ico] at hr
          have hr1 : r - 1 + 1 = r := by omega
          rw [hr1]
      rw [h_shift]
      abel
    rw [h_rhs, ← h_ico, Nat.choose_zero_right, Nat.choose_zero_right, Nat.choose_self,
      Nat.choose_self]
    abel

end IteratedDeriv

section RingStructure

variable {A : Type u} [CommRing A] [Algebra ℚ A] {D : Derivation ℚ A A}

/-- Monomial pseudo-differential operator `a ∂^n`. -/
def single (D : Derivation ℚ A A) (a : A) (n : ℤ) : D.PseudoDiffOperator where
  coeff i := if i = n then a else 0
  bddAbove := ⟨n, fun _ hi => ite_eq_right_iff.mpr fun h => absurd h (ne_of_gt hi)⟩

@[simp]
theorem coeff_single (a : A) (n i : ℤ) :
    (single D a n).coeff i = if i = n then a else 0 := by
  dsimp [single]

/-- Multiplication operator `a ∂^0` for `a : A`. -/
def ofCoeff (D : Derivation ℚ A A) (a : A) : D.PseudoDiffOperator :=
  single D a 0

@[simp]
theorem coeff_ofCoeff (a : A) (i : ℤ) :
    (ofCoeff D a).coeff i = if i = 0 then a else 0 := by
  dsimp [ofCoeff, single]

/-- The elementary derivation operator `∂ = 1 · ∂^1`. -/
def del (D : Derivation ℚ A A) : D.PseudoDiffOperator :=
  single D 1 1

@[simp]
theorem coeff_del (i : ℤ) : (del D).coeff i = if i = 1 then 1 else 0 := by
  dsimp [del, single]

/-- The formal anti-derivation operator `∂⁻¹ = 1 · ∂⁻¹`. -/
def delInv (D : Derivation ℚ A A) : D.PseudoDiffOperator :=
  single D 1 (-1)

@[simp]
theorem coeff_delInv (i : ℤ) : (delInv D).coeff i = if i = -1 then 1 else 0 := by
  dsimp [delInv, single]

/-- Zero pseudo-differential operator. -/
@[expose] def zeroOp : D.PseudoDiffOperator where
  coeff _ := 0
  bddAbove := ⟨0, fun _ _ => rfl⟩

/-- Multiplicative identity pseudo-differential operator `1 · ∂^0`. -/
@[expose] def oneOp (D : Derivation ℚ A A) : D.PseudoDiffOperator :=
  ofCoeff D 1

/-- Pointwise addition of pseudo-differential operators. -/
@[expose] def addOp (P Q : D.PseudoDiffOperator) : D.PseudoDiffOperator where
  coeff i := P.coeff i + Q.coeff i
  bddAbove := by
    obtain ⟨NP, hP⟩ := P.bddAbove
    obtain ⟨NQ, hQ⟩ := Q.bddAbove
    refine ⟨max NP NQ, fun i hi => ?_⟩
    rw [hP i (lt_of_le_of_lt (le_max_left _ _) hi),
      hQ i (lt_of_le_of_lt (le_max_right _ _) hi), add_zero]

/-- Pointwise negation of a pseudo-differential operator. -/
@[expose] def negOp (P : D.PseudoDiffOperator) : D.PseudoDiffOperator where
  coeff i := -P.coeff i
  bddAbove := by
    obtain ⟨NP, hP⟩ := P.bddAbove
    exact ⟨NP, fun i hi => by rw [hP i hi, neg_zero]⟩

/-- Pointwise subtraction of pseudo-differential operators. -/
@[expose] def subOp (P Q : D.PseudoDiffOperator) : D.PseudoDiffOperator where
  coeff i := P.coeff i - Q.coeff i
  bddAbove := by
    obtain ⟨NP, hP⟩ := P.bddAbove
    obtain ⟨NQ, hQ⟩ := Q.bddAbove
    refine ⟨max NP NQ, fun i hi => ?_⟩
    rw [hP i (lt_of_le_of_lt (le_max_left _ _) hi),
      hQ i (lt_of_le_of_lt (le_max_right _ _) hi), sub_zero]

/-- Rational scalar multiplication on pseudo-differential operators. -/
@[expose] def smulOp (q : ℚ) (P : D.PseudoDiffOperator) : D.PseudoDiffOperator where
  coeff i := q • P.coeff i
  bddAbove := by
    obtain ⟨NP, hP⟩ := P.bddAbove
    exact ⟨NP, fun i hi => by rw [hP i hi, smul_zero]⟩

/-- Generalized Leibniz multiplication of pseudo-differential operators. -/
@[expose] noncomputable def mulOp (P Q : D.PseudoDiffOperator) : D.PseudoDiffOperator where
  coeff k :=
    let N₁ := P.bddAbove.choose
    let N₂ := Q.bddAbove.choose
    ∑ j ∈ Finset.range (N₁ + N₂ - k + 1).toNat,
      ∑ i ∈ Finset.Icc (k - N₂) N₁,
        genBinom i j • (P.coeff i * iterDeriv D j (Q.coeff (k + j - i)))
  bddAbove := by
    refine ⟨P.bddAbove.choose + Q.bddAbove.choose, fun k hk => ?_⟩
    have htoNat : (P.bddAbove.choose + Q.bddAbove.choose - k + 1).toNat = 0 := by omega
    simp [htoNat]

private theorem mul_sum_eq_of_bounds {P Q : D.PseudoDiffOperator}
    {N₁ N₁' N₂ N₂' k : ℤ}
    (h1 : ∀ i : ℤ, N₁ < i → P.coeff i = 0)
    (h1' : ∀ i : ℤ, N₁' < i → P.coeff i = 0)
    (h2 : ∀ l : ℤ, N₂ < l → Q.coeff l = 0)
    (h2' : ∀ l : ℤ, N₂' < l → Q.coeff l = 0) :
    (∑ j ∈ Finset.range (N₁ + N₂ - k + 1).toNat,
      ∑ i ∈ Finset.Icc (k - N₂) N₁,
        genBinom i j • (P.coeff i * iterDeriv D j (Q.coeff (k + j - i)))) =
    (∑ j ∈ Finset.range (N₁' + N₂' - k + 1).toNat,
      ∑ i ∈ Finset.Icc (k - N₂') N₁',
        genBinom i j • (P.coeff i * iterDeriv D j (Q.coeff (k + j - i)))) := by
  let M₁ := max N₁ N₁'
  let M₂ := max N₂ N₂'
  suffices h : ∀ {A₁ A₂ : ℤ}, (∀ i, A₁ < i → P.coeff i = 0) →
      (∀ l, A₂ < l → Q.coeff l = 0) → A₁ ≤ M₁ → A₂ ≤ M₂ →
      (∑ j ∈ Finset.range (A₁ + A₂ - k + 1).toNat,
        ∑ i ∈ Finset.Icc (k - A₂) A₁,
          genBinom i j • (P.coeff i * iterDeriv D j (Q.coeff (k + j - i)))) =
      (∑ j ∈ Finset.range (M₁ + M₂ - k + 1).toNat,
        ∑ i ∈ Finset.Icc (k - M₂) M₁,
          genBinom i j • (P.coeff i * iterDeriv D j (Q.coeff (k + j - i)))) by
    rw [h h1 h2 (le_max_left _ _) (le_max_left _ _),
      h h1' h2' (le_max_right _ _) (le_max_right _ _)]
  intro A₁ A₂ hA₁ hA₂ hle₁ hle₂
  have hrange : (A₁ + A₂ - k + 1).toNat ≤ (M₁ + M₂ - k + 1).toNat := by omega
  rw [← Finset.sum_subset (Finset.range_mono hrange)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hicc : Finset.Icc (k - A₂) A₁ ⊆ Finset.Icc (k - M₂) M₁ :=
      Finset.Icc_subset_Icc (by omega) hle₁
    rw [← Finset.sum_subset hicc]
    intro i _ hnot
    rw [Finset.mem_Icc] at hnot
    by_cases hiA₁ : A₁ < i
    · rw [hA₁ i hiA₁, zero_mul, smul_zero]
    · have hlA₂ : A₂ < k + (j : ℤ) - i := by omega
      rw [hA₂ _ hlA₂, iterDeriv_map_zero, mul_zero, smul_zero]
  · intro j _ hnot
    have hj_ge : (A₁ + A₂ - k + 1).toNat ≤ j := by
      rwa [Finset.mem_range, not_lt] at hnot
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hiA₁ : A₁ < i
    · rw [hA₁ i hiA₁, zero_mul, smul_zero]
    · have hlA₂ : A₂ < k + (j : ℤ) - i := by omega
      rw [hA₂ _ hlA₂, iterDeriv_map_zero, mul_zero, smul_zero]

private theorem coeff_mulOp_eq {P Q : D.PseudoDiffOperator} {N₁ N₂ : ℤ}
    (h1 : ∀ i : ℤ, N₁ < i → P.coeff i = 0)
    (h2 : ∀ l : ℤ, N₂ < l → Q.coeff l = 0) (k : ℤ) :
    (mulOp P Q).coeff k =
      ∑ j ∈ Finset.range (N₁ + N₂ - k + 1).toNat,
        ∑ i ∈ Finset.Icc (k - N₂) N₁,
          genBinom i j • (P.coeff i * iterDeriv D j (Q.coeff (k + j - i))) :=
  mul_sum_eq_of_bounds P.bddAbove.choose_spec h1 Q.bddAbove.choose_spec h2

private theorem coeff_mulOp_eq_zero_of_gt {P Q : D.PseudoDiffOperator} {N₁ N₂ k : ℤ}
    (h1 : ∀ i : ℤ, N₁ < i → P.coeff i = 0)
    (h2 : ∀ l : ℤ, N₂ < l → Q.coeff l = 0) (hk : N₁ + N₂ < k) :
    (mulOp P Q).coeff k = 0 := by
  rw [coeff_mulOp_eq h1 h2]
  have htoNat : (N₁ + N₂ - k + 1).toNat = 0 := by omega
  simp [htoNat]

private theorem coeff_single_mulOp_single (a b : A) (n m k : ℤ) :
    (mulOp (single D a n) (single D b m)).coeff k =
      if k ≤ n + m then
        genBinom n (n + m - k).toNat • (a * iterDeriv D (n + m - k).toNat b)
      else 0 := by
  rw [coeff_mulOp_eq (N₁ := n) (N₂ := m)
    (fun i hi => by simp [ne_of_gt hi]) (fun l hl => by simp [ne_of_gt hl])]
  by_cases hknm : k ≤ n + m
  · simp only [hknm, ↓reduceIte]
    have hmem_n : n ∈ Finset.Icc (k - m) n := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hmem_j : (n + m - k).toNat ∈ Finset.range (n + m - k + 1).toNat :=
      Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single (n + m - k).toNat]
    · rw [Finset.sum_eq_single n]
      · have hk_eq : k + ((n + m - k).toNat : ℤ) - n = m := by omega
        rw [coeff_single, coeff_single, hk_eq]
        simp
      · intro i _ hin; simp [hin]
      · intro hnot; exact absurd hmem_n hnot
    · intro j _ hjn
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hin : i = n
      · subst hin
        have hne_m : k + (j : ℤ) - i ≠ m := by omega
        simp [hne_m]
      · simp [hin]
    · intro hnot; exact absurd hmem_j hnot
  · simp only [hknm, ↓reduceIte]
    have h0 : (n + m - k + 1).toNat = 0 := by omega
    simp [h0]

private theorem addOp_assoc (P Q R : D.PseudoDiffOperator) :
    addOp (addOp P Q) R = addOp P (addOp Q R) := by
  ext i; exact add_assoc _ _ _

private theorem zeroOp_addOp (P : D.PseudoDiffOperator) : addOp zeroOp P = P := by
  ext i; exact zero_add _

private theorem addOp_zeroOp (P : D.PseudoDiffOperator) : addOp P zeroOp = P := by
  ext i; exact add_zero _

private theorem subOp_eq_addOp_negOp (P Q : D.PseudoDiffOperator) :
    subOp P Q = addOp P (negOp Q) := by
  ext i; exact sub_eq_add_neg _ _

private theorem negOp_addOp_cancel (P : D.PseudoDiffOperator) :
    addOp (negOp P) P = zeroOp := by
  ext i; exact neg_add_cancel _

private theorem addOp_comm (P Q : D.PseudoDiffOperator) : addOp P Q = addOp Q P := by
  ext i; exact add_comm _ _

private theorem left_distrib_aux (P Q R : D.PseudoDiffOperator) :
    mulOp P (addOp Q R) = addOp (mulOp P Q) (mulOp P R) := by
  ext k
  obtain ⟨NP, hP⟩ := P.bddAbove
  obtain ⟨NQ, hQ⟩ := Q.bddAbove
  obtain ⟨NR, hR⟩ := R.bddAbove
  let N₂ := max NQ NR
  have hQ' : ∀ l, N₂ < l → Q.coeff l = 0 := fun l hl => hQ l (lt_of_le_of_lt (le_max_left _ _) hl)
  have hR' : ∀ l, N₂ < l → R.coeff l = 0 := fun l hl => hR l (lt_of_le_of_lt (le_max_right _ _) hl)
  have hQR' : ∀ l, N₂ < l → (addOp Q R).coeff l = 0 := fun l hl => by
    change Q.coeff l + R.coeff l = 0; rw [hQ' l hl, hR' l hl, add_zero]
  change (mulOp P (addOp Q R)).coeff k = (mulOp P Q).coeff k + (mulOp P R).coeff k
  rw [coeff_mulOp_eq hP hQR', coeff_mulOp_eq hP hQ', coeff_mulOp_eq hP hR',
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change genBinom i j • (P.coeff i * iterDeriv D j (Q.coeff (k + j - i) + R.coeff (k + j - i))) =
    genBinom i j • (P.coeff i * iterDeriv D j (Q.coeff (k + j - i))) +
      genBinom i j • (P.coeff i * iterDeriv D j (R.coeff (k + j - i)))
  simp only [iterDeriv_map_add, mul_add, smul_add]

private theorem right_distrib_aux (P Q R : D.PseudoDiffOperator) :
    mulOp (addOp P Q) R = addOp (mulOp P R) (mulOp Q R) := by
  ext k
  obtain ⟨NP, hP⟩ := P.bddAbove
  obtain ⟨NQ, hQ⟩ := Q.bddAbove
  obtain ⟨NR, hR⟩ := R.bddAbove
  let N₁ := max NP NQ
  have hP' : ∀ i, N₁ < i → P.coeff i = 0 := fun i hi => hP i (lt_of_le_of_lt (le_max_left _ _) hi)
  have hQ' : ∀ i, N₁ < i → Q.coeff i = 0 := fun i hi => hQ i (lt_of_le_of_lt (le_max_right _ _) hi)
  have hPQ' : ∀ i, N₁ < i → (addOp P Q).coeff i = 0 := fun i hi => by
    change P.coeff i + Q.coeff i = 0; rw [hP' i hi, hQ' i hi, add_zero]
  change (mulOp (addOp P Q) R).coeff k = (mulOp P R).coeff k + (mulOp Q R).coeff k
  rw [coeff_mulOp_eq hPQ' hR, coeff_mulOp_eq hP' hR, coeff_mulOp_eq hQ' hR,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change genBinom i j • ((P.coeff i + Q.coeff i) * iterDeriv D j (R.coeff (k + j - i))) =
    genBinom i j • (P.coeff i * iterDeriv D j (R.coeff (k + j - i))) +
      genBinom i j • (Q.coeff i * iterDeriv D j (R.coeff (k + j - i)))
  simp only [add_mul, smul_add]

private theorem zeroOp_mulOp (P : D.PseudoDiffOperator) : mulOp zeroOp P = zeroOp := by
  ext k
  obtain ⟨NP, hP⟩ := P.bddAbove
  rw [coeff_mulOp_eq (N₁ := 0) (fun _ _ => rfl) hP]
  simp [zeroOp]

private theorem mulOp_zeroOp (P : D.PseudoDiffOperator) : mulOp P zeroOp = zeroOp := by
  ext k
  obtain ⟨NP, hP⟩ := P.bddAbove
  rw [coeff_mulOp_eq (N₂ := 0) hP (fun _ _ => rfl)]
  simp [zeroOp]

private instance instStdAssocAddOp : Std.Associative (addOp (D := D)) where
  assoc := addOp_assoc

private instance instStdCommAddOp : Std.Commutative (addOp (D := D)) where
  comm := addOp_comm

private theorem coeff_finset_sum_addOp {ι : Type*} (s : Finset ι)
    (f : ι → D.PseudoDiffOperator) (k : ℤ) :
    (s.fold addOp zeroOp f).coeff k = ∑ x ∈ s, (f x).coeff k := by
  classical
  induction s using Finset.induction with
  | empty => simp [zeroOp]
  | @insert x s hx ih =>
    rw [Finset.fold_insert hx, Finset.sum_insert hx]
    change (f x).coeff k + (s.fold addOp zeroOp f).coeff k = _
    rw [ih]

private theorem fold_addOp_mulOp {ι : Type*} (s : Finset ι) (f : ι → D.PseudoDiffOperator)
    (Q : D.PseudoDiffOperator) :
    mulOp (s.fold addOp zeroOp f) Q = s.fold addOp zeroOp (fun x => mulOp (f x) Q) := by
  classical
  induction s using Finset.induction with
  | empty => simp [zeroOp_mulOp]
  | @insert x s hx ih =>
    rw [Finset.fold_insert hx, Finset.fold_insert hx, right_distrib_aux, ih]

private theorem mulOp_fold_addOp {ι : Type*} (P : D.PseudoDiffOperator) (s : Finset ι)
    (f : ι → D.PseudoDiffOperator) :
    mulOp P (s.fold addOp zeroOp f) = s.fold addOp zeroOp (fun x => mulOp P (f x)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [mulOp_zeroOp]
  | @insert x s hx ih =>
    rw [Finset.fold_insert hx, Finset.fold_insert hx, left_distrib_aux, ih]

private def truncInterval (P : D.PseudoDiffOperator) (M N : ℤ) : D.PseudoDiffOperator :=
  (Finset.Icc M N).fold addOp zeroOp (fun i => single D (P.coeff i) i)

private theorem coeff_truncInterval (P : D.PseudoDiffOperator) {M N : ℤ}
    (hN : ∀ i, N < i → P.coeff i = 0) (k : ℤ) (hk : M ≤ k) :
    (truncInterval P M N).coeff k = P.coeff k := by
  rw [truncInterval, coeff_finset_sum_addOp]
  by_cases hkN : k ≤ N
  · have hmem : k ∈ Finset.Icc M N := Finset.mem_Icc.mpr ⟨hk, hkN⟩
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik
      rw [coeff_single, ite_eq_right_iff]
      intro h
      exact absurd h.symm hik
    · intro hnot; exact absurd hmem hnot
  · push Not at hkN
    rw [hN k hkN]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    have hik : k ≠ i := by omega
    rw [coeff_single, ite_eq_right_iff]
    intro h
    exact absurd h hik

private theorem truncInterval_bddAbove (P : D.PseudoDiffOperator) {M N : ℤ}
    (_hN : ∀ i, N < i → P.coeff i = 0) :
    ∀ i, N < i → (truncInterval P M N).coeff i = 0 := by
  intro i hi
  rw [truncInterval, coeff_finset_sum_addOp]
  refine Finset.sum_eq_zero fun r hr => ?_
  rw [Finset.mem_Icc] at hr
  have hir : i ≠ r := by omega
  rw [coeff_single, ite_eq_right_iff]
  intro h
  exact absurd h hir

private theorem coeff_truncInterval_mulOp {P Q : D.PseudoDiffOperator} {M N₁ N₂ k : ℤ}
    (h1 : ∀ i, N₁ < i → P.coeff i = 0) (h2 : ∀ l, N₂ < l → Q.coeff l = 0)
    (hM : M ≤ k - N₂) :
    (mulOp (truncInterval P M N₁) Q).coeff k = (mulOp P Q).coeff k := by
  rw [coeff_mulOp_eq (truncInterval_bddAbove P h1) h2, coeff_mulOp_eq h1 h2]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_Icc] at hi
  rw [coeff_truncInterval P h1 i (by omega)]

private theorem coeff_mulOp_truncInterval {P Q : D.PseudoDiffOperator} {M N₁ N₂ k : ℤ}
    (h1 : ∀ i, N₁ < i → P.coeff i = 0) (h2 : ∀ l, N₂ < l → Q.coeff l = 0)
    (hM : M ≤ k - N₁) :
    (mulOp P (truncInterval Q M N₂)).coeff k = (mulOp P Q).coeff k := by
  rw [coeff_mulOp_eq h1 (truncInterval_bddAbove Q h2), coeff_mulOp_eq h1 h2]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_Icc] at hi
  rw [coeff_truncInterval Q h2 (k + (j : ℤ) - i) (by omega)]

private theorem single_mulOp_single_assoc (a b c : A) (n m p : ℤ) :
    mulOp (mulOp (single D a n) (single D b m)) (single D c p) =
      mulOp (single D a n) (mulOp (single D b m) (single D c p)) := by
  ext k
  have h12 : ∀ r, n + m < r → (mulOp (single D a n) (single D b m)).coeff r = 0 := fun r hr => by
    rw [coeff_single_mulOp_single, ite_eq_right_iff]; intro h; exact absurd h (not_le_of_gt hr)
  have h23 : ∀ r, m + p < r → (mulOp (single D b m) (single D c p)).coeff r = 0 := fun r hr => by
    rw [coeff_single_mulOp_single, ite_eq_right_iff]; intro h; exact absurd h (not_le_of_gt hr)
  by_cases hk : k ≤ n + m + p
  · let N : ℕ := (n + m + p - k).toNat
    have hL : (mulOp (mulOp (single D a n) (single D b m)) (single D c p)).coeff k =
        ∑ s ∈ Finset.range (N + 1),
          (genBinom n s * genBinom (n + m - s) (N - s)) •
            (a * iterDeriv D s b * iterDeriv D (N - s) c) := by
      rw [coeff_mulOp_eq (N₁ := n + m) (N₂ := p) h12 (fun l hl => by simp [ne_of_gt hl])]
      have hN1 : (n + m + p - k + 1).toNat = N + 1 := by omega
      rw [hN1]
      have hterm : ∀ t ∈ Finset.range (N + 1),
          (∑ r ∈ Finset.Icc (k - p) (n + m),
            genBinom r t •
              ((mulOp (single D a n) (single D b m)).coeff r *
                iterDeriv D t ((single D c p).coeff (k + t - r)))) =
          (genBinom n (N - t) * genBinom (n + m - (N - t : ℕ)) t) •
            (a * iterDeriv D (N - t) b * iterDeriv D t c) := by
        intro t ht
        have htN : t ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        rw [Finset.sum_eq_single (k + (t : ℤ) - p)]
        · have hle : k + (t : ℤ) - p ≤ n + m := by omega
          have hsub : (n + m - (k + (t : ℤ) - p)).toNat = N - t := by omega
          have hr_eq : k + (t : ℤ) - p = n + m - ((N - t : ℕ) : ℤ) := by omega
          have hcp : k + (t : ℤ) - (k + (t : ℤ) - p) = p := by ring
          rw [coeff_single_mulOp_single, ite_eq_left_iff.mpr (fun hc => absurd hle hc), hsub,
            coeff_single, ite_eq_left_iff.mpr (fun hc => absurd hcp hc), ← hr_eq, smul_mul_assoc,
            smul_smul, mul_comm (genBinom (k + (t : ℤ) - p) t)]
        · intro r _ hne
          have hne_p : k + (t : ℤ) - r ≠ p := by omega
          simp [coeff_single, hne_p]
        · intro hnot
          exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hnot
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_range_reflect (fun s =>
        (genBinom n s * genBinom (n + m - (s : ℕ)) (N - s)) •
          (a * iterDeriv D s b * iterDeriv D (N - s) c)) (N + 1)]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htN : t ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have h1 : N + 1 - 1 - t = N - t := by omega
      have h2 : N - (N - t) = t := by omega
      rw [h1, h2]
    have hR : (mulOp (single D a n) (mulOp (single D b m) (single D c p))).coeff k =
        ∑ s ∈ Finset.range (N + 1),
          (genBinom n s * genBinom (n + m - s) (N - s)) •
            (a * iterDeriv D s b * iterDeriv D (N - s) c) := by
      rw [coeff_mulOp_eq (N₁ := n) (N₂ := m + p) (fun i hi => by simp [ne_of_gt hi]) h23]
      have hN1 : (n + (m + p) - k + 1).toNat = N + 1 := by omega
      rw [hN1]
      have hterm : ∀ v ∈ Finset.range (N + 1),
          (∑ i ∈ Finset.Icc (k - (m + p)) n,
            genBinom i v •
              ((single D a n).coeff i *
                iterDeriv D v ((mulOp (single D b m) (single D c p)).coeff (k + v - i)))) =
          ∑ s ∈ Finset.range (v + 1),
            (genBinom n v * genBinom m (N - v) * (Nat.choose v s : ℚ)) •
              (a * iterDeriv D s b * iterDeriv D (N - s) c) := by
        intro v hv
        have hvN : v ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
        rw [Finset.sum_eq_single n]
        · have hle : k + (v : ℤ) - n ≤ m + p := by omega
          have hsub : (m + p - (k + (v : ℤ) - n)).toNat = N - v := by omega
          rw [coeff_single, ite_eq_left_iff.mpr (fun hc => absurd rfl hc),
            coeff_single_mulOp_single, ite_eq_left_iff.mpr (fun hc => absurd hle hc), hsub,
            iterDeriv_map_smul, iterDeriv_mul]
          simp only [mul_smul_comm, Finset.smul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s hs => ?_
          have hsv : s ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
          have hadd : v - s + (N - v) = N - s := by omega
          rw [← iterDeriv_add, hadd, smul_comm (genBinom n v)]
          simp only [smul_smul, mul_assoc a]
          congr 1
          ring
        · intro i _ hin; simp [hin]
        · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hnot
      rw [Finset.sum_congr rfl hterm, Finset.sum_sigma']
      have hswap : (∑ q ∈ (Finset.range (N + 1)).sigma (fun v => Finset.range (v + 1)),
          (genBinom n q.1 * genBinom m (N - q.1) * (Nat.choose q.1 q.2 : ℚ)) •
            (a * iterDeriv D q.2 b * iterDeriv D (N - q.2) c)) =
          ∑ q ∈ (Finset.range (N + 1)).sigma (fun s => Finset.Icc s N),
            (genBinom n q.2 * genBinom m (N - q.2) * (Nat.choose q.2 q.1 : ℚ)) •
              (a * iterDeriv D q.1 b * iterDeriv D (N - q.1) c) := by
        refine Finset.sum_bij (fun q _ => ⟨q.2, q.1⟩) ?_ ?_ ?_ ?_
        · intro q hq
          have hv0 := (Finset.mem_sigma.mp hq).1
          have hs0 := (Finset.mem_sigma.mp hq).2
          rw [Finset.mem_range] at hv0 hs0
          refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
          · dsimp only; omega
          · dsimp only; omega
          · dsimp only; omega
        · intro q₁ _ q₂ _ h; rcases q₁ with ⟨v₁, s₁⟩; rcases q₂ with ⟨v₂, s₂⟩; cases h; rfl
        · intro q hq
          have hs0 := (Finset.mem_sigma.mp hq).1
          have hv0 := (Finset.mem_sigma.mp hq).2
          rw [Finset.mem_range] at hs0
          rw [Finset.mem_Icc] at hv0
          refine ⟨⟨q.2, q.1⟩,
            Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩, rfl⟩
          · dsimp only; omega
          · dsimp only; omega
        · intro q _; rcases q with ⟨v, s⟩; rfl
      have hsig := Finset.sum_sigma' (Finset.range (N + 1)) (fun s => Finset.Icc s N)
        (fun s v => (genBinom n v * genBinom m (N - v) * (Nat.choose v s : ℚ)) •
          (a * iterDeriv D s b * iterDeriv D (N - s) c))
      rw [hswap, ← hsig]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hsN : s ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      rw [← Finset.sum_smul]
      congr 1
      have hreindex : (∑ v ∈ Finset.Icc s N,
          genBinom n v * genBinom m (N - v) * (Nat.choose v s : ℚ)) =
          ∑ w ∈ Finset.range (N - s + 1),
            genBinom n s * (genBinom (n - s) w * genBinom m (N - s - w)) := by
        refine Finset.sum_bij (fun v _ => v - s) ?_ ?_ ?_ ?_
        · intro v hv; rw [Finset.mem_Icc] at hv; exact Finset.mem_range.mpr (by omega)
        · intro v₁ hv₁ v₂ hv₂ h; rw [Finset.mem_Icc] at hv₁ hv₂; omega
        · intro w hw; have hw' := Finset.mem_range.mp hw
          exact ⟨s + w, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro v hv
          rw [Finset.mem_Icc] at hv
          have hch := genBinom_mul_choose (x := n) hv.1
          have hsub : N - v = N - s - (v - s) := by omega
          rw [hsub, mul_right_comm (genBinom n v), hch]
          ring
      rw [hreindex, ← Finset.mul_sum, sum_genBinom_mul_genBinom]
      have hadd_eq : n - (s : ℤ) + m = n + m - (s : ℤ) := by ring
      rw [hadd_eq]
    exact hL.trans hR.symm
  · push Not at hk
    rw [coeff_mulOp_eq_zero_of_gt (N₁ := n + m) (N₂ := p) h12
        (fun l hl => by simp [ne_of_gt hl]) hk,
      coeff_mulOp_eq_zero_of_gt (N₁ := n) (N₂ := m + p)
        (fun i hi => by simp [ne_of_gt hi]) h23 (by omega)]

private theorem mulOp_assoc (P Q R : D.PseudoDiffOperator) :
    mulOp (mulOp P Q) R = mulOp P (mulOp Q R) := by
  ext k
  obtain ⟨NP0, hP0⟩ := P.bddAbove
  obtain ⟨NQ0, hQ0⟩ := Q.bddAbove
  obtain ⟨NR0, hR0⟩ := R.bddAbove
  let NP := max NP0 0
  let NQ := max NQ0 0
  let NR := max NR0 0
  have hP : ∀ i, NP < i → P.coeff i = 0 := fun i hi => hP0 i (lt_of_le_of_lt (le_max_left _ _) hi)
  have hQ : ∀ l, NQ < l → Q.coeff l = 0 := fun l hl => hQ0 l (lt_of_le_of_lt (le_max_left _ _) hl)
  have hR : ∀ r, NR < r → R.coeff r = 0 := fun r hr => hR0 r (lt_of_le_of_lt (le_max_left _ _) hr)
  let M := k - NQ - NR - NP - 1
  let P' := truncInterval P M NP
  let Q' := truncInterval Q M NQ
  let R' := truncInterval R M NR
  have hP' : ∀ i, NP < i → P'.coeff i = 0 := truncInterval_bddAbove P hP
  have hQ' : ∀ l, NQ < l → Q'.coeff l = 0 := truncInterval_bddAbove Q hQ
  have hR' : ∀ r, NR < r → R'.coeff r = 0 := truncInterval_bddAbove R hR
  have hPQ : ∀ m, NP + NQ < m → (mulOp P Q).coeff m = 0 :=
    fun _ hm => coeff_mulOp_eq_zero_of_gt hP hQ hm
  have hPQ' : ∀ m, NP + NQ < m → (mulOp P' Q').coeff m = 0 :=
    fun _ hm => coeff_mulOp_eq_zero_of_gt hP' hQ' hm
  have hQR : ∀ m, NQ + NR < m → (mulOp Q R).coeff m = 0 :=
    fun _ hm => coeff_mulOp_eq_zero_of_gt hQ hR hm
  have hQR' : ∀ m, NQ + NR < m → (mulOp Q' R').coeff m = 0 :=
    fun _ hm => coeff_mulOp_eq_zero_of_gt hQ' hR' hm
  have hL : (mulOp (mulOp P Q) R).coeff k = (mulOp (mulOp P' Q') R').coeff k := by
    rw [← coeff_mulOp_truncInterval hPQ hR (show M ≤ k - (NP + NQ) by omega)]
    rw [coeff_mulOp_eq hPQ (truncInterval_bddAbove R hR),
      coeff_mulOp_eq hPQ' (truncInterval_bddAbove R hR)]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    have hPQ_eq : (mulOp P Q).coeff i = (mulOp P' Q').coeff i := by
      rw [← coeff_truncInterval_mulOp hP hQ (show M ≤ i - NQ by omega)]
      exact (coeff_mulOp_truncInterval hP' hQ (show M ≤ i - NP by omega)).symm
    rw [hPQ_eq]
  have hR_eq : (mulOp P (mulOp Q R)).coeff k = (mulOp P' (mulOp Q' R')).coeff k := by
    rw [← coeff_truncInterval_mulOp hP hQR (show M ≤ k - (NQ + NR) by omega)]
    rw [coeff_mulOp_eq (truncInterval_bddAbove P hP) hQR,
      coeff_mulOp_eq (truncInterval_bddAbove P hP) hQR']
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    have hQR_eq : (mulOp Q R).coeff (k + (j : ℤ) - i) = (mulOp Q' R').coeff (k + (j : ℤ) - i) := by
      rw [← coeff_truncInterval_mulOp hQ hR (show M ≤ k + (j : ℤ) - i - NR by omega)]
      exact (coeff_mulOp_truncInterval hQ' hR (show M ≤ k + (j : ℤ) - i - NQ by omega)).symm
    rw [hQR_eq]
  have htrunc : mulOp (mulOp P' Q') R' = mulOp P' (mulOp Q' R') := by
    classical
    dsimp [P', Q', R', truncInterval]
    simp only [fold_addOp_mulOp, mulOp_fold_addOp]
    refine Finset.fold_congr fun _ _ => Finset.fold_congr fun _ _ =>
      Finset.fold_congr fun _ _ => single_mulOp_single_assoc _ _ _ _ _ _
  rw [hL, htrunc, hR_eq]

private theorem oneOp_mulOp (P : D.PseudoDiffOperator) : mulOp (oneOp D) P = P := by
  ext k
  obtain ⟨NP, hP⟩ := P.bddAbove
  let N₂ := max NP k
  have hP' : ∀ l, N₂ < l → P.coeff l = 0 := fun l hl => hP l (lt_of_le_of_lt (le_max_left _ _) hl)
  rw [coeff_mulOp_eq (N₁ := 0) (N₂ := N₂)
    (fun i hi => by simp [oneOp, ne_of_gt hi]) hP']
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (k - N₂) 0 := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have h0_r : 0 ∈ Finset.range (0 + N₂ - k + 1).toNat := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · simp [oneOp]
    · intro i _ hi0; simp [oneOp, hi0]
    · intro hnot; exact absurd h0_mem hnot
  · intro j _ hj0
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi0 : i = 0
    · subst hi0
      have hgb : genBinom 0 j = 0 := by
        have := genBinom_natCast 0 j
        simpa [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj0)] using this
      simp [hgb]
    · simp [oneOp, hi0]
  · intro hnot; exact absurd h0_r hnot

private theorem mulOp_oneOp (P : D.PseudoDiffOperator) : mulOp P (oneOp D) = P := by
  ext k
  obtain ⟨NP, hP⟩ := P.bddAbove
  let N₁ := max NP k
  have hP' : ∀ i, N₁ < i → P.coeff i = 0 := fun i hi => hP i (lt_of_le_of_lt (le_max_left _ _) hi)
  rw [coeff_mulOp_eq (N₁ := N₁) (N₂ := 0) hP'
    (fun l hl => by simp [oneOp, ne_of_gt hl])]
  have hk_mem : k ∈ Finset.Icc (k - 0) N₁ := Finset.mem_Icc.mpr ⟨by omega, le_max_right _ _⟩
  have h0_r : 0 ∈ Finset.range (N₁ + 0 - k + 1).toNat := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single k]
    · simp [oneOp]
    · intro i _ hik
      have hne : k - i ≠ 0 := by omega
      simp [oneOp, hne]
    · intro hnot; exact absurd hk_mem hnot
  · intro j _ hj0
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h0 : k + (j : ℤ) - i = 0
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      have hiter : iterDeriv D j (1 : A) = 0 := by
        rw [hm, iterDeriv_succ]
        clear hm hj0
        induction m with
        | zero => simp
        | succ m ihm => rw [iterDeriv_succ, ihm, map_zero]
      simp [oneOp, h0, hiter]
    · simp [oneOp, h0]
  · intro hnot; exact absurd h0_r hnot

/-- Non-commutative associative ring structure on `D.PseudoDiffOperator`. -/
noncomputable instance instRing : Ring D.PseudoDiffOperator where
  add := addOp
  add_assoc P Q R := by exact addOp_assoc P Q R
  zero := zeroOp
  zero_add P := by exact zeroOp_addOp P
  add_zero P := by exact addOp_zeroOp P
  nsmul n P := smulOp (n : ℚ) P
  nsmul_zero P := by ext i; change ((0 : ℕ) : ℚ) • P.coeff i = 0; simp
  nsmul_succ n P := by
    ext i
    change (((n + 1 : ℕ) : ℚ)) • P.coeff i = ((n : ℕ) : ℚ) • P.coeff i + P.coeff i
    push_cast
    rw [add_smul, one_smul]
  neg := negOp
  sub := subOp
  sub_eq_add_neg P Q := by exact subOp_eq_addOp_negOp P Q
  zsmul z P := smulOp (z : ℚ) P
  zsmul_zero' P := by ext i; change ((0 : ℤ) : ℚ) • P.coeff i = 0; simp
  zsmul_succ' n P := by
    ext i
    change (((n + 1 : ℕ) : ℤ) : ℚ) • P.coeff i = (((n : ℕ) : ℤ) : ℚ) • P.coeff i + P.coeff i
    push_cast
    rw [add_smul, one_smul]
  zsmul_neg' n P := by
    ext i
    change ((Int.negSucc n : ℤ) : ℚ) • P.coeff i = -((((n + 1 : ℕ) : ℤ) : ℚ) • P.coeff i)
    push_cast
    rw [neg_smul]
  neg_add_cancel P := by exact negOp_addOp_cancel P
  add_comm P Q := by exact addOp_comm P Q
  mul := mulOp
  left_distrib P Q R := by exact left_distrib_aux P Q R
  right_distrib P Q R := by exact right_distrib_aux P Q R
  zero_mul P := by exact zeroOp_mulOp P
  mul_zero P := by exact mulOp_zeroOp P
  mul_assoc P Q R := by exact mulOp_assoc P Q R
  one := oneOp D
  one_mul P := by exact oneOp_mulOp P
  mul_one P := by exact mulOp_oneOp P
  npow n P := Nat.rec (oneOp D) (fun _ acc => mulOp acc P) n
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  natCast n := ofCoeff D (n : A)
  natCast_zero := by
    ext i
    change (ofCoeff D ((0 : ℕ) : A)).coeff i = (zeroOp : D.PseudoDiffOperator).coeff i
    simp [zeroOp]
  natCast_succ n := by
    ext i
    change (ofCoeff D (((n + 1 : ℕ) : A))).coeff i =
      (ofCoeff D (n : A)).coeff i + (oneOp D).coeff i
    simp only [coeff_ofCoeff, oneOp, Nat.cast_add, Nat.cast_one]
    split_ifs <;> simp
  intCast z := ofCoeff D (z : A)
  intCast_ofNat n := by
    ext i
    change (ofCoeff D ((n : ℤ) : A)).coeff i = (ofCoeff D (n : A)).coeff i
    simp
  intCast_negSucc n := by
    ext i
    change (ofCoeff D ((Int.negSucc n : ℤ) : A)).coeff i = -(ofCoeff D ((n + 1 : ℕ) : A)).coeff i
    simp only [coeff_ofCoeff, Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
    split_ifs <;> simp

@[simp]
theorem coeff_zero (i : ℤ) : (0 : D.PseudoDiffOperator).coeff i = 0 := rfl

@[simp]
theorem coeff_one (i : ℤ) : (1 : D.PseudoDiffOperator).coeff i = if i = 0 then 1 else 0 := by
  change (oneOp D).coeff i = _
  exact coeff_ofCoeff 1 i

@[simp]
theorem coeff_add (P Q : D.PseudoDiffOperator) (i : ℤ) :
    (P + Q).coeff i = P.coeff i + Q.coeff i := rfl

@[simp]
theorem coeff_neg (P : D.PseudoDiffOperator) (i : ℤ) :
    (-P).coeff i = -P.coeff i := rfl

@[simp]
theorem coeff_sub (P Q : D.PseudoDiffOperator) (i : ℤ) :
    (P - Q).coeff i = P.coeff i - Q.coeff i := rfl

@[simp]
theorem coeff_natCast (n : ℕ) (i : ℤ) :
    (n : D.PseudoDiffOperator).coeff i = if i = 0 then (n : A) else 0 := by
  change (ofCoeff D (n : A)).coeff i = _
  simp

@[simp]
theorem coeff_intCast (z : ℤ) (i : ℤ) :
    (z : D.PseudoDiffOperator).coeff i = if i = 0 then (z : A) else 0 := by
  change (ofCoeff D (z : A)).coeff i = _
  simp

/-- Explicit finite-sum formula for `(P * Q).coeff k` given any upper bounds `N₁, N₂`. -/
theorem coeff_mul_eq {P Q : D.PseudoDiffOperator} {N₁ N₂ : ℤ}
    (h1 : ∀ i : ℤ, N₁ < i → P.coeff i = 0)
    (h2 : ∀ l : ℤ, N₂ < l → Q.coeff l = 0) (k : ℤ) :
    (P * Q).coeff k =
      ∑ j ∈ Finset.range (N₁ + N₂ - k + 1).toNat,
        ∑ i ∈ Finset.Icc (k - N₂) N₁,
          genBinom i j • (P.coeff i * iterDeriv D j (Q.coeff (k + j - i))) := by
  change (mulOp P Q).coeff k = _
  exact coeff_mulOp_eq h1 h2 k

/-- Degree upper bound: `(P * Q).coeff k = 0` for `k > N₁ + N₂`. -/
theorem coeff_mul_eq_zero_of_gt {P Q : D.PseudoDiffOperator} {N₁ N₂ k : ℤ}
    (h1 : ∀ i : ℤ, N₁ < i → P.coeff i = 0)
    (h2 : ∀ l : ℤ, N₂ < l → Q.coeff l = 0) (hk : N₁ + N₂ < k) :
    (P * Q).coeff k = 0 := by
  change (mulOp P Q).coeff k = 0
  exact coeff_mulOp_eq_zero_of_gt h1 h2 hk

/-- Coefficient formula for the product of two monomials `(a ∂^n) * (b ∂^m)`. -/
theorem coeff_single_mul_single (a b : A) (n m k : ℤ) :
    (single D a n * single D b m).coeff k =
      if k ≤ n + m then
        genBinom n (n + m - k).toNat • (a * iterDeriv D (n + m - k).toNat b)
      else 0 := by
  change (mulOp (single D a n) (single D b m)).coeff k = _
  exact coeff_single_mulOp_single a b n m k

/-- Coefficient of a finite sum of pseudo-differential operators. -/
theorem coeff_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → D.PseudoDiffOperator) (k : ℤ) :
    (∑ x ∈ s, f x).coeff k = ∑ x ∈ s, (f x).coeff k := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact coeff_zero k
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, coeff_add, ih]

/-- Canonical embedding `ℚ →+* D.PseudoDiffOperator`. -/
@[expose] noncomputable def ratAlgebraMap (D : Derivation ℚ A A) : ℚ →+* D.PseudoDiffOperator where
  toFun q := ofCoeff D (algebraMap ℚ A q)
  map_one' := by
    ext i
    change (ofCoeff D (algebraMap ℚ A 1)).coeff i = (1 : D.PseudoDiffOperator).coeff i
    rw [coeff_ofCoeff, map_one, coeff_one]
  map_mul' q₁ q₂ := by
    ext k
    change (ofCoeff D (algebraMap ℚ A (q₁ * q₂))).coeff k =
      (ofCoeff D (algebraMap ℚ A q₁) * ofCoeff D (algebraMap ℚ A q₂)).coeff k
    have hmul : (ofCoeff D (algebraMap ℚ A q₁) * ofCoeff D (algebraMap ℚ A q₂)).coeff k =
        (single D (algebraMap ℚ A q₁) 0 * single D (algebraMap ℚ A q₂) 0).coeff k := rfl
    rw [hmul, coeff_single_mul_single, coeff_ofCoeff]
    by_cases hk : k ≤ 0
    · have hk00 : k ≤ 0 + 0 := by omega
      rw [ite_eq_left_iff.mpr (fun hc => absurd hk00 hc)]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (-k).toNat ≠ 0)
        have hpos : (0 + 0 - k).toNat = m + 1 := by omega
        rw [ite_eq_right_iff.mpr (fun h => absurd h hk0), hpos, iterDeriv_algebraMap_succ]
        simp
    · have hk00 : ¬k ≤ 0 + 0 := by omega
      have hne : k ≠ 0 := by omega
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne),
        ite_eq_right_iff.mpr (fun h => absurd h hk00)]
  map_zero' := by
    ext i
    change (ofCoeff D (algebraMap ℚ A 0)).coeff i = (0 : D.PseudoDiffOperator).coeff i
    rw [coeff_ofCoeff, map_zero, ite_self, coeff_zero]
  map_add' q₁ q₂ := by
    ext i
    change (ofCoeff D (algebraMap ℚ A (q₁ + q₂))).coeff i =
      (ofCoeff D (algebraMap ℚ A q₁) + ofCoeff D (algebraMap ℚ A q₂)).coeff i
    rw [coeff_add, coeff_ofCoeff, coeff_ofCoeff, coeff_ofCoeff, map_add]
    split_ifs <;> simp

/-- `ℚ`-algebra structure on `D.PseudoDiffOperator`. -/
noncomputable instance instAlgebraRat : Algebra ℚ D.PseudoDiffOperator where
  smul := smulOp
  algebraMap := ratAlgebraMap D
  commutes' q P := by
    ext k
    change (ofCoeff D (algebraMap ℚ A q) * P).coeff k =
      (P * ofCoeff D (algebraMap ℚ A q)).coeff k
    obtain ⟨NP, hP⟩ := P.bddAbove
    have hL : (ofCoeff D (algebraMap ℚ A q) * P).coeff k = q • P.coeff k := by
      rw [ofCoeff, coeff_mul_eq (N₁ := 0) (fun i hi => by simp [ne_of_gt hi]) hP]
      by_cases hk : k ≤ NP
      · have h0_mem : (0 : ℤ) ∈ Finset.Icc (k - NP) 0 := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
        have h0_r : 0 ∈ Finset.range (0 + NP - k + 1).toNat := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single 0]
        · rw [Finset.sum_eq_single 0]
          · simp [Algebra.algebraMap_eq_smul_one]
          · intro i _ hi0; simp [hi0]
          · intro hnot; exact absurd h0_mem hnot
        · intro j _ hj0
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases hi0 : i = 0
          · subst hi0
            have hgb : genBinom 0 j = 0 := by
              have := genBinom_natCast 0 j
              simpa [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj0)] using this
            simp [hgb]
          · simp [hi0]
        · intro hnot; exact absurd h0_r hnot
      · push Not at hk
        rw [hP k hk, smul_zero]
        have h0 : (0 + NP - k + 1).toNat = 0 := by omega
        rw [h0, Finset.range_zero, Finset.sum_empty]
    have hR : (P * ofCoeff D (algebraMap ℚ A q)).coeff k = q • P.coeff k := by
      rw [ofCoeff, coeff_mul_eq (N₂ := 0) hP (fun l hl => by simp [ne_of_gt hl])]
      by_cases hk : k ≤ NP
      · have hk_mem : k ∈ Finset.Icc (k - 0) NP := Finset.mem_Icc.mpr ⟨by omega, hk⟩
        have h0_r : 0 ∈ Finset.range (NP + 0 - k + 1).toNat := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single 0]
        · rw [Finset.sum_eq_single k]
          · simp [Algebra.algebraMap_eq_smul_one]
          · intro i _ hik
            have hne : k - i ≠ 0 := by omega
            simp [coeff_single, hne]
          · intro hnot; exact absurd hk_mem hnot
        · intro j _ hj0
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases h0 : k + (j : ℤ) - i = 0
          · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hj0
            have hiter : iterDeriv D j (algebraMap ℚ A q) = 0 := by
              rw [hm]; exact iterDeriv_algebraMap_succ D m q
            simp [coeff_single, h0, hiter]
          · simp [coeff_single, h0]
        · intro hnot; exact absurd h0_r hnot
      · push Not at hk
        rw [hP k hk, smul_zero]
        have h0 : (NP + 0 - k + 1).toNat = 0 := by omega
        rw [h0, Finset.range_zero, Finset.sum_empty]
    exact hL.trans hR.symm
  smul_def' q P := by
    ext k
    change q • P.coeff k = (ofCoeff D (algebraMap ℚ A q) * P).coeff k
    obtain ⟨NP, hP⟩ := P.bddAbove
    rw [ofCoeff, coeff_mul_eq (N₁ := 0) (fun i hi => by simp [ne_of_gt hi]) hP]
    by_cases hk : k ≤ NP
    · have h0_mem : (0 : ℤ) ∈ Finset.Icc (k - NP) 0 := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      have h0_r : 0 ∈ Finset.range (0 + NP - k + 1).toNat := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single 0]
      · rw [Finset.sum_eq_single 0]
        · simp [Algebra.algebraMap_eq_smul_one]
        · intro i _ hi0; simp [hi0]
        · intro hnot; exact absurd h0_mem hnot
      · intro j _ hj0
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hi0 : i = 0
        · subst hi0
          have hgb : genBinom 0 j = 0 := by
            have := genBinom_natCast 0 j
            simpa [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj0)] using this
          simp [hgb]
        · simp [hi0]
      · intro hnot; exact absurd h0_r hnot
    · push Not at hk
      rw [hP k hk, smul_zero]
      have h0 : (0 + NP - k + 1).toNat = 0 := by omega
      rw [h0, Finset.range_zero, Finset.sum_empty]

@[simp]
theorem coeff_smul (q : ℚ) (P : D.PseudoDiffOperator) (i : ℤ) :
    (q • P).coeff i = q • P.coeff i := rfl

@[simp]
theorem ofCoeff_zero : ofCoeff D (0 : A) = 0 := by ext i; simp

@[simp]
theorem ofCoeff_one : ofCoeff D (1 : A) = 1 := by ext i; simp

@[simp]
theorem ofCoeff_add (a b : A) : ofCoeff D (a + b) = ofCoeff D a + ofCoeff D b := by
  ext i; simp; split_ifs <;> simp

@[simp]
theorem ofCoeff_neg (a : A) : ofCoeff D (-a) = -ofCoeff D a := by
  ext i; simp; split_ifs <;> simp

@[simp]
theorem ofCoeff_sub (a b : A) : ofCoeff D (a - b) = ofCoeff D a - ofCoeff D b := by
  ext i; simp; split_ifs <;> simp

@[simp]
theorem ofCoeff_smul (q : ℚ) (a : A) : ofCoeff D (q • a) = q • ofCoeff D a := by
  ext i; simp

@[simp]
theorem ofCoeff_mul (a b : A) : ofCoeff D (a * b) = ofCoeff D a * ofCoeff D b := by
  ext k
  have hmul : (ofCoeff D a * ofCoeff D b).coeff k = (single D a 0 * single D b 0).coeff k := rfl
  rw [hmul, coeff_single_mul_single, coeff_ofCoeff]
  by_cases hk : k ≤ 0
  · have hk00 : k ≤ 0 + 0 := by omega
    rw [ite_eq_left_iff.mpr (fun hc => absurd hk00 hc)]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hgb : genBinom 0 (-k).toNat = 0 := by
        have := genBinom_natCast 0 (-k).toNat
        simpa [Nat.choose_eq_zero_of_lt (by omega : 0 < (-k).toNat)] using this
      have hpos : (0 + 0 - k).toNat = (-k).toNat := by omega
      rw [ite_eq_right_iff.mpr (fun h => absurd h hk0), hpos, hgb, zero_smul]
  · have hk00 : ¬k ≤ 0 + 0 := by omega
    have hne : k ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h hne),
      ite_eq_right_iff.mpr (fun h => absurd h hk00)]

/-- Factoring `a ∂^n = ofCoeff D a * single D 1 n`. -/
theorem single_eq_ofCoeff_mul_single_one (a : A) (n : ℤ) :
    single D a n = ofCoeff D a * single D 1 n := by
  ext k
  have hmul : (ofCoeff D a * single D 1 n).coeff k = (single D a 0 * single D 1 n).coeff k := rfl
  rw [hmul, coeff_single_mul_single, coeff_single]
  by_cases hkn : k ≤ n
  · have hk0n : k ≤ 0 + n := by omega
    rw [ite_eq_left_iff.mpr (fun hc => absurd hk0n hc)]
    by_cases heq : k = n
    · subst heq; simp
    · have hgb : genBinom 0 (n - k).toNat = 0 := by
        have := genBinom_natCast 0 (n - k).toNat
        simpa [Nat.choose_eq_zero_of_lt (by omega : 0 < (n - k).toNat)] using this
      have hsub : (0 + n - k).toNat = (n - k).toNat := by omega
      rw [ite_eq_right_iff.mpr (fun h => absurd h heq), hsub, hgb, zero_smul]
  · have hk0n : ¬k ≤ 0 + n := by omega
    have hne : k ≠ n := by omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h hne),
      ite_eq_right_iff.mpr (fun h => absurd h hk0n)]

@[simp]
theorem single_one_mul_single_one (n m : ℤ) :
    single D 1 n * single D 1 m = single D 1 (n + m) := by
  ext k
  rw [coeff_single_mul_single, coeff_single]
  by_cases hknm : k ≤ n + m
  · rw [ite_eq_left_iff.mpr (fun hc => absurd hknm hc)]
    by_cases heq : k = n + m
    · subst heq; simp
    · obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (n + m - k).toNat ≠ 0)
      have hiter : iterDeriv D (n + m - k).toNat (1 : A) = 0 := by
        rw [hs, iterDeriv_succ]
        clear hs
        induction s with
        | zero => simp
        | succ s ihs => rw [iterDeriv_succ, ihs, map_zero]
      simp [heq, hiter]
  · have hne : k ≠ n + m := by omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h hknm),
      ite_eq_right_iff.mpr (fun h => absurd h hne)]

@[simp]
theorem del_mul_delInv : del D * delInv D = 1 := by
  ext i; simp [del, delInv]

@[simp]
theorem delInv_mul_del : delInv D * del D = 1 := by
  ext i; simp [del, delInv]

/-- Fundamental Leibniz commutation `∂ * a = a * ∂ + D(a)`. -/
theorem del_mul_ofCoeff (a : A) :
    del D * ofCoeff D a = ofCoeff D a * del D + ofCoeff D (D a) := by
  ext k
  have h1 : (del D * ofCoeff D a).coeff k = (single D 1 1 * single D a 0).coeff k := rfl
  have h2 : (ofCoeff D a * del D).coeff k = (single D a 0 * single D 1 1).coeff k := rfl
  rw [coeff_add, h1, h2, coeff_single_mul_single, coeff_single_mul_single, coeff_ofCoeff]
  by_cases hk1 : k ≤ 1
  · have h1k0 : k ≤ 1 + 0 := by omega
    have h0k1 : k ≤ 0 + 1 := by omega
    rw [ite_eq_left_iff.mpr (fun hc => absurd h1k0 hc),
      ite_eq_left_iff.mpr (fun hc => absurd h0k1 hc)]
    by_cases h1k : k = 1
    · subst h1k; simp
    · by_cases h0k : k = 0
      · subst h0k
        have hgb1 : genBinom 1 1 = 1 := by simpa using genBinom_natCast 1 1
        have hgb0 : genBinom 0 1 = 0 := by simpa using genBinom_natCast 0 1
        simp [hgb1, hgb0]
      · have hgb1 : genBinom 1 (1 + 0 - k).toNat = 0 := by
          have h := genBinom_natCast 1 (1 + 0 - k).toNat
          rwa [Nat.choose_eq_zero_of_lt (by omega : 1 < (1 + 0 - k).toNat), Nat.cast_zero] at h
        have hgb0 : genBinom 0 (0 + 1 - k).toNat = 0 := by
          have h := genBinom_natCast 0 (0 + 1 - k).toNat
          rwa [Nat.choose_eq_zero_of_lt (by omega : 0 < (0 + 1 - k).toNat), Nat.cast_zero] at h
        rw [ite_eq_right_iff.mpr (fun h => absurd h h0k), hgb1, hgb0, zero_smul, zero_smul,
          add_zero]
  · have h1k0 : ¬k ≤ 1 + 0 := by omega
    have h0k1 : ¬k ≤ 0 + 1 := by omega
    have hne0 : k ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h h1k0),
      ite_eq_right_iff.mpr (fun h => absurd h h0k1),
      ite_eq_right_iff.mpr (fun h => absurd h hne0), add_zero]

/-- Integration-by-parts identity `∂⁻¹ * D(U) * ∂⁻¹ = U * ∂⁻¹ - ∂⁻¹ * U`. -/
theorem delInv_mul_ofCoeff_mul_delInv {U u : A} (hU : D U = u) :
    delInv D * ofCoeff D u * delInv D = ofCoeff D U * delInv D - delInv D * ofCoeff D U := by
  have h1 : del D * ofCoeff D U - ofCoeff D U * del D = ofCoeff D u := by
    rw [← hU, del_mul_ofCoeff, add_sub_cancel_left]
  calc
    delInv D * ofCoeff D u * delInv D
      = delInv D * (del D * ofCoeff D U - ofCoeff D U * del D) * delInv D := by rw [h1]
    _ = delInv D * (del D * ofCoeff D U) * delInv D -
          delInv D * (ofCoeff D U * del D) * delInv D := by
        rw [mul_sub, sub_mul]
    _ = (delInv D * del D) * ofCoeff D U * delInv D -
          delInv D * ofCoeff D U * (del D * delInv D) := by
        simp only [mul_assoc]
    _ = ofCoeff D U * delInv D - delInv D * ofCoeff D U := by
        rw [delInv_mul_del, del_mul_delInv, one_mul, mul_one]

end RingStructure

end Derivation.PseudoDiffOperator
