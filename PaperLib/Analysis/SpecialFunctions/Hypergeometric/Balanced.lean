module

public import PaperLib.Analysis.SpecialFunctions.Racah

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Balanced Generalized Hypergeometric Series, Contiguous Shifts, Pfaff–Saalschütz, and Whipple

Algebraic transformation theory of balanced (Saalschützian) terminating generalized hypergeometric
series `ₚF_q` over characteristic-zero fields, built on `Hypergeometric.generalizedCoeff`,
`Hypergeometric.terminatingGeneralized`, `Hypergeometric.generalized`, `ordinaryHypergeometric`
(`₂F₁`), and `(ascPochhammer K n).eval`:

1. Negative-integer binomial ratio and tail nonvanishing utilities.
2. `s`-balancedness (`balanceExcess`, `IsKBalanced`, `IsBalanced`) with permutation invariance and
   nontrivial `ℚ` witnesses.
3. Contiguous shift relation C14 and its `r`-fold iteration (general and `₄F₃` specialization).
4. Pfaff–Saalschütz `₃F₂(1)` summation theorem.
5. Whipple's balanced `₄F₃(1)` transformation via a denominator-free ring-level double-sum identity.
6. Terminating `₂F₁(z)` reversal (homogeneous pole-free form and literal `ordinaryHypergeometric`).

## Main declarations

* `Hypergeometric.ascPochhammer_eval_neg_natCast_div_factorial`,
  `Hypergeometric.ascPochhammer_eval_shift_ne_zero_of_le`.
* `Hypergeometric.balanceExcess`, `Hypergeometric.IsKBalanced`, `Hypergeometric.IsBalanced`,
  `Hypergeometric.isBalanced_witness_rat`, `Hypergeometric.not_isBalanced_witness_rat`.
* `Hypergeometric.generalized_eq_one_of_upper_zero`,
  `Hypergeometric.terminatingGeneralized_contiguous`,
  `Hypergeometric.terminatingGeneralized_contiguous_iter`,
  `Hypergeometric.generalized_contiguous_iter`,
  `Hypergeometric.generalized_four_three_contiguous_iter`.
* `Hypergeometric.terminatingGeneralized_pfaffSaalschutz`,
  `Hypergeometric.generalized_pfaffSaalschutz`,
  `Hypergeometric.terminatingGeneralized_whipple_balanced`,
  `Hypergeometric.generalized_whipple_balanced`,
  `Hypergeometric.sum_choose_ascPochhammer_reversal`,
  `Hypergeometric.ordinaryHypergeometric_neg_natCast_reversal`.
-/

@[expose] public section

namespace Hypergeometric

open Finset Polynomial
open scoped Nat

/-! ### 1. Pochhammer Algebraic Utilities -/
section PochhammerUtils

/-- Negative-integer Pochhammer ratio: `(-m)_k / k! = (-1)^k * m.choose k` in characteristic
zero. -/
theorem ascPochhammer_eval_neg_natCast_div_factorial {K : Type*} [Field K] [CharZero K]
    (m k : ℕ) :
    (ascPochhammer K k).eval (-(m : K)) / (k ! : K) = (-1 : K) ^ k * (m.choose k : K) := by
  rw [TauCeti.ascPochhammer_eval_neg_natCast]
  have hk : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  field_simp [hk]

/-- Nonvanishing of `(a)_n` implies nonvanishing of the tail `(a + m)_{n - m}` for `m ≤ n`. -/
theorem ascPochhammer_eval_shift_ne_zero_of_le {R : Type*} [Semiring R] {m n : ℕ} {a : R}
    (hmn : m ≤ n) (hn : (ascPochhammer R n).eval a ≠ 0) :
    (ascPochhammer R (n - m)).eval (a + m) ≠ 0 := by
  have h := TauCeti.ascPochhammer_add_eval a m (n - m)
  rw [Nat.add_sub_of_le hmn] at h; exact right_ne_zero_of_mul (h ▸ hn)

private lemma ascPochhammer_eval_split {R : Type*} [CommSemiring R] {k n : ℕ} (hkn : k ≤ n)
    (a : R) :
    (ascPochhammer R n).eval a =
      (ascPochhammer R k).eval a * (ascPochhammer R (n - k)).eval (a + k) := by
  conv_lhs => rw [← Nat.add_sub_of_le hkn, TauCeti.ascPochhammer_add_eval]

private lemma ascPochhammer_eval_one_sub_sub_nat_mul {R : Type*} [CommRing R]
    {k n : ℕ} (hkn : k ≤ n) (u : R) :
    (ascPochhammer R k).eval (1 - u - n) * (ascPochhammer R (n - k)).eval u =
      (-1 : R) ^ k * (ascPochhammer R n).eval u := by
  have h1 := TauCeti.ascPochhammer_eval_neg_sub_add_one (u + ((n - k : ℕ) : R)) k
  rw [show -(u + ((n - k : ℕ) : R)) - (k : R) + 1 = 1 - u - n by
    rw [Nat.cast_sub hkn]; ring] at h1
  rw [h1, mul_comm _ ((ascPochhammer R (n - k)).eval u), ← mul_assoc, mul_comm _ ((-1 : R) ^ k),
    mul_assoc, ← TauCeti.ascPochhammer_add_eval u (n - k) k, Nat.sub_add_cancel hkn]

private lemma ascPochhammer_eval_eq_neg_one_pow_mul {R : Type*} [CommRing R]
    {k n : ℕ} (hkn : k ≤ n) (u : R) :
    (ascPochhammer R n).eval u =
      (-1 : R) ^ k * ((ascPochhammer R k).eval (1 - u - n) * (ascPochhammer R (n - k)).eval u) := by
  rw [ascPochhammer_eval_one_sub_sub_nat_mul hkn u, ← mul_assoc, ← mul_pow]; simp

private lemma ascPochhammer_eval_one_sub_sub_nat_ne_zero {K : Type*} [Field K]
    {k n : ℕ} {u : K} (hkn : k ≤ n) (hu : (ascPochhammer K n).eval u ≠ 0) :
    (ascPochhammer K k).eval (1 - u - n) ≠ 0 :=
  left_ne_zero_of_mul
    ((ascPochhammer_eval_one_sub_sub_nat_mul hkn u).symm ▸
      mul_ne_zero (pow_ne_zero k (by norm_num)) hu)

private lemma neg_one_pow_sq {R : Type*} [CommRing R] (k : ℕ) : ((-1 : R) ^ k) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

private lemma neg_one_pow_four {R : Type*} [CommRing R] (k : ℕ) : ((-1 : R) ^ k) ^ 4 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

end PochhammerUtils

/-! ### 2. `s`-Balancedness of Hypergeometric Parameters -/
section BalancedParams
variable {R : Type*} [AddCommGroup R] {p q : ℕ}

/-- The balance excess `(∑ j, b j) - (∑ i, a i)` of upper parameters `a` and lower parameters
`b`. -/
def balanceExcess (a : Fin p → R) (b : Fin q → R) : R := (∑ j, b j) - ∑ i, a i

/-- Definitional expansion of `Hypergeometric.balanceExcess`. -/
theorem balanceExcess_def (a : Fin p → R) (b : Fin q → R) :
    balanceExcess a b = (∑ j, b j) - ∑ i, a i := rfl

/-- `Hypergeometric.balanceExcess` is invariant under permuting the upper parameters. -/
theorem balanceExcess_comp_perm_upper (a : Fin p → R) (b : Fin q → R) (σ : Equiv.Perm (Fin p)) :
    balanceExcess (a ∘ σ) b = balanceExcess a b := by
  simp only [balanceExcess_def, Function.comp_apply, Equiv.sum_comp σ a]

/-- `Hypergeometric.balanceExcess` is invariant under permuting the lower parameters. -/
theorem balanceExcess_comp_perm_lower (a : Fin p → R) (b : Fin q → R) (τ : Equiv.Perm (Fin q)) :
    balanceExcess a (b ∘ τ) = balanceExcess a b := by
  simp only [balanceExcess_def, Function.comp_apply, Equiv.sum_comp τ b]

/-- Parameter vectors `(a, b)` are `s`-balanced (or `s`-Saalschützian) when
`balanceExcess a b = s`, i.e., `(∑ j, b j) - (∑ i, a i) = s`. -/
def IsKBalanced (s : R) (a : Fin p → R) (b : Fin q → R) : Prop := balanceExcess a b = s

@[simp, grind =] theorem isKBalanced_iff (s : R) (a : Fin p → R) (b : Fin q → R) :
    IsKBalanced s a b ↔ balanceExcess a b = s := Iff.rfl

/-- `Hypergeometric.IsKBalanced` is invariant under permuting the upper parameters. -/
theorem isKBalanced_comp_perm_upper_iff (s : R) (a : Fin p → R) (b : Fin q → R)
    (σ : Equiv.Perm (Fin p)) : IsKBalanced s (a ∘ σ) b ↔ IsKBalanced s a b := by
  simp only [isKBalanced_iff, balanceExcess_comp_perm_upper]

/-- `Hypergeometric.IsKBalanced` is invariant under permuting the lower parameters. -/
theorem isKBalanced_comp_perm_lower_iff (s : R) (a : Fin p → R) (b : Fin q → R)
    (τ : Equiv.Perm (Fin q)) : IsKBalanced s a (b ∘ τ) ↔ IsKBalanced s a b := by
  simp only [isKBalanced_iff, balanceExcess_comp_perm_lower]

/-- Parameter vectors `(a, b)` are balanced (Saalschützian) when `balanceExcess a b = 1`. -/
def IsBalanced [One R] (a : Fin p → R) (b : Fin q → R) : Prop := IsKBalanced 1 a b

@[simp, grind =] theorem isBalanced_iff [One R] (a : Fin p → R) (b : Fin q → R) :
    IsBalanced a b ↔ balanceExcess a b = 1 := Iff.rfl

/-- `Hypergeometric.IsBalanced` is invariant under permuting the upper parameters. -/
theorem isBalanced_comp_perm_upper_iff [One R] (a : Fin p → R) (b : Fin q → R)
    (σ : Equiv.Perm (Fin p)) : IsBalanced (a ∘ σ) b ↔ IsBalanced a b := by
  simp only [isBalanced_iff, balanceExcess_comp_perm_upper]

/-- `Hypergeometric.IsBalanced` is invariant under permuting the lower parameters. -/
theorem isBalanced_comp_perm_lower_iff [One R] (a : Fin p → R) (b : Fin q → R)
    (τ : Equiv.Perm (Fin q)) : IsBalanced a (b ∘ τ) ↔ IsBalanced a b := by
  simp only [isBalanced_iff, balanceExcess_comp_perm_lower]

/-- Non-vacuity witness on `ℚ`: the `₃F₂` parameters `(-1, 1, 2; 2, 1)` are balanced. -/
theorem isBalanced_witness_rat : IsBalanced ![-(1 : ℚ), 1, 2] ![(2 : ℚ), 1] := by
  rw [isBalanced_iff, balanceExcess_def, Fin.sum_univ_three, Fin.sum_univ_two]; norm_num

/-- Negative non-vacuity witness on `ℚ`: the `₃F₂` parameters `(-1, 1, 2; 2, 2)` are not
balanced. -/
theorem not_isBalanced_witness_rat : ¬ IsBalanced ![-(1 : ℚ), 1, 2] ![(2 : ℚ), 2] := by
  rw [isBalanced_iff, balanceExcess_def, Fin.sum_univ_three, Fin.sum_univ_two]; norm_num

end BalancedParams

/-! ### 3. Contiguous Shift Relation C14 and Its `r`-Fold Iteration -/
section Contiguous

/-- If any upper parameter vanishes, then `Hypergeometric.generalized a b z = 1`. -/
theorem generalized_eq_one_of_upper_zero {K : Type*} [Field K] [TopologicalSpace K] {p q : ℕ}
    {a : Fin p → K} (b : Fin q → K) (z : K) {i₀ : Fin p} (ha : a i₀ = 0) :
    generalized a b z = 1 := by
  rw [← terminatingGeneralized_eq_generalized b z (m := 0) (by simpa using ha),
    terminatingGeneralized_zero]

private lemma generalizedCoeff_contiguous_step {K : Type*} [Field K] [CharZero K] {p q : ℕ}
    (A : K) (a : Fin p → K) (b : Fin q → K) (z : K) (l : ℕ) (hb : ∀ j : Fin q, b j ≠ 0) :
    generalizedCoeff (Fin.cons A a) b z (l + 1) -
        generalizedCoeff (Fin.cons (A - 1) a) b z (l + 1) =
      z * ((∏ i, a i) / ∏ j, b j) *
        generalizedCoeff (Fin.cons A (fun i ↦ a i + 1)) (fun j ↦ b j + 1) z l := by
  have hA : (ascPochhammer K (l + 1)).eval A - (ascPochhammer K (l + 1)).eval (A - 1) =
      (l + 1 : K) * (ascPochhammer K l).eval A := by
    rw [ascPochhammer_succ_eval, TauCeti.ascPochhammer_succ_eval_left, sub_add_cancel]; ring
  have ha_prod : (∏ i, (ascPochhammer K (l + 1)).eval (a i)) =
      (∏ i, a i) * ∏ i, (ascPochhammer K l).eval (a i + 1) := by
    simp_rw [TauCeti.ascPochhammer_succ_eval_left, prod_mul_distrib]
  have hb_prod : (∏ j, (ascPochhammer K (l + 1)).eval (b j)) =
      (∏ j, b j) * ∏ j, (ascPochhammer K l).eval (b j + 1) := by
    simp_rw [TauCeti.ascPochhammer_succ_eval_left, prod_mul_distrib]
  have hfac : ((l + 1)! : K) = (l + 1 : K) * (l ! : K) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hb0 : (∏ j, b j) ≠ 0 := prod_ne_zero_iff.mpr fun j _ ↦ hb j
  have hl1 : (l + 1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero l
  have hlf : (l ! : K) ≠ 0 := Nat.cast_ne_zero.mpr l.factorial_ne_zero
  simp only [generalizedCoeff_def, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [← sub_div, ← sub_mul, ← sub_mul, hA, ha_prod, hb_prod, hfac, pow_succ]
  by_cases hbl : (∏ j, (ascPochhammer K l).eval (b j + 1)) = 0
  · simp [hbl]
  · field_simp [hb0, hl1, hlf, hbl]

/-- Single-step contiguous shift relation (C14) for terminating generalized hypergeometric series:
when `a i₀ = -(n : K)` and `b j ≠ 0` for all `j`, decrementing the distinguished upper parameter
`A` produces a shifted `ₚF_q` term of degree `n - 1`. -/
theorem terminatingGeneralized_contiguous {K : Type*} [Field K] [CharZero K] {p q : ℕ}
    {n : ℕ} (A : K) {a : Fin p → K} (b : Fin q → K) (z : K) {i₀ : Fin p}
    (ha : a i₀ = -(n : K)) (hb : ∀ j : Fin q, b j ≠ 0) :
    terminatingGeneralized n (Fin.cons A a) b z =
      z * ((∏ i, a i) / ∏ j, b j) *
          terminatingGeneralized (n - 1) (Fin.cons A (fun i ↦ a i + 1)) (fun j ↦ b j + 1) z +
        terminatingGeneralized n (Fin.cons (A - 1) a) b z := by
  cases n with
  | zero => simp [prod_eq_zero (mem_univ i₀) (by simpa using ha)]
  | succ m =>
    rw [Nat.add_sub_cancel, ← sub_eq_iff_eq_add, terminatingGeneralized_def,
      terminatingGeneralized_def, terminatingGeneralized_def,
      sum_range_succ' (fun k ↦ generalizedCoeff (Fin.cons A a) b z k),
      sum_range_succ' (fun k ↦ generalizedCoeff (Fin.cons (A - 1) a) b z k),
      generalizedCoeff_zero, generalizedCoeff_zero, add_sub_add_right_eq_sub,
      ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun l _ ↦ generalizedCoeff_contiguous_step A a b z l hb

/-- `r`-fold iterated contiguous shift relation (C14) for `Hypergeometric.terminatingGeneralized`
when `r ≤ n`, `a i₀ = -(n : K)`, and `(b j)_r ≠ 0` for all `j`. -/
theorem terminatingGeneralized_contiguous_iter {K : Type*} [Field K] [CharZero K] {p q : ℕ}
    {n r : ℕ} (A : K) {a : Fin p → K} (b : Fin q → K) (z : K) {i₀ : Fin p}
    (ha : a i₀ = -(n : K)) (hr : r ≤ n) (hb : ∀ j : Fin q, (ascPochhammer K r).eval (b j) ≠ 0) :
    terminatingGeneralized n (Fin.cons A a) b z =
      z ^ r * ((∏ i, (ascPochhammer K r).eval (a i)) / ∏ j, (ascPochhammer K r).eval (b j)) *
          terminatingGeneralized (n - r) (Fin.cons A (fun i ↦ a i + r)) (fun j ↦ b j + r) z +
        ∑ s ∈ range r,
          z ^ s * ((∏ i, (ascPochhammer K s).eval (a i)) / ∏ j, (ascPochhammer K s).eval (b j)) *
            terminatingGeneralized (n - s)
              (Fin.cons (A - 1) (fun i ↦ a i + s)) (fun j ↦ b j + s) z := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hrn : r ≤ n := Nat.le_of_succ_le hr
    have hbr : ∀ j, (ascPochhammer K r).eval (b j) ≠ 0 := fun j ↦
      TauCeti.ascPochhammer_eval_ne_zero_of_le (Nat.le_succ r) (hb j)
    have hbr1 : ∀ j, b j + (r : K) ≠ 0 := fun j ↦
      right_ne_zero_of_mul (ascPochhammer_succ_eval r (b j) ▸ hb j)
    have hstep := terminatingGeneralized_contiguous (n := n - r) A (a := fun i ↦ a i + r)
      (b := fun j ↦ b j + r) z (i₀ := i₀) (by rw [ha, Nat.cast_sub hrn]; ring) hbr1
    have hshift_a : (fun i ↦ a i + (r : K) + 1) = (fun i ↦ a i + ((r + 1 : ℕ) : K)) := by
      funext i; push_cast; ring
    have hshift_b : (fun j ↦ b j + (r : K) + 1) = (fun j ↦ b j + ((r + 1 : ℕ) : K)) := by
      funext j; push_cast; ring
    rw [hshift_a, hshift_b, Nat.sub_sub] at hstep
    rw [ih hrn hbr, hstep, mul_add, sum_range_succ]
    have ha_prod : (∏ i, (ascPochhammer K (r + 1)).eval (a i)) =
        (∏ i, (ascPochhammer K r).eval (a i)) * ∏ i, (a i + r) := by
      simp_rw [ascPochhammer_succ_eval, prod_mul_distrib]
    have hb_prod : (∏ j, (ascPochhammer K (r + 1)).eval (b j)) =
        (∏ j, (ascPochhammer K r).eval (b j)) * ∏ j, (b j + r) := by
      simp_rw [ascPochhammer_succ_eval, prod_mul_distrib]
    rw [ha_prod, hb_prod, pow_succ, ← div_mul_div_comm]; ring

/-- `r`-fold iterated contiguous shift relation (C14) for `Hypergeometric.generalized` over a
topological field of characteristic zero. -/
theorem generalized_contiguous_iter {K : Type*} [Field K] [CharZero K] [TopologicalSpace K]
    {p q : ℕ} {n r : ℕ} (A : K) {a : Fin p → K} (b : Fin q → K) (z : K) {i₀ : Fin p}
    (ha : a i₀ = -(n : K)) (hr : r ≤ n) (hb : ∀ j : Fin q, (ascPochhammer K r).eval (b j) ≠ 0) :
    generalized (Fin.cons A a) b z =
      z ^ r * ((∏ i, (ascPochhammer K r).eval (a i)) / ∏ j, (ascPochhammer K r).eval (b j)) *
          generalized (Fin.cons A (fun i ↦ a i + r)) (fun j ↦ b j + r) z +
        ∑ s ∈ range r,
          z ^ s * ((∏ i, (ascPochhammer K s).eval (a i)) / ∏ j, (ascPochhammer K s).eval (b j)) *
            generalized (Fin.cons (A - 1) (fun i ↦ a i + s)) (fun j ↦ b j + s) z := by
  have hmain := terminatingGeneralized_contiguous_iter A b z ha hr hb
  rw [terminatingGeneralized_eq_generalized b z (i₀ := Fin.succ i₀) (by simpa using ha),
    terminatingGeneralized_eq_generalized _ z (i₀ := Fin.succ i₀)
      (by simp [ha, Nat.cast_sub hr]; ring)] at hmain
  rw [hmain]; congr 1
  refine sum_congr rfl fun s hs ↦ ?_
  have hsn : s ≤ n := le_trans (le_of_lt (mem_range.mp hs)) hr
  rw [terminatingGeneralized_eq_generalized _ z (i₀ := Fin.succ i₀)
    (by simp [ha, Nat.cast_sub hsn]; ring)]

/-- `₄F₃` specialization of the `r`-fold iterated contiguous shift relation (C14) when
`B = -(n : K)`, `r ≤ n`, and `(E)_r`, `(F)_r`, `(G)_r` are nonzero. -/
theorem generalized_four_three_contiguous_iter {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] {n r : ℕ} (A B C D E F G z : K) (hB : B = -(n : K)) (hr : r ≤ n)
    (hE : (ascPochhammer K r).eval E ≠ 0) (hF : (ascPochhammer K r).eval F ≠ 0)
    (hG : (ascPochhammer K r).eval G ≠ 0) :
    generalized ![A, B, C, D] ![E, F, G] z =
      z ^ r * (((ascPochhammer K r).eval B * (ascPochhammer K r).eval C *
          (ascPochhammer K r).eval D) /
        ((ascPochhammer K r).eval E * (ascPochhammer K r).eval F *
          (ascPochhammer K r).eval G)) *
        generalized ![A, B + r, C + r, D + r] ![E + r, F + r, G + r] z +
      ∑ s ∈ range r,
        z ^ s * (((ascPochhammer K s).eval B * (ascPochhammer K s).eval C *
            (ascPochhammer K s).eval D) /
          ((ascPochhammer K s).eval E * (ascPochhammer K s).eval F *
            (ascPochhammer K s).eval G)) *
          generalized ![A - 1, B + s, C + s, D + s] ![E + s, F + s, G + s] z := by
  have hb : ∀ j : Fin 3, (ascPochhammer K r).eval (![E, F, G] j) ≠ 0 := fun j ↦ by
    fin_cases j <;> assumption
  have h := generalized_contiguous_iter A (a := ![B, C, D]) (b := ![E, F, G]) z (i₀ := 0)
    (by simpa using hB) hr hb
  have hcons : Fin.cons A ![B, C, D] = ![A, B, C, D] := rfl
  have hshift_u : ∀ (X : K) (s : ℕ),
      Fin.cons X (fun i : Fin 3 ↦ ![B, C, D] i + (s : K)) = ![X, B + s, C + s, D + s] :=
    fun X s ↦ by funext i; fin_cases i <;> rfl
  have hshift_l : ∀ (s : ℕ),
      (fun j : Fin 3 ↦ ![E, F, G] j + (s : K)) = ![E + s, F + s, G + s] :=
    fun s ↦ by funext j; fin_cases j <;> rfl
  rw [hcons] at h
  simpa only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hshift_u, hshift_l] using h

end Contiguous

/-! ### 4. Pfaff–Saalschütz `₃F₂(1)` Summation Theorem -/
section PfaffSaalschutz

private lemma sum_choose_pfaffSaalschutz_poly {R : Type*} [CommRing R] (a b c : R) (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : R) *
      (ascPochhammer R (n - k)).eval (a + b - c) * (ascPochhammer R (n - k)).eval (c + k) *
      (ascPochhammer R k).eval (c - a) * (ascPochhammer R k).eval (c - b) =
      (ascPochhammer R n).eval a * (ascPochhammer R n).eval b := by
  calc _ = ∑ k ∈ range (n + 1), ∑ i ∈ range (k + 1),
        (n.choose i : R) * ((n - i).choose (k - i) : R) *
        (ascPochhammer R (n - i)).eval (a + b - c) * (ascPochhammer R i).eval (1 - a - n) *
        (-1 : R) ^ k * (ascPochhammer R k).eval (c - a) *
        (ascPochhammer R (n - k)).eval (c + k) := by
        refine sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
        have hcb : (ascPochhammer R k).eval (c - b) =
            (-1 : R) ^ k * ∑ i ∈ range (k + 1), (k.choose i : R) *
              (ascPochhammer R i).eval (1 - a - n) *
              (ascPochhammer R (k - i)).eval (a + b - c + ((n - k : ℕ) : R)) := by
          have hmul : (-1 : R) ^ k * (ascPochhammer R k).eval (-(c - b) - k + 1) =
              (ascPochhammer R k).eval (c - b) := by
            rw [TauCeti.ascPochhammer_eval_neg_sub_add_one, ← mul_assoc, ← mul_pow]; simp
          rw [← hmul,
            show -(c - b) - (k : R) + 1 = (1 - a - n) + (a + b - c + ((n - k : ℕ) : R)) by
              rw [Nat.cast_sub hkn]; ring, ascPochhammer_eval_add_eq_sum]
        rw [hcb, ← mul_assoc, mul_sum]
        refine sum_congr rfl fun i hi ↦ ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
        have hcomb : (n.choose k : R) * (k.choose i : R) =
            (n.choose i : R) * ((n - i).choose (k - i) : R) := by
          simpa only [Nat.cast_mul] using
            congrArg (Nat.cast : ℕ → R) (Nat.choose_mul (n := n) (k := k) (s := i) hik)
        have hpoch : (ascPochhammer R (n - k)).eval (a + b - c) *
            (ascPochhammer R (k - i)).eval (a + b - c + ((n - k : ℕ) : R)) =
            (ascPochhammer R (n - i)).eval (a + b - c) := by
          rw [← TauCeti.ascPochhammer_add_eval, show (n - k) + (k - i) = n - i by omega]
        calc _ = ((n.choose k : R) * (k.choose i : R)) *
                ((ascPochhammer R (n - k)).eval (a + b - c) *
                  (ascPochhammer R (k - i)).eval (a + b - c + ((n - k : ℕ) : R))) *
                ((ascPochhammer R i).eval (1 - a - n) * (-1 : R) ^ k *
                  (ascPochhammer R k).eval (c - a) * (ascPochhammer R (n - k)).eval (c + k)) := by
              ring
          _ = _ := by rw [hcomb, hpoch]; ring
    _ = ∑ i ∈ range (n + 1), ∑ k ∈ Ico i (n + 1),
        (n.choose i : R) * ((n - i).choose (k - i) : R) *
        (ascPochhammer R (n - i)).eval (a + b - c) * (ascPochhammer R i).eval (1 - a - n) *
        (-1 : R) ^ k * (ascPochhammer R k).eval (c - a) *
        (ascPochhammer R (n - k)).eval (c + k) := by
        simp_rw [range_eq_Ico]; rw [← sum_Ico_Ico_comm]
    _ = ∑ i ∈ range (n + 1), (ascPochhammer R n).eval a *
        ((n.choose i : R) * (ascPochhammer R i).eval (c - a) *
          (ascPochhammer R (n - i)).eval (a + b - c)) := by
        refine sum_congr rfl fun i hi ↦ ?_
        have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
        rw [sum_Ico_eq_sum_range, show n + 1 - i = (n - i) + 1 by omega]
        have ha : ((-1 : R) ^ i * (ascPochhammer R i).eval (1 - a - n)) *
            (ascPochhammer R (n - i)).eval a = (ascPochhammer R n).eval a := by
          rw [mul_assoc, ascPochhammer_eval_one_sub_sub_nat_mul hin a, ← mul_assoc, ← mul_pow]
          simp
        calc _ = (n.choose i : R) * (ascPochhammer R (n - i)).eval (a + b - c) *
                ((-1 : R) ^ i * (ascPochhammer R i).eval (1 - a - n)) *
                (ascPochhammer R i).eval (c - a) *
                ∑ m ∈ range (n - i + 1), (-1 : R) ^ m * ((n - i).choose m : R) *
                  (ascPochhammer R m).eval ((c + i) - a) *
                  (ascPochhammer R (n - i - m)).eval ((c + i) + m) := by
              rw [mul_sum]; refine sum_congr rfl fun m _ ↦ ?_
              rw [Nat.add_sub_cancel_left, show n - (i + m) = n - i - m by omega, pow_add,
                TauCeti.ascPochhammer_add_eval (c - a) i m,
                show c - a + (i : R) = (c + i) - a by ring,
                Nat.cast_add, show c + ((i : R) + m) = (c + i) + m by ring]; ring
          _ = (n.choose i : R) * (ascPochhammer R i).eval (c - a) *
                (ascPochhammer R (n - i)).eval (a + b - c) *
                (((-1 : R) ^ i * (ascPochhammer R i).eval (1 - a - n)) *
                  (ascPochhammer R (n - i)).eval a) := by
              rw [TauCeti.sum_neg_one_pow_mul_choose_ascPochhammer (n - i) ((c + i) - a) (c + i),
                show (c + i) - ((c + i) - a) = a by ring]; ring
          _ = _ := by rw [ha]; ring
    _ = (ascPochhammer R n).eval a * (ascPochhammer R n).eval b := by
        rw [← mul_sum, ← ascPochhammer_eval_add_eq_sum (c - a) (a + b - c) n,
          show (c - a) + (a + b - c) = b by ring]

/-- **Pfaff–Saalschütz `₃F₂(1)` summation theorem** for `Hypergeometric.terminatingGeneralized`:
over any field `K` of characteristic zero, if `(E)_n ≠ 0` and `(E - A - B)_n ≠ 0`, then
`₃F₂(-n, A, B; E, 1 + A + B - E - n; 1) = ((E - A)_n * (E - B)_n) / ((E)_n * (E - A - B)_n)`. -/
theorem terminatingGeneralized_pfaffSaalschutz {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (A B E : K) (hE : (ascPochhammer K n).eval E ≠ 0)
    (hEAB : (ascPochhammer K n).eval (E - A - B) ≠ 0) :
    terminatingGeneralized n ![-(n : K), A, B] ![E, 1 + A + B - E - n] 1 =
      ((ascPochhammer K n).eval (E - A) * (ascPochhammer K n).eval (E - B)) /
        ((ascPochhammer K n).eval E * (ascPochhammer K n).eval (E - A - B)) := by
  rw [eq_div_iff (mul_ne_zero hE hEAB), terminatingGeneralized_def, sum_mul,
    ← sum_choose_pfaffSaalschutz_poly (E - A) (E - B) E n]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hkf : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hEk : (ascPochhammer K k).eval E ≠ 0 := TauCeti.ascPochhammer_eval_ne_zero_of_le hkn hE
  have hFk : (ascPochhammer K k).eval (1 + A + B - E - n) ≠ 0 := by
    simpa only [show 1 - (E - A - B) - (n : K) = 1 + A + B - E - n by ring] using
      ascPochhammer_eval_one_sub_sub_nat_ne_zero hkn hEAB
  have hneg : (ascPochhammer K k).eval (-(n : K)) =
      (-1 : K) ^ k * (n.choose k : K) * (k ! : K) :=
    (div_eq_iff hkf).mp (ascPochhammer_eval_neg_natCast_div_factorial n k)
  have hFsolve := ascPochhammer_eval_eq_neg_one_pow_mul hkn (E - A - B)
  rw [show 1 - (E - A - B) - (n : K) = 1 + A + B - E - n by ring] at hFsolve
  simp only [generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_pow,
    mul_one, show (E - A) + (E - B) - E = E - A - B by ring, sub_sub_cancel]
  rw [hneg, ascPochhammer_eval_split hkn E, hFsolve]
  field_simp [hkf, hEk, hFk]; rw [neg_one_pow_sq]; ring

/-- **Pfaff–Saalschütz `₃F₂(1)` summation theorem** for `Hypergeometric.generalized` over a
topological field of characteristic zero. -/
theorem generalized_pfaffSaalschutz {K : Type*} [Field K] [CharZero K] [TopologicalSpace K]
    (n : ℕ) (A B E : K) (hE : (ascPochhammer K n).eval E ≠ 0)
    (hEAB : (ascPochhammer K n).eval (E - A - B) ≠ 0) :
    generalized ![-(n : K), A, B] ![E, 1 + A + B - E - n] 1 =
      ((ascPochhammer K n).eval (E - A) * (ascPochhammer K n).eval (E - B)) /
        ((ascPochhammer K n).eval E * (ascPochhammer K n).eval (E - A - B)) := by
  rw [← terminatingGeneralized_eq_generalized _ 1 (m := n) (i₀ := 0) rfl]
  exact terminatingGeneralized_pfaffSaalschutz n A B E hE hEAB

end PfaffSaalschutz

/-! ### 5. Whipple's Balanced `₄F₃(1)` Transformation -/
section Whipple

private lemma sum_range_sub_comm {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → ℕ → M) :
    ∑ k ∈ range (n + 1), ∑ j ∈ range (n - k + 1), f k j =
      ∑ j ∈ range (n + 1), ∑ k ∈ range (n - j + 1), f k j := by
  have hL : ∀ k ∈ range (n + 1),
      ∑ j ∈ range (n - k + 1), f k j = ∑ j ∈ range (n + 1), if k + j ≤ n then f k j else 0 :=
    fun k hk ↦ by
      rw [← sum_filter]; refine sum_congr ?_ fun _ _ ↦ rfl
      ext j; simp only [mem_filter, mem_range] at hk ⊢; omega
  have hR : ∀ j ∈ range (n + 1),
      ∑ k ∈ range (n - j + 1), f k j = ∑ k ∈ range (n + 1), if k + j ≤ n then f k j else 0 :=
    fun j hj ↦ by
      rw [← sum_filter]; refine sum_congr ?_ fun _ _ ↦ rfl
      ext k; simp only [mem_filter, mem_range] at hj ⊢; omega
  rw [sum_congr rfl hL, sum_comm, sum_congr rfl fun j hj ↦ (hR j hj).symm]

private lemma choose_mul_sub_choose_comm {n k j : ℕ} (hkj : k + j ≤ n) :
    n.choose k * (n - k).choose j = n.choose j * (n - j).choose k := by
  rw [← Nat.choose_symm (show k ≤ n by omega),
    Nat.choose_mul (n := n) (k := n - k) (s := j) (by omega),
    Nat.sub_right_comm, Nat.choose_symm (show k ≤ n - j by omega)]

private lemma sum_choose_whipple_poly {R : Type*} [CommRing R] (n : ℕ) (A B C E F : R) :
    ∑ k ∈ range (n + 1), (n.choose k : R) *
      (ascPochhammer R k).eval A * (ascPochhammer R k).eval B * (ascPochhammer R k).eval C *
      (ascPochhammer R (n - k)).eval (E + k) * (ascPochhammer R (n - k)).eval (F + k) *
      (ascPochhammer R (n - k)).eval (E + F - A - B - C) =
    ∑ j ∈ range (n + 1), (n.choose j : R) *
      (ascPochhammer R j).eval (E - A) * (ascPochhammer R j).eval (F - A) *
      (ascPochhammer R j).eval (E + F - A - B - C) * (ascPochhammer R (n - j)).eval A *
      (ascPochhammer R (n - j)).eval (E + F - A - B + j) *
      (ascPochhammer R (n - j)).eval (E + F - A - C + j) := by
  calc _ = ∑ k ∈ range (n + 1), ∑ j ∈ range (n - k + 1),
        (n.choose j : R) * ((n - j).choose k : R) *
        (ascPochhammer R j).eval (E - A) * (ascPochhammer R j).eval (F - A) *
        (ascPochhammer R j).eval (E + F - A - B - C) * (ascPochhammer R (n - j)).eval A *
        (ascPochhammer R (n - j - k)).eval (E + F - A - B - C + j) *
        (ascPochhammer R (n - j - k)).eval (E + F - A + j + k) *
        (ascPochhammer R k).eval B * (ascPochhammer R k).eval C := by
        refine sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
        have hps := (sum_choose_pfaffSaalschutz_poly (E + k) (F + k) (E + F - A + k) (n - k)).symm
        rw [show (E + k) + (F + k) - (E + F - A + k) = A + k by ring,
          show (E + F - A + k) - (E + k) = F - A by ring,
          show (E + F - A + k) - (F + k) = E - A by ring] at hps
        calc _ = ((n.choose k : R) * (ascPochhammer R k).eval A * (ascPochhammer R k).eval B *
                (ascPochhammer R k).eval C * (ascPochhammer R (n - k)).eval (E + F - A - B - C)) *
              ((ascPochhammer R (n - k)).eval (E + k) *
                (ascPochhammer R (n - k)).eval (F + k)) := by ring
          _ = _ := by
              rw [hps, mul_sum]; refine sum_congr rfl fun j hj ↦ ?_
              have hkj : k + j ≤ n := by have := Nat.lt_succ_iff.mp (mem_range.mp hj); omega
              have hcomb : (n.choose k : R) * ((n - k).choose j : R) =
                  (n.choose j : R) * ((n - j).choose k : R) := by
                simpa only [Nat.cast_mul] using
                  congrArg (Nat.cast : ℕ → R) (choose_mul_sub_choose_comm hkj)
              have hA : (ascPochhammer R k).eval A * (ascPochhammer R (n - j - k)).eval (A + k) =
                  (ascPochhammer R (n - j)).eval A := by
                rw [← TauCeti.ascPochhammer_add_eval, show k + (n - j - k) = n - j by omega]
              have hEFABC : (ascPochhammer R (n - k)).eval (E + F - A - B - C) =
                  (ascPochhammer R j).eval (E + F - A - B - C) *
                    (ascPochhammer R (n - j - k)).eval (E + F - A - B - C + j) := by
                rw [← TauCeti.ascPochhammer_add_eval, show j + (n - j - k) = n - k by omega]
              rw [show n - k - j = n - j - k by omega,
                show E + F - A + (k : R) + j = E + F - A + j + k by ring, hEFABC]
              calc _ = ((n.choose k : R) * ((n - k).choose j : R)) *
                      ((ascPochhammer R k).eval A * (ascPochhammer R (n - j - k)).eval (A + k)) *
                      ((ascPochhammer R j).eval (E - A) * (ascPochhammer R j).eval (F - A) *
                        (ascPochhammer R j).eval (E + F - A - B - C) *
                        (ascPochhammer R (n - j - k)).eval (E + F - A - B - C + j) *
                        (ascPochhammer R (n - j - k)).eval (E + F - A + j + k) *
                        (ascPochhammer R k).eval B * (ascPochhammer R k).eval C) := by ring
                _ = _ := by rw [hcomb, hA]; ring
    _ = ∑ j ∈ range (n + 1), ∑ k ∈ range (n - j + 1), _ := sum_range_sub_comm n _
    _ = _ := by
        refine sum_congr rfl fun j _ ↦ ?_
        have hps2 := sum_choose_pfaffSaalschutz_poly
          (E + F - A - B + j) (E + F - A - C + j) (E + F - A + j) (n - j)
        rw [show (E + F - A - B + j) + (E + F - A - C + j) - (E + F - A + j) =
            E + F - A - B - C + j by ring,
          show (E + F - A + j) - (E + F - A - B + j) = B by ring,
          show (E + F - A + j) - (E + F - A - C + j) = C by ring] at hps2
        calc _ = ((n.choose j : R) * (ascPochhammer R j).eval (E - A) *
                (ascPochhammer R j).eval (F - A) * (ascPochhammer R j).eval (E + F - A - B - C) *
                (ascPochhammer R (n - j)).eval A) *
              ∑ k ∈ range (n - j + 1), ((n - j).choose k : R) *
                (ascPochhammer R (n - j - k)).eval (E + F - A - B - C + j) *
                (ascPochhammer R (n - j - k)).eval (E + F - A + j + k) *
                (ascPochhammer R k).eval B * (ascPochhammer R k).eval C := by
              rw [mul_sum]; refine sum_congr rfl fun k _ ↦ by ring
          _ = _ := by rw [hps2]; ring

private lemma generalizedCoeff_four_three_one_mul {K : Type*} [Field K] [CharZero K]
    {k n : ℕ} (hkn : k ≤ n) (u₁ u₂ u₃ v₁ v₂ w : K)
    (hv₁ : (ascPochhammer K n).eval v₁ ≠ 0) (hv₂ : (ascPochhammer K n).eval v₂ ≠ 0)
    (hw : (ascPochhammer K n).eval w ≠ 0) :
    generalizedCoeff ![-(n : K), u₁, u₂, u₃] ![v₁, v₂, 1 - w - n] 1 k *
        ((ascPochhammer K n).eval v₁ * (ascPochhammer K n).eval v₂ *
          (ascPochhammer K n).eval w) =
      (n.choose k : K) * (ascPochhammer K k).eval u₁ * (ascPochhammer K k).eval u₂ *
        (ascPochhammer K k).eval u₃ * (ascPochhammer K (n - k)).eval (v₁ + k) *
        (ascPochhammer K (n - k)).eval (v₂ + k) * (ascPochhammer K (n - k)).eval w := by
  have hkf : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hv₁k : (ascPochhammer K k).eval v₁ ≠ 0 := TauCeti.ascPochhammer_eval_ne_zero_of_le hkn hv₁
  have hv₂k : (ascPochhammer K k).eval v₂ ≠ 0 := TauCeti.ascPochhammer_eval_ne_zero_of_le hkn hv₂
  have hwk : (ascPochhammer K k).eval (1 - w - n) ≠ 0 :=
    ascPochhammer_eval_one_sub_sub_nat_ne_zero hkn hw
  have hneg : (ascPochhammer K k).eval (-(n : K)) =
      (-1 : K) ^ k * (n.choose k : K) * (k ! : K) :=
    (div_eq_iff hkf).mp (ascPochhammer_eval_neg_natCast_div_factorial n k)
  have hcoeff : generalizedCoeff ![-(n : K), u₁, u₂, u₃] ![v₁, v₂, 1 - w - n] 1 k =
      ((ascPochhammer K k).eval (-(n : K)) * (ascPochhammer K k).eval u₁ *
        (ascPochhammer K k).eval u₂ * (ascPochhammer K k).eval u₃) /
      ((k ! : K) * ((ascPochhammer K k).eval v₁ * (ascPochhammer K k).eval v₂ *
        (ascPochhammer K k).eval (1 - w - n))) := by
    rw [generalizedCoeff_def, Fin.prod_univ_four, Fin.prod_univ_three, one_pow, mul_one]; rfl
  rw [hcoeff, hneg, ascPochhammer_eval_split hkn v₁, ascPochhammer_eval_split hkn v₂,
    ascPochhammer_eval_eq_neg_one_pow_mul hkn w]
  field_simp [hkf, hv₁k, hv₂k, hwk]; rw [neg_one_pow_sq]; ring

/-- **Whipple's balanced `₄F₃(1)` transformation** for `Hypergeometric.terminatingGeneralized` over
any field `K` of characteristic zero. -/
theorem terminatingGeneralized_whipple_balanced {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (A B C E F : K)
    (hE : (ascPochhammer K n).eval E ≠ 0) (hF : (ascPochhammer K n).eval F ≠ 0)
    (hEFABC : (ascPochhammer K n).eval (E + F - A - B - C) ≠ 0)
    (hEFAB : (ascPochhammer K n).eval (E + F - A - B) ≠ 0)
    (hEFAC : (ascPochhammer K n).eval (E + F - A - C) ≠ 0)
    (hA : (ascPochhammer K n).eval A ≠ 0) :
    terminatingGeneralized n ![A, B, C, -(n : K)] ![E, F, 1 + A + B + C - E - F - n] 1 =
      ((ascPochhammer K n).eval A * (ascPochhammer K n).eval (E + F - A - B) *
          (ascPochhammer K n).eval (E + F - A - C)) /
        ((ascPochhammer K n).eval E * (ascPochhammer K n).eval F *
          (ascPochhammer K n).eval (E + F - A - B - C)) *
        terminatingGeneralized n ![-(n : K), E - A, F - A, E + F - A - B - C]
          ![E + F - A - B, E + F - A - C, 1 - A - n] 1 := by
  let σ : Equiv.Perm (Fin 4) :=
    { toFun := ![1, 2, 3, 0], invFun := ![3, 0, 1, 2],
      left_inv := fun i ↦ by fin_cases i <;> rfl,
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hperm : (![A, B, C, -(n : K)] : Fin 4 → K) = ![-(n : K), A, B, C] ∘ σ := by
    funext i; fin_cases i <;> rfl
  rw [hperm, terminatingGeneralized_comp_perm_upper, div_mul_eq_mul_div,
    eq_div_iff (mul_ne_zero (mul_ne_zero hE hF) hEFABC), terminatingGeneralized_def,
    terminatingGeneralized_def, sum_mul, mul_sum]
  calc _ = ∑ k ∈ range (n + 1), (n.choose k : K) * (ascPochhammer K k).eval A *
          (ascPochhammer K k).eval B * (ascPochhammer K k).eval C *
          (ascPochhammer K (n - k)).eval (E + k) * (ascPochhammer K (n - k)).eval (F + k) *
          (ascPochhammer K (n - k)).eval (E + F - A - B - C) := by
        refine sum_congr rfl fun k hk ↦ ?_
        rw [show 1 + A + B + C - E - F - (n : K) = 1 - (E + F - A - B - C) - n by ring]
        exact generalizedCoeff_four_three_one_mul (Nat.lt_succ_iff.mp (mem_range.mp hk))
          A B C E F (E + F - A - B - C) hE hF hEFABC
    _ = ∑ j ∈ range (n + 1), (n.choose j : K) * (ascPochhammer K j).eval (E - A) *
          (ascPochhammer K j).eval (F - A) * (ascPochhammer K j).eval (E + F - A - B - C) *
          (ascPochhammer K (n - j)).eval A *
          (ascPochhammer K (n - j)).eval (E + F - A - B + j) *
          (ascPochhammer K (n - j)).eval (E + F - A - C + j) := sum_choose_whipple_poly n A B C E F
    _ = _ := by
        refine sum_congr rfl fun j hj ↦ ?_
        have h := generalizedCoeff_four_three_one_mul (Nat.lt_succ_iff.mp (mem_range.mp hj))
          (E - A) (F - A) (E + F - A - B - C) (E + F - A - B) (E + F - A - C) A hEFAB hEFAC hA
        calc _ = generalizedCoeff ![-(n : K), E - A, F - A, E + F - A - B - C]
                ![E + F - A - B, E + F - A - C, 1 - A - n] 1 j *
                ((ascPochhammer K n).eval (E + F - A - B) *
                  (ascPochhammer K n).eval (E + F - A - C) * (ascPochhammer K n).eval A) := by
              rw [h]; ring
          _ = _ := by ring

/-- **Whipple's balanced `₄F₃(1)` transformation** for `Hypergeometric.generalized` over a
topological field of characteristic zero. -/
theorem generalized_whipple_balanced {K : Type*} [Field K] [CharZero K] [TopologicalSpace K]
    (n : ℕ) (A B C E F : K)
    (hE : (ascPochhammer K n).eval E ≠ 0) (hF : (ascPochhammer K n).eval F ≠ 0)
    (hEFABC : (ascPochhammer K n).eval (E + F - A - B - C) ≠ 0)
    (hEFAB : (ascPochhammer K n).eval (E + F - A - B) ≠ 0)
    (hEFAC : (ascPochhammer K n).eval (E + F - A - C) ≠ 0)
    (hA : (ascPochhammer K n).eval A ≠ 0) :
    generalized ![A, B, C, -(n : K)] ![E, F, 1 + A + B + C - E - F - n] 1 =
      ((ascPochhammer K n).eval A * (ascPochhammer K n).eval (E + F - A - B) *
          (ascPochhammer K n).eval (E + F - A - C)) /
        ((ascPochhammer K n).eval E * (ascPochhammer K n).eval F *
          (ascPochhammer K n).eval (E + F - A - B - C)) *
        generalized ![-(n : K), E - A, F - A, E + F - A - B - C]
          ![E + F - A - B, E + F - A - C, 1 - A - n] 1 := by
  rw [← terminatingGeneralized_eq_generalized _ 1 (m := n) (i₀ := 3) rfl,
    ← terminatingGeneralized_eq_generalized _ 1 (m := n) (i₀ := 0) rfl]
  exact terminatingGeneralized_whipple_balanced n A B C E F hE hF hEFABC hEFAB hEFAC hA

end Whipple

/-! ### 6. Terminating `₂F₁(z)` Reversal -/
section Reversal

private lemma sum_choose_ascPochhammer_reversal_poly {R : Type*} [CommRing R]
    (n : ℕ) (A C x y : R) :
    ∑ m ∈ range (n + 1), (-1 : R) ^ m * (n.choose m : R) * (ascPochhammer R m).eval A *
        (ascPochhammer R (n - m)).eval (C + m) * x ^ m * y ^ (n - m) =
      ∑ i ∈ range (n + 1), (n.choose i : R) * (ascPochhammer R (n - i)).eval (C - A) *
        (ascPochhammer R i).eval (C + n - i) * x ^ (n - i) * (y - x) ^ i := by
  calc _ = ∑ m ∈ range (n + 1), ∑ i ∈ range (n - m + 1),
        (n.choose i : R) * ((n - i).choose m : R) * (-1 : R) ^ m *
        (ascPochhammer R m).eval A * (ascPochhammer R (n - i - m)).eval (C + m) *
        (ascPochhammer R i).eval (C + n - i) * x ^ (n - i) * (y - x) ^ i := by
        refine sum_congr rfl fun m hm ↦ ?_
        have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
        have hy : y ^ (n - m) =
            ∑ i ∈ range (n - m + 1), ((n - m).choose i : R) * (y - x) ^ i * x ^ (n - m - i) := by
          rw [show y = (y - x) + x by ring, add_pow]; refine sum_congr rfl fun i _ ↦ by ring
        rw [hy, mul_sum]; refine sum_congr rfl fun i hi ↦ ?_
        have hmi : m + i ≤ n := by have := Nat.lt_succ_iff.mp (mem_range.mp hi); omega
        have hcomb : (n.choose m : R) * ((n - m).choose i : R) =
            (n.choose i : R) * ((n - i).choose m : R) := by
          simpa only [Nat.cast_mul] using
            congrArg (Nat.cast : ℕ → R) (choose_mul_sub_choose_comm hmi)
        have hC : (ascPochhammer R (n - m)).eval (C + m) =
            (ascPochhammer R (n - i - m)).eval (C + m) * (ascPochhammer R i).eval (C + n - i) := by
          have h := TauCeti.ascPochhammer_add_eval (C + m) (n - i - m) i
          rw [show (n - i - m) + i = n - m by omega,
            show C + (m : R) + ((n - i - m : ℕ) : R) = C + n - i by
              rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; ring] at h
          exact h
        have hx : x ^ m * x ^ (n - m - i) = x ^ (n - i) := by
          rw [← pow_add, show m + (n - m - i) = n - i by omega]
        calc _ = ((n.choose m : R) * ((n - m).choose i : R)) * (x ^ m * x ^ (n - m - i)) *
                (ascPochhammer R (n - m)).eval (C + m) *
                ((-1 : R) ^ m * (ascPochhammer R m).eval A * (y - x) ^ i) := by ring
          _ = _ := by rw [hcomb, hx, hC]; ring
    _ = ∑ i ∈ range (n + 1), ∑ m ∈ range (n - i + 1), _ := sum_range_sub_comm n _
    _ = _ := by
        refine sum_congr rfl fun i _ ↦ ?_
        have hinner := TauCeti.sum_neg_one_pow_mul_choose_ascPochhammer (n - i) A C
        calc _ = ((n.choose i : R) * (ascPochhammer R i).eval (C + n - i) *
                x ^ (n - i) * (y - x) ^ i) *
              ∑ m ∈ range (n - i + 1), (-1 : R) ^ m * ((n - i).choose m : R) *
                (ascPochhammer R m).eval A * (ascPochhammer R (n - i - m)).eval (C + m) := by
              rw [mul_sum]; refine sum_congr rfl fun m _ ↦ by ring
          _ = _ := by rw [hinner]; ring

/-- Homogeneous pole-free reversal identity for terminating `₂F₁` polynomials over any field `K`
with `(C)_n ≠ 0`, valid for all `x, y : K`. -/
theorem sum_choose_ascPochhammer_reversal {K : Type*} [Field K]
    (n : ℕ) (A C x y : K) (hC : (ascPochhammer K n).eval C ≠ 0) :
    ∑ m ∈ range (n + 1), (-1 : K) ^ m * (n.choose m : K) *
        ((ascPochhammer K m).eval A / (ascPochhammer K m).eval C) * x ^ m * y ^ (n - m) =
      ((ascPochhammer K n).eval C)⁻¹ *
        ∑ i ∈ range (n + 1), (n.choose i : K) * (ascPochhammer K (n - i)).eval (C - A) *
          (ascPochhammer K i).eval (C + n - i) * x ^ (n - i) * (y - x) ^ i := by
  rw [inv_mul_eq_div, eq_div_iff hC, sum_mul, ← sum_choose_ascPochhammer_reversal_poly]
  refine sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have hCm : (ascPochhammer K m).eval C ≠ 0 := TauCeti.ascPochhammer_eval_ne_zero_of_le hmn hC
  rw [ascPochhammer_eval_split hmn C]; field_simp [hCm]

/-- Terminating `₂F₁(z)` reversal transformation (T2106): over any topological field `K` of
characteristic zero, for `z ≠ 0`, `(C)_n ≠ 0`, and `(C - A)_n ≠ 0`,
`₂F₁(A, -n; C; z) = z^n * ((C - A)_n / (C)_n) * ₂F₁(-n, 1 - C - n; 1 + A - C - n; -((1 - z) / z))`.
-/
theorem ordinaryHypergeometric_neg_natCast_reversal {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] [IsTopologicalRing K] (n : ℕ) (A C z : K) (hz : z ≠ 0)
    (hC : (ascPochhammer K n).eval C ≠ 0) (hCA : (ascPochhammer K n).eval (C - A) ≠ 0) :
    ordinaryHypergeometric A (-(n : K)) C z =
      z ^ n * ((ascPochhammer K n).eval (C - A) / (ascPochhammer K n).eval C) *
        ordinaryHypergeometric (-(n : K)) (1 - C - n) (1 + A - C - n) (-((1 - z) / z)) := by
  have htrunc : ∀ (u v w : K),
      ordinaryHypergeometric (-(n : K)) u v w =
        ∑ k ∈ range (n + 1), (-1 : K) ^ k * (n.choose k : K) *
          ((ascPochhammer K k).eval u / (ascPochhammer K k).eval v) * w ^ k := by
    intro u v w
    rw [ordinaryHypergeometric_eq_tsum]; dsimp only
    rw [tsum_eq_sum (s := range (n + 1))]
    · refine sum_congr rfl fun k _ ↦ ?_
      have hneg := ascPochhammer_eval_neg_natCast_div_factorial (K := K) n k
      simp only [smul_eq_mul]; rw [← hneg]; ring
    · intro k hk
      have hlt : n < k := by rw [mem_range, not_lt] at hk; omega
      simp [ascPochhammer_eval_neg_natCast_of_lt hlt]
  rw [ordinaryHypergeometric_symm A (-(n : K)) C z, htrunc, htrunc]
  have hrev := sum_choose_ascPochhammer_reversal n A C z 1 hC
  simp only [one_pow, mul_one] at hrev
  rw [hrev, mul_sum, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have h1i : (ascPochhammer K i).eval (1 + A - C - n) ≠ 0 := by
    simpa only [show 1 - (C - A) - (n : K) = 1 + A - C - n by ring] using
      ascPochhammer_eval_one_sub_sub_nat_ne_zero hin hCA
  have hCA_eq : (ascPochhammer K n).eval (C - A) =
      (-1 : K) ^ i * ((ascPochhammer K i).eval (1 + A - C - n) *
        (ascPochhammer K (n - i)).eval (C - A)) := by
    simpa only [show 1 - (C - A) - (n : K) = 1 + A - C - n by ring] using
      ascPochhammer_eval_eq_neg_one_pow_mul hin (C - A)
  have hC_eq : (ascPochhammer K i).eval (1 - C - n) =
      (-1 : K) ^ i * (ascPochhammer K i).eval (C + n - i) := by
    simpa only [show -(C + n - i) - (i : K) + 1 = 1 - C - n by ring] using
      TauCeti.ascPochhammer_eval_neg_sub_add_one (C + n - i) i
  have hzi : (-((1 - z) / z)) ^ i = (-1 : K) ^ i * (1 - z) ^ i / z ^ i := by
    rw [neg_eq_neg_one_mul, mul_pow, div_pow, mul_div_assoc]
  have hzn : z ^ n = z ^ (n - i) * z ^ i := by rw [← pow_add, Nat.sub_add_cancel hin]
  rw [hCA_eq, hC_eq, hzi, hzn]
  field_simp [hC, h1i, pow_ne_zero i hz]; rw [neg_one_pow_four]; ring

end Reversal

end Hypergeometric
