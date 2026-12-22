module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Integer-Indexed Pochhammer Symbol and Real Appell $F_4$ Hypergeometric Series

This module defines the integer-indexed rising Pochhammer symbol $(a)_m$ for $a \in \mathbb{R}$
and $m \in \mathbb{Z}$ together with the real bivariate Appell fourth hypergeometric series
$$F_4(a_1, a_2; c_1, c_2; \xi_1, \xi_2)
  = \sum_{(m_1, m_2) \in \mathbb{N}^2}
    \frac{(a_1)_{m_1 + m_2}\,(a_2)_{m_1 + m_2}}{(c_1)_{m_1}\,(c_2)_{m_2}}
    \frac{\xi_1^{m_1}}{m_1!} \frac{\xi_2^{m_2}}{m_2!}.$$

## Main declarations

* `SpecialFunctions.intPochhammer`: integer-indexed Pochhammer symbol $(a)_m$ for
  $a \in \mathbb{R}$ and $m \in \mathbb{Z}$, equal to `(ascPochhammer ℝ n).eval a` for
  $m = n \ge 0$ and $(-1)^n / (1 - a)_n$ for $m = -n < 0$.
* `SpecialFunctions.intPochhammer_one_sub_neg`: unconditional reflection identity
  $(1 - a)_{-m} = (-1)^m / (a)_m$.
* `SpecialFunctions.intPochhammer_eq_gamma_div`: Gamma-quotient representation
  $(a)_m = \Gamma(a + m) / \Gamma(a)$ away from poles.
* `SpecialFunctions.appellF4Term`, `SpecialFunctions.appellF4`: summands and series of Appell's
  $F_4$ on $\mathbb{R}$, with `appellF4_comm_top` and `appellF4_swap`.
* `SpecialFunctions.summable_norm_appellF4Term`, `SpecialFunctions.summable_appellF4Term`,
  `SpecialFunctions.summable_appellF4Term_of_nonneg`: absolute convergence on
  $\sqrt{|\xi_1|} + \sqrt{|\xi_2|} < 1$ for $c_1, c_2 \notin -\mathbb{N}$.
* `SpecialFunctions.not_summable_appellF4Term_ones_of_one_lt`: divergence of
  $F_4(1, 1; 1, 1; \xi_1, \xi_2)$ for $\xi_1, \xi_2 \ge 0$ with $\sqrt{\xi_1} + \sqrt{\xi_2} > 1$.

## References

* K. B. Alkalaev, Semyon Mandrygin, *Multipoint conformal integrals in $D$ dimensions. Part II:
  Polygons and basis functions*, arXiv:2507.01904 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset Polynomial
open scoped Nat

namespace SpecialFunctions

/-! ### 1. Integer-indexed Pochhammer symbol -/

/-- The integer-indexed rising Pochhammer symbol $(a)_m$ for $a \in \mathbb{R}$ and
$m \in \mathbb{Z}$, equal to $(a)_n = \prod_{j=0}^{n-1} (a + j)$ for $m = n \ge 0$ and to
$(-1)^{k+1} / (1 - a)_{k+1}$ for $m = -(k + 1) < 0$. -/
noncomputable def intPochhammer (a : ℝ) (m : ℤ) : ℝ :=
  match m with
  | Int.ofNat n => (ascPochhammer ℝ n).eval a
  | Int.negSucc k => (-1 : ℝ) ^ (k + 1) / (ascPochhammer ℝ (k + 1)).eval (1 - a)

/-- Unapplied definitional characterization of `SpecialFunctions.intPochhammer`. -/
theorem intPochhammer_def (a : ℝ) :
    intPochhammer a = fun m ↦
      match m with
      | Int.ofNat n => (ascPochhammer ℝ n).eval a
      | Int.negSucc k => (-1 : ℝ) ^ (k + 1) / (ascPochhammer ℝ (k + 1)).eval (1 - a) := by rfl

/-- Evaluation $(a)_0 = 1$ at index $0$. -/
@[simp] theorem intPochhammer_zero (a : ℝ) : intPochhammer a 0 = 1 := by
  change (ascPochhammer ℝ 0).eval a = 1; simp

/-- Evaluation $(a)_1 = a$ at index $1$. -/
@[simp] theorem intPochhammer_one (a : ℝ) : intPochhammer a 1 = a := by
  change (ascPochhammer ℝ 1).eval a = a; simp

/-- Agreement of `intPochhammer` at non-negative integer indices with `ascPochhammer`. -/
@[simp low] theorem intPochhammer_natCast (a : ℝ) (n : ℕ) :
    intPochhammer a (n : ℤ) = (ascPochhammer ℝ n).eval a := by rfl

/-- Evaluation of `intPochhammer` at non-positive integer indices $-(n : \mathbb{Z})$. -/
@[simp] theorem intPochhammer_neg_natCast (a : ℝ) (n : ℕ) :
    intPochhammer a (-(n : ℤ)) = (-1 : ℝ) ^ n / (ascPochhammer ℝ n).eval (1 - a) := by
  cases n with | zero => simp | succ k => rfl

/-- Evaluation $(0)_n = \delta_{n, 0}$ at left argument $0$ and non-negative index $n$. -/
@[simp] theorem intPochhammer_zero_left_natCast (n : ℕ) :
    intPochhammer 0 (n : ℤ) = if n = 0 then 1 else 0 := by
  rw [intPochhammer_natCast]; cases n with
  | zero => simp
  | succ k => simp [ascPochhammer_succ_left]

/-- If $a \notin -\mathbb{N}$, then $(a)_n \ne 0$ for every $n \in \mathbb{N}$. -/
theorem intPochhammer_natCast_ne_zero {a : ℝ} {n : ℕ} (ha : ∀ k : ℕ, a ≠ -(k : ℝ)) :
    intPochhammer a (n : ℤ) ≠ 0 := by
  rw [intPochhammer_natCast]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast]
    exact mul_ne_zero ih fun hsum ↦ ha k (by linarith)

/-- Reflection identity $(1 - a)_{-n} = (-1)^n / (a)_n$ for non-positive integer indices. -/
theorem intPochhammer_one_sub_neg_natCast (a : ℝ) (n : ℕ) :
    intPochhammer (1 - a) (-(n : ℤ)) = (-1 : ℝ) ^ n / (ascPochhammer ℝ n).eval a := by
  rw [intPochhammer_neg_natCast, sub_sub_cancel]

/-- Unconditional reflection identity $(1 - a)_{-m} = (-1)^m / (a)_m$ for all $a \in \mathbb{R}$
and $m \in \mathbb{Z}$, holding across vanishing denominators via real division by zero. -/
theorem intPochhammer_one_sub_neg (a : ℝ) (m : ℤ) :
    intPochhammer (1 - a) (-m) = (-1 : ℝ) ^ m / intPochhammer a m := by
  cases m with
  | ofNat n => simp [intPochhammer_neg_natCast, sub_sub_cancel]
  | negSucc k =>
    have hns : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := rfl
    have hneg : -(Int.negSucc k) = ((k + 1 : ℕ) : ℤ) := rfl
    have hzpow : (-1 : ℝ) ^ (Int.negSucc k) = (-1 : ℝ) ^ (k + 1) := by
      rw [hns, zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
    have hsign_ne : (-1 : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hneg, intPochhammer_natCast, hzpow]
    change (ascPochhammer ℝ (k + 1)).eval (1 - a) =
      (-1 : ℝ) ^ (k + 1) / ((-1 : ℝ) ^ (k + 1) / (ascPochhammer ℝ (k + 1)).eval (1 - a))
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hsign_ne]

private lemma ascPochhammer_eval_one_sub (a : ℝ) (n : ℕ) :
    (ascPochhammer ℝ n).eval (1 - a) =
      (-1 : ℝ) ^ n * (ascPochhammer ℝ n).eval (a - (n : ℝ)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hlhs : (ascPochhammer ℝ (k + 1)).eval (1 - a) =
        (ascPochhammer ℝ k).eval (1 - a) * (1 - a + (k : ℝ)) := by
      rw [ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast]
    have hrhs : (ascPochhammer ℝ (k + 1)).eval (a - ((k + 1 : ℕ) : ℝ)) =
        (a - ((k + 1 : ℕ) : ℝ)) * (ascPochhammer ℝ k).eval (a - (k : ℝ)) := by
      have hshift : a - ((k + 1 : ℕ) : ℝ) + 1 = a - (k : ℝ) := by push_cast; ring
      rw [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one,
        hshift]
    rw [hlhs, ih, hrhs, pow_succ]; push_cast; ring

private lemma ascPochhammer_eval_eq_gamma_div {a : ℝ} (n : ℕ) (ha : ∀ k : ℕ, a ≠ -(k : ℝ)) :
    (ascPochhammer ℝ n).eval a = Real.Gamma (a + (n : ℝ)) / Real.Gamma a := by
  have hga : Real.Gamma a ≠ 0 := Real.Gamma_ne_zero ha
  induction n with
  | zero => simp [div_self hga]
  | succ k ih =>
    have hak : a + (k : ℝ) ≠ 0 := fun h ↦ ha k (by linarith)
    rw [ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast, ih, Nat.cast_succ,
      ← add_assoc, Real.Gamma_add_one hak]
    ring

/-- Gamma-quotient representation $(a)_m = \Gamma(a + m) / \Gamma(a)$ for all $a \in \mathbb{R}$
and $m \in \mathbb{Z}$ whenever neither $a$ nor $a + m$ is a non-positive integer. -/
theorem intPochhammer_eq_gamma_div {a : ℝ} (m : ℤ)
    (ha : ∀ k : ℕ, a ≠ -(k : ℝ)) (ham : ∀ k : ℕ, a + (m : ℝ) ≠ -(k : ℝ)) :
    intPochhammer a m = Real.Gamma (a + (m : ℝ)) / Real.Gamma a := by
  cases m with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, intPochhammer_natCast, Int.cast_natCast] using
      ascPochhammer_eval_eq_gamma_div n ha
  | negSucc k =>
    have hm_eq : (Int.negSucc k : ℤ) = -((k + 1 : ℕ) : ℤ) := rfl
    rw [hm_eq, intPochhammer_neg_natCast, ascPochhammer_eval_one_sub]
    have hb : ∀ j : ℕ, a - ((k + 1 : ℕ) : ℝ) ≠ -(j : ℝ) := fun j hj ↦
      ham j (by rw [hm_eq, Int.cast_neg, Int.cast_natCast]; linarith)
    have hpoch : (ascPochhammer ℝ (k + 1)).eval (a - ((k + 1 : ℕ) : ℝ)) =
        Real.Gamma a / Real.Gamma (a - ((k + 1 : ℕ) : ℝ)) := by
      have h := ascPochhammer_eval_eq_gamma_div (k + 1) hb
      rwa [sub_add_cancel] at h
    have hsign_ne : (-1 : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hpoch, Int.cast_neg, Int.cast_natCast, ← sub_eq_add_neg, mul_div_assoc',
      div_div_eq_mul_div, mul_div_mul_left _ _ hsign_ne]

/-- Away from non-positive integer poles of $\Gamma(a)$ and $\Gamma(a + m)$, $(a)_m \ne 0$. -/
theorem intPochhammer_ne_zero {a : ℝ} {m : ℤ}
    (ha : ∀ k : ℕ, a ≠ -(k : ℝ)) (ham : ∀ k : ℕ, a + (m : ℝ) ≠ -(k : ℝ)) :
    intPochhammer a m ≠ 0 := by
  rw [intPochhammer_eq_gamma_div m ha ham]
  exact div_ne_zero (Real.Gamma_ne_zero ham) (Real.Gamma_ne_zero ha)

/-! ### 2. Appell's fourth hypergeometric series $F_4$ -/

/-- The $(m_1, m_2)$-summand
$\frac{(a_1)_{m_1 + m_2} (a_2)_{m_1 + m_2}}{(c_1)_{m_1} (c_2)_{m_2}}
\frac{\xi_1^{m_1}}{m_1!} \frac{\xi_2^{m_2}}{m_2!}$
of Appell's fourth bivariate hypergeometric series $F_4$. -/
noncomputable def appellF4Term (a₁ a₂ c₁ c₂ ξ₁ ξ₂ : ℝ) (m : ℕ × ℕ) : ℝ :=
  ((ascPochhammer ℝ (m.1 + m.2)).eval a₁ * (ascPochhammer ℝ (m.1 + m.2)).eval a₂) /
    ((ascPochhammer ℝ m.1).eval c₁ * (ascPochhammer ℝ m.2).eval c₂) *
    (ξ₁ ^ m.1 / (m.1.factorial : ℝ)) * (ξ₂ ^ m.2 / (m.2.factorial : ℝ))

/-- Unapplied definitional characterization of `SpecialFunctions.appellF4Term`. -/
theorem appellF4Term_def (a₁ a₂ c₁ c₂ ξ₁ ξ₂ : ℝ) :
    appellF4Term a₁ a₂ c₁ c₂ ξ₁ ξ₂ = fun m ↦
      ((ascPochhammer ℝ (m.1 + m.2)).eval a₁ * (ascPochhammer ℝ (m.1 + m.2)).eval a₂) /
        ((ascPochhammer ℝ m.1).eval c₁ * (ascPochhammer ℝ m.2).eval c₂) *
        (ξ₁ ^ m.1 / (m.1.factorial : ℝ)) * (ξ₂ ^ m.2 / (m.2.factorial : ℝ)) := by rfl

/-- Evaluation of `appellF4Term` at a pair `m : ℕ × ℕ`. -/
theorem appellF4Term_apply (a₁ a₂ c₁ c₂ ξ₁ ξ₂ : ℝ) (m : ℕ × ℕ) :
    appellF4Term a₁ a₂ c₁ c₂ ξ₁ ξ₂ m =
      ((ascPochhammer ℝ (m.1 + m.2)).eval a₁ * (ascPochhammer ℝ (m.1 + m.2)).eval a₂) /
        ((ascPochhammer ℝ m.1).eval c₁ * (ascPochhammer ℝ m.2).eval c₂) *
        (ξ₁ ^ m.1 / (m.1.factorial : ℝ)) * (ξ₂ ^ m.2 / (m.2.factorial : ℝ)) := by rfl

/-- Evaluation of `appellF4Term` at an explicit pair `(m₁, m₂)`. -/
theorem appellF4Term_mk (a₁ a₂ c₁ c₂ ξ₁ ξ₂ : ℝ) (m₁ m₂ : ℕ) :
    appellF4Term a₁ a₂ c₁ c₂ ξ₁ ξ₂ (m₁, m₂) =
      ((ascPochhammer ℝ (m₁ + m₂)).eval a₁ * (ascPochhammer ℝ (m₁ + m₂)).eval a₂) /
        ((ascPochhammer ℝ m₁).eval c₁ * (ascPochhammer ℝ m₂).eval c₂) *
        (ξ₁ ^ m₁ / (m₁.factorial : ℝ)) * (ξ₂ ^ m₂ / (m₂.factorial : ℝ)) := by rfl

/-- Constant-term normalization `appellF4Term a₁ a₂ c₁ c₂ ξ₁ ξ₂ (0, 0) = 1`. -/
@[simp] theorem appellF4Term_zero_zero (a₁ a₂ c₁ c₂ ξ₁ ξ₂ : ℝ) :
    appellF4Term a₁ a₂ c₁ c₂ ξ₁ ξ₂ (0, 0) = 1 := by simp [appellF4Term_apply]

/-- Appell's fourth bivariate hypergeometric function
$F_4(a_1, a_2; c_1, c_2; \xi_1, \xi_2) = \sum_{(m_1, m_2) \in \mathbb{N}^2}
\mathrm{appellF4Term}(a_1, a_2, c_1, c_2, \xi_1, \xi_2, (m_1, m_2))$ on $\mathbb{R}$. -/
noncomputable def appellF4 (a₁ a₂ c₁ c₂ ξ₁ ξ₂ : ℝ) : ℝ :=
  ∑' m : ℕ × ℕ, appellF4Term a₁ a₂ c₁ c₂ ξ₁ ξ₂ m

/-- Unapplied definitional characterization of `SpecialFunctions.appellF4`. -/
theorem appellF4_def (a₁ a₂ c₁ c₂ : ℝ) :
    appellF4 a₁ a₂ c₁ c₂ = fun ξ₁ ξ₂ ↦ ∑' m : ℕ × ℕ, appellF4Term a₁ a₂ c₁ c₂ ξ₁ ξ₂ m := by rfl

/-- Applied series expansion of `SpecialFunctions.appellF4`. -/
theorem appellF4_apply (a₁ a₂ c₁ c₂ ξ₁ ξ₂ : ℝ) :
    appellF4 a₁ a₂ c₁ c₂ ξ₁ ξ₂ = ∑' m : ℕ × ℕ, appellF4Term a₁ a₂ c₁ c₂ ξ₁ ξ₂ m := by rfl

/-- Origin evaluation $F_4(a_1, a_2; c_1, c_2; 0, 0) = 1$. -/
@[simp] theorem appellF4_zero_zero (a₁ a₂ c₁ c₂ : ℝ) : appellF4 a₁ a₂ c₁ c₂ 0 0 = 1 := by
  rw [appellF4_apply, tsum_eq_single (0, 0)]
  · exact appellF4Term_zero_zero a₁ a₂ c₁ c₂ 0 0
  · rintro ⟨m₁, m₂⟩ hne
    rw [appellF4Term_mk]
    rcases eq_or_ne m₁ 0 with rfl | hm₁
    · have hm₂ : m₂ ≠ 0 := fun hm₂ ↦ hne (congrArg (Prod.mk 0) hm₂)
      simp [zero_pow hm₂]
    · simp [zero_pow hm₁]

/-- Upper-parameter symmetry of `appellF4Term` under swapping $a_1$ and $a_2$. -/
theorem appellF4Term_comm_top (a₁ a₂ c₁ c₂ ξ₁ ξ₂ : ℝ) (m : ℕ × ℕ) :
    appellF4Term a₂ a₁ c₁ c₂ ξ₁ ξ₂ m = appellF4Term a₁ a₂ c₁ c₂ ξ₁ ξ₂ m := by
  simp only [appellF4Term_apply, mul_comm ((ascPochhammer ℝ (m.1 + m.2)).eval a₂)]

/-- Upper-parameter symmetry $F_4(a_2, a_1; c_1, c_2; \xi_1, \xi_2) =
F_4(a_1, a_2; c_1, c_2; \xi_1, \xi_2)$. -/
theorem appellF4_comm_top (a₁ a₂ c₁ c₂ ξ₁ ξ₂ : ℝ) :
    appellF4 a₂ a₁ c₁ c₂ ξ₁ ξ₂ = appellF4 a₁ a₂ c₁ c₂ ξ₁ ξ₂ := by
  simp only [appellF4_apply, appellF4Term_comm_top]

/-- Simultaneous swap symmetry of `appellF4Term` in $(c_1, \xi_1, m_1) \leftrightarrow
(c_2, \xi_2, m_2)$. -/
theorem appellF4Term_swap (a₁ a₂ c₁ c₂ ξ₁ ξ₂ : ℝ) (m : ℕ × ℕ) :
    appellF4Term a₁ a₂ c₂ c₁ ξ₂ ξ₁ m.swap = appellF4Term a₁ a₂ c₁ c₂ ξ₁ ξ₂ m := by
  rcases m with ⟨m₁, m₂⟩; simp only [Prod.swap_prod_mk, appellF4Term_mk, add_comm m₂ m₁]; ring

/-- Simultaneous lower-parameter and argument symmetry
$F_4(a_1, a_2; c_2, c_1; \xi_2, \xi_1) = F_4(a_1, a_2; c_1, c_2; \xi_1, \xi_2)$. -/
theorem appellF4_swap (a₁ a₂ c₁ c₂ ξ₁ ξ₂ : ℝ) :
    appellF4 a₁ a₂ c₂ c₁ ξ₂ ξ₁ = appellF4 a₁ a₂ c₁ c₂ ξ₁ ξ₂ := by
  rw [appellF4_apply, appellF4_apply, ← (Equiv.prodComm ℕ ℕ).tsum_eq]
  exact tsum_congr fun m ↦ appellF4Term_swap a₁ a₂ c₁ c₂ ξ₁ ξ₂ m

/-! ### 3. Horn's absolute convergence theorem and boundary divergence -/

private lemma nat_choose_eq_div (m₁ m₂ : ℕ) :
    ((m₁ + m₂).choose m₁ : ℝ) = ((m₁ + m₂)! : ℝ) / ((m₁ ! : ℝ) * (m₂ ! : ℝ)) := by
  have h₁ : (m₁ ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m₁.factorial_ne_zero
  have h₂ : (m₂ ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m₂.factorial_ne_zero
  have hnat : ((m₁ + m₂).choose m₁ * m₁ ! * m₂ ! : ℕ) = (m₁ + m₂)! := by
    simpa only [Nat.add_sub_cancel_left] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m₁ m₂)
  rw [eq_div_iff (mul_ne_zero h₁ h₂), ← mul_assoc]; exact_mod_cast hnat

private lemma sqrt_pow_sq {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : (Real.sqrt x ^ n) ^ 2 = x ^ n := by
  rw [← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt hx]

private lemma exists_le_mul_pow_of_step {f : ℕ → ℝ} {r : ℝ} (hr : 1 ≤ r)
    (hf : ∀ n, 0 ≤ f n) (K : ℕ) (hstep : ∀ N, K ≤ N → f (N + 1) ≤ r * f N) :
    ∃ C > 0, ∀ N : ℕ, f N ≤ C * r ^ N := by
  let C : ℝ := 1 + ∑ k ∈ range (K + 1), f k
  have hsum_nn : 0 ≤ ∑ k ∈ range (K + 1), f k := sum_nonneg fun k _ ↦ hf k
  refine ⟨C, by dsimp [C]; linarith, fun N ↦ ?_⟩
  induction N with
  | zero =>
    have hle := single_le_sum (fun k _ ↦ hf k) (mem_range.mpr (Nat.zero_lt_succ K))
    dsimp [C]; linarith [pow_zero r]
  | succ N ih =>
    by_cases hNK : N + 1 ≤ K
    · have hle := single_le_sum (fun k _ ↦ hf k) (mem_range.mpr (Nat.lt_succ_of_le hNK))
      have hpow : (1 : ℝ) ≤ r ^ (N + 1) := one_le_pow₀ hr
      dsimp [C]; nlinarith
    · calc f (N + 1) ≤ r * f N := hstep N (by omega)
        _ ≤ r * (C * r ^ N) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ = C * r ^ (N + 1) := by rw [pow_succ]; ring

private lemma exists_abs_ascPochhammer_div_factorial_le (a : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ C > 0, ∀ N : ℕ, |(ascPochhammer ℝ N).eval a| / (N ! : ℝ) ≤ C * (1 + η) ^ N := by
  let f : ℕ → ℝ := fun N ↦ |(ascPochhammer ℝ N).eval a| / (N ! : ℝ)
  obtain ⟨K, hK⟩ := exists_nat_gt (|a| / η)
  refine exists_le_mul_pow_of_step (by linarith)
    (fun k ↦ div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) K fun N hKN ↦ ?_
  have hfac_pos : (0 : ℝ) < (N ! : ℝ) := Nat.cast_pos.mpr N.factorial_pos
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hrec : f (N + 1) = f N * (|a + (N : ℝ)| / ((N : ℝ) + 1)) := by
    dsimp only [f]
    rw [ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast, abs_mul,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    field_simp [hfac_pos.ne', hN1_pos.ne']
  have hKN1 : (K : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (by omega : K ≤ N + 1)
  have haN : |a| ≤ η * ((N : ℝ) + 1) := ((div_lt_iff₀ hη).mp hK).le.trans
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hKN1 hη.le)
  have hstep : |a + (N : ℝ)| / ((N : ℝ) + 1) ≤ 1 + η := by
    have htri : |a + (N : ℝ)| ≤ |a| + (N : ℝ) := by
      simpa only [Nat.abs_cast] using abs_add_le a (N : ℝ)
    exact (div_le_iff₀ hN1_pos).mpr (by linarith)
  change f (N + 1) ≤ (1 + η) * f N; rw [hrec, mul_comm]
  exact mul_le_mul_of_nonneg_right hstep (div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))

private lemma exists_factorial_div_abs_ascPochhammer_le {c : ℝ} (hc : ∀ k : ℕ, c ≠ -(k : ℝ))
    {η : ℝ} (hη : 0 < η) :
    ∃ C > 0, ∀ N : ℕ, (N ! : ℝ) / |(ascPochhammer ℝ N).eval c| ≤ C * (1 + η) ^ N := by
  let f : ℕ → ℝ := fun N ↦ (N ! : ℝ) / |(ascPochhammer ℝ N).eval c|
  obtain ⟨K, hK⟩ := exists_nat_gt ((1 + (1 + η) * |c|) / η)
  refine exists_le_mul_pow_of_step (by linarith)
    (fun k ↦ div_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) K fun N hKN ↦ ?_
  have hpoch_ne : |(ascPochhammer ℝ N).eval c| ≠ 0 := by
    rw [abs_ne_zero, ← intPochhammer_natCast]; exact intPochhammer_natCast_ne_zero hc
  have hcn_pos : 0 < |c + (N : ℝ)| := abs_pos.mpr fun h ↦ hc N (by linarith)
  have hrec : f (N + 1) = f N * (((N : ℝ) + 1) / |c + (N : ℝ)|) := by
    dsimp only [f]
    rw [ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast, abs_mul,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    field_simp [hpoch_ne, hcn_pos.ne']
  have hKN' : (K : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hKN
  have hN_mul : 1 + (1 + η) * |c| < η * (N : ℝ) := ((div_lt_iff₀ hη).mp hK).trans_le
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hKN' hη.le)
  have htri : (N : ℝ) ≤ |c + (N : ℝ)| + |c| := by
    calc (N : ℝ) = |(N : ℝ)| := (Nat.abs_cast N).symm
      _ = |(c + (N : ℝ)) + (-c)| := by ring_nf
      _ ≤ |c + (N : ℝ)| + |-c| := abs_add_le _ _
      _ = |c + (N : ℝ)| + |c| := by rw [abs_neg]
  have hstep : ((N : ℝ) + 1) / |c + (N : ℝ)| ≤ 1 + η := by
    rw [div_le_iff₀ hcn_pos]
    have hlin : (N : ℝ) + 1 ≤ (1 + η) * ((N : ℝ) - |c|) := by
      rw [show (1 + η) * ((N : ℝ) - |c|) = (N : ℝ) + η * (N : ℝ) - (1 + η) * |c| by ring]
      linarith
    exact hlin.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  change f (N + 1) ≤ (1 + η) * f N; rw [hrec, mul_comm]
  exact mul_le_mul_of_nonneg_right hstep (div_nonneg (Nat.cast_nonneg _) (abs_nonneg _))

private lemma choose_sq_mul_abs_pow_le (ξ₁ ξ₂ : ℝ) (m₁ m₂ : ℕ) :
    ((m₁ + m₂).choose m₁ : ℝ) ^ 2 * |ξ₁| ^ m₁ * |ξ₂| ^ m₂ ≤
      (Real.sqrt |ξ₁| + Real.sqrt |ξ₂|) ^ (2 * (m₁ + m₂)) := by
  let r₁ := Real.sqrt |ξ₁|; let r₂ := Real.sqrt |ξ₂|
  have hsingle : r₁ ^ m₁ * r₂ ^ m₂ * ((m₁ + m₂).choose m₁ : ℝ) ≤ (r₁ + r₂) ^ (m₁ + m₂) := by
    rw [add_pow r₁ r₂ (m₁ + m₂)]
    have hle := single_le_sum
      (f := fun k ↦ r₁ ^ k * r₂ ^ (m₁ + m₂ - k) * ((m₁ + m₂).choose k : ℝ))
      (fun k _ ↦ by positivity) (mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_right m₁ m₂)))
    simpa only [Nat.add_sub_cancel_left] using hle
  have hsq := pow_le_pow_left₀ (by positivity) hsingle 2
  have hlhs : (r₁ ^ m₁ * r₂ ^ m₂ * ((m₁ + m₂).choose m₁ : ℝ)) ^ 2 =
      ((m₁ + m₂).choose m₁ : ℝ) ^ 2 * |ξ₁| ^ m₁ * |ξ₂| ^ m₂ := by
    calc (r₁ ^ m₁ * r₂ ^ m₂ * ((m₁ + m₂).choose m₁ : ℝ)) ^ 2
        = ((m₁ + m₂).choose m₁ : ℝ) ^ 2 * (r₁ ^ m₁) ^ 2 * (r₂ ^ m₂) ^ 2 := by ring
      _ = ((m₁ + m₂).choose m₁ : ℝ) ^ 2 * |ξ₁| ^ m₁ * |ξ₂| ^ m₂ := by
          rw [sqrt_pow_sq (abs_nonneg ξ₁), sqrt_pow_sq (abs_nonneg ξ₂)]
  rw [hlhs, ← pow_mul, mul_comm (m₁ + m₂) 2] at hsq; exact hsq

/-- **Horn's absolute convergence theorem for Appell's $F_4$** (norm summability): for all
$a_1, a_2, c_1, c_2, \xi_1, \xi_2 \in \mathbb{R}$ with $c_1, c_2 \notin -\mathbb{N}$ and
$\sqrt{|\xi_1|} + \sqrt{|\xi_2|} < 1$, the bivariate series of norms of `appellF4Term` is
summable over $\mathbb{N} \times \mathbb{N}$. -/
theorem summable_norm_appellF4Term (a₁ a₂ : ℝ) {c₁ c₂ ξ₁ ξ₂ : ℝ}
    (hc₁ : ∀ k : ℕ, c₁ ≠ -(k : ℝ)) (hc₂ : ∀ k : ℕ, c₂ ≠ -(k : ℝ))
    (hξ : Real.sqrt |ξ₁| + Real.sqrt |ξ₂| < 1) :
    Summable (fun m : ℕ × ℕ ↦ ‖appellF4Term a₁ a₂ c₁ c₂ ξ₁ ξ₂ m‖) := by
  let s : ℝ := Real.sqrt |ξ₁| + Real.sqrt |ξ₂|; have hs0 : 0 ≤ s := by positivity
  let η : ℝ := (1 - s) / 4; have hη : 0 < η := by dsimp [η]; linarith
  have h1s : (1 + η) ^ 2 * s < 1 := by
    have h1 : (1 + η) ^ 2 ≤ 1 + 3 * η := by dsimp [η]; nlinarith
    have h2 : (1 + 3 * η) * s = 1 - (1 - s) * (1 - 3 / 4 * s) := by dsimp [η]; ring
    have h3 : 0 < (1 - s) * (1 - 3 / 4 * s) := mul_pos (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right h1 hs0]
  let q : ℝ := (1 + η) ^ 4 * s ^ 2; have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    rw [show q = ((1 + η) ^ 2 * s) ^ 2 by dsimp [q]; ring, sq]
    exact (mul_le_mul_of_nonneg_left h1s.le (by positivity)).trans_lt (by linarith)
  obtain ⟨C₁, _, hC₁⟩ := exists_abs_ascPochhammer_div_factorial_le a₁ hη
  obtain ⟨C₂, _, hC₂⟩ := exists_abs_ascPochhammer_div_factorial_le a₂ hη
  obtain ⟨C₃, _, hC₃⟩ := exists_factorial_div_abs_ascPochhammer_le hc₁ hη
  obtain ⟨C₄, _, hC₄⟩ := exists_factorial_div_abs_ascPochhammer_le hc₂ hη
  have hgeom : Summable (fun m : ℕ × ℕ ↦ (C₁ * C₂ * C₃ * C₄) * (q ^ m.1 * q ^ m.2)) :=
    ((summable_geometric_of_lt_one hq0 hq1).mul_of_nonneg
      (summable_geometric_of_lt_one hq0 hq1)
      (fun _ ↦ pow_nonneg hq0 _) (fun _ ↦ pow_nonneg hq0 _)).mul_left _
  refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨m₁, m₂⟩ ↦ ?_
  have hm₁_ne : (m₁ ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m₁.factorial_ne_zero
  have hm₂_ne : (m₂ ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m₂.factorial_ne_zero
  have hmn_ne : ((m₁ + m₂)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m₁ + m₂).factorial_ne_zero
  have hpc₁_ne : |(ascPochhammer ℝ m₁).eval c₁| ≠ 0 := by
    rw [abs_ne_zero, ← intPochhammer_natCast]; exact intPochhammer_natCast_ne_zero hc₁
  have hpc₂_ne : |(ascPochhammer ℝ m₂).eval c₂| ≠ 0 := by
    rw [abs_ne_zero, ← intPochhammer_natCast]; exact intPochhammer_natCast_ne_zero hc₂
  have hnorm_eq : ‖appellF4Term a₁ a₂ c₁ c₂ ξ₁ ξ₂ (m₁, m₂)‖ =
      (|(ascPochhammer ℝ (m₁ + m₂)).eval a₁| / ((m₁ + m₂)! : ℝ)) *
        (|(ascPochhammer ℝ (m₁ + m₂)).eval a₂| / ((m₁ + m₂)! : ℝ)) *
        ((m₁ ! : ℝ) / |(ascPochhammer ℝ m₁).eval c₁|) *
        ((m₂ ! : ℝ) / |(ascPochhammer ℝ m₂).eval c₂|) *
        (((m₁ + m₂).choose m₁ : ℝ) ^ 2 * |ξ₁| ^ m₁ * |ξ₂| ^ m₂) := by
    simp only [Real.norm_eq_abs, appellF4Term_mk, abs_mul, abs_div, abs_pow, Nat.abs_cast,
      nat_choose_eq_div m₁ m₂]
    field_simp [hm₁_ne, hm₂_ne, hmn_ne, hpc₁_ne, hpc₂_ne]
  have hraw : ‖appellF4Term a₁ a₂ c₁ c₂ ξ₁ ξ₂ (m₁, m₂)‖ ≤
      (C₁ * (1 + η) ^ (m₁ + m₂)) * (C₂ * (1 + η) ^ (m₁ + m₂)) *
        (C₃ * (1 + η) ^ m₁) * (C₄ * (1 + η) ^ m₂) * s ^ (2 * (m₁ + m₂)) := by
    rw [hnorm_eq]; gcongr
    exacts [hC₁ _, hC₂ _, hC₃ _, hC₄ _, choose_sq_mul_abs_pow_le ξ₁ ξ₂ m₁ m₂]
  have hpow_le : (1 + η) ^ (m₁ + m₂) * (1 + η) ^ (m₁ + m₂) * (1 + η) ^ m₁ * (1 + η) ^ m₂ ≤
      (1 + η) ^ (4 * (m₁ + m₂)) := by
    rw [← pow_add, ← pow_add, ← pow_add]; exact pow_le_pow_right₀ (by linarith) (by omega)
  have hq_eq : (1 + η) ^ (4 * (m₁ + m₂)) * s ^ (2 * (m₁ + m₂)) = q ^ m₁ * q ^ m₂ := by
    dsimp [q]; rw [mul_add 4 m₁ m₂, mul_add 2 m₁ m₂, pow_add, pow_add]
    simp only [mul_pow, ← pow_mul]; ring
  calc ‖appellF4Term a₁ a₂ c₁ c₂ ξ₁ ξ₂ (m₁, m₂)‖
      ≤ (C₁ * C₂ * C₃ * C₄) * ((1 + η) ^ (m₁ + m₂) * (1 + η) ^ (m₁ + m₂) *
          (1 + η) ^ m₁ * (1 + η) ^ m₂ * s ^ (2 * (m₁ + m₂))) := hraw.trans_eq (by ring)
    _ ≤ (C₁ * C₂ * C₃ * C₄) * ((1 + η) ^ (4 * (m₁ + m₂)) * s ^ (2 * (m₁ + m₂))) := by gcongr
    _ = (C₁ * C₂ * C₃ * C₄) * (q ^ m₁ * q ^ m₂) := by rw [hq_eq]

/-- **Horn's absolute convergence theorem for Appell's $F_4$**: when $c_1, c_2 \notin -\mathbb{N}$
and $\sqrt{|\xi_1|} + \sqrt{|\xi_2|} < 1$, the bivariate series defining
$F_4(a_1, a_2; c_1, c_2; \xi_1, \xi_2)$ is summable over $\mathbb{N} \times \mathbb{N}$. -/
theorem summable_appellF4Term (a₁ a₂ : ℝ) {c₁ c₂ ξ₁ ξ₂ : ℝ}
    (hc₁ : ∀ k : ℕ, c₁ ≠ -(k : ℝ)) (hc₂ : ∀ k : ℕ, c₂ ≠ -(k : ℝ))
    (hξ : Real.sqrt |ξ₁| + Real.sqrt |ξ₂| < 1) :
    Summable (appellF4Term a₁ a₂ c₁ c₂ ξ₁ ξ₂) :=
  (summable_norm_appellF4Term a₁ a₂ hc₁ hc₂ hξ).of_norm

/-- Non-negative specialization of `SpecialFunctions.summable_appellF4Term` when
$\xi_1, \xi_2 \ge 0$ and $\sqrt{\xi_1} + \sqrt{\xi_2} < 1$. -/
theorem summable_appellF4Term_of_nonneg (a₁ a₂ : ℝ) {c₁ c₂ ξ₁ ξ₂ : ℝ}
    (hc₁ : ∀ k : ℕ, c₁ ≠ -(k : ℝ)) (hc₂ : ∀ k : ℕ, c₂ ≠ -(k : ℝ))
    (hξ₁ : 0 ≤ ξ₁) (hξ₂ : 0 ≤ ξ₂) (hξ : Real.sqrt ξ₁ + Real.sqrt ξ₂ < 1) :
    Summable (appellF4Term a₁ a₂ c₁ c₂ ξ₁ ξ₂) := by
  refine summable_appellF4Term a₁ a₂ hc₁ hc₂ ?_; rwa [abs_of_nonneg hξ₁, abs_of_nonneg hξ₂]

/-- On Horn's convergence domain $\sqrt{|\xi_1|} + \sqrt{|\xi_2|} < 1$ with
$c_1, c_2 \notin -\mathbb{N}$, `appellF4` agrees with its iterated double sum over
$\mathbb{N}$. -/
theorem appellF4_eq_tsum_prod (a₁ a₂ : ℝ) {c₁ c₂ ξ₁ ξ₂ : ℝ}
    (hc₁ : ∀ k : ℕ, c₁ ≠ -(k : ℝ)) (hc₂ : ∀ k : ℕ, c₂ ≠ -(k : ℝ))
    (hξ : Real.sqrt |ξ₁| + Real.sqrt |ξ₂| < 1) :
    appellF4 a₁ a₂ c₁ c₂ ξ₁ ξ₂ =
      ∑' m₁ : ℕ, ∑' m₂ : ℕ, appellF4Term a₁ a₂ c₁ c₂ ξ₁ ξ₂ (m₁, m₂) := by
  have hs := summable_appellF4Term a₁ a₂ hc₁ hc₂ hξ
  rw [appellF4_apply, hs.tsum_prod' (fun m₁ ↦ hs.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2))]

private lemma appellF4Term_ones_eq (ξ₁ ξ₂ : ℝ) (m₁ m₂ : ℕ) :
    appellF4Term 1 1 1 1 ξ₁ ξ₂ (m₁, m₂) =
      ((m₁ + m₂).choose m₁ : ℝ) ^ 2 * ξ₁ ^ m₁ * ξ₂ ^ m₂ := by
  have h₁ : (m₁ ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m₁.factorial_ne_zero
  have h₂ : (m₂ ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m₂.factorial_ne_zero
  rw [appellF4Term_mk, ascPochhammer_eval_one, ascPochhammer_eval_one, ascPochhammer_eval_one,
    nat_choose_eq_div m₁ m₂]
  field_simp [h₁, h₂]

private lemma sq_sum_range_le_card_mul_sum_sq (M : ℕ) (u : ℕ → ℝ) :
    (∑ j ∈ range (M + 1), u j) ^ 2 ≤ ((M + 1 : ℕ) : ℝ) * ∑ j ∈ range (M + 1), (u j) ^ 2 := by
  let N : ℝ := ((M + 1 : ℕ) : ℝ); have hN_pos : 0 < N := by positivity
  let S : ℝ := ∑ j ∈ range (M + 1), u j
  have hnonneg : 0 ≤ ∑ j ∈ range (M + 1), (u j - S / N) ^ 2 := sum_nonneg fun j _ ↦ sq_nonneg _
  have hexp : ∑ j ∈ range (M + 1), (u j - S / N) ^ 2 =
      (∑ j ∈ range (M + 1), (u j) ^ 2) - S ^ 2 / N := by
    have h1 : ∑ j ∈ range (M + 1), (u j - S / N) ^ 2 =
        ∑ j ∈ range (M + 1), ((u j) ^ 2 - 2 * (S / N) * u j + (S / N) ^ 2) :=
      sum_congr rfl fun j _ ↦ by ring
    rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    change (∑ j ∈ range (M + 1), (u j) ^ 2) - 2 * (S / N) * S + N * (S / N) ^ 2 =
      (∑ j ∈ range (M + 1), (u j) ^ 2) - S ^ 2 / N
    field_simp [hN_pos.ne']; ring
  rw [hexp, sub_nonneg, div_le_iff₀ hN_pos, mul_comm] at hnonneg; exact hnonneg

/-- **Sharpness of Horn's convergence domain**: for $\xi_1, \xi_2 \ge 0$ strictly outside the
closed domain $\sqrt{\xi_1} + \sqrt{\xi_2} \le 1$, the series `appellF4Term 1 1 1 1 ξ₁ ξ₂`
diverges over $\mathbb{N} \times \mathbb{N}$. -/
theorem not_summable_appellF4Term_ones_of_one_lt {ξ₁ ξ₂ : ℝ}
    (hξ₁ : 0 ≤ ξ₁) (hξ₂ : 0 ≤ ξ₂) (hgt : 1 < Real.sqrt ξ₁ + Real.sqrt ξ₂) :
    ¬ Summable (appellF4Term 1 1 1 1 ξ₁ ξ₂) := by
  intro hsum
  let r₁ := Real.sqrt ξ₁; let r₂ := Real.sqrt ξ₂; let r := r₁ + r₂; let δ := r - 1
  have hδ : 0 < δ := by dsimp [δ, r, r₁, r₂]; linarith
  have hf_nn : ∀ m : ℕ × ℕ, 0 ≤ appellF4Term 1 1 1 1 ξ₁ ξ₂ m := by
    rintro ⟨m₁, m₂⟩; rw [appellF4Term_ones_eq]; positivity
  let T : ℝ := ∑' m : ℕ × ℕ, appellF4Term 1 1 1 1 ξ₁ ξ₂ m
  have hT_nn : 0 ≤ T := tsum_nonneg hf_nn
  have hbound : ∀ M : ℕ, r ^ (2 * M) ≤ ((M + 1 : ℕ) : ℝ) * T := fun M ↦ by
    let u : ℕ → ℝ := fun j ↦ r₁ ^ j * r₂ ^ (M - j) * (M.choose j : ℝ)
    have hsum_u : ∑ j ∈ range (M + 1), u j = r ^ M := (add_pow r₁ r₂ M).symm
    have hsq_u : ∀ j ∈ range (M + 1), (u j) ^ 2 = appellF4Term 1 1 1 1 ξ₁ ξ₂ (j, M - j) := by
      intro j hj
      have hjM : j + (M - j) = M := Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hj))
      rw [appellF4Term_ones_eq, hjM]; dsimp only [u]
      calc (r₁ ^ j * r₂ ^ (M - j) * (M.choose j : ℝ)) ^ 2
          = (M.choose j : ℝ) ^ 2 * (r₁ ^ j) ^ 2 * (r₂ ^ (M - j)) ^ 2 := by ring
        _ = (M.choose j : ℝ) ^ 2 * ξ₁ ^ j * ξ₂ ^ (M - j) := by
            rw [sqrt_pow_sq hξ₁, sqrt_pow_sq hξ₂]
    have hcs : r ^ (2 * M) ≤
        ((M + 1 : ℕ) : ℝ) * ∑ j ∈ range (M + 1), appellF4Term 1 1 1 1 ξ₁ ξ₂ (j, M - j) := by
      calc r ^ (2 * M) = (r ^ M) ^ 2 := by rw [mul_comm 2 M, pow_mul]
        _ = (∑ j ∈ range (M + 1), u j) ^ 2 := by rw [hsum_u]
        _ ≤ ((M + 1 : ℕ) : ℝ) * ∑ j ∈ range (M + 1), (u j) ^ 2 :=
            sq_sum_range_le_card_mul_sum_sq M u
        _ = ((M + 1 : ℕ) : ℝ) * ∑ j ∈ range (M + 1), appellF4Term 1 1 1 1 ξ₁ ξ₂ (j, M - j) := by
            rw [sum_congr rfl hsq_u]
    let g : ℕ ↪ ℕ × ℕ := ⟨fun j ↦ (j, M - j), fun i j hij ↦ (Prod.mk.inj hij).1⟩
    have hfin_le : ∑ j ∈ range (M + 1), appellF4Term 1 1 1 1 ξ₁ ξ₂ (j, M - j) ≤ T := by
      change ∑ j ∈ range (M + 1), appellF4Term 1 1 1 1 ξ₁ ξ₂ (g j) ≤ T
      rw [← sum_map (range (M + 1)) g]
      exact hsum.sum_le_tsum ((range (M + 1)).map g) (fun m _ ↦ hf_nn m)
    exact hcs.trans (mul_le_mul_of_nonneg_left hfin_le (by positivity))
  obtain ⟨M, hM⟩ := exists_nat_gt ((2 * T) / δ ^ 2 + 1)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by
    linarith [div_nonneg (mul_nonneg zero_le_two hT_nn) (sq_nonneg δ)]
  have hbernoulli : 1 + (M : ℝ) * δ ≤ r ^ M := by
    rw [show r = 1 + δ by dsimp [δ]; ring]; exact one_add_mul_le_pow (by linarith) M
  have hlow : 1 + (M : ℝ) ^ 2 * δ ^ 2 ≤ r ^ (2 * M) := by
    calc 1 + (M : ℝ) ^ 2 * δ ^ 2
        ≤ (1 + (M : ℝ) * δ) ^ 2 := by nlinarith [mul_nonneg (Nat.cast_nonneg M) hδ.le]
      _ ≤ (r ^ M) ^ 2 := pow_le_pow_left₀ (by positivity) hbernoulli 2
      _ = r ^ (2 * M) := by rw [← pow_mul, mul_comm M 2]
  have hup : r ^ (2 * M) ≤ 2 * T * (M : ℝ) := by
    calc r ^ (2 * M) ≤ ((M + 1 : ℕ) : ℝ) * T := hbound M
      _ = ((M : ℝ) + 1) * T := by push_cast; rfl
      _ ≤ (2 * (M : ℝ)) * T := mul_le_mul_of_nonneg_right (by linarith) hT_nn
      _ = 2 * T * (M : ℝ) := by ring
  have hM_mul : 2 * T < (M : ℝ) * δ ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hδ)).mp (by linarith)
  nlinarith

end SpecialFunctions
