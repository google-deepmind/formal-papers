module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Implicit Discrete Grönwall Product Factors and Recurrence Estimates

This module develops implicit discrete Grönwall product factors (`gronwallUpperProd`,
`gronwallLowerProd`), the auxiliary difference sequence (`gronwallAuxSeq`), and discrete sum-form
and multi-step recurrence bounds for implicit time-stepping schemes.

## Main declarations

- `gronwallUpperProd`, `gronwallLowerProd`, `gronwallAuxSeq`: upper and lower implicit discrete
  Grönwall product factors and the auxiliary product-sum sequence.
- `gronwallUpperProd_pos`, `one_le_gronwallUpperProd`, `gronwallLowerProd_pos`,
  `gronwallLowerProd_nonneg`, `gronwallLowerProd_le_one`, `gronwallUpperProd_ne_zero`,
  `gronwallAuxSeq_eq_div_gronwallUpperProd`: positivity, monotonicity, non-vanishing, and quotient
  representation of the Grönwall product factors and auxiliary sequence.
- `gronwallAuxSeq_succ_sub`, `gronwallAuxSeq_le_zero`, `add_sum_le_mul_gronwallUpperProd`,
  `le_mul_gronwallUpperProd`, `le_mul_gronwallUpperProd_of_forall_le`,
  `le_mul_gronwallUpperProd_of_sup`: auxiliary difference recurrence and sum-form implicit
  discrete Grönwall bounds under pointwise, uniform, and supremum step-size conditions.
- `le_mul_gronwallUpperProd_of_step_le`, `le_mul_inv_pow_of_step_le`,
  `mul_gronwallLowerProd_le_of_le_step`, `mul_inv_pow_le_of_le_step`: variable-weight and
  constant-weight multi-step upper and lower implicit recurrence estimates.

## References

* Luciano Lopez, Sabrina Francesca Pellegrino, *A space-time discretization of a nonlinear
  peridynamic model on a 2D lamina*, arXiv:2102.06485 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

section DiscreteGronwall

/-- For a time step $\Delta t \in \mathbb{R}$ and a sequence $a : \mathbb{N} \to \mathbb{R}$, the
upper implicit discrete Grönwall product factor at step $n \in \mathbb{N}$ is
$\Pi_n^+(\Delta t, a) = \prod_{k=1}^n (1 - \Delta t \, a_k)^{-1}$. -/
noncomputable def gronwallUpperProd (dt : ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.Icc 1 n, (1 - dt * a k)⁻¹

/-- Function-level unfolding of `gronwallUpperProd`. -/
lemma gronwallUpperProd_def (dt : ℝ) (a : ℕ → ℝ) :
    gronwallUpperProd dt a = fun n ↦ ∏ k ∈ Finset.Icc 1 n, (1 - dt * a k)⁻¹ := rfl

/-- For every $\Delta t \in \mathbb{R}$, $a : \mathbb{N} \to \mathbb{R}$, and $n \in \mathbb{N}$,
the upper implicit discrete Grönwall product factor evaluates to
$\prod_{k=1}^n (1 - \Delta t \, a_k)^{-1}$. -/
@[grind =]
lemma gronwallUpperProd_apply (dt : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    gronwallUpperProd dt a n = ∏ k ∈ Finset.Icc 1 n, (1 - dt * a k)⁻¹ := rfl

/-- For a time step $\Delta t \in \mathbb{R}$ and a sequence $b : \mathbb{N} \to \mathbb{R}$, the
lower implicit discrete Grönwall product factor at step $n \in \mathbb{N}$ is
$\Pi_n^-(\Delta t, b) = \prod_{k=1}^n (1 + \Delta t \, b_k)^{-1}$. -/
noncomputable def gronwallLowerProd (dt : ℝ) (b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.Icc 1 n, (1 + dt * b k)⁻¹

/-- Function-level unfolding of `gronwallLowerProd`. -/
lemma gronwallLowerProd_def (dt : ℝ) (b : ℕ → ℝ) :
    gronwallLowerProd dt b = fun n ↦ ∏ k ∈ Finset.Icc 1 n, (1 + dt * b k)⁻¹ := rfl

/-- For every $\Delta t \in \mathbb{R}$, $b : \mathbb{N} \to \mathbb{R}$, and $n \in \mathbb{N}$,
the lower implicit discrete Grönwall product factor evaluates to
$\prod_{k=1}^n (1 + \Delta t \, b_k)^{-1}$. -/
@[grind =]
lemma gronwallLowerProd_apply (dt : ℝ) (b : ℕ → ℝ) (n : ℕ) :
    gronwallLowerProd dt b n = ∏ k ∈ Finset.Icc 1 n, (1 + dt * b k)⁻¹ := rfl

/-- For a time step $\Delta t \in \mathbb{R}$ and sequences $a, u : \mathbb{N} \to \mathbb{R}$, the
auxiliary sequence for the implicit discrete Grönwall inequality is
$w_n(\Delta t, a, u) =
(u_0 + \Delta t \sum_{k=1}^n a_k u_k) \prod_{k=1}^n (1 - \Delta t \, a_k)$. -/
noncomputable def gronwallAuxSeq (dt : ℝ) (a u : ℕ → ℝ) (n : ℕ) : ℝ :=
  (u 0 + dt * ∑ k ∈ Finset.Icc 1 n, a k * u k) * ∏ k ∈ Finset.Icc 1 n, (1 - dt * a k)

/-- Function-level unfolding of `gronwallAuxSeq`. -/
lemma gronwallAuxSeq_def (dt : ℝ) (a u : ℕ → ℝ) :
    gronwallAuxSeq dt a u =
      fun n ↦ (u 0 + dt * ∑ k ∈ Finset.Icc 1 n, a k * u k) *
        ∏ k ∈ Finset.Icc 1 n, (1 - dt * a k) := rfl

/-- For every $\Delta t \in \mathbb{R}$, $a, u : \mathbb{N} \to \mathbb{R}$, and $n \in \mathbb{N}$,
the auxiliary discrete Grönwall sequence evaluates to
$(u_0 + \Delta t \sum_{k=1}^n a_k u_k) \prod_{k=1}^n (1 - \Delta t \, a_k)$. -/
@[grind =]
lemma gronwallAuxSeq_apply (dt : ℝ) (a u : ℕ → ℝ) (n : ℕ) :
    gronwallAuxSeq dt a u n =
      (u 0 + dt * ∑ k ∈ Finset.Icc 1 n, a k * u k) * ∏ k ∈ Finset.Icc 1 n, (1 - dt * a k) := rfl

/-- At $n = 0$, the upper implicit discrete Grönwall product factor
$\Pi_0^+(\Delta t, a) = \prod_{k=1}^0 (1 - \Delta t \, a_k)^{-1}$ equals $1$. -/
@[simp, grind =]
lemma gronwallUpperProd_zero (dt : ℝ) (a : ℕ → ℝ) : gronwallUpperProd dt a 0 = 1 := by
  simp [gronwallUpperProd_apply]

/-- For every $\Delta t \in \mathbb{R}$, $a : \mathbb{N} \to \mathbb{R}$, and $n \in \mathbb{N}$,
the upper implicit discrete Grönwall product factor
$\Pi_n^+(\Delta t, a) = \prod_{k=1}^n (1 - \Delta t \, a_k)^{-1}$ satisfies
$\Pi_{n+1}^+(\Delta t, a) = \Pi_n^+(\Delta t, a) (1 - \Delta t \, a_{n+1})^{-1}$. -/
@[grind =]
lemma gronwallUpperProd_succ (dt : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    gronwallUpperProd dt a (n + 1) = gronwallUpperProd dt a n * (1 - dt * a (n + 1))⁻¹ := by
  rw [gronwallUpperProd_apply, gronwallUpperProd_apply, Finset.prod_Icc_succ_top (by omega)]

/-- For a constant sequence $a_k \equiv c$, the upper implicit discrete Grönwall product factor
$\Pi_n^+(\Delta t, c) = \prod_{k=1}^n (1 - \Delta t \, c)^{-1}$ equals
$((1 - \Delta t \, c)^{-1})^n$. -/
@[simp]
lemma gronwallUpperProd_const (dt c : ℝ) (n : ℕ) :
    gronwallUpperProd dt (fun _ ↦ c) n = ((1 - dt * c)⁻¹) ^ n := by
  rw [gronwallUpperProd_apply]
  simp [Nat.card_Icc]

/-- Let $\Delta t \in \mathbb{R}$, $a : \mathbb{N} \to \mathbb{R}$, and $n \in \mathbb{N}$. If
$\Delta t \, a_k < 1$ for all $1 \le k \le n$, then the upper implicit discrete Grönwall product
factor $\Pi_n^+(\Delta t, a) = \prod_{k=1}^n (1 - \Delta t \, a_k)^{-1}$ is strictly positive. -/
theorem gronwallUpperProd_pos {dt : ℝ} {a : ℕ → ℝ} {n : ℕ}
    (ha : ∀ k ∈ Finset.Icc 1 n, dt * a k < 1) : 0 < gronwallUpperProd dt a n := by
  rw [gronwallUpperProd_apply]
  refine Finset.prod_pos fun k hk ↦ inv_pos.mpr ?_
  linarith [ha k hk]

/-- Let $\Delta t \in \mathbb{R}$, $a : \mathbb{N} \to \mathbb{R}$, and $n \in \mathbb{N}$. If
$\Delta t \ge 0$ and $0 \le a_k$, $\Delta t \, a_k < 1$ for all $1 \le k \le n$, then the upper
implicit discrete Grönwall product factor
$\Pi_n^+(\Delta t, a) = \prod_{k=1}^n (1 - \Delta t \, a_k)^{-1}$ satisfies
$1 \le \Pi_n^+(\Delta t, a)$. -/
theorem one_le_gronwallUpperProd {dt : ℝ} {a : ℕ → ℝ} {n : ℕ} (hdt : 0 ≤ dt)
    (ha0 : ∀ k ∈ Finset.Icc 1 n, 0 ≤ a k) (ha1 : ∀ k ∈ Finset.Icc 1 n, dt * a k < 1) :
    1 ≤ gronwallUpperProd dt a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmem_top : n + 1 ∈ Finset.Icc 1 (n + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hsub_Icc : Finset.Icc 1 n ⊆ Finset.Icc 1 (n + 1) :=
      Finset.Icc_subset_Icc_right (Nat.le_succ n)
    have hind : 1 ≤ gronwallUpperProd dt a n :=
      ih (fun k hk ↦ ha0 k (hsub_Icc hk)) (fun k hk ↦ ha1 k (hsub_Icc hk))
    have hpos : 0 < 1 - dt * a (n + 1) := by linarith [ha1 (n + 1) hmem_top]
    have hle : 1 - dt * a (n + 1) ≤ 1 := by nlinarith [ha0 (n + 1) hmem_top]
    have hinv : 1 ≤ (1 - dt * a (n + 1))⁻¹ := (one_le_inv₀ hpos).mpr hle
    rw [gronwallUpperProd_succ]
    exact one_le_mul_of_one_le_of_one_le hind hinv

/-- For every $\Delta t \in \mathbb{R}$, $b : \mathbb{N} \to \mathbb{R}$, and $n \in \mathbb{N}$,
the lower implicit discrete Grönwall product factor satisfies the sign-duality identity
$\Pi_n^-(\Delta t, b) = \Pi_n^+(\Delta t, -b)$. -/
@[grind =]
lemma gronwallLowerProd_eq_gronwallUpperProd_neg (dt : ℝ) (b : ℕ → ℝ) (n : ℕ) :
    gronwallLowerProd dt b n = gronwallUpperProd dt (-b) n := by
  simp [gronwallLowerProd_apply, gronwallUpperProd_apply, sub_neg_eq_add]

/-- At $n = 0$, the lower implicit discrete Grönwall product factor
$\Pi_0^-(\Delta t, b) = \prod_{k=1}^0 (1 + \Delta t \, b_k)^{-1}$ equals $1$. -/
@[simp, grind =]
lemma gronwallLowerProd_zero (dt : ℝ) (b : ℕ → ℝ) : gronwallLowerProd dt b 0 = 1 := by
  rw [gronwallLowerProd_eq_gronwallUpperProd_neg, gronwallUpperProd_zero]

/-- For every $\Delta t \in \mathbb{R}$, $b : \mathbb{N} \to \mathbb{R}$, and $n \in \mathbb{N}$,
the lower implicit discrete Grönwall product factor
$\Pi_n^-(\Delta t, b) = \prod_{k=1}^n (1 + \Delta t \, b_k)^{-1}$ satisfies
$\Pi_{n+1}^-(\Delta t, b) = \Pi_n^-(\Delta t, b) (1 + \Delta t \, b_{n+1})^{-1}$. -/
@[grind =]
lemma gronwallLowerProd_succ (dt : ℝ) (b : ℕ → ℝ) (n : ℕ) :
    gronwallLowerProd dt b (n + 1) = gronwallLowerProd dt b n * (1 + dt * b (n + 1))⁻¹ := by
  rw [gronwallLowerProd_eq_gronwallUpperProd_neg, gronwallUpperProd_succ,
    ← gronwallLowerProd_eq_gronwallUpperProd_neg]
  simp [sub_neg_eq_add]

/-- For a constant sequence $b_k \equiv c$, the lower implicit discrete Grönwall product factor
$\Pi_n^-(\Delta t, c) = \prod_{k=1}^n (1 + \Delta t \, c)^{-1}$ equals
$((1 + \Delta t \, c)^{-1})^n$. -/
@[simp]
lemma gronwallLowerProd_const (dt c : ℝ) (n : ℕ) :
    gronwallLowerProd dt (fun _ ↦ c) n = ((1 + dt * c)⁻¹) ^ n := by
  rw [gronwallLowerProd_eq_gronwallUpperProd_neg, Pi.neg_def, gronwallUpperProd_const]
  simp [sub_neg_eq_add]

/-- Let $\Delta t \in \mathbb{R}$, $b : \mathbb{N} \to \mathbb{R}$, and $n \in \mathbb{N}$. If
$1 + \Delta t \, b_k > 0$ for all $1 \le k \le n$, then the lower implicit discrete Grönwall
product factor $\Pi_n^-(\Delta t, b) = \prod_{k=1}^n (1 + \Delta t \, b_k)^{-1}$ is strictly
positive. -/
theorem gronwallLowerProd_pos {dt : ℝ} {b : ℕ → ℝ} {n : ℕ}
    (hb : ∀ k ∈ Finset.Icc 1 n, 0 < 1 + dt * b k) :
    0 < gronwallLowerProd dt b n := by
  rw [gronwallLowerProd_eq_gronwallUpperProd_neg]
  exact gronwallUpperProd_pos fun k hk ↦ by
    simp only [Pi.neg_apply, mul_neg]
    linarith [hb k hk]

/-- Let $\Delta t \in \mathbb{R}$, $b : \mathbb{N} \to \mathbb{R}$, and $n \in \mathbb{N}$. If
$1 + \Delta t \, b_k > 0$ for all $1 \le k \le n$, then the lower implicit discrete Grönwall
product factor $\Pi_n^-(\Delta t, b) = \prod_{k=1}^n (1 + \Delta t \, b_k)^{-1}$ is
non-negative. -/
theorem gronwallLowerProd_nonneg {dt : ℝ} {b : ℕ → ℝ} {n : ℕ}
    (hb : ∀ k ∈ Finset.Icc 1 n, 0 < 1 + dt * b k) :
    0 ≤ gronwallLowerProd dt b n :=
  (gronwallLowerProd_pos hb).le

/-- Let $\Delta t \in \mathbb{R}$, $b : \mathbb{N} \to \mathbb{R}$, and $n \in \mathbb{N}$. If
$\Delta t \ge 0$ and $b_k \ge 0$ for all $1 \le k \le n$, then the lower implicit discrete Grönwall
product factor $\Pi_n^-(\Delta t, b) = \prod_{k=1}^n (1 + \Delta t \, b_k)^{-1}$ satisfies
$\Pi_n^-(\Delta t, b) \le 1$. -/
theorem gronwallLowerProd_le_one {dt : ℝ} {b : ℕ → ℝ} {n : ℕ} (hdt : 0 ≤ dt)
    (hb : ∀ k ∈ Finset.Icc 1 n, 0 ≤ b k) : gronwallLowerProd dt b n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmem_top : n + 1 ∈ Finset.Icc 1 (n + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hsub_Icc : Finset.Icc 1 n ⊆ Finset.Icc 1 (n + 1) :=
      Finset.Icc_subset_Icc_right (Nat.le_succ n)
    have hind : gronwallLowerProd dt b n ≤ 1 := ih fun k hk ↦ hb k (hsub_Icc hk)
    have hnonneg : 0 ≤ gronwallLowerProd dt b n :=
      gronwallLowerProd_nonneg fun k hk ↦ by nlinarith [hb k (hsub_Icc hk)]
    have hinv_le : (1 + dt * b (n + 1))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by nlinarith [hb (n + 1) hmem_top])
    rw [gronwallLowerProd_succ]
    nlinarith

/-- At $n = 0$, the auxiliary discrete Grönwall sequence
$w_0(\Delta t, a, u) = (u_0 + \Delta t \sum_{k=1}^0 a_k u_k) \prod_{k=1}^0 (1 - \Delta t \, a_k)$
equals $u_0$. -/
@[simp, grind =]
lemma gronwallAuxSeq_zero (dt : ℝ) (a u : ℕ → ℝ) : gronwallAuxSeq dt a u 0 = u 0 := by
  simp [gronwallAuxSeq_apply]

/-- Let $\Delta t \in \mathbb{R}$, $a : \mathbb{N} \to \mathbb{R}$, and $n \in \mathbb{N}$. If
$\Delta t \, a_k \ne 1$ for all $1 \le k \le n$, then the upper implicit discrete Grönwall product
factor $\Pi_n^+(\Delta t, a) = \prod_{k=1}^n (1 - \Delta t \, a_k)^{-1}$ is non-zero. -/
theorem gronwallUpperProd_ne_zero {dt : ℝ} {a : ℕ → ℝ} {n : ℕ}
    (ha : ∀ k ∈ Finset.Icc 1 n, dt * a k ≠ 1) : gronwallUpperProd dt a n ≠ 0 := by
  refine right_ne_zero_of_mul_eq_one (a := ∏ k ∈ Finset.Icc 1 n, (1 - dt * a k)) ?_
  rw [gronwallUpperProd_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun k hk ↦ mul_inv_cancel₀ (sub_ne_zero.mpr (ha k hk).symm)

/-- Let $\Delta t \in \mathbb{R}$, $a, u : \mathbb{N} \to \mathbb{R}$, and $n \in \mathbb{N}$. If
$\Delta t \, a_k \ne 1$ for all $1 \le k \le n$, then the auxiliary discrete Grönwall sequence
$w_n(\Delta t, a, u) = (u_0 + \Delta t \sum_{k=1}^n a_k u_k) \prod_{k=1}^n (1 - \Delta t \, a_k)$
equals $(u_0 + \Delta t \sum_{k=1}^n a_k u_k) / \Pi_n^+(\Delta t, a)$, where
$\Pi_n^+(\Delta t, a) = \prod_{k=1}^n (1 - \Delta t \, a_k)^{-1} \ne 0$. -/
theorem gronwallAuxSeq_eq_div_gronwallUpperProd {dt : ℝ} {a u : ℕ → ℝ} {n : ℕ}
    (ha : ∀ k ∈ Finset.Icc 1 n, dt * a k ≠ 1) :
    gronwallAuxSeq dt a u n =
      (u 0 + dt * ∑ k ∈ Finset.Icc 1 n, a k * u k) / gronwallUpperProd dt a n := by
  have hmul : (∏ k ∈ Finset.Icc 1 n, (1 - dt * a k)) * gronwallUpperProd dt a n = 1 := by
    rw [gronwallUpperProd_apply, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun k hk ↦ mul_inv_cancel₀ (sub_ne_zero.mpr (ha k hk).symm)
  rw [eq_div_iff (gronwallUpperProd_ne_zero ha), gronwallAuxSeq_apply, mul_assoc, hmul, mul_one]

/-- For every $\Delta t \in \mathbb{R}$, $a, u : \mathbb{N} \to \mathbb{R}$, and $n \in \mathbb{N}$,
the auxiliary discrete Grönwall sequence
$w_n(\Delta t, a, u) = (u_0 + \Delta t \sum_{k=1}^n a_k u_k) \prod_{k=1}^n (1 - \Delta t \, a_k)$
satisfies
$w_{n+1} - w_n = -\Delta t \, a_{n+1} (\prod_{k=1}^n (1 - \Delta t \, a_k))
(u_0 - u_{n+1} + \Delta t \sum_{k=1}^{n+1} a_k u_k)$. -/
theorem gronwallAuxSeq_succ_sub (dt : ℝ) (a u : ℕ → ℝ) (n : ℕ) :
    gronwallAuxSeq dt a u (n + 1) - gronwallAuxSeq dt a u n =
      -dt * a (n + 1) * (∏ k ∈ Finset.Icc 1 n, (1 - dt * a k)) *
        (u 0 - u (n + 1) + dt * ∑ k ∈ Finset.Icc 1 (n + 1), a k * u k) := by
  rw [gronwallAuxSeq_apply, gronwallAuxSeq_apply, Finset.sum_Icc_succ_top (by omega),
    Finset.prod_Icc_succ_top (by omega)]
  ring

/-- Let $\Delta t \in \mathbb{R}$, $a, u : \mathbb{N} \to \mathbb{R}$, and $n \in \mathbb{N}$. If
$\Delta t \ge 0$ and for every $1 \le k \le n$ we have $a_k \ge 0$, $\Delta t \, a_k \le 1$, and
$u_k \le u_0 + \Delta t \sum_{j=1}^k a_j u_j$, then
$w_n(\Delta t, a, u) = (u_0 + \Delta t \sum_{k=1}^n a_k u_k) \prod_{k=1}^n (1 - \Delta t \, a_k)
\le u_0$. -/
theorem gronwallAuxSeq_le_zero {dt : ℝ} {a u : ℕ → ℝ} {n : ℕ} (hdt : 0 ≤ dt)
    (ha0 : ∀ k ∈ Finset.Icc 1 n, 0 ≤ a k) (ha1 : ∀ k ∈ Finset.Icc 1 n, dt * a k ≤ 1)
    (hu : ∀ k ∈ Finset.Icc 1 n, u k ≤ u 0 + dt * ∑ j ∈ Finset.Icc 1 k, a j * u j) :
    gronwallAuxSeq dt a u n ≤ u 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmem_top : n + 1 ∈ Finset.Icc 1 (n + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hsub_Icc : Finset.Icc 1 n ⊆ Finset.Icc 1 (n + 1) :=
      Finset.Icc_subset_Icc_right (Nat.le_succ n)
    have hsub := gronwallAuxSeq_succ_sub dt a u n
    have hprod : 0 ≤ ∏ k ∈ Finset.Icc 1 n, (1 - dt * a k) :=
      Finset.prod_nonneg fun k hk ↦ by linarith [ha1 k (hsub_Icc hk)]
    have hterm : 0 ≤ u 0 - u (n + 1) + dt * ∑ k ∈ Finset.Icc 1 (n + 1), a k * u k := by
      linarith [hu (n + 1) hmem_top]
    have ha_top : 0 ≤ a (n + 1) := ha0 (n + 1) hmem_top
    have hmul : 0 ≤ dt * a (n + 1) * (∏ k ∈ Finset.Icc 1 n, (1 - dt * a k)) *
        (u 0 - u (n + 1) + dt * ∑ k ∈ Finset.Icc 1 (n + 1), a k * u k) := by positivity
    have hstep : gronwallAuxSeq dt a u (n + 1) ≤ gronwallAuxSeq dt a u n := by linarith
    have hind : gronwallAuxSeq dt a u n ≤ u 0 :=
      ih (fun k hk ↦ ha0 k (hsub_Icc hk)) (fun k hk ↦ ha1 k (hsub_Icc hk))
        (fun k hk ↦ hu k (hsub_Icc hk))
    exact hstep.trans hind

/-- Let $\Delta t \in \mathbb{R}$, $a, u : \mathbb{N} \to \mathbb{R}$, and $n \in \mathbb{N}$. If
$\Delta t \ge 0$ and for every $1 \le k \le n$ we have $a_k \ge 0$, $\Delta t \, a_k < 1$, and
$u_k \le u_0 + \Delta t \sum_{j=1}^k a_j u_j$, then
$u_0 + \Delta t \sum_{k=1}^n a_k u_k \le u_0 \, \Pi_n^+(\Delta t, a)$, where
$\Pi_n^+(\Delta t, a) = \prod_{k=1}^n (1 - \Delta t \, a_k)^{-1}$. -/
theorem add_sum_le_mul_gronwallUpperProd {dt : ℝ} {a u : ℕ → ℝ} {n : ℕ} (hdt : 0 ≤ dt)
    (ha0 : ∀ k ∈ Finset.Icc 1 n, 0 ≤ a k) (ha1 : ∀ k ∈ Finset.Icc 1 n, dt * a k < 1)
    (hu : ∀ k ∈ Finset.Icc 1 n, u k ≤ u 0 + dt * ∑ j ∈ Finset.Icc 1 k, a j * u j) :
    u 0 + dt * ∑ k ∈ Finset.Icc 1 n, a k * u k ≤ u 0 * gronwallUpperProd dt a n := by
  have haux : gronwallAuxSeq dt a u n ≤ u 0 :=
    gronwallAuxSeq_le_zero hdt ha0 (fun k hk ↦ le_of_lt (ha1 k hk)) hu
  have hpos : 0 < gronwallUpperProd dt a n := gronwallUpperProd_pos ha1
  rw [gronwallAuxSeq_eq_div_gronwallUpperProd (fun k hk ↦ (ha1 k hk).ne), div_le_iff₀ hpos] at haux
  exact haux

/-- Let $\Delta t \in \mathbb{R}$, $a, u : \mathbb{N} \to \mathbb{R}$, and $n \in \mathbb{N}$. If
$\Delta t \ge 0$ and for every $1 \le k \le n$ we have $a_k \ge 0$, $\Delta t \, a_k < 1$, and
$u_k \le u_0 + \Delta t \sum_{j=1}^k a_j u_j$, then $u_n \le u_0 \, \Pi_n^+(\Delta t, a)$, where
$\Pi_n^+(\Delta t, a) = \prod_{k=1}^n (1 - \Delta t \, a_k)^{-1}$. -/
theorem le_mul_gronwallUpperProd {dt : ℝ} {a u : ℕ → ℝ} {n : ℕ} (hdt : 0 ≤ dt)
    (ha0 : ∀ k ∈ Finset.Icc 1 n, 0 ≤ a k) (ha1 : ∀ k ∈ Finset.Icc 1 n, dt * a k < 1)
    (hu : ∀ k ∈ Finset.Icc 1 n, u k ≤ u 0 + dt * ∑ j ∈ Finset.Icc 1 k, a j * u j) :
    u n ≤ u 0 * gronwallUpperProd dt a n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hmem : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hn, le_rfl⟩
    exact (hu n hmem).trans (add_sum_le_mul_gronwallUpperProd hdt ha0 ha1 hu)

/-- Let $\Delta t, M \in \mathbb{R}$, $a, u : \mathbb{N} \to \mathbb{R}$, and $n \in \mathbb{N}$.
If $\Delta t \ge 0$, $0 \le a_k \le M$ for $1 \le k \le n$ with $\Delta t \, M < 1$, and
$u_k \le u_0 + \Delta t \sum_{j=1}^k a_j u_j$ for $1 \le k \le n$, then
$u_n \le u_0 \, \Pi_n^+(\Delta t, a)$, where
$\Pi_n^+(\Delta t, a) = \prod_{k=1}^n (1 - \Delta t \, a_k)^{-1}$. -/
theorem le_mul_gronwallUpperProd_of_forall_le {dt M : ℝ} {a u : ℕ → ℝ} {n : ℕ} (hdt : 0 ≤ dt)
    (ha0 : ∀ k ∈ Finset.Icc 1 n, 0 ≤ a k) (haM : ∀ k ∈ Finset.Icc 1 n, a k ≤ M) (hdtM : dt * M < 1)
    (hu : ∀ k ∈ Finset.Icc 1 n, u k ≤ u 0 + dt * ∑ j ∈ Finset.Icc 1 k, a j * u j) :
    u n ≤ u 0 * gronwallUpperProd dt a n := by
  refine le_mul_gronwallUpperProd hdt ha0 (fun k hk ↦ ?_) hu
  have hle : dt * a k ≤ dt * M := mul_le_mul_of_nonneg_left (haM k hk) hdt
  linarith

/-- Let $\Delta t \in \mathbb{R}$, $a, u : \mathbb{N} \to \mathbb{R}$, and $n \in \mathbb{N}$. If
$\Delta t \ge 0$, $a_k \ge 0$ for $1 \le k \le n$, the range of $a$ is bounded above with
$\Delta t \sup_{j \in \mathbb{N}} a_j < 1$, and
$u_k \le u_0 + \Delta t \sum_{j=1}^k a_j u_j$ for $1 \le k \le n$, then
$u_n \le u_0 \, \Pi_n^+(\Delta t, a)$, where
$\Pi_n^+(\Delta t, a) = \prod_{k=1}^n (1 - \Delta t \, a_k)^{-1}$. -/
theorem le_mul_gronwallUpperProd_of_sup {dt : ℝ} {a u : ℕ → ℝ} {n : ℕ}
    (hdt : 0 ≤ dt) (ha0 : ∀ k ∈ Finset.Icc 1 n, 0 ≤ a k)
    (hbdd : BddAbove (Set.range a)) (hdt_sup : dt * sSup (Set.range a) < 1)
    (hu : ∀ k ∈ Finset.Icc 1 n, u k ≤ u 0 + dt * ∑ j ∈ Finset.Icc 1 k, a j * u j) :
    u n ≤ u 0 * gronwallUpperProd dt a n :=
  le_mul_gronwallUpperProd_of_forall_le hdt ha0
    (fun k _ ↦ le_csSup hbdd (Set.mem_range_self k)) hdt_sup hu

/-- Let $\Delta t \in \mathbb{R}$, $a, z : \mathbb{N} \to \mathbb{R}$, and $k \in \mathbb{N}$. If
$\Delta t \, a_n < 1$ and $(1 - \Delta t \, a_n) z_n \le z_{n-1}$ for all $1 \le n \le k$, then
$z_k \le z_0 \, \Pi_k^+(\Delta t, a)$, where
$\Pi_k^+(\Delta t, a) = \prod_{j=1}^k (1 - \Delta t \, a_j)^{-1}$. -/
theorem le_mul_gronwallUpperProd_of_step_le {dt : ℝ} {a z : ℕ → ℝ} {k : ℕ}
    (ha : ∀ n ∈ Finset.Icc 1 k, dt * a n < 1)
    (hz : ∀ n ∈ Finset.Icc 1 k, (1 - dt * a n) * z n ≤ z (n - 1)) :
    z k ≤ z 0 * gronwallUpperProd dt a k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmem_top : k + 1 ∈ Finset.Icc 1 (k + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hsub_Icc : Finset.Icc 1 k ⊆ Finset.Icc 1 (k + 1) :=
      Finset.Icc_subset_Icc_right (Nat.le_succ k)
    have hpos : 0 < 1 - dt * a (k + 1) := by linarith [ha (k + 1) hmem_top]
    have hstep : (1 - dt * a (k + 1)) * z (k + 1) ≤ z k := by
      simpa using hz (k + 1) hmem_top
    have hind : z k ≤ z 0 * gronwallUpperProd dt a k :=
      ih (fun n hn ↦ ha n (hsub_Icc hn)) (fun n hn ↦ hz n (hsub_Icc hn))
    rw [gronwallUpperProd_succ, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
    exact hstep.trans hind

/-- Let $\Delta t, \alpha \in \mathbb{R}$, $z : \mathbb{N} \to \mathbb{R}$, and $k \in \mathbb{N}$.
If $\Delta t \, \alpha < 1$ and $(1 - \Delta t \, \alpha) z_n \le z_{n-1}$ for all $1 \le n \le k$,
then $z_k \le z_0 ((1 - \Delta t \, \alpha)^{-1})^k$. -/
theorem le_mul_inv_pow_of_step_le {dt α : ℝ} {z : ℕ → ℝ} {k : ℕ}
    (hα : dt * α < 1)
    (hz : ∀ n ∈ Finset.Icc 1 k, (1 - dt * α) * z n ≤ z (n - 1)) :
    z k ≤ z 0 * ((1 - dt * α)⁻¹) ^ k := by
  simpa only [gronwallUpperProd_const] using
    le_mul_gronwallUpperProd_of_step_le (a := fun _ ↦ α) (fun _ _ ↦ hα) hz

/-- Let $\Delta t \in \mathbb{R}$, $b, z : \mathbb{N} \to \mathbb{R}$, and $k \in \mathbb{N}$. If
$1 + \Delta t \, b_n > 0$ and $z_{n-1} \le (1 + \Delta t \, b_n) z_n$ for all $1 \le n \le k$, then
$z_0 \, \Pi_k^-(\Delta t, b) \le z_k$, where
$\Pi_k^-(\Delta t, b) = \prod_{j=1}^k (1 + \Delta t \, b_j)^{-1}$. -/
theorem mul_gronwallLowerProd_le_of_le_step {dt : ℝ} {b z : ℕ → ℝ} {k : ℕ}
    (hb : ∀ n ∈ Finset.Icc 1 k, 0 < 1 + dt * b n)
    (hz : ∀ n ∈ Finset.Icc 1 k, z (n - 1) ≤ (1 + dt * b n) * z n) :
    z 0 * gronwallLowerProd dt b k ≤ z k := by
  have h := le_mul_gronwallUpperProd_of_step_le (dt := dt) (a := -b) (z := -z) (k := k)
    (fun n hn ↦ by simpa [mul_neg] using sub_pos.mp (by linarith [hb n hn] : 0 < 1 - -(dt * b n)))
    (fun n hn ↦ by simp only [Pi.neg_apply]; linarith [hz n hn])
  simp only [Pi.neg_apply, ← gronwallLowerProd_eq_gronwallUpperProd_neg] at h
  linarith

/-- Let $\Delta t, \beta \in \mathbb{R}$, $z : \mathbb{N} \to \mathbb{R}$, and $k \in \mathbb{N}$.
If $1 + \Delta t \, \beta > 0$ and $z_{n-1} \le (1 + \Delta t \, \beta) z_n$ for all
$1 \le n \le k$, then $z_0 ((1 + \Delta t \, \beta)^{-1})^k \le z_k$. -/
theorem mul_inv_pow_le_of_le_step {dt β : ℝ} {z : ℕ → ℝ} {k : ℕ}
    (hβ : 0 < 1 + dt * β)
    (hz : ∀ n ∈ Finset.Icc 1 k, z (n - 1) ≤ (1 + dt * β) * z n) :
    z 0 * ((1 + dt * β)⁻¹) ^ k ≤ z k := by
  simpa only [gronwallLowerProd_const] using
    mul_gronwallLowerProd_le_of_le_step (b := fun _ ↦ β) (fun _ _ ↦ hβ) hz

end DiscreteGronwall
