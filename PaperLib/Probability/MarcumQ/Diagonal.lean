module

public import PaperLib.Probability.Distributions.MarcumQ
public import PaperLib.Probability.MarcumQ.Basic

import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Diagonal Identities for the First-Order Marcum Q-Function

Establishes the identification between `ProbabilityTheory.marcumQ 1` and
`ProbabilityTheory.marcumQ1`, Brychkov's closed-form identity along the diagonal $a = b \ge 0$,
the sharp sign-boundary behavior for $a < 0$, and the Laplace–Bessel tail change-of-variables
identity for $Q_1(\sqrt{2u}, \sqrt{2u})$.

## Main declarations

* `ProbabilityTheory.marcumQ_one_eq_marcumQ1`: exact agreement `marcumQ 1 a b = marcumQ1 a b`.
* `ProbabilityTheory.marcumQ1_self`: Brychkov's diagonal identity
  $Q_1(a, a) = (\exp(-a^2) I_0(a^2) + 1) / 2$ for $a \ge 0$.
* `ProbabilityTheory.marcumQ1_neg_self`, `ProbabilityTheory.marcumQ1_self_of_neg`,
  `ProbabilityTheory.marcumQ1_zero_self`: sign-symmetry, negative-half-line, and origin cases.
* `ProbabilityTheory.marcumQ_one_self`: diagonal identity for `ProbabilityTheory.marcumQ 1`.
* `ProbabilityTheory.exp_mul_marcumQ1_sqrt_eq_integral`,
  `ProbabilityTheory.exp_mul_marcumQ_one_sqrt_eq_integral`: integral identity connecting
  $e^u Q_1(\sqrt{2u}, \sqrt{2u})$ with $\int_u^\infty I_0(2\sqrt{ut}) e^{-t}\,\mathrm{d}t$.

## References

* Roberto Vila, Helton Saulo, *On the bias of the Gini coefficient estimator for zero-truncated
  Poisson distributions*, arXiv:2504.04518 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Nat

namespace ProbabilityTheory

/-! ### 1. Equivalence of Order-One Generalized and First-Order Marcum Q-Functions -/

/-- The generalized Marcum $Q$-function of order $\nu = 1$ coincides everywhere with
`ProbabilityTheory.marcumQ1`. -/
theorem marcumQ_one_eq_marcumQ1 (a b : ℝ) : marcumQ 1 a b = marcumQ1 a b := by
  rw [marcumQ_def, marcumQ1_def, mul_one]

/-! ### 2. Brychkov's Diagonal Identity -/

private lemma two_mul_sum_mul_sum_range (c : ℕ → ℝ) (N : ℕ) :
    2 * ∑ n ∈ Finset.range N, c n * ∑ k ∈ Finset.range (n + 1), c k =
      (∑ n ∈ Finset.range N, c n) ^ 2 + ∑ n ∈ Finset.range N, c n ^ 2 := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ (f := c),
      Finset.sum_range_succ (f := fun n ↦ c n ^ 2)]
    ring

/-- **Brychkov's diagonal identity**: for every $a \ge 0$,
$$Q_1(a, a) = \frac{\exp(-a^2) I_0(a^2) + 1}{2}.$$
The hypothesis $0 \le a$ is sharp: for $a < 0$, `marcumQ1 a a = 1`. -/
theorem marcumQ1_self {a : ℝ} (ha : 0 ≤ a) :
    marcumQ1 a a = (Real.exp (-(a ^ 2)) * Real.besselI 0 (a ^ 2) + 1) / 2 := by
  let u : ℝ := a ^ 2 / 2
  have hu : 0 ≤ u := by positivity
  let c : ℕ → ℝ := fun n ↦ u ^ n / (n ! : ℝ)
  have hc_sum : HasSum c (Real.exp u) := by
    simpa only [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div] using
      (NormedSpace.expSeries_div_summable u).hasSum
  have hc2_sum : HasSum (fun n : ℕ ↦ c n ^ 2) (Real.besselI 0 (a ^ 2)) := by
    have hb := Real.hasSum_besselI_natCast 0 (a ^ 2)
    rw [Nat.cast_zero] at hb
    refine hb.congr_fun fun n ↦ ?_
    dsimp [c, u]
    rw [div_pow, ← pow_mul, mul_comm n 2]
    simp only [sq]
  have htri_tendsto :
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, c n * ∑ k ∈ Finset.range (n + 1), c k)
        atTop (nhds ((Real.exp (a ^ 2) + Real.besselI 0 (a ^ 2)) / 2)) := by
    have hsq : Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N, c n) ^ 2) atTop
        (nhds (Real.exp (a ^ 2))) := by
      have hexp2 : (Real.exp u) ^ 2 = Real.exp (a ^ 2) := by
        rw [sq, ← Real.exp_add]
        congr 1
        dsimp [u]
        ring
      rw [← hexp2]
      exact hc_sum.tendsto_sum_nat.pow 2
    refine ((hsq.add hc2_sum.tendsto_sum_nat).div_const 2).congr fun N ↦ ?_
    linarith [two_mul_sum_mul_sum_range c N]
  have htri_hasSum :
      HasSum (fun n : ℕ ↦ c n * ∑ k ∈ Finset.range (n + 1), c k)
        ((Real.exp (a ^ 2) + Real.besselI 0 (a ^ 2)) / 2) :=
    (hasSum_iff_tendsto_nat_of_nonneg
      (fun n ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ by positivity)) _).mpr
      htri_tendsto
  have hscaled :
      HasSum
        (fun n : ℕ ↦
          Real.exp (-(a ^ 2)) * (c n * ∑ k ∈ Finset.range (n + 1), c k))
        (Real.exp (-(a ^ 2)) * ((Real.exp (a ^ 2) + Real.besselI 0 (a ^ 2)) / 2)) :=
    htri_hasSum.mul_left (Real.exp (-(a ^ 2)))
  have hseries := hasSum_marcumQ1 a ha
  have hcongr :
      (fun n : ℕ ↦
        (Real.exp (-(a ^ 2 / 2)) * (a ^ 2 / 2) ^ n / n !) *
          (Real.exp (-(a ^ 2 / 2)) * ∑ k ∈ Finset.range (n + 1), (a ^ 2 / 2) ^ k / k !)) =
      fun n : ℕ ↦ Real.exp (-(a ^ 2)) * (c n * ∑ k ∈ Finset.range (n + 1), c k) := by
    ext n
    have hexp : Real.exp (-(a ^ 2 / 2)) * Real.exp (-(a ^ 2 / 2)) = Real.exp (-(a ^ 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    dsimp [c, u]
    rw [← hexp]
    ring
  rw [hcongr] at hseries
  have hEq := hseries.unique hscaled
  have hcancel : Real.exp (-(a ^ 2)) * Real.exp (a ^ 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    marcumQ1 a a =
        Real.exp (-(a ^ 2)) * ((Real.exp (a ^ 2) + Real.besselI 0 (a ^ 2)) / 2) := hEq
    _ = (Real.exp (-(a ^ 2)) * Real.besselI 0 (a ^ 2) +
          Real.exp (-(a ^ 2)) * Real.exp (a ^ 2)) / 2 := by ring
    _ = (Real.exp (-(a ^ 2)) * Real.besselI 0 (a ^ 2) + 1) / 2 := by rw [hcancel]

/-- Reflection identity on the anti-diagonal $(-a, a)$ for $a \ge 0$. -/
theorem marcumQ1_neg_self {a : ℝ} (ha : 0 ≤ a) :
    marcumQ1 (-a) a = (Real.exp (-(a ^ 2)) * Real.besselI 0 (a ^ 2) + 1) / 2 := by
  rw [marcumQ1_neg_left, marcumQ1_self ha]

/-- Sharp boundary behavior on the negative half-line: for $a < 0$, $Q_1(a, a) = 1$. -/
theorem marcumQ1_self_of_neg {a : ℝ} (ha : a < 0) : marcumQ1 a a = 1 :=
  marcumQ1_of_neg ha

/-- Origin specialization $Q_1(0, 0) = 1$. -/
theorem marcumQ1_zero_self : marcumQ1 0 0 = 1 :=
  marcumQ1_zero_right 0

/-- Brychkov's diagonal identity for the generalized Marcum $Q$-function at order $\nu = 1$:
$Q_1(a, a) = (\exp(-a^2) I_0(a^2) + 1) / 2$ for every $a \ge 0$. -/
theorem marcumQ_one_self {a : ℝ} (ha : 0 ≤ a) :
    marcumQ 1 a a = (Real.exp (-(a ^ 2)) * Real.besselI 0 (a ^ 2) + 1) / 2 := by
  rw [marcumQ_one_eq_marcumQ1, marcumQ1_self ha]

/-! ### 3. Diagonal Bessel–Laplace Tail Identity -/

/-- Change-of-variables identity $t = s^2 / 2$ connecting the diagonal first-order Marcum
$Q$-function to the tail modified-Bessel Laplace integral for all $u \ge 0$:
$$\exp(u)\, Q_1(\sqrt{2u}, \sqrt{2u})
  = \int_u^\infty I_0(2\sqrt{ut}) \exp(-t)\,\mathrm{d}t.$$ -/
theorem exp_mul_marcumQ1_sqrt_eq_integral {u : ℝ} (hu : 0 ≤ u) :
    Real.exp u * marcumQ1 (√(2 * u)) (√(2 * u)) =
      ∫ t in Set.Ioi u, Real.besselI 0 (2 * √(u * t)) * Real.exp (-t) := by
  let f_sq : ℝ → ℝ := fun s ↦ s ^ 2 / 2
  have hderiv : ∀ s ∈ Set.Ioi (√(2 * u)),
      HasDerivWithinAt f_sq s (Set.Ioi (√(2 * u))) s := fun s _ ↦ by
    have h1 : HasDerivAt f_sq s s := by
      convert (hasDerivAt_pow 2 s).div_const (2 : ℝ) using 1
      push_cast
      ring
    exact h1.hasDerivWithinAt
  have hinj : Set.InjOn f_sq (Set.Ioi (√(2 * u))) := fun s₁ hs₁ s₂ hs₂ hf ↦ by
    have hs₁0 : 0 ≤ s₁ := (Real.sqrt_nonneg _).trans hs₁.le
    have hs₂0 : 0 ≤ s₂ := (Real.sqrt_nonneg _).trans hs₂.le
    have hsq : s₁ ^ 2 = s₂ ^ 2 := by
      dsimp [f_sq] at hf
      linarith
    nlinarith [sq_nonneg (s₁ - s₂)]
  have himg : f_sq '' Set.Ioi (√(2 * u)) = Set.Ioi u := by
    ext t
    simp only [Set.mem_image, Set.mem_Ioi, f_sq]
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hsq : (√(2 * u)) ^ 2 < s ^ 2 := sq_lt_sq.mpr (by
        rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos ((Real.sqrt_nonneg _).trans_lt hs)]
        exact hs)
      rw [Real.sq_sqrt (by positivity)] at hsq
      linarith
    · intro ht
      have ht0 : 0 ≤ t := hu.trans ht.le
      refine ⟨√(2 * t), Real.sqrt_lt_sqrt (by positivity) (by linarith), ?_⟩
      rw [Real.sq_sqrt (by positivity)]
      ring
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hderiv hinj
    (fun t : ℝ ↦ Real.besselI 0 (2 * √(u * t)) * Real.exp (-t))
  rw [himg] at hchg
  rw [hchg, marcumQ1_eq_integral_besselI0_of_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  have hs_pos : 0 < s := (Real.sqrt_nonneg _).trans_lt hs
  rw [abs_of_pos hs_pos, smul_eq_mul]
  dsimp [f_sq]
  have harg : 2 * √(u * (s ^ 2 / 2)) = √(2 * u) * s := by
    have h2 : (2 : ℝ) = √4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hrew : 4 * (u * (s ^ 2 / 2)) = (2 * u) * s ^ 2 := by ring
    calc
      2 * √(u * (s ^ 2 / 2)) = √4 * √(u * (s ^ 2 / 2)) := by rw [h2]
      _ = √(4 * (u * (s ^ 2 / 2))) := (Real.sqrt_mul (by norm_num) _).symm
      _ = √((2 * u) * s ^ 2) := by rw [hrew]
      _ = √(2 * u) * √(s ^ 2) := Real.sqrt_mul (by positivity) (s ^ 2)
      _ = √(2 * u) * s := by rw [Real.sqrt_sq hs_pos.le]
  have hexp :
      Real.exp u * Real.exp (-((s ^ 2 + (√(2 * u)) ^ 2) / 2)) = Real.exp (-(s ^ 2 / 2)) := by
    rw [← Real.exp_add, Real.sq_sqrt (by positivity)]
    congr 1
    ring
  rw [harg, ← hexp]
  ring

/-- Generalized Marcum $Q$-function form of `ProbabilityTheory.exp_mul_marcumQ1_sqrt_eq_integral`
for all $u \ge 0$. -/
theorem exp_mul_marcumQ_one_sqrt_eq_integral {u : ℝ} (hu : 0 ≤ u) :
    Real.exp u * marcumQ 1 (√(2 * u)) (√(2 * u)) =
      ∫ t in Set.Ioi u, Real.besselI 0 (2 * √(u * t)) * Real.exp (-t) := by
  rw [marcumQ_one_eq_marcumQ1, exp_mul_marcumQ1_sqrt_eq_integral hu]

end ProbabilityTheory

end
