module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor

/-!
# Theta-Method Weighted Discretization, Energy Identities, and Truncation Bounds

Reusable Banach-space and Hilbert-space infrastructure for $\theta$-weighted time-stepping
discretizations $f^{n,\theta} = \frac{1+\theta}{2} f^{n+1} + \frac{1-\theta}{2} f^n$ covering
Crank–Nicolson ($\theta = 0$), Backward Euler ($\theta = 1$), Forward Euler ($\theta = -1$), and
general $\theta \in [0, 1]$: algebraic/convexity APIs, shifted time nodes, discrete Bochner-type
space–time norms, exact inner-product energy identities and telescoping bounds, sharp Taylor
truncation bounds, and time-differentiated orthogonal projection commutation.

## Main declarations

- `NumericalAnalysis.thetaWeight`, `NumericalAnalysis.thetaTime`,
  `NumericalAnalysis.discreteL2Sq`, `NumericalAnalysis.discreteVNormSq` and their algebraic,
  convexity, and triangle-squared APIs (`norm_thetaWeight_le`, `norm_thetaWeight_sq_le`,
  `discreteL2Sq_add_le`, `discreteVNormSq_add_le`, `le_discreteVNormSq_sup`,
  `discreteL2Sq_le_discreteVNormSq`).
- `NumericalAnalysis.inner_sub_thetaWeight`, `NumericalAnalysis.inner_div_dt_thetaWeight`,
  `NumericalAnalysis.half_norm_sq_sub_le_inner_sub_thetaWeight`,
  `NumericalAnalysis.half_norm_sq_sub_div_le_inner_div_dt_thetaWeight`,
  `NumericalAnalysis.sum_inner_sub_thetaWeight_eq`,
  `NumericalAnalysis.half_norm_sq_sub_le_sum_inner_sub_thetaWeight`,
  `NumericalAnalysis.exists_inner_sub_thetaWeight_ne_sq_diff_norm_sq`,
  `NumericalAnalysis.exists_not_half_norm_sq_sub_le_of_neg`.
- `NumericalAnalysis.thetaWeight_one_eq_eval`, `NumericalAnalysis.abs_thetaWeight_sub_eval_le`,
  `NumericalAnalysis.abs_diffQuot_sub_derivWithin_backwardEuler_le`,
  `NumericalAnalysis.abs_diffQuot_sub_deriv_backwardEuler_le`,
  `NumericalAnalysis.abs_diffQuot_sub_deriv_crankNicolson_le`,
  `NumericalAnalysis.abs_diffQuot_sub_derivWithin_theta_le`,
  `NumericalAnalysis.abs_diffQuot_sub_deriv_theta_le`,
  `NumericalAnalysis.thetaWeight_eval_sharp_sq`,
  `NumericalAnalysis.backwardEuler_truncation_sharp_sq`,
  `NumericalAnalysis.crankNicolson_truncation_sharp_cube`.
- `NumericalAnalysis.inner_deriv_sub_proj_eq_zero`,
  `NumericalAnalysis.inner_deriv_sub_proj_eq_zero_of_timeDep`,
  `NumericalAnalysis.inner_sub_proj_diff_eq_zero`,
  `NumericalAnalysis.inner_deriv_sub_starProjection_eq_zero`,
  `NumericalAnalysis.inner_deriv_sub_starProjection_eq_zero_of_timeDep`,
  `NumericalAnalysis.inner_sub_starProjection_diff_eq_zero`,
  `NumericalAnalysis.exists_timeDep_starProjection_commutation_witness`.

## References

* B. V. Rathish Kumar, Manisha Chowdhury, *Subgrid multiscale stabilized finite element analysis
  of fully-coupled unified Stokes-Darcy-Brinkman/Transport model*, arXiv:1911.11392 (2019)
  (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped InnerProductSpace

namespace NumericalAnalysis

/-! ### Theta-Weighted Averages, Shifted Time Nodes, and Discrete Norms -/

section ThetaWeightMonoid
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- The $\theta$-weighted average `((1 + θ) / 2) • b + ((1 - θ) / 2) • a` of two states
`a, b : E`, recovering Crank–Nicolson (`θ = 0`), Backward Euler (`θ = 1`), and Forward Euler
(`θ = -1`). -/
noncomputable def thetaWeight (θ : ℝ) (a b : E) : E :=
  ((1 + θ) / 2) • b + ((1 - θ) / 2) • a

lemma thetaWeight_def (θ : ℝ) (a b : E) :
    thetaWeight θ a b = ((1 + θ) / 2) • b + ((1 - θ) / 2) • a := rfl

@[simp, grind =] lemma thetaWeight_zero (a b : E) : thetaWeight 0 a b = (1 / 2 : ℝ) • (a + b) := by
  rw [thetaWeight_def, add_zero, sub_zero, smul_add, add_comm]

@[simp, grind =] lemma thetaWeight_one (a b : E) : thetaWeight 1 a b = b := by
  simp only [thetaWeight_def, sub_self, zero_div, zero_smul, add_zero]; norm_num

@[simp, grind =] lemma thetaWeight_neg_one (a b : E) : thetaWeight (-1) a b = a := by
  simp only [thetaWeight_def, add_neg_cancel, zero_div, zero_smul, zero_add]; norm_num

@[simp, grind =] lemma thetaWeight_self (θ : ℝ) (a : E) : thetaWeight θ a a = a := by
  rw [thetaWeight_def, ← add_smul]
  have h : (1 + θ) / 2 + (1 - θ) / 2 = 1 := by ring
  rw [h, one_smul]

lemma thetaWeight_add (θ : ℝ) (a₁ a₂ b₁ b₂ : E) :
    thetaWeight θ (a₁ + a₂) (b₁ + b₂) = thetaWeight θ a₁ b₁ + thetaWeight θ a₂ b₂ := by
  simp only [thetaWeight_def, smul_add]; abel

lemma thetaWeight_smul (θ c : ℝ) (a b : E) :
    thetaWeight θ (c • a) (c • b) = c • thetaWeight θ a b := by
  simp only [thetaWeight_def, smul_add, smul_comm _ c]

lemma thetaWeight_comm_neg (θ : ℝ) (a b : E) : thetaWeight (-θ) a b = thetaWeight θ b a := by
  rw [thetaWeight_def, thetaWeight_def, sub_neg_eq_add, add_comm (((1 + -θ) / 2) • b),
    ← sub_eq_add_neg]

/-- Any `ℝ`-linear map (including `LinearMap` and `ContinuousLinearMap`) commutes with
`thetaWeight`. -/
lemma map_thetaWeight {E' F : Type*} [AddCommMonoid E'] [Module ℝ E']
    [FunLike F E E'] [LinearMapClass F ℝ E E'] (f : F) (θ : ℝ) (a b : E) :
    f (thetaWeight θ a b) = thetaWeight θ (f a) (f b) := by
  simp only [thetaWeight_def, map_add, map_smul]
end ThetaWeightMonoid

section ThetaWeightGroup
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
lemma thetaWeight_sub (θ : ℝ) (a₁ a₂ b₁ b₂ : E) :
    thetaWeight θ (a₁ - a₂) (b₁ - b₂) = thetaWeight θ a₁ b₁ - thetaWeight θ a₂ b₂ := by
  simp only [thetaWeight_def, smul_sub]; abel
end ThetaWeightGroup

section ThetaWeightNormed
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Convex triangle bound for `thetaWeight` when `θ ∈ [-1, 1]`. -/
theorem norm_thetaWeight_le {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (a b : E) :
    ‖thetaWeight θ a b‖ ≤ ((1 + θ) / 2) * ‖b‖ + ((1 - θ) / 2) * ‖a‖ := by
  have hp : 0 ≤ (1 + θ) / 2 := by linarith [hθ.1]
  have hq : 0 ≤ (1 - θ) / 2 := by linarith [hθ.2]
  rw [thetaWeight_def]
  calc ‖((1 + θ) / 2) • b + ((1 - θ) / 2) • a‖
      ≤ ‖((1 + θ) / 2) • b‖ + ‖((1 - θ) / 2) • a‖ := norm_add_le _ _
    _ = ((1 + θ) / 2) * ‖b‖ + ((1 - θ) / 2) * ‖a‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hp, Real.norm_of_nonneg hq]

/-- Convexity of the squared norm along `thetaWeight` for `θ ∈ [-1, 1]`. -/
theorem norm_thetaWeight_sq_le {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (a b : E) :
    ‖thetaWeight θ a b‖ ^ 2 ≤ ((1 + θ) / 2) * ‖b‖ ^ 2 + ((1 - θ) / 2) * ‖a‖ ^ 2 := by
  have h2 : ‖thetaWeight θ a b‖ ^ 2 ≤ (((1 + θ) / 2) * ‖b‖ + ((1 - θ) / 2) * ‖a‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_thetaWeight_le hθ a b) 2
  have hpq : 0 ≤ ((1 + θ) / 2) * ((1 - θ) / 2) :=
    mul_nonneg (by linarith [hθ.1]) (by linarith [hθ.2])
  have hdiff : ((1 + θ) / 2) * ‖b‖ ^ 2 + ((1 - θ) / 2) * ‖a‖ ^ 2 -
      (((1 + θ) / 2) * ‖b‖ + ((1 - θ) / 2) * ‖a‖) ^ 2 =
      ((1 + θ) / 2) * ((1 - θ) / 2) * (‖b‖ - ‖a‖) ^ 2 := by ring
  nlinarith [mul_nonneg hpq (sq_nonneg (‖b‖ - ‖a‖))]
end ThetaWeightNormed

section ThetaTime
/-- The $\theta$-shifted time node `t₀ + n * dt + ((1 + θ) / 2) * dt` associated with step `n`. -/
noncomputable def thetaTime (t₀ dt θ : ℝ) (n : ℕ) : ℝ :=
  t₀ + (n : ℝ) * dt + ((1 + θ) / 2) * dt

lemma thetaTime_def (t₀ dt θ : ℝ) (n : ℕ) :
    thetaTime t₀ dt θ n = t₀ + (n : ℝ) * dt + ((1 + θ) / 2) * dt := rfl

@[simp, grind =] lemma thetaTime_zero (t₀ dt : ℝ) (n : ℕ) :
    thetaTime t₀ dt 0 n = t₀ + (n : ℝ) * dt + dt / 2 := by rw [thetaTime_def]; ring

@[simp, grind =] lemma thetaTime_one (t₀ dt : ℝ) (n : ℕ) :
    thetaTime t₀ dt 1 n = t₀ + ((n + 1 : ℕ) : ℝ) * dt := by
  rw [thetaTime_def, Nat.cast_add, Nat.cast_one]; ring

@[simp, grind =] lemma thetaTime_neg_one (t₀ dt : ℝ) (n : ℕ) :
    thetaTime t₀ dt (-1) n = t₀ + (n : ℝ) * dt := by rw [thetaTime_def]; ring

lemma thetaTime_sub_left (t₀ dt θ : ℝ) (n : ℕ) :
    thetaTime t₀ dt θ n - (t₀ + (n : ℝ) * dt) = ((1 + θ) / 2) * dt := by rw [thetaTime_def]; ring

lemma thetaTime_sub_right (t₀ dt θ : ℝ) (n : ℕ) :
    thetaTime t₀ dt θ n - (t₀ + ((n + 1 : ℕ) : ℝ) * dt) = -(((1 - θ) / 2) * dt) := by
  rw [thetaTime_def, Nat.cast_add, Nat.cast_one]; ring

lemma thetaTime_mem_Icc {t₀ dt θ : ℝ} (hdt : 0 ≤ dt) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (n : ℕ) :
    thetaTime t₀ dt θ n ∈ Set.Icc (t₀ + (n : ℝ) * dt) (t₀ + ((n + 1 : ℕ) : ℝ) * dt) := by
  rw [Set.mem_Icc, thetaTime_def, Nat.cast_add, Nat.cast_one]
  constructor <;> nlinarith [hθ.1, hθ.2]
end ThetaTime

section DiscreteL2
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_add_sq_le_two_mul {F : Type*} [SeminormedAddCommGroup F] (x y : F) :
    ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h1 : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

/-- Discrete $L^2$-in-time squared norm `∑ n < N, ‖thetaWeight θ (u n) (u (n + 1))‖ ^ 2 * dt`
over `N` time steps with step size `dt`. -/
noncomputable def discreteL2Sq (N : ℕ) (dt θ : ℝ) (u : ℕ → E) : ℝ :=
  ∑ n ∈ Finset.range N, ‖thetaWeight θ (u n) (u (n + 1))‖ ^ 2 * dt

lemma discreteL2Sq_def (N : ℕ) (dt θ : ℝ) (u : ℕ → E) :
    discreteL2Sq N dt θ u = ∑ n ∈ Finset.range N, ‖thetaWeight θ (u n) (u (n + 1))‖ ^ 2 * dt := rfl

@[simp, grind =] lemma discreteL2Sq_zero (dt θ : ℝ) (u : ℕ → E) : discreteL2Sq 0 dt θ u = 0 := by
  simp only [discreteL2Sq_def, Finset.range_zero, Finset.sum_empty]

lemma discreteL2Sq_nonneg (N : ℕ) {dt : ℝ} (hdt : 0 ≤ dt) (θ : ℝ) (u : ℕ → E) :
    0 ≤ discreteL2Sq N dt θ u := Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) hdt

/-- Triangle-squared inequality for `discreteL2Sq`. -/
theorem discreteL2Sq_add_le (N : ℕ) {dt : ℝ} (hdt : 0 ≤ dt) (θ : ℝ) (u v : ℕ → E) :
    discreteL2Sq N dt θ (u + v) ≤ 2 * (discreteL2Sq N dt θ u + discreteL2Sq N dt θ v) := by
  simp only [discreteL2Sq_def, Pi.add_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  rw [thetaWeight_add]
  linarith [mul_le_mul_of_nonneg_right
    (norm_add_sq_le_two_mul (thetaWeight θ (u n) (u (n + 1)))
      (thetaWeight θ (v n) (v (n + 1)))) hdt]
end DiscreteL2

section DiscreteVNorm
variable {H V : Type*} [SeminormedAddCommGroup H] [SeminormedAddCommGroup V] [NormedSpace ℝ V]

private lemma sup'_norm_sq_nonneg (N : ℕ) (u : ℕ → H) :
    0 ≤ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun n ↦ ‖u n‖ ^ 2) :=
  le_trans (sq_nonneg ‖u 0‖)
    (Finset.le_sup' (f := fun n ↦ ‖u n‖ ^ 2) (Finset.mem_range.2 (Nat.zero_lt_succ N)))

/-- Discrete $L^\infty(0, T; H) \cap L^2(0, T; V)$ squared Bochner-type norm combining the
maximum squared $H$-norm over `0 ≤ n ≤ N` with `discreteL2Sq` in `V`. -/
noncomputable def discreteVNormSq (N : ℕ) (dt θ : ℝ) (uL2 : ℕ → H) (uH1 : ℕ → V) : ℝ :=
  (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun n ↦ ‖uL2 n‖ ^ 2) +
    discreteL2Sq N dt θ uH1

lemma discreteVNormSq_def (N : ℕ) (dt θ : ℝ) (uL2 : ℕ → H) (uH1 : ℕ → V) :
    discreteVNormSq N dt θ uL2 uH1 =
      (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun n ↦ ‖uL2 n‖ ^ 2) +
        discreteL2Sq N dt θ uH1 := rfl

lemma discreteVNormSq_nonneg (N : ℕ) {dt : ℝ} (hdt : 0 ≤ dt) (θ : ℝ)
    (uL2 : ℕ → H) (uH1 : ℕ → V) : 0 ≤ discreteVNormSq N dt θ uL2 uH1 :=
  add_nonneg (sup'_norm_sq_nonneg N uL2) (discreteL2Sq_nonneg N hdt θ uH1)

/-- Triangle-squared inequality for `discreteVNormSq`. -/
theorem discreteVNormSq_add_le (N : ℕ) {dt : ℝ} (hdt : 0 ≤ dt) (θ : ℝ)
    (uL2 vL2 : ℕ → H) (uH1 vH1 : ℕ → V) :
    discreteVNormSq N dt θ (uL2 + vL2) (uH1 + vH1) ≤
      2 * (discreteVNormSq N dt θ uL2 uH1 + discreteVNormSq N dt θ vL2 vH1) := by
  rw [discreteVNormSq_def, discreteVNormSq_def, discreteVNormSq_def]
  have hsup : (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
      (fun n ↦ ‖(uL2 + vL2) n‖ ^ 2) ≤
      2 * ((Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun n ↦ ‖uL2 n‖ ^ 2) +
        (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun n ↦ ‖vL2 n‖ ^ 2)) := by
    refine Finset.sup'_le _ _ fun n hn ↦ ?_
    change ‖uL2 n + vL2 n‖ ^ 2 ≤ _
    have hu := Finset.le_sup' (f := fun k ↦ ‖uL2 k‖ ^ 2) hn
    have hv := Finset.le_sup' (f := fun k ↦ ‖vL2 k‖ ^ 2) hn
    linarith [norm_add_sq_le_two_mul (uL2 n) (vL2 n)]
  linarith [discreteL2Sq_add_le N hdt θ uH1 vH1]

/-- Any nodal squared $H$-norm at `n ≤ N` is bounded by `discreteVNormSq`. -/
theorem le_discreteVNormSq_sup {N n : ℕ} (hn : n ≤ N) {dt : ℝ} (hdt : 0 ≤ dt) (θ : ℝ)
    (uL2 : ℕ → H) (uH1 : ℕ → V) : ‖uL2 n‖ ^ 2 ≤ discreteVNormSq N dt θ uL2 uH1 := by
  rw [discreteVNormSq_def]
  have h1 := Finset.le_sup' (f := fun k ↦ ‖uL2 k‖ ^ 2) (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
  linarith [discreteL2Sq_nonneg N hdt θ uH1]

/-- The discrete $L^2$-in-time squared norm is bounded by `discreteVNormSq`. -/
theorem discreteL2Sq_le_discreteVNormSq (N : ℕ) (dt θ : ℝ) (uL2 : ℕ → H) (uH1 : ℕ → V) :
    discreteL2Sq N dt θ uH1 ≤ discreteVNormSq N dt θ uL2 uH1 := by
  rw [discreteVNormSq_def]; linarith [sup'_norm_sq_nonneg N uL2]
end DiscreteVNorm

/-! ### Exact Inner-Product Energy Identity, Telescoping, and Sharpness -/

section EnergyIdentities
variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact real inner-product energy identity for a $\theta$-weighted state:
`⟪b - a, thetaWeight θ a b⟫_ℝ = (1 / 2) * (‖b‖ ^ 2 - ‖a‖ ^ 2) + (θ / 2) * ‖b - a‖ ^ 2`. -/
theorem inner_sub_thetaWeight (θ : ℝ) (a b : H) :
    ⟪b - a, thetaWeight θ a b⟫_ℝ = (1 / 2) * (‖b‖ ^ 2 - ‖a‖ ^ 2) + (θ / 2) * ‖b - a‖ ^ 2 := by
  rw [thetaWeight_def, inner_add_right, inner_smul_right, inner_smul_right, inner_sub_left,
    inner_sub_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_sub_sq_real,
    real_inner_comm b a]
  ring

/-- Divided-difference form of `inner_sub_thetaWeight` for nonzero step size `dt`. -/
theorem inner_div_dt_thetaWeight (θ : ℝ) {dt : ℝ} (hdt : dt ≠ 0) (a b : H) :
    ⟪(1 / dt) • (b - a), thetaWeight θ a b⟫_ℝ =
      (1 / (2 * dt)) * (‖b‖ ^ 2 - ‖a‖ ^ 2) + (θ / (2 * dt)) * ‖b - a‖ ^ 2 := by
  rw [inner_smul_left, RCLike.conj_to_real, inner_sub_thetaWeight]; field_simp [hdt]

/-- Non-negative numerical dissipation lower bound for `0 ≤ θ`. -/
theorem half_norm_sq_sub_le_inner_sub_thetaWeight {θ : ℝ} (hθ : 0 ≤ θ) (a b : H) :
    (1 / 2) * (‖b‖ ^ 2 - ‖a‖ ^ 2) ≤ ⟪b - a, thetaWeight θ a b⟫_ℝ := by
  rw [inner_sub_thetaWeight]; nlinarith [sq_nonneg ‖b - a‖]

/-- Divided-difference dissipation lower bound for `0 ≤ θ` and `0 < dt`. -/
theorem half_norm_sq_sub_div_le_inner_div_dt_thetaWeight {θ dt : ℝ} (hθ : 0 ≤ θ) (hdt : 0 < dt)
    (a b : H) :
    (1 / (2 * dt)) * (‖b‖ ^ 2 - ‖a‖ ^ 2) ≤ ⟪(1 / dt) • (b - a), thetaWeight θ a b⟫_ℝ := by
  rw [inner_div_dt_thetaWeight θ hdt.ne']
  linarith [mul_nonneg (div_nonneg hθ (by positivity : (0 : ℝ) ≤ 2 * dt)) (sq_nonneg ‖b - a‖)]

/-- Telescoping sum of $\theta$-weighted inner products over `N` steps. -/
theorem sum_inner_sub_thetaWeight_eq (θ : ℝ) (N : ℕ) (u : ℕ → H) :
    ∑ n ∈ Finset.range N, ⟪u (n + 1) - u n, thetaWeight θ (u n) (u (n + 1))⟫_ℝ =
      (1 / 2) * (‖u N‖ ^ 2 - ‖u 0‖ ^ 2) +
        (θ / 2) * ∑ n ∈ Finset.range N, ‖u (n + 1) - u n‖ ^ 2 := by
  simp_rw [inner_sub_thetaWeight]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_range_sub (fun n ↦ ‖u n‖ ^ 2)]

/-- Telescoping energy inequality for `0 ≤ θ`. -/
theorem half_norm_sq_sub_le_sum_inner_sub_thetaWeight {θ : ℝ} (hθ : 0 ≤ θ) (N : ℕ) (u : ℕ → H) :
    (1 / 2) * (‖u N‖ ^ 2 - ‖u 0‖ ^ 2) ≤
      ∑ n ∈ Finset.range N, ⟪u (n + 1) - u n, thetaWeight θ (u n) (u (n + 1))⟫_ℝ := by
  rw [sum_inner_sub_thetaWeight_eq]
  have hsum : 0 ≤ ∑ n ∈ Finset.range N, ‖u (n + 1) - u n‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith

private lemma norm_sq_e1_sub_e0 :
    ‖(WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 ![1, 0]‖ ^ 2 = 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]; norm_num

/-- Sharpness witness refuting replacement of `‖b - a‖ ^ 2` by `(‖b‖ ^ 2 - ‖a‖ ^ 2) ^ 2` in the
$\theta$-method energy identity for every `θ ≠ 0`. -/
theorem exists_inner_sub_thetaWeight_ne_sq_diff_norm_sq {θ : ℝ} (hθ : θ ≠ 0) :
    ∃ a b : EuclideanSpace ℝ (Fin 2),
      (1 / 2) * (‖b‖ ^ 2 - ‖a‖ ^ 2) + (θ / 2) * (‖b‖ ^ 2 - ‖a‖ ^ 2) ^ 2 ≠
        ⟪b - a, thetaWeight θ a b⟫_ℝ := by
  refine ⟨WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1], ?_⟩
  rw [inner_sub_thetaWeight, norm_sq_e1_sub_e0]
  have ha : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hb : ‖(WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  rw [ha, hb]; intro heq; apply hθ; linarith

/-- Sharpness witness showing that for any `θ < 0`, the numerical dissipation lower bound fails on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_not_half_norm_sq_sub_le_of_neg {θ : ℝ} (hθ : θ < 0) :
    ∃ a b : EuclideanSpace ℝ (Fin 2),
      ⟪b - a, thetaWeight θ a b⟫_ℝ < (1 / 2) * (‖b‖ ^ 2 - ‖a‖ ^ 2) := by
  refine ⟨WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1], ?_⟩
  rw [inner_sub_thetaWeight, norm_sq_e1_sub_e0]; linarith
end EnergyIdentities

/-! ### Taylor Truncation Error Bounds and Sharpness Witnesses -/

section TaylorTruncation

/-- Backward Euler (`θ = 1`) evaluation coincides exactly with evaluating at `thetaTime`. -/
lemma thetaWeight_one_eq_eval {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f : ℝ → E) (t₀ dt : ℝ) (n : ℕ) :
    thetaWeight 1 (f (t₀ + (n : ℝ) * dt)) (f (t₀ + ((n + 1 : ℕ) : ℝ) * dt)) =
      f (thetaTime t₀ dt 1 n) := by
  simp only [thetaWeight_one, thetaTime_one]

private lemma abs_mul_add_mul_le {a b c d M : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ha : |a| ≤ M) (hb : |b| ≤ M) : |a * c + b * d| ≤ M * (c + d) := by
  calc |a * c + b * d| ≤ |a * c| + |b * d| := abs_add_le _ _
    _ = |a| * c + |b| * d := by rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hd]
    _ ≤ M * c + M * d := by gcongr
    _ = M * (c + d) := by ring

private lemma taylorWithinEval_one_eq (f : ℝ → ℝ) (s : Set ℝ) (x₀ x : ℝ) :
    taylorWithinEval f 1 s x₀ x = f x₀ + (x - x₀) * derivWithin f s x₀ := by
  simp [taylorWithinEval_succ, iteratedDerivWithin_one]

private lemma taylorWithinEval_two_eq (f : ℝ → ℝ) (s : Set ℝ) (x₀ x : ℝ) :
    taylorWithinEval f 2 s x₀ x =
      f x₀ + (x - x₀) * derivWithin f s x₀ +
        ((x - x₀) ^ 2 / 2) * iteratedDerivWithin 2 f s x₀ := by
  rw [taylorWithinEval_succ, taylorWithinEval_one_eq]
  simp only [Nat.factorial_one, Nat.cast_one, mul_one, smul_eq_mul]; ring

private lemma iteratedDerivWithin_eq_of_mem_Ioo {f : ℝ → ℝ} {a b c : ℝ} {n k : ℕ}
    (hcd : ContDiffOn ℝ n f (Set.Icc a b)) (hkn : k ≤ n) (hc : c ∈ Set.Ioo a b)
    {s : Set ℝ} (hs : UniqueDiffOn ℝ s) (hcs : c ∈ s) :
    iteratedDerivWithin k f s c = iteratedDeriv k f c := by
  have hca : ContDiffAt ℝ k f c :=
    (hcd.contDiffAt (Icc_mem_nhds hc.1 hc.2)).of_le (by exact_mod_cast hkn)
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
    iteratedFDerivWithin_eq_iteratedFDeriv hs hca hcs]

private lemma taylor_order1_from_interior {f : ℝ → ℝ} {a b c x : ℝ} (hc : c ∈ Set.Ioo a b)
    (hx : x ∈ Set.Icc a b) (hcx : c ≠ x) (hf : ContDiffOn ℝ 2 f (Set.Icc a b)) :
    ∃ ξ ∈ Set.Icc a b,
      f x = f c + (x - c) * deriv f c + iteratedDeriv 2 f ξ * (x - c) ^ 2 / 2 := by
  have hsub : Set.uIcc c x ⊆ Set.Icc a b :=
    Set.uIcc_subset_Icc ⟨hc.1.le, hc.2.le⟩ hx
  obtain ⟨ξ, hξ, hlag⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hcx (hf.mono hsub)
  have hd : derivWithin f (Set.uIcc c x) c = deriv f c := by
    rw [← iteratedDerivWithin_one, ← iteratedDeriv_one]
    exact iteratedDerivWithin_eq_of_mem_Ioo hf (by norm_num) hc (uniqueDiffOn_uIcc hcx)
      Set.left_mem_uIcc
  have hfact : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num
  rw [taylorWithinEval_one_eq, hd] at hlag; simp only [Nat.reduceAdd, hfact] at hlag
  exact ⟨ξ, hsub (Set.Ioo_subset_Icc_self hξ), by linarith⟩

private lemma taylor_order2_from_interior {f : ℝ → ℝ} {a b c x : ℝ} (hc : c ∈ Set.Ioo a b)
    (hx : x ∈ Set.Icc a b) (hcx : c ≠ x) (hf : ContDiffOn ℝ 3 f (Set.Icc a b)) :
    ∃ ξ ∈ Set.Icc a b,
      f x = f c + (x - c) * deriv f c + ((x - c) ^ 2 / 2) * iteratedDeriv 2 f c +
        iteratedDeriv 3 f ξ * (x - c) ^ 3 / 6 := by
  have hsub : Set.uIcc c x ⊆ Set.Icc a b := Set.uIcc_subset_Icc ⟨hc.1.le, hc.2.le⟩ hx
  obtain ⟨ξ, hξ, hlag⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hcx (hf.mono hsub)
  have hd1 : derivWithin f (Set.uIcc c x) c = deriv f c := by
    rw [← iteratedDerivWithin_one, ← iteratedDeriv_one]
    exact iteratedDerivWithin_eq_of_mem_Ioo hf (by norm_num) hc (uniqueDiffOn_uIcc hcx)
      Set.left_mem_uIcc
  have hd2 : iteratedDerivWithin 2 f (Set.uIcc c x) c = iteratedDeriv 2 f c :=
    iteratedDerivWithin_eq_of_mem_Ioo hf (by norm_num) hc (uniqueDiffOn_uIcc hcx) Set.left_mem_uIcc
  have hfact : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num
  rw [taylorWithinEval_two_eq, hd1, hd2] at hlag; simp only [Nat.reduceAdd, hfact] at hlag
  exact ⟨ξ, hsub (Set.Ioo_subset_Icc_self hξ), by linarith⟩

private lemma diffQuot_sub_deriv_order3_interior {f : ℝ → ℝ} {t dt c : ℝ} (hdt : 0 < dt)
    (hca : t < c) (hcb : c < t + dt) (hf : ContDiffOn ℝ 3 f (Set.Icc t (t + dt))) :
    ∃ ξ₁ ∈ Set.Icc t (t + dt), ∃ ξ₂ ∈ Set.Icc t (t + dt),
      (f (t + dt) - f t) / dt - deriv f c =
        ((t + dt - c) ^ 2 - (t - c) ^ 2) / (2 * dt) * iteratedDeriv 2 f c +
          (iteratedDeriv 3 f ξ₁ * (t + dt - c) ^ 3 -
            iteratedDeriv 3 f ξ₂ * (t - c) ^ 3) / (6 * dt) := by
  obtain ⟨ξ₁, hξ₁, h1⟩ := taylor_order2_from_interior ⟨hca, hcb⟩
    (Set.right_mem_Icc.2 (by linarith)) hcb.ne hf
  obtain ⟨ξ₂, hξ₂, h2⟩ := taylor_order2_from_interior ⟨hca, hcb⟩
    (Set.left_mem_Icc.2 (by linarith)) hca.ne' hf
  refine ⟨ξ₁, hξ₁, ξ₂, hξ₂, ?_⟩
  rw [h1, h2]; field_simp [hdt.ne']; ring

/-- Second-order truncation bound for the $\theta$-weighted average of a $C^2$ scalar function:
`|thetaWeight θ (f tₙ) (f tₙ₊₁) - f t_{n,θ}| ≤ ((1 - θ ^ 2) / 8) * M₂ * dt ^ 2`. -/
theorem abs_thetaWeight_sub_eval_le {f : ℝ → ℝ} {t₀ dt θ M₂ : ℝ} {n : ℕ}
    (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (hdt : 0 ≤ dt)
    (hf : ContDiffOn ℝ 2 f (Set.Icc (t₀ + (n : ℝ) * dt) (t₀ + ((n + 1 : ℕ) : ℝ) * dt)))
    (hM₂ : ∀ s ∈ Set.Icc (t₀ + (n : ℝ) * dt) (t₀ + ((n + 1 : ℕ) : ℝ) * dt),
      |iteratedDeriv 2 f s| ≤ M₂) :
    |thetaWeight θ (f (t₀ + (n : ℝ) * dt)) (f (t₀ + ((n + 1 : ℕ) : ℝ) * dt)) -
        f (thetaTime t₀ dt θ n)| ≤
      ((1 - θ ^ 2) / 8) * M₂ * dt ^ 2 := by
  set a := t₀ + (n : ℝ) * dt; set b := t₀ + ((n + 1 : ℕ) : ℝ) * dt; set c := thetaTime t₀ dt θ n
  rcases hdt.eq_or_lt with rfl | hdt_pos; · simp [a, b, c, thetaTime_def]
  rcases hθ.1.eq_or_lt with rfl | hθ_gt; · simp [c, a]
  rcases hθ.2.eq_or_lt with rfl | hθ_lt; · simp [c, b]
  have hp : 0 < (1 + θ) / 2 := by linarith
  have hq : 0 < (1 - θ) / 2 := by linarith
  have hbc : b - c = ((1 - θ) / 2) * dt := by
    have := thetaTime_sub_right t₀ dt θ n; change c - b = -(((1 - θ) / 2) * dt) at this; linarith
  have hac : a - c = -(((1 + θ) / 2) * dt) := by
    have := thetaTime_sub_left t₀ dt θ n; change c - a = ((1 + θ) / 2) * dt at this; linarith
  have hca : a < c := by nlinarith
  have hcb : c < b := by nlinarith
  obtain ⟨ξ₁, hξ₁, hfb⟩ := taylor_order1_from_interior ⟨hca, hcb⟩
    (Set.right_mem_Icc.2 (by linarith)) hcb.ne hf
  obtain ⟨ξ₂, hξ₂, hfa⟩ := taylor_order1_from_interior ⟨hca, hcb⟩
    (Set.left_mem_Icc.2 (by linarith)) hca.ne' hf
  have hcomb : thetaWeight θ (f a) (f b) - f c =
      iteratedDeriv 2 f ξ₁ * (((1 + θ) / 2) * (((1 - θ) / 2) * dt) ^ 2 / 2) +
        iteratedDeriv 2 f ξ₂ * (((1 - θ) / 2) * (((1 + θ) / 2) * dt) ^ 2 / 2) := by
    rw [thetaWeight_def, smul_eq_mul, smul_eq_mul, hfb, hfa, hbc, hac]; ring
  rw [hcomb]
  calc _ ≤ M₂ * (((1 + θ) / 2) * (((1 - θ) / 2) * dt) ^ 2 / 2 +
            ((1 - θ) / 2) * (((1 + θ) / 2) * dt) ^ 2 / 2) :=
        abs_mul_add_mul_le (by positivity) (by positivity) (hM₂ ξ₁ hξ₁) (hM₂ ξ₂ hξ₂)
    _ = ((1 - θ ^ 2) / 8) * M₂ * dt ^ 2 := by ring

/-- First-order Backward Euler difference-quotient truncation bound using the one-sided derivative
`derivWithin` on `[t, t + dt]`, requiring no smoothness outside `[t, t + dt]`. -/
theorem abs_diffQuot_sub_derivWithin_backwardEuler_le {f : ℝ → ℝ} {t dt M₂ : ℝ} (hdt : 0 < dt)
    (hf : ContDiffOn ℝ 2 f (Set.Icc t (t + dt)))
    (hM₂ : ∀ s ∈ Set.Icc t (t + dt), |iteratedDeriv 2 f s| ≤ M₂) :
    |(f (t + dt) - f t) / dt - derivWithin f (Set.Icc t (t + dt)) (t + dt)| ≤
      (1 / 2) * M₂ * dt := by
  have hne : t + dt ≠ t := by linarith
  have hu : Set.uIcc (t + dt) t = Set.Icc t (t + dt) := Set.uIcc_of_ge (by linarith)
  obtain ⟨ξ, hξ, hlag⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hne (by rwa [hu])
  have hfact : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num
  rw [hu, taylorWithinEval_one_eq] at hlag; simp only [Nat.reduceAdd, hfact] at hlag
  have hξ_mem : ξ ∈ Set.Icc t (t + dt) := by
    rw [Set.uIoo_of_ge (by linarith)] at hξ; exact Set.Ioo_subset_Icc_self hξ
  have heq : (f (t + dt) - f t) / dt - derivWithin f (Set.Icc t (t + dt)) (t + dt) =
      -(iteratedDeriv 2 f ξ * dt / 2) := by
    have hft : f t = f (t + dt) + (t - (t + dt)) * derivWithin f (Set.Icc t (t + dt)) (t + dt) +
        iteratedDeriv 2 f ξ * (t - (t + dt)) ^ 2 / 2 := by linarith
    rw [hft]; field_simp [hdt.ne']; ring
  rw [heq, abs_neg, abs_div, abs_mul, abs_two, abs_of_pos hdt]; nlinarith [hM₂ ξ hξ_mem]

/-- First-order Backward Euler difference-quotient truncation bound for `deriv f (t + dt)`,
guarded by `DifferentiableAt ℝ f (t + dt)` at the right endpoint. -/
theorem abs_diffQuot_sub_deriv_backwardEuler_le {f : ℝ → ℝ} {t dt M₂ : ℝ} (hdt : 0 < dt)
    (hf : ContDiffOn ℝ 2 f (Set.Icc t (t + dt))) (hd : DifferentiableAt ℝ f (t + dt))
    (hM₂ : ∀ s ∈ Set.Icc t (t + dt), |iteratedDeriv 2 f s| ≤ M₂) :
    |(f (t + dt) - f t) / dt - deriv f (t + dt)| ≤ (1 / 2) * M₂ * dt := by
  have hdw := hd.derivWithin (uniqueDiffOn_Icc (by linarith) (t + dt)
    (Set.right_mem_Icc.2 (by linarith)))
  rw [← hdw]; exact abs_diffQuot_sub_derivWithin_backwardEuler_le hdt hf hM₂

/-- Second-order Crank–Nicolson centered difference-quotient truncation bound at the interior
midpoint `t + dt / 2`. -/
theorem abs_diffQuot_sub_deriv_crankNicolson_le {f : ℝ → ℝ} {t dt M₃ : ℝ} (hdt : 0 < dt)
    (hf : ContDiffOn ℝ 3 f (Set.Icc t (t + dt)))
    (hM₃ : ∀ s ∈ Set.Icc t (t + dt), |iteratedDeriv 3 f s| ≤ M₃) :
    |(f (t + dt) - f t) / dt - deriv f (t + dt / 2)| ≤ (1 / 24) * M₃ * dt ^ 2 := by
  obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, heq⟩ := diffQuot_sub_deriv_order3_interior (c := t + dt / 2) hdt
    (by linarith) (by linarith) hf
  have hsimp : (f (t + dt) - f t) / dt - deriv f (t + dt / 2) =
      (iteratedDeriv 3 f ξ₁ + iteratedDeriv 3 f ξ₂) * dt ^ 2 / 48 := by
    rw [heq]; field_simp [hdt.ne']; ring
  rw [hsimp, abs_div, abs_mul, abs_of_nonneg (sq_nonneg dt),
    abs_of_pos (by norm_num : (0 : ℝ) < 48)]
  have htri : |iteratedDeriv 3 f ξ₁ + iteratedDeriv 3 f ξ₂| ≤ 2 * M₃ := by
    linarith [abs_add_le (iteratedDeriv 3 f ξ₁) (iteratedDeriv 3 f ξ₂), hM₃ ξ₁ hξ₁, hM₃ ξ₂ hξ₂]
  linarith [mul_le_mul_of_nonneg_right htri (sq_nonneg dt)]

/-- General $\theta$-method difference-quotient truncation bound for `θ ∈ [0, 1]` using
`derivWithin` on `[t, t + dt]`. -/
theorem abs_diffQuot_sub_derivWithin_theta_le {f : ℝ → ℝ} {t dt θ M₂ M₃ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hdt : 0 < dt)
    (hf : ContDiffOn ℝ 3 f (Set.Icc t (t + dt)))
    (hM : ∀ s ∈ Set.Icc t (t + dt), |iteratedDeriv 2 f s| ≤ M₂ ∧ |iteratedDeriv 3 f s| ≤ M₃) :
    |(f (t + dt) - f t) / dt -
        derivWithin f (Set.Icc t (t + dt)) (t + ((1 + θ) / 2) * dt)| ≤
      (θ / 2) * M₂ * dt + (((1 - θ) ^ 3 + (1 + θ) ^ 3) / 48) * M₃ * dt ^ 2 := by
  rcases hθ.2.eq_or_lt with rfl | hθ_lt
  · have hM₃_nn : 0 ≤ M₃ := le_trans (abs_nonneg _) (hM t (Set.left_mem_Icc.2 (by linarith))).2
    have hbe := abs_diffQuot_sub_derivWithin_backwardEuler_le hdt
      (hf.of_le (by norm_num)) (fun s hs ↦ (hM s hs).1)
    have hpt : t + ((1 + 1) / 2) * dt = t + dt := by ring
    rw [hpt]
    have hrem : 0 ≤ (((1 - (1 : ℝ)) ^ 3 + (1 + 1) ^ 3) / 48) * M₃ * dt ^ 2 := by positivity
    linarith
  set c := t + ((1 + θ) / 2) * dt
  have hp : 0 < (1 + θ) / 2 := by linarith [hθ.1]
  have hq : 0 < (1 - θ) / 2 := by linarith
  have hca : t < c := by dsimp only [c]; nlinarith
  have hcb : c < t + dt := by dsimp only [c]; nlinarith
  obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, heq⟩ := diffQuot_sub_deriv_order3_interior hdt hca hcb hf
  have hdw : derivWithin f (Set.Icc t (t + dt)) c = deriv f c := by
    rw [← iteratedDerivWithin_one, ← iteratedDeriv_one]
    exact iteratedDerivWithin_eq_of_mem_Ioo hf (by norm_num) ⟨hca, hcb⟩
      (uniqueDiffOn_Icc (by linarith)) ⟨hca.le, hcb.le⟩
  have hsimp : (f (t + dt) - f t) / dt - deriv f c =
      -(θ / 2) * iteratedDeriv 2 f c * dt +
        (iteratedDeriv 3 f ξ₁ * ((1 - θ) / 2) ^ 3 +
          iteratedDeriv 3 f ξ₂ * ((1 + θ) / 2) ^ 3) * dt ^ 2 / 6 := by
    rw [heq]; simp only [c]; field_simp [hdt.ne']; ring
  rw [hdw, hsimp]
  have hA : |-(θ / 2) * iteratedDeriv 2 f c * dt| ≤ (θ / 2) * M₂ * dt := by
    have hθ2 : 0 ≤ θ / 2 := by linarith [hθ.1]
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hθ2, abs_of_pos hdt]
    gcongr; exact (hM c ⟨hca.le, hcb.le⟩).1
  have hB : |(iteratedDeriv 3 f ξ₁ * ((1 - θ) / 2) ^ 3 +
      iteratedDeriv 3 f ξ₂ * ((1 + θ) / 2) ^ 3) * dt ^ 2 / 6| ≤
      (((1 - θ) ^ 3 + (1 + θ) ^ 3) / 48) * M₃ * dt ^ 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg dt), abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have hsum := abs_mul_add_mul_le (pow_nonneg hq.le 3) (pow_nonneg hp.le 3)
      (hM ξ₁ hξ₁).2 (hM ξ₂ hξ₂).2
    linarith [mul_le_mul_of_nonneg_right hsum (sq_nonneg dt)]
  linarith [abs_add_le (-(θ / 2) * iteratedDeriv 2 f c * dt)
    ((iteratedDeriv 3 f ξ₁ * ((1 - θ) / 2) ^ 3 +
      iteratedDeriv 3 f ξ₂ * ((1 + θ) / 2) ^ 3) * dt ^ 2 / 6)]

/-- General $\theta$-method difference-quotient truncation bound for `deriv` at
`t + ((1 + θ) / 2) * dt` for `θ ∈ [0, 1]`, guarded by `DifferentiableAt` at the evaluation point
(automatic whenever `θ < 1`). -/
theorem abs_diffQuot_sub_deriv_theta_le {f : ℝ → ℝ} {t dt θ M₂ M₃ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hdt : 0 < dt)
    (hf : ContDiffOn ℝ 3 f (Set.Icc t (t + dt)))
    (hd : DifferentiableAt ℝ f (t + ((1 + θ) / 2) * dt))
    (hM : ∀ s ∈ Set.Icc t (t + dt), |iteratedDeriv 2 f s| ≤ M₂ ∧ |iteratedDeriv 3 f s| ≤ M₃) :
    |(f (t + dt) - f t) / dt - deriv f (t + ((1 + θ) / 2) * dt)| ≤
      (θ / 2) * M₂ * dt + (((1 - θ) ^ 3 + (1 + θ) ^ 3) / 48) * M₃ * dt ^ 2 := by
  have hmem : t + ((1 + θ) / 2) * dt ∈ Set.Icc t (t + dt) := by
    constructor <;> nlinarith [hθ.1, hθ.2]
  rw [← hd.derivWithin (uniqueDiffOn_Icc (by linarith) _ hmem)]
  exact abs_diffQuot_sub_derivWithin_theta_le hθ hdt hf hM

/-- Sharpness witness: `f(s) = s ^ 2` achieves exact equality in `abs_thetaWeight_sub_eval_le`
with `M₂ = 2`. -/
theorem thetaWeight_eval_sharp_sq (t₀ dt : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (n : ℕ) :
    |thetaWeight θ ((t₀ + (n : ℝ) * dt) ^ 2) ((t₀ + ((n + 1 : ℕ) : ℝ) * dt) ^ 2) -
        (thetaTime t₀ dt θ n) ^ 2| =
      ((1 - θ ^ 2) / 8) * 2 * dt ^ 2 ∧
      ∀ s : ℝ, |iteratedDeriv 2 (fun x : ℝ ↦ x ^ 2) s| = 2 := by
  refine ⟨?_, fun s ↦ ?_⟩
  · have hident : thetaWeight θ ((t₀ + (n : ℝ) * dt) ^ 2) ((t₀ + ((n + 1 : ℕ) : ℝ) * dt) ^ 2) -
        (thetaTime t₀ dt θ n) ^ 2 = ((1 - θ ^ 2) / 8) * 2 * dt ^ 2 := by
      rw [thetaWeight_def, thetaTime_def, smul_eq_mul, smul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring
    rw [hident, abs_of_nonneg]; have h1 : 0 ≤ 1 - θ ^ 2 := by nlinarith [hθ.1, hθ.2]
    positivity
  · have hd1 : deriv (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ 2 * x := by ext x; simp
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    have hd2 : deriv (fun x : ℝ ↦ 2 * x) s = 2 := by simp
    rw [hd2]; norm_num

/-- Sharpness witness: `f(s) = s ^ 2` achieves exact equality in
`abs_diffQuot_sub_deriv_backwardEuler_le` with `M₂ = 2`. -/
theorem backwardEuler_truncation_sharp_sq (t : ℝ) {dt : ℝ} (hdt : 0 < dt) :
    |((t + dt) ^ 2 - t ^ 2) / dt - deriv (fun x : ℝ ↦ x ^ 2) (t + dt)| =
      (1 / 2) * 2 * dt ∧
      ∀ s : ℝ, |iteratedDeriv 2 (fun x : ℝ ↦ x ^ 2) s| = 2 := by
  refine ⟨?_, (thetaWeight_eval_sharp_sq 0 dt (θ := 0) ⟨by norm_num, by norm_num⟩ 0).2⟩
  have hd : deriv (fun x : ℝ ↦ x ^ 2) (t + dt) = 2 * (t + dt) := by simp
  have heq : ((t + dt) ^ 2 - t ^ 2) / dt - 2 * (t + dt) = -dt := by field_simp [hdt.ne']; ring
  rw [hd, heq, abs_neg, abs_of_pos hdt]; ring

/-- Sharpness witness: `f(s) = s ^ 3` achieves exact equality in
`abs_diffQuot_sub_deriv_crankNicolson_le` with `M₃ = 6`. -/
theorem crankNicolson_truncation_sharp_cube (t : ℝ) {dt : ℝ} (hdt : 0 < dt) :
    |((t + dt) ^ 3 - t ^ 3) / dt - deriv (fun x : ℝ ↦ x ^ 3) (t + dt / 2)| =
      (1 / 24) * 6 * dt ^ 2 ∧
      ∀ s : ℝ, |iteratedDeriv 3 (fun x : ℝ ↦ x ^ 3) s| = 6 := by
  refine ⟨?_, fun s ↦ ?_⟩
  · have hd : deriv (fun x : ℝ ↦ x ^ 3) (t + dt / 2) = 3 * (t + dt / 2) ^ 2 := by simp
    have heq : ((t + dt) ^ 3 - t ^ 3) / dt - 3 * (t + dt / 2) ^ 2 = dt ^ 2 / 4 := by
      field_simp [hdt.ne']; ring
    rw [hd, heq, abs_of_nonneg (by positivity)]; ring
  · have hd1 : deriv (fun x : ℝ ↦ x ^ 3) = fun x : ℝ ↦ 3 * x ^ 2 := by ext x; simp
    have hd2 : deriv (fun x : ℝ ↦ 3 * x ^ 2) = fun x : ℝ ↦ 6 * x := by ext x; simp; ring
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2]
    have hd3 : deriv (fun x : ℝ ↦ 6 * x) s = 6 := by simp
    rw [hd3]; norm_num
end TaylorTruncation

/-! ### Time-Differentiated Orthogonal Projection Commutation -/

section ProjectionCommutation
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Time differentiation commutes with a continuous linear projection `P : H →L[ℝ] H` orthogonal
to a submodule `W`, preserving orthogonality of the derivative residual `c' - P c'`. -/
theorem inner_deriv_sub_proj_eq_zero {W : Submodule ℝ H} {P : H →L[ℝ] H}
    (hP : ∀ x : H, ∀ w ∈ W, ⟪x - P x, w⟫_ℝ = 0)
    {c : ℝ → H} {c' : H} {t : ℝ} (hc : HasDerivAt c c' t) :
    HasDerivAt (fun s ↦ c s - P (c s)) (c' - P c') t ∧ ∀ w ∈ W, ⟪c' - P c', w⟫_ℝ = 0 :=
  ⟨hc.fun_sub (P.hasFDerivAt.comp_hasDerivAt t hc), fun w hw ↦ hP c' w hw⟩

/-- Time-dependent test-function version of orthogonal projection commutation: if `d` takes values
in a closed submodule `W`, then `d' ∈ W` and `c' - P c'` is orthogonal to both `d t` and `d'`. -/
theorem inner_deriv_sub_proj_eq_zero_of_timeDep {W : Submodule ℝ H}
    (hW : IsClosed (W : Set H)) {P : H →L[ℝ] H}
    (hP : ∀ x : H, ∀ w ∈ W, ⟪x - P x, w⟫_ℝ = 0)
    {c d : ℝ → H} {c' d' : H} {t : ℝ}
    (hc : HasDerivAt c c' t) (hd : HasDerivAt d d' t) (hdW : ∀ s, d s ∈ W) :
    d' ∈ W ∧ HasDerivAt (fun s ↦ c s - P (c s)) (c' - P c') t ∧
      ⟪c' - P c', d t⟫_ℝ = 0 ∧ ⟪c' - P c', d'⟫_ℝ = 0 := by
  have hd'_mem : d' ∈ W := by
    refine hW.mem_of_tendsto hd.tendsto_slope ?_
    filter_upwards [self_mem_nhdsWithin] with s _
    rw [slope_def_module]
    exact W.smul_mem _ (W.sub_mem (hdW s) (hdW t))
  exact ⟨hd'_mem, hc.fun_sub (P.hasFDerivAt.comp_hasDerivAt t hc),
    hP c' (d t) (hdW t), hP c' d' hd'_mem⟩

/-- Discrete difference version of orthogonal projection commutation along a sequence `c : ℕ → H`.
-/
theorem inner_sub_proj_diff_eq_zero {W : Submodule ℝ H} {P : H →L[ℝ] H}
    (hP : ∀ x : H, ∀ w ∈ W, ⟪x - P x, w⟫_ℝ = 0)
    (c : ℕ → H) (n : ℕ) {w : H} (hw : w ∈ W) :
    ⟪(c (n + 1) - P (c (n + 1))) - (c n - P (c n)), w⟫_ℝ = 0 := by
  rw [inner_sub_left, hP _ _ hw, hP _ _ hw, sub_self]

/-- Instantiation of `inner_deriv_sub_proj_eq_zero` for the canonical Mathlib orthogonal
projection `W.starProjection` onto a complete submodule `W`. -/
theorem inner_deriv_sub_starProjection_eq_zero (W : Submodule ℝ H) [CompleteSpace W]
    {c : ℝ → H} {c' : H} {t : ℝ} (hc : HasDerivAt c c' t) :
    HasDerivAt (fun s ↦ c s - W.starProjection (c s)) (c' - W.starProjection c') t ∧
      ∀ w ∈ W, ⟪c' - W.starProjection c', w⟫_ℝ = 0 :=
  inner_deriv_sub_proj_eq_zero (fun x w hw ↦ W.starProjection_inner_eq_zero x w hw) hc

/-- Instantiation of `inner_deriv_sub_proj_eq_zero_of_timeDep` for the canonical Mathlib
orthogonal projection `W.starProjection` onto a complete submodule `W`. -/
theorem inner_deriv_sub_starProjection_eq_zero_of_timeDep (W : Submodule ℝ H) [CompleteSpace W]
    {c d : ℝ → H} {c' d' : H} {t : ℝ}
    (hc : HasDerivAt c c' t) (hd : HasDerivAt d d' t) (hdW : ∀ s, d s ∈ W) :
    d' ∈ W ∧
      HasDerivAt (fun s ↦ c s - W.starProjection (c s)) (c' - W.starProjection c') t ∧
      ⟪c' - W.starProjection c', d t⟫_ℝ = 0 ∧ ⟪c' - W.starProjection c', d'⟫_ℝ = 0 :=
  inner_deriv_sub_proj_eq_zero_of_timeDep
    (completeSpace_coe_iff_isComplete.1 inferInstance).isClosed
    (fun x w hw ↦ W.starProjection_inner_eq_zero x w hw) hc hd hdW

/-- Instantiation of `inner_sub_proj_diff_eq_zero` for `W.starProjection`. -/
theorem inner_sub_starProjection_diff_eq_zero (W : Submodule ℝ H) [CompleteSpace W]
    (c : ℕ → H) (n : ℕ) {w : H} (hw : w ∈ W) :
    ⟪(c (n + 1) - W.starProjection (c (n + 1))) -
      (c n - W.starProjection (c n)), w⟫_ℝ = 0 :=
  inner_sub_proj_diff_eq_zero (fun x w hw ↦ W.starProjection_inner_eq_zero x w hw) c n hw

/-- Nontrivial witness of time-differentiated orthogonal projection commutation on
`EuclideanSpace ℝ (Fin 2)` with a nonvanishing derivative residual `c' - W.starProjection c' ≠ 0`.
-/
theorem exists_timeDep_starProjection_commutation_witness :
    ∃ (W : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) (_ : CompleteSpace W)
      (c d : ℝ → EuclideanSpace ℝ (Fin 2)) (c' d' : EuclideanSpace ℝ (Fin 2)),
      HasDerivAt c c' 1 ∧ HasDerivAt d d' 1 ∧ (∀ s, d s ∈ W) ∧
      c' - W.starProjection c' ≠ 0 ∧ d' ∈ W ∧
      ⟪c' - W.starProjection c', d 1⟫_ℝ = 0 ∧ ⟪c' - W.starProjection c', d'⟫_ℝ = 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₀}
  have hcomp : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  let c : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ s • e₀ + (s ^ 2) • e₁
  let d : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ (s ^ 2) • e₀
  let c' : EuclideanSpace ℝ (Fin 2) := (1 : ℝ) • e₀ + (2 : ℝ) • e₁
  let d' : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • e₀
  have hc : HasDerivAt c c' 1 := ((hasDerivAt_id 1).smul_const e₀).add
    (by simpa using (hasDerivAt_pow 2 (1 : ℝ)).smul_const e₁)
  have hd : HasDerivAt d d' 1 := by simpa [d, d'] using (hasDerivAt_pow 2 (1 : ℝ)).smul_const e₀
  have hdW : ∀ s, d s ∈ W := fun s ↦ Submodule.smul_mem W _ (Submodule.subset_span rfl)
  have hcomm := inner_deriv_sub_starProjection_eq_zero_of_timeDep W hc hd hdW
  have hne : c' - W.starProjection c' ≠ 0 := by
    intro hzero
    have hc'_mem : c' ∈ W := by rw [sub_eq_zero.1 hzero]; exact W.starProjection_apply_mem c'
    rcases Submodule.mem_span_singleton.1 hc'_mem with ⟨r, hr⟩
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hr
    simp [c', e₀, e₁] at h1
  exact ⟨W, hcomp, c, d, c', d', hc, hd, hdW, hne, hcomm.1, hcomm.2.2.1, hcomm.2.2.2⟩
end ProjectionCommutation

end NumericalAnalysis
