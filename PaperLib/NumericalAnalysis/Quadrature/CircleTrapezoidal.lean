/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Circle Averages, Periodic Trapezoidal Rules, and Trigonometric Precision

Numerical quadrature infrastructure on the Euclidean plane `ℝ × ℝ` valued in any real Banach
space `E`:

1. **Euclidean Closed Disks and Circle Parametrizations**: `Quadrature.closedDisk`,
   `Quadrature.circlePoint`, and `Quadrature.circleTrapezoidalNode`, with convexity
   (`Quadrature.convex_closedDisk`), compactness (`Quadrature.isCompact_closedDisk`), and
   `Prod`-norm displacement bounds (`Quadrature.norm_circlePoint_sub_le`).
2. **Circle Averages, Weighted Integrals, and Composite Trapezoidal Rules**:
   `Quadrature.circleAvg`, `Quadrature.circleWeightedIntegral`,
   `Quadrature.circleTrapezoidalQuad`, `Quadrature.circleWeightedQuad`,
   `Quadrature.circleTrapezoidalAvg`, `Quadrature.twoCirclePointApprox`, and
   `Quadrature.twoCircleTrapezoidalApprox`, with definitional equations, zero-radius and constant
   `@[simp]` lemmas, and linearity.
3. **Exact Trigonometric Quadrature Precision via Roots of Unity**: exactness of the
   $n$-point periodic trapezoidal rule on all trigonometric monomials $\cos^a \theta \sin^b \theta$
   with $a + b < n$ (`Quadrature.integral_cos_pow_mul_sin_pow_eq_trapezoidal`) and all
   `Quadrature.IsTrigPolyDeg` polynomials (`Quadrature.integral_trigPoly_eq_trapezoidal`),
   together with closed-form moments over $[0, 2\pi]$ (`Quadrature.integral_cos_sq_two_pi`,
   `Quadrature.integral_sin_sq_two_pi`, `Quadrature.integral_cos_pow_four_two_pi`, and vanishing
   odd/cubic moments).

See `PaperLib.NumericalAnalysis.Quadrature.CircleTrapezoidalBounds` for local planar $C^3$ and
$C^4$ Taylor remainder estimates, weighted trapezoidal error bounds, two-circle recovery error
bounds, and exactness/degree-barrier witnesses.

## Main declarations

- Geometry: `Quadrature.closedDisk`, `Quadrature.circlePoint`,
  `Quadrature.circleTrapezoidalNode`, `Quadrature.convex_closedDisk`,
  `Quadrature.isClosed_closedDisk`, `Quadrature.isCompact_closedDisk`,
  `Quadrature.norm_circlePoint_sub_le`.
- Quadrature rules: `Quadrature.circleAvg`, `Quadrature.circleWeightedIntegral`,
  `Quadrature.circleTrapezoidalQuad`, `Quadrature.circleWeightedQuad`,
  `Quadrature.circleTrapezoidalAvg`, `Quadrature.twoCirclePointApprox`,
  `Quadrature.twoCircleTrapezoidalApprox`.
- Trigonometric precision: `Quadrature.IsTrigPolyDeg`,
  `Quadrature.integral_cos_pow_mul_sin_pow_eq_trapezoidal`,
  `Quadrature.integral_trigPoly_eq_trapezoidal`, `Quadrature.integral_cos_two_pi`,
  `Quadrature.integral_sin_two_pi`, `Quadrature.integral_cos_sq_two_pi`,
  `Quadrature.integral_sin_sq_two_pi`, `Quadrature.integral_cos_mul_sin_two_pi`,
  `Quadrature.integral_cos_cube_two_pi`, `Quadrature.integral_sin_cube_two_pi`,
  `Quadrature.integral_cos_sq_mul_sin_two_pi`, `Quadrature.integral_cos_mul_sin_sq_two_pi`,
  `Quadrature.integral_cos_pow_four_two_pi`.

## References

* Amelie Porfetye, Zhuyan Tang, Shaoshuai Chu, Christiane Helzel, Maria Lukacova-Medvidova, *New
  Fully Discrete Active Flux Methods with Truly Multi-Dimensional Evolution Operators and WENO
  Reconstruction*, arXiv:2512.16359 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Set
open scoped Real

namespace Quadrature

/-! ### 1. Euclidean Closed Disks and Circle Parametrizations -/

section Geometry

/-- Closed Euclidean disk $\overline{B_R(p_0)} \subseteq \mathbb{R}^2$ centered at `p₀` with
radius `R` (defined via the Euclidean inequality $(q_1 - p_{0,1})^2 + (q_2 - p_{0,2})^2 \le R^2$
rather than the product $L^\infty$ metric). -/
def closedDisk (p₀ : ℝ × ℝ) (R : ℝ) : Set (ℝ × ℝ) :=
  {q | (q.1 - p₀.1) ^ 2 + (q.2 - p₀.2) ^ 2 ≤ R ^ 2}

/-- Parametrization of the circle of signed radius `r` around `p₀ : ℝ × ℝ`:
$\mathbf{Q}_r(\theta) = (p_{0,1} + r\cos\theta, p_{0,2} + r\sin\theta)$. -/
def circlePoint (p₀ : ℝ × ℝ) (r θ : ℝ) : ℝ × ℝ :=
  (p₀.1 + r * Real.cos θ, p₀.2 + r * Real.sin θ)

/-- Equidistant angular node $\theta_k = \frac{2\pi k}{n}$ for $n$-point periodic trapezoidal
quadrature on $[0, 2\pi]$. -/
def circleTrapezoidalNode (n : ℕ) (k : Fin n) : ℝ :=
  2 * Real.pi * (k : ℝ) / (n : ℝ)

theorem closedDisk_def (p₀ : ℝ × ℝ) (R : ℝ) :
    closedDisk p₀ R = {q | (q.1 - p₀.1) ^ 2 + (q.2 - p₀.2) ^ 2 ≤ R ^ 2} := rfl

theorem circlePoint_def (p₀ : ℝ × ℝ) (r θ : ℝ) :
    circlePoint p₀ r θ = (p₀.1 + r * Real.cos θ, p₀.2 + r * Real.sin θ) := rfl

theorem circleTrapezoidalNode_def (n : ℕ) (k : Fin n) :
    circleTrapezoidalNode n k = 2 * Real.pi * (k : ℝ) / (n : ℝ) := rfl

@[simp, grind =]
theorem mem_closedDisk_iff {p₀ q : ℝ × ℝ} {R : ℝ} :
    q ∈ closedDisk p₀ R ↔ (q.1 - p₀.1) ^ 2 + (q.2 - p₀.2) ^ 2 ≤ R ^ 2 := Iff.rfl

/-- Every closed disk contains its center. -/
theorem center_mem_closedDisk (p₀ : ℝ × ℝ) (R : ℝ) : p₀ ∈ closedDisk p₀ R := by
  simp only [mem_closedDisk_iff, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero]
  exact sq_nonneg R

/-- Monotonicity of Euclidean closed disks with respect to the nonnegative radius. -/
theorem closedDisk_mono {p₀ : ℝ × ℝ} {r R : ℝ} (hr : |r| ≤ R) :
    closedDisk p₀ r ⊆ closedDisk p₀ R := by
  intro q hq
  rw [mem_closedDisk_iff] at hq ⊢
  have hsq : r ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs r]
    exact sq_le_sq' (by linarith [abs_nonneg r]) hr
  exact hq.trans hsq

@[simp, grind =]
theorem circlePoint_zero (p₀ : ℝ × ℝ) (θ : ℝ) : circlePoint p₀ 0 θ = p₀ := by
  simp [circlePoint_def]

@[simp]
theorem circlePoint_add_two_pi (p₀ : ℝ × ℝ) (r θ : ℝ) :
    circlePoint p₀ r (θ + 2 * Real.pi) = circlePoint p₀ r θ := by
  simp [circlePoint_def, Real.cos_add_two_pi, Real.sin_add_two_pi]

@[fun_prop]
theorem continuous_circlePoint (p₀ : ℝ × ℝ) (r : ℝ) : Continuous (circlePoint p₀ r) := by
  unfold circlePoint
  fun_prop

theorem circlePoint_mem_closedDisk {p₀ : ℝ × ℝ} {r R : ℝ} (hr : |r| ≤ R) (θ : ℝ) :
    circlePoint p₀ r θ ∈ closedDisk p₀ R := by
  rw [mem_closedDisk_iff, circlePoint_def]
  have hid : (p₀.1 + r * Real.cos θ - p₀.1) ^ 2 + (p₀.2 + r * Real.sin θ - p₀.2) ^ 2 =
      r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
  rw [hid, Real.cos_sq_add_sin_sq, mul_one, ← sq_abs r]
  exact sq_le_sq' (by linarith [abs_nonneg r]) hr

/-- Every point on `circlePoint p₀ r` lies within product norm `|r|` of `p₀`. -/
theorem norm_circlePoint_sub_le (p₀ : ℝ × ℝ) (r θ : ℝ) :
    ‖circlePoint p₀ r θ - p₀‖ ≤ |r| := by
  rw [circlePoint_def, Prod.norm_def]
  simp only [Prod.fst_sub, Prod.snd_sub, add_sub_cancel_left, Real.norm_eq_abs, abs_mul]
  exact max_le (mul_le_of_le_one_right (abs_nonneg r) (Real.abs_cos_le_one θ))
    (mul_le_of_le_one_right (abs_nonneg r) (Real.abs_sin_le_one θ))

/-- A Euclidean closed disk is convex in `ℝ × ℝ`. -/
theorem convex_closedDisk (p₀ : ℝ × ℝ) (R : ℝ) : Convex ℝ (closedDisk p₀ R) := by
  intro p hp q hq a b ha hb hab
  rw [mem_closedDisk_iff] at hp hq ⊢
  set u₁ : ℝ := p.1 - p₀.1
  set v₁ : ℝ := p.2 - p₀.2
  set u₂ : ℝ := q.1 - p₀.1
  set v₂ : ℝ := q.2 - p₀.2
  have h1 : (a • p + b • q).1 - p₀.1 = a * u₁ + b * u₂ := by
    calc (a • p + b • q).1 - p₀.1
        = a * p.1 + b * q.1 - (a + b) * p₀.1 := by rw [hab, one_mul]; rfl
      _ = a * u₁ + b * u₂ := by dsimp [u₁, u₂]; ring
  have h2 : (a • p + b • q).2 - p₀.2 = a * v₁ + b * v₂ := by
    calc (a • p + b • q).2 - p₀.2
        = a * p.2 + b * q.2 - (a + b) * p₀.2 := by rw [hab, one_mul]; rfl
      _ = a * v₁ + b * v₂ := by dsimp [v₁, v₂]; ring
  have hid : (a * u₁ + b * u₂) ^ 2 + (a * v₁ + b * v₂) ^ 2 =
      a * (u₁ ^ 2 + v₁ ^ 2) + b * (u₂ ^ 2 + v₂ ^ 2) -
        a * b * ((u₁ - u₂) ^ 2 + (v₁ - v₂) ^ 2) +
      (a + b - 1) * (a * (u₁ ^ 2 + v₁ ^ 2) + b * (u₂ ^ 2 + v₂ ^ 2)) := by ring
  rw [h1, h2, hid, hab, sub_self, zero_mul, add_zero]
  nlinarith [mul_nonneg ha hb, sq_nonneg (u₁ - u₂), sq_nonneg (v₁ - v₂)]

/-- A Euclidean closed disk is closed in `ℝ × ℝ`. -/
theorem isClosed_closedDisk (p₀ : ℝ × ℝ) (R : ℝ) : IsClosed (closedDisk p₀ R) := by
  have hc : Continuous fun q : ℝ × ℝ ↦ (q.1 - p₀.1) ^ 2 + (q.2 - p₀.2) ^ 2 := by fun_prop
  exact isClosed_Iic.preimage hc

/-- A Euclidean closed disk is compact in `ℝ × ℝ`. -/
theorem isCompact_closedDisk (p₀ : ℝ × ℝ) (R : ℝ) : IsCompact (closedDisk p₀ R) := by
  have hsub : closedDisk p₀ R ⊆ Metric.closedBall p₀ |R| := by
    intro q hq
    rw [mem_closedDisk_iff] at hq
    rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have hq1 : (q.1 - p₀.1) ^ 2 ≤ |R| ^ 2 := by
      rw [sq_abs]
      linarith [sq_nonneg (q.2 - p₀.2)]
    have hq2 : (q.2 - p₀.2) ^ 2 ≤ |R| ^ 2 := by
      rw [sq_abs]
      linarith [sq_nonneg (q.1 - p₀.1)]
    exact max_le (abs_le.mpr (abs_le_of_sq_le_sq' hq1 (abs_nonneg R)))
      (abs_le.mpr (abs_le_of_sq_le_sq' hq2 (abs_nonneg R)))
  exact (isCompact_closedBall p₀ |R|).of_isClosed_subset (isClosed_closedDisk p₀ R) hsub

end Geometry

/-! ### 2. Circle Averages, Periodic Trapezoidal Rules, and Two-Circle Approximations -/

section QuadratureDefs

variable {E : Type*}

/-- Uniform angular circle average
$\frac{1}{2\pi}\int_0^{2\pi} f(\mathbf{Q}_r(\theta))\,\mathrm{d}\theta$
of a map `f : ℝ × ℝ → E` around center `p₀` at radius `r`. -/
def circleAvg [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) (p₀ : ℝ × ℝ) (r : ℝ) : E :=
  (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi), f (circlePoint p₀ r θ)

/-- Weight-modulated angular integral
$\int_0^{2\pi} w(\theta) \cdot f(\mathbf{Q}_r(\theta))\,\mathrm{d}\theta$
of a map `f : ℝ × ℝ → E` with scalar weight `w : ℝ → ℝ`. -/
def circleWeightedIntegral [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : ℝ → ℝ) (f : ℝ × ℝ → E) (p₀ : ℝ × ℝ) (r : ℝ) : E :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), w θ • f (circlePoint p₀ r θ)

/-- $n$-point periodic trapezoidal quadrature approximation
$T_n(f; p_0, r) = \frac{2\pi}{n}\sum_{k=0}^{n-1} f(\mathbf{Q}_r(\frac{2\pi k}{n}))$ to the
unnormalized angular integral over $[0, 2\pi]$. -/
def circleTrapezoidalQuad [AddCommMonoid E] [Module ℝ E]
    (n : ℕ) (f : ℝ × ℝ → E) (p₀ : ℝ × ℝ) (r : ℝ) : E :=
  ((2 * Real.pi) / (n : ℝ)) • ∑ k : Fin n, f (circlePoint p₀ r (circleTrapezoidalNode n k))

/-- Weight-modulated $n$-point periodic trapezoidal quadrature rule
$\frac{2\pi}{n}\sum_{k=0}^{n-1} w(\theta_k)\,f(\mathbf{Q}_r(\theta_k))$. -/
def circleWeightedQuad [AddCommMonoid E] [Module ℝ E]
    (n : ℕ) (w : ℝ → ℝ) (f : ℝ × ℝ → E) (p₀ : ℝ × ℝ) (r : ℝ) : E :=
  ((2 * Real.pi) / (n : ℝ)) •
    ∑ k : Fin n, w (circleTrapezoidalNode n k) • f (circlePoint p₀ r (circleTrapezoidalNode n k))

/-- $n$-point periodic trapezoidal average
$\frac{1}{n}\sum_{k=0}^{n-1} f(\mathbf{Q}_r(\frac{2\pi k}{n}))$ approximating `circleAvg`. -/
def circleTrapezoidalAvg [AddCommMonoid E] [Module ℝ E]
    (n : ℕ) (f : ℝ × ℝ → E) (p₀ : ℝ × ℝ) (r : ℝ) : E :=
  (n : ℝ)⁻¹ • ∑ k : Fin n, f (circlePoint p₀ r (circleTrapezoidalNode n k))

/-- Two-circle Richardson-extrapolated point-value approximation
$\frac{1}{3}\bigl(4\,\mathrm{circleAvg}(f, p_0, R/2) - \mathrm{circleAvg}(f, p_0, R)\bigr)$,
eliminating the quadratic Laplacian error term. -/
def twoCirclePointApprox [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) (p₀ : ℝ × ℝ) (R : ℝ) : E :=
  (1 / 3 : ℝ) • ((4 : ℝ) • circleAvg f p₀ (R / 2) - circleAvg f p₀ R)

/-- Fully discrete $n$-point trapezoidal two-circle point-value approximation
$\frac{1}{3}\bigl(4\,\mathrm{circleTrapezoidalAvg}(n, f, p_0, R/2) -
\mathrm{circleTrapezoidalAvg}(n, f, p_0, R)\bigr)$. -/
def twoCircleTrapezoidalApprox [AddCommGroup E] [Module ℝ E]
    (n : ℕ) (f : ℝ × ℝ → E) (p₀ : ℝ × ℝ) (R : ℝ) : E :=
  (1 / 3 : ℝ) •
    ((4 : ℝ) • circleTrapezoidalAvg n f p₀ (R / 2) - circleTrapezoidalAvg n f p₀ R)

theorem circleAvg_def [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) (p₀ : ℝ × ℝ) (r : ℝ) :
    circleAvg f p₀ r = (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi), f (circlePoint p₀ r θ) :=
  rfl

theorem circleWeightedIntegral_def [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : ℝ → ℝ) (f : ℝ × ℝ → E) (p₀ : ℝ × ℝ) (r : ℝ) :
    circleWeightedIntegral w f p₀ r =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), w θ • f (circlePoint p₀ r θ) :=
  rfl

theorem circleTrapezoidalQuad_def [AddCommMonoid E] [Module ℝ E]
    (n : ℕ) (f : ℝ × ℝ → E) (p₀ : ℝ × ℝ) (r : ℝ) :
    circleTrapezoidalQuad n f p₀ r =
      ((2 * Real.pi) / (n : ℝ)) • ∑ k : Fin n, f (circlePoint p₀ r (circleTrapezoidalNode n k)) :=
  rfl

theorem circleWeightedQuad_def [AddCommMonoid E] [Module ℝ E]
    (n : ℕ) (w : ℝ → ℝ) (f : ℝ × ℝ → E) (p₀ : ℝ × ℝ) (r : ℝ) :
    circleWeightedQuad n w f p₀ r =
      ((2 * Real.pi) / (n : ℝ)) •
        ∑ k : Fin n, w (circleTrapezoidalNode n k) •
          f (circlePoint p₀ r (circleTrapezoidalNode n k)) :=
  rfl

theorem circleTrapezoidalAvg_def [AddCommMonoid E] [Module ℝ E]
    (n : ℕ) (f : ℝ × ℝ → E) (p₀ : ℝ × ℝ) (r : ℝ) :
    circleTrapezoidalAvg n f p₀ r =
      (n : ℝ)⁻¹ • ∑ k : Fin n, f (circlePoint p₀ r (circleTrapezoidalNode n k)) :=
  rfl

theorem twoCirclePointApprox_def [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) (p₀ : ℝ × ℝ) (R : ℝ) :
    twoCirclePointApprox f p₀ R =
      (1 / 3 : ℝ) • ((4 : ℝ) • circleAvg f p₀ (R / 2) - circleAvg f p₀ R) :=
  rfl

theorem twoCircleTrapezoidalApprox_def [AddCommGroup E] [Module ℝ E]
    (n : ℕ) (f : ℝ × ℝ → E) (p₀ : ℝ × ℝ) (R : ℝ) :
    twoCircleTrapezoidalApprox n f p₀ R =
      (1 / 3 : ℝ) •
        ((4 : ℝ) • circleTrapezoidalAvg n f p₀ (R / 2) - circleTrapezoidalAvg n f p₀ R) :=
  rfl

@[simp]
theorem circleTrapezoidalQuad_zero_count [AddCommMonoid E] [Module ℝ E]
    (f : ℝ × ℝ → E) (p₀ : ℝ × ℝ) (r : ℝ) :
    circleTrapezoidalQuad 0 f p₀ r = 0 := by
  simp [circleTrapezoidalQuad_def]

@[simp]
theorem circleWeightedQuad_zero_count [AddCommMonoid E] [Module ℝ E]
    (w : ℝ → ℝ) (f : ℝ × ℝ → E) (p₀ : ℝ × ℝ) (r : ℝ) :
    circleWeightedQuad 0 w f p₀ r = 0 := by
  simp [circleWeightedQuad_def]

@[simp]
theorem circleTrapezoidalAvg_zero_count [AddCommMonoid E] [Module ℝ E]
    (f : ℝ × ℝ → E) (p₀ : ℝ × ℝ) (r : ℝ) :
    circleTrapezoidalAvg 0 f p₀ r = 0 := by
  simp [circleTrapezoidalAvg_def]

@[simp]
theorem circleWeightedIntegral_one [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) (p₀ : ℝ × ℝ) (r : ℝ) :
    circleWeightedIntegral (fun _ ↦ 1) f p₀ r = (2 * Real.pi) • circleAvg f p₀ r := by
  rw [circleWeightedIntegral_def, circleAvg_def, smul_smul,
    mul_inv_cancel₀ Real.two_pi_pos.ne', one_smul]
  simp only [one_smul]

@[simp]
theorem circleWeightedQuad_one [AddCommMonoid E] [Module ℝ E]
    (n : ℕ) (f : ℝ × ℝ → E) (p₀ : ℝ × ℝ) (r : ℝ) :
    circleWeightedQuad n (fun _ ↦ 1) f p₀ r = circleTrapezoidalQuad n f p₀ r := by
  simp [circleWeightedQuad_def, circleTrapezoidalQuad_def]

theorem circleTrapezoidalQuad_eq_two_pi_smul_avg [AddCommMonoid E] [Module ℝ E]
    (n : ℕ) (f : ℝ × ℝ → E) (p₀ : ℝ × ℝ) (r : ℝ) :
    circleTrapezoidalQuad n f p₀ r = (2 * Real.pi) • circleTrapezoidalAvg n f p₀ r := by
  rw [circleTrapezoidalQuad_def, circleTrapezoidalAvg_def, smul_smul, div_eq_mul_inv]

@[simp]
theorem circleAvg_const [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (c : E) (p₀ : ℝ × ℝ) (r : ℝ) :
    circleAvg (fun _ ↦ c) p₀ r = c := by
  rw [circleAvg_def, intervalIntegral.integral_const, sub_zero, smul_smul,
    inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]

@[simp]
theorem circleAvg_zero_radius [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ × ℝ → E) (p₀ : ℝ × ℝ) :
    circleAvg f p₀ 0 = f p₀ := by
  simp only [circleAvg_def, circlePoint_zero, intervalIntegral.integral_const, sub_zero, smul_smul,
    inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]

@[simp]
theorem circleWeightedIntegral_zero_weight [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) (p₀ : ℝ × ℝ) (r : ℝ) :
    circleWeightedIntegral (fun _ ↦ 0) f p₀ r = 0 := by
  simp [circleWeightedIntegral_def]

@[simp]
theorem circleWeightedQuad_zero_weight [AddCommMonoid E] [Module ℝ E]
    (n : ℕ) (f : ℝ × ℝ → E) (p₀ : ℝ × ℝ) (r : ℝ) :
    circleWeightedQuad n (fun _ ↦ 0) f p₀ r = 0 := by
  simp [circleWeightedQuad_def]

@[simp]
theorem circleTrapezoidalAvg_const [AddCommMonoid E] [Module ℝ E]
    {n : ℕ} (hn : 0 < n) (c : E) (p₀ : ℝ × ℝ) (r : ℝ) :
    circleTrapezoidalAvg n (fun _ ↦ c) p₀ r = c := by
  rw [circleTrapezoidalAvg_def, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_smul]

@[simp]
theorem circleTrapezoidalQuad_const [AddCommMonoid E] [Module ℝ E]
    {n : ℕ} (hn : 0 < n) (c : E) (p₀ : ℝ × ℝ) (r : ℝ) :
    circleTrapezoidalQuad n (fun _ ↦ c) p₀ r = (2 * Real.pi) • c := by
  rw [circleTrapezoidalQuad_eq_two_pi_smul_avg, circleTrapezoidalAvg_const hn]

@[simp]
theorem circleTrapezoidalAvg_zero_radius [AddCommMonoid E] [Module ℝ E]
    {n : ℕ} (hn : 0 < n) (f : ℝ × ℝ → E) (p₀ : ℝ × ℝ) :
    circleTrapezoidalAvg n f p₀ 0 = f p₀ := by
  rw [circleTrapezoidalAvg_def]
  simp only [circlePoint_zero]
  rw [Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_smul]

@[simp]
theorem circleTrapezoidalQuad_zero_radius [AddCommMonoid E] [Module ℝ E]
    {n : ℕ} (hn : 0 < n) (f : ℝ × ℝ → E) (p₀ : ℝ × ℝ) :
    circleTrapezoidalQuad n f p₀ 0 = (2 * Real.pi) • f p₀ := by
  rw [circleTrapezoidalQuad_eq_two_pi_smul_avg, circleTrapezoidalAvg_zero_radius hn]

@[simp]
theorem twoCirclePointApprox_const [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (c : E) (p₀ : ℝ × ℝ) (R : ℝ) :
    twoCirclePointApprox (fun _ ↦ c) p₀ R = c := by
  rw [twoCirclePointApprox_def, circleAvg_const, circleAvg_const]
  module

@[simp]
theorem twoCirclePointApprox_zero_radius [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ × ℝ → E) (p₀ : ℝ × ℝ) :
    twoCirclePointApprox f p₀ 0 = f p₀ := by
  rw [twoCirclePointApprox_def, zero_div, circleAvg_zero_radius]
  module

@[simp]
theorem twoCircleTrapezoidalApprox_const [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (hn : 0 < n) (c : E) (p₀ : ℝ × ℝ) (R : ℝ) :
    twoCircleTrapezoidalApprox n (fun _ ↦ c) p₀ R = c := by
  rw [twoCircleTrapezoidalApprox_def, circleTrapezoidalAvg_const hn, circleTrapezoidalAvg_const hn]
  module

@[simp]
theorem twoCircleTrapezoidalApprox_zero_radius [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (hn : 0 < n) (f : ℝ × ℝ → E) (p₀ : ℝ × ℝ) :
    twoCircleTrapezoidalApprox n f p₀ 0 = f p₀ := by
  rw [twoCircleTrapezoidalApprox_def, zero_div, circleTrapezoidalAvg_zero_radius hn]
  module

theorem circleWeightedIntegral_add [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ℝ → ℝ} {f g : ℝ × ℝ → E} {p₀ : ℝ × ℝ} {r : ℝ}
    (hf : IntervalIntegrable (fun θ ↦ w θ • f (circlePoint p₀ r θ)) volume 0 (2 * Real.pi))
    (hg : IntervalIntegrable (fun θ ↦ w θ • g (circlePoint p₀ r θ)) volume 0 (2 * Real.pi)) :
    circleWeightedIntegral w (fun q ↦ f q + g q) p₀ r =
      circleWeightedIntegral w f p₀ r + circleWeightedIntegral w g p₀ r := by
  simp only [circleWeightedIntegral_def, smul_add]
  exact intervalIntegral.integral_add hf hg

theorem circleWeightedIntegral_sub [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ℝ → ℝ} {f g : ℝ × ℝ → E} {p₀ : ℝ × ℝ} {r : ℝ}
    (hf : IntervalIntegrable (fun θ ↦ w θ • f (circlePoint p₀ r θ)) volume 0 (2 * Real.pi))
    (hg : IntervalIntegrable (fun θ ↦ w θ • g (circlePoint p₀ r θ)) volume 0 (2 * Real.pi)) :
    circleWeightedIntegral w (fun q ↦ f q - g q) p₀ r =
      circleWeightedIntegral w f p₀ r - circleWeightedIntegral w g p₀ r := by
  simp only [circleWeightedIntegral_def, smul_sub]
  exact intervalIntegral.integral_sub hf hg

theorem circleWeightedIntegral_smul [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : ℝ → ℝ) (c : ℝ) (f : ℝ × ℝ → E) (p₀ : ℝ × ℝ) (r : ℝ) :
    circleWeightedIntegral w (fun q ↦ c • f q) p₀ r =
      c • circleWeightedIntegral w f p₀ r := by
  simp only [circleWeightedIntegral_def, smul_comm (w _) c, intervalIntegral.integral_smul]

theorem circleWeightedQuad_add [AddCommMonoid E] [Module ℝ E]
    (n : ℕ) (w : ℝ → ℝ) (f g : ℝ × ℝ → E) (p₀ : ℝ × ℝ) (r : ℝ) :
    circleWeightedQuad n w (fun q ↦ f q + g q) p₀ r =
      circleWeightedQuad n w f p₀ r + circleWeightedQuad n w g p₀ r := by
  simp only [circleWeightedQuad_def, smul_add, Finset.sum_add_distrib]

theorem circleWeightedQuad_sub [AddCommGroup E] [Module ℝ E]
    (n : ℕ) (w : ℝ → ℝ) (f g : ℝ × ℝ → E) (p₀ : ℝ × ℝ) (r : ℝ) :
    circleWeightedQuad n w (fun q ↦ f q - g q) p₀ r =
      circleWeightedQuad n w f p₀ r - circleWeightedQuad n w g p₀ r := by
  simp only [circleWeightedQuad_def, smul_sub, Finset.sum_sub_distrib]

theorem circleWeightedQuad_smul [AddCommMonoid E] [Module ℝ E]
    (n : ℕ) (w : ℝ → ℝ) (c : ℝ) (f : ℝ × ℝ → E) (p₀ : ℝ × ℝ) (r : ℝ) :
    circleWeightedQuad n w (fun q ↦ c • f q) p₀ r =
      c • circleWeightedQuad n w f p₀ r := by
  simp only [circleWeightedQuad_def, smul_comm (w _) c, ← Finset.smul_sum, smul_comm _ c]

end QuadratureDefs

/-! ### 3. Exact Trigonometric Quadrature Precision via Complex Roots of Unity -/

section TrigExactness

private lemma exp_I_int_mul_two_pi (m : ℤ) :
    Complex.exp (Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
  rw [Complex.exp_eq_one_iff]
  exact ⟨m, by push_cast; ring⟩

private lemma integral_exp_I_int_eq_trapezoidal {n : ℕ} (hn : 0 < n) {m : ℤ}
    (hm : |m| < (n : ℤ)) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) =
      (((2 * Real.pi) / (n : ℝ) : ℝ) : ℂ) *
        ∑ k : Fin n, Complex.exp (Complex.I * (m : ℂ) * (circleTrapezoidalNode n k : ℂ)) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  by_cases hm0 : m = 0
  · subst hm0
    have hL : (∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (0 : ℤ) * (θ : ℂ))) =
        (2 * Real.pi : ℂ) := by
      simp [intervalIntegral.integral_const, Complex.real_smul]
    have hR : (((2 * Real.pi) / (n : ℝ) : ℝ) : ℂ) *
        ∑ k : Fin n, Complex.exp (Complex.I * (0 : ℤ) * (circleTrapezoidalNode n k : ℂ)) =
        (2 * Real.pi : ℂ) := by
      simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, mul_one]
      push_cast
      field_simp [hn0]
    exact hL.trans hR.symm
  · have hIm : Complex.I * (m : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm0)
    have hL : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) = 0 := by
      have hi := integral_exp_mul_complex (a := (0 : ℝ)) (b := 2 * Real.pi) hIm
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hi
      rw [hi, exp_I_int_mul_two_pi m, sub_self, zero_div]
    set ζ : ℂ := Complex.exp (Complex.I * (m : ℂ) * ((2 * Real.pi / (n : ℝ) : ℝ) : ℂ))
    have hζn : ζ ^ n = 1 := by
      rw [← Complex.exp_natCast_mul]
      have harg : (n : ℂ) * (Complex.I * (m : ℂ) * ((2 * Real.pi / (n : ℝ) : ℝ) : ℂ)) =
          Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) := by
        push_cast; field_simp [hn0]
      rw [harg]
      exact exp_I_int_mul_two_pi m
    have hζ1 : ζ ≠ 1 := by
      intro hEq
      rw [Complex.exp_eq_one_iff] at hEq
      obtain ⟨l, hl⟩ := hEq
      have hrat : (m : ℂ) / (n : ℂ) = (l : ℂ) := by
        have hpiI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        apply mul_right_cancel₀ hpiI
        push_cast at hl
        calc ((m : ℂ) / (n : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I)
            = Complex.I * (m : ℂ) * (2 * (Real.pi : ℂ) / (n : ℂ)) := by ring
          _ = (l : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hl
      have hZ : (m : ℂ) = ((l * (n : ℤ) : ℤ) : ℂ) := by
        push_cast
        field_simp [hn0] at hrat
        linear_combination hrat
      have hmZ : m = l * (n : ℤ) := Int.cast_injective hZ
      have hl0 : l ≠ 0 := fun h0 ↦ hm0 (by simp [hmZ, h0])
      have hbd : (n : ℤ) ≤ |m| := by
        rw [hmZ, abs_mul, abs_of_nonneg (Int.natCast_nonneg n)]
        exact le_mul_of_one_le_left (Int.natCast_nonneg n) (Int.one_le_abs hl0)
      omega
    have hpow : ∀ k : ℕ,
        Complex.exp (Complex.I * (m : ℂ) * ((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ)) =
          ζ ^ k := fun k ↦ by
      rw [← Complex.exp_natCast_mul]
      congr 1; push_cast; ring
    have hsum : (∑ k : Fin n,
        Complex.exp (Complex.I * (m : ℂ) * (circleTrapezoidalNode n k : ℂ))) = 0 := by
      simp_rw [circleTrapezoidalNode_def, hpow]
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ζ ^ k) n, geom_sum_eq hζ1 n, hζn, sub_self,
        zero_div]
    rw [hL, hsum, mul_zero]

private lemma cos_pow_mul_sin_pow_eq_exp_sum :
    ∀ d a b : ℕ, a + b ≤ d →
      ∃ c : ℤ → ℂ, ∀ θ : ℝ,
        (Real.cos θ : ℂ) ^ a * (Real.sin θ : ℂ) ^ b =
          ∑ m ∈ Finset.Icc (-(d : ℤ)) d, c m * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))
  | 0, a, b, hab => by
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    exact ⟨fun _ ↦ 1, fun θ ↦ by simp⟩
  | d + 1, a, b, hab => by
    have step_mul :
        ∀ (w : ℝ → ℂ) (α β : ℂ),
          (∃ c : ℤ → ℂ, ∀ θ : ℝ, w θ =
            ∑ m ∈ Finset.Icc (-(d : ℤ)) d, c m * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) →
          ∃ c' : ℤ → ℂ, ∀ θ : ℝ,
            w θ * (α * Complex.exp (Complex.I * (θ : ℂ)) +
              β * Complex.exp (-Complex.I * (θ : ℂ))) =
              ∑ m ∈ Finset.Icc (-((d + 1 : ℕ) : ℤ)) ((d + 1 : ℕ) : ℤ),
                c' m * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
      rintro w α β ⟨c, hw⟩
      refine ⟨fun m ↦
        (if -(d : ℤ) ≤ m - 1 ∧ m - 1 ≤ d then α * c (m - 1) else 0) +
        (if -(d : ℤ) ≤ m + 1 ∧ m + 1 ≤ d then β * c (m + 1) else 0), fun θ ↦ ?_⟩
      let E : ℤ → ℂ := fun m ↦ Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))
      have hE_add : ∀ m : ℤ, E m * Complex.exp (Complex.I * (θ : ℂ)) = E (m + 1) := fun m ↦ by
        simp only [E, ← Complex.exp_add]; congr 1; push_cast; ring
      have hE_sub : ∀ m : ℤ, E m * Complex.exp (-Complex.I * (θ : ℂ)) = E (m - 1) := fun m ↦ by
        simp only [E, ← Complex.exp_add]; congr 1; push_cast; ring
      have hp1 :
          (∑ m ∈ Finset.Icc (-(d : ℤ)) d, α * c m * E (m + 1)) =
            ∑ m ∈ Finset.Icc (-((d + 1 : ℕ) : ℤ)) ((d + 1 : ℕ) : ℤ),
              (if -(d : ℤ) ≤ m - 1 ∧ m - 1 ≤ d then α * c (m - 1) else 0) * E m := by
        simp_rw [ite_mul, zero_mul, ← Finset.sum_filter]
        refine Finset.sum_bij (fun m _ ↦ m + 1)
          (fun m hm ↦ by simp only [Finset.mem_Icc, Finset.mem_filter] at hm ⊢; omega)
          (fun m₁ _ m₂ _ h ↦ by omega)
          (fun m hm ↦ ⟨m - 1, Finset.mem_Icc.mpr
            (by simp only [Finset.mem_Icc, Finset.mem_filter] at hm; exact hm.2), by ring⟩)
          (fun m _ ↦ by simp)
      have hm1 :
          (∑ m ∈ Finset.Icc (-(d : ℤ)) d, β * c m * E (m - 1)) =
            ∑ m ∈ Finset.Icc (-((d + 1 : ℕ) : ℤ)) ((d + 1 : ℕ) : ℤ),
              (if -(d : ℤ) ≤ m + 1 ∧ m + 1 ≤ d then β * c (m + 1) else 0) * E m := by
        simp_rw [ite_mul, zero_mul, ← Finset.sum_filter]
        refine Finset.sum_bij (fun m _ ↦ m - 1)
          (fun m hm ↦ by simp only [Finset.mem_Icc, Finset.mem_filter] at hm ⊢; omega)
          (fun m₁ _ m₂ _ h ↦ by omega)
          (fun m hm ↦ ⟨m + 1, Finset.mem_Icc.mpr
            (by simp only [Finset.mem_Icc, Finset.mem_filter] at hm; exact hm.2), by ring⟩)
          (fun m _ ↦ by simp)
      calc w θ * (α * Complex.exp (Complex.I * (θ : ℂ)) +
              β * Complex.exp (-Complex.I * (θ : ℂ)))
          = (∑ m ∈ Finset.Icc (-(d : ℤ)) d, c m * E m) *
              (α * Complex.exp (Complex.I * (θ : ℂ)) +
                β * Complex.exp (-Complex.I * (θ : ℂ))) := by rw [hw θ]
        _ = (∑ m ∈ Finset.Icc (-(d : ℤ)) d,
                α * c m * (E m * Complex.exp (Complex.I * (θ : ℂ)))) +
              (∑ m ∈ Finset.Icc (-(d : ℤ)) d,
                β * c m * (E m * Complex.exp (-Complex.I * (θ : ℂ)))) := by
              rw [mul_add, Finset.sum_mul, Finset.sum_mul]
              congr 1 <;> refine Finset.sum_congr rfl fun m _ ↦ by ring
        _ = (∑ m ∈ Finset.Icc (-(d : ℤ)) d, α * c m * E (m + 1)) +
              (∑ m ∈ Finset.Icc (-(d : ℤ)) d, β * c m * E (m - 1)) := by simp_rw [hE_add, hE_sub]
        _ = ∑ m ∈ Finset.Icc (-((d + 1 : ℕ) : ℤ)) ((d + 1 : ℕ) : ℤ),
              ((if -(d : ℤ) ≤ m - 1 ∧ m - 1 ≤ d then α * c (m - 1) else 0) +
               (if -(d : ℤ) ≤ m + 1 ∧ m + 1 ≤ d then β * c (m + 1) else 0)) * E m := by
              rw [hp1, hm1, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun m _ ↦ by ring
    cases a with
    | zero =>
      cases b with
      | zero =>
        obtain ⟨c, hc⟩ := cos_pow_mul_sin_pow_eq_exp_sum d 0 0 (by omega)
        refine ⟨fun m ↦ if -(d : ℤ) ≤ m ∧ m ≤ d then c m else 0, fun θ ↦ ?_⟩
        calc (Real.cos θ : ℂ) ^ 0 * (Real.sin θ : ℂ) ^ 0
            = ∑ m ∈ Finset.Icc (-(d : ℤ)) d, c m * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) :=
              hc θ
          _ = ∑ m ∈ Finset.Icc (-((d + 1 : ℕ) : ℤ)) ((d + 1 : ℕ) : ℤ),
                (if -(d : ℤ) ≤ m ∧ m ≤ d then c m else 0) *
                  Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
              simp_rw [ite_mul, zero_mul, ← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun m _ ↦ rfl
              ext m; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
      | succ b' =>
        obtain ⟨c', hc'⟩ := step_mul (fun θ ↦ (Real.cos θ : ℂ) ^ 0 * (Real.sin θ : ℂ) ^ b')
          (1 / (2 * Complex.I)) (-(1 / (2 * Complex.I)))
          (cos_pow_mul_sin_pow_eq_exp_sum d 0 b' (by omega))
        refine ⟨c', fun θ ↦ ?_⟩
        have hsin : (Real.sin θ : ℂ) =
            (1 / (2 * Complex.I)) * Complex.exp (Complex.I * (θ : ℂ)) +
              (-(1 / (2 * Complex.I))) * Complex.exp (-Complex.I * (θ : ℂ)) := by
          rw [mul_comm Complex.I (θ : ℂ),
            show (-Complex.I * (θ : ℂ)) = -(θ : ℂ) * Complex.I by ring,
            Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
            Complex.ofReal_sin]
          field_simp [Complex.I_ne_zero]
          ring
        rw [pow_succ, ← mul_assoc]
        conv_lhs => rhs; rw [hsin]
        exact hc' θ
    | succ a' =>
      obtain ⟨c', hc'⟩ := step_mul (fun θ ↦ (Real.cos θ : ℂ) ^ a' * (Real.sin θ : ℂ) ^ b)
        (1 / 2) (1 / 2) (cos_pow_mul_sin_pow_eq_exp_sum d a' b (by omega))
      refine ⟨c', fun θ ↦ ?_⟩
      have hcos : (Real.cos θ : ℂ) =
          (1 / 2 : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) +
            (1 / 2 : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) := by
        rw [mul_comm Complex.I (θ : ℂ),
          show (-Complex.I * (θ : ℂ)) = -(θ : ℂ) * Complex.I by ring,
          Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
          Complex.ofReal_cos]
        ring
      calc (Real.cos θ : ℂ) ^ (a' + 1) * (Real.sin θ : ℂ) ^ b
          = ((Real.cos θ : ℂ) ^ a' * (Real.sin θ : ℂ) ^ b) * (Real.cos θ : ℂ) := by
              rw [pow_succ]; ring
        _ = ((Real.cos θ : ℂ) ^ a' * (Real.sin θ : ℂ) ^ b) *
              ((1 / 2 : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) +
                (1 / 2 : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) := by rw [hcos]
        _ = _ := hc' θ

/-- **Trigonometric degree-$< n$ precision of periodic trapezoidal quadrature**: for every `n : ℕ`
and `a, b : ℕ` with `a + b < n`, the $n$-point periodic trapezoidal rule integrates
$\theta \mapsto \cos^a\theta \sin^b\theta$ over $[0, 2\pi]$ with zero error. -/
theorem integral_cos_pow_mul_sin_pow_eq_trapezoidal {n a b : ℕ} (hab : a + b < n) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ a * Real.sin θ ^ b) =
      ((2 * Real.pi) / (n : ℝ)) *
        ∑ k : Fin n, Real.cos (circleTrapezoidalNode n k) ^ a *
          Real.sin (circleTrapezoidalNode n k) ^ b := by
  have hn : 0 < n := by omega
  obtain ⟨c, hc⟩ := cos_pow_mul_sin_pow_eq_exp_sum (a + b) a b le_rfl
  have hC_int :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ((Real.cos θ ^ a * Real.sin θ ^ b : ℝ) : ℂ)) =
        (((∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ a * Real.sin θ ^ b) : ℝ) : ℂ) :=
    intervalIntegral.integral_ofReal
  have hC_eq :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ((Real.cos θ ^ a * Real.sin θ ^ b : ℝ) : ℂ)) =
        (((2 * Real.pi) / (n : ℝ) : ℝ) : ℂ) *
          ∑ k : Fin n, ((Real.cos (circleTrapezoidalNode n k) ^ a *
            Real.sin (circleTrapezoidalNode n k) ^ b : ℝ) : ℂ) := by
    have hfun : ∀ θ : ℝ, ((Real.cos θ ^ a * Real.sin θ ^ b : ℝ) : ℂ) =
        ∑ m ∈ Finset.Icc (-((a + b : ℕ) : ℤ)) (a + b : ℕ),
          c m * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := fun θ ↦ by
      simp only [Complex.ofReal_mul, Complex.ofReal_pow]; exact hc θ
    rw [intervalIntegral.integral_congr fun θ _ ↦ hfun θ]
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul]
      have hmodes : ∀ m ∈ Finset.Icc (-((a + b : ℕ) : ℤ)) (a + b : ℕ),
          c m * (∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) =
            c m * ((((2 * Real.pi) / (n : ℝ) : ℝ) : ℂ) *
              ∑ k : Fin n, Complex.exp (Complex.I * (m : ℂ) *
                (circleTrapezoidalNode n k : ℂ))) := fun m hm ↦ by
        rw [Finset.mem_Icc] at hm
        rw [integral_exp_I_int_eq_trapezoidal hn (abs_lt.mpr ⟨by omega, by omega⟩)]
      rw [Finset.sum_congr rfl hmodes]
      let α : ℂ := (((2 * Real.pi) / (n : ℝ) : ℝ) : ℂ)
      let E : ℤ → Fin n → ℂ :=
        fun m k ↦ Complex.exp (Complex.I * (m : ℂ) * (circleTrapezoidalNode n k : ℂ))
      calc ∑ m ∈ Finset.Icc (-((a + b : ℕ) : ℤ)) (a + b : ℕ), c m * (α * ∑ k : Fin n, E m k)
          = ∑ m ∈ Finset.Icc (-((a + b : ℕ) : ℤ)) (a + b : ℕ),
              α * ∑ k : Fin n, c m * E m k :=
            Finset.sum_congr rfl fun m _ ↦ by
              simp_rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = α * ∑ m ∈ Finset.Icc (-((a + b : ℕ) : ℤ)) (a + b : ℕ), ∑ k : Fin n, c m * E m k := by
            rw [← Finset.mul_sum]
        _ = α * ∑ k : Fin n, ∑ m ∈ Finset.Icc (-((a + b : ℕ) : ℤ)) (a + b : ℕ), c m * E m k := by
            rw [Finset.sum_comm]
        _ = α * ∑ k : Fin n, ((Real.cos (circleTrapezoidalNode n k) ^ a *
              Real.sin (circleTrapezoidalNode n k) ^ b : ℝ) : ℂ) := by
            congr 1; exact Finset.sum_congr rfl fun k _ ↦ (hfun (circleTrapezoidalNode n k)).symm
    · intro m _
      exact ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).const_mul _).intervalIntegrable _ _
  have hre := congrArg Complex.re hC_eq
  rw [hC_int] at hre
  simpa only [Complex.ofReal_re, ← Complex.ofReal_sum, ← Complex.ofReal_mul] using hre

private lemma integral_cos_pow_mul_sin_pow_four_eval {a b : ℕ} (hab : a + b < 4) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ a * Real.sin θ ^ b) =
      (Real.pi / 2) *
        ((1 : ℝ) ^ a * 0 ^ b + 0 ^ a * 1 ^ b + (-1) ^ a * 0 ^ b + 0 ^ a * (-1) ^ b) := by
  rw [integral_cos_pow_mul_sin_pow_eq_trapezoidal hab, Fin.sum_univ_four]
  have h0 : circleTrapezoidalNode 4 0 = 0 := by simp [circleTrapezoidalNode_def]
  have h1 : circleTrapezoidalNode 4 1 = Real.pi / 2 := by simp [circleTrapezoidalNode_def]; ring
  have h2 : circleTrapezoidalNode 4 2 = Real.pi := by simp [circleTrapezoidalNode_def]; ring
  have h3 : circleTrapezoidalNode 4 3 = Real.pi + Real.pi / 2 := by
    simp [circleTrapezoidalNode_def]; ring
  rw [h0, h1, h2, h3]
  simp only [Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi,
    Real.sin_pi, Real.cos_add, Real.sin_add, mul_zero, sub_zero, zero_mul, zero_add]
  ring

/-- Integral of `cos θ` over `[0, 2π]` equals `0`. -/
theorem integral_cos_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ = 0 := by
  have h := integral_cos_pow_mul_sin_pow_four_eval (a := 1) (b := 0) (by omega)
  simp only [pow_one, pow_zero, mul_one, add_zero] at h
  linarith

/-- Integral of `sin θ` over `[0, 2π]` equals `0`. -/
theorem integral_sin_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ = 0 := by
  have h := integral_cos_pow_mul_sin_pow_four_eval (a := 0) (b := 1) (by omega)
  simp only [pow_zero, pow_one, one_mul, mul_zero, add_zero, zero_add] at h
  linarith

/-- Integral of `cos² θ` over `[0, 2π]` equals `π`. -/
theorem integral_cos_sq_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2 = Real.pi := by
  have h := integral_cos_pow_mul_sin_pow_four_eval (a := 2) (b := 0) (by omega)
  simp only [pow_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
  linarith

/-- Integral of `sin² θ` over `[0, 2π]` equals `π`. -/
theorem integral_sin_sq_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 2 = Real.pi := by
  have h := integral_cos_pow_mul_sin_pow_four_eval (a := 0) (b := 2) (by omega)
  simp only [pow_zero, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
  linarith

@[simp]
theorem integral_cos_mul_sin_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * Real.sin θ = 0 := by
  simpa using integral_cos_pow_mul_sin_pow_four_eval (a := 1) (b := 1) (by omega)

theorem integral_cos_cube_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 3 = 0 := by
  have h := integral_cos_pow_mul_sin_pow_four_eval (a := 3) (b := 0) (by omega)
  simp only [pow_zero, mul_one] at h
  linarith

theorem integral_sin_cube_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 3 = 0 := by
  have h := integral_cos_pow_mul_sin_pow_four_eval (a := 0) (b := 3) (by omega)
  simp only [pow_zero, one_mul] at h
  linarith

theorem integral_cos_sq_mul_sin_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2 * Real.sin θ = 0 := by
  simpa using integral_cos_pow_mul_sin_pow_four_eval (a := 2) (b := 1) (by omega)

theorem integral_cos_mul_sin_sq_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * Real.sin θ ^ 2 = 0 := by
  simpa using integral_cos_pow_mul_sin_pow_four_eval (a := 1) (b := 2) (by omega)

/-- Closed-form fourth cosine moment
$\int_0^{2\pi} \cos^4\theta\,\mathrm{d}\theta = \frac{3\pi}{4}$,
computed directly via exact $8$-point trapezoidal quadrature. -/
theorem integral_cos_pow_four_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 4 = (3 / 4 : ℝ) * Real.pi := by
  have h := integral_cos_pow_mul_sin_pow_eq_trapezoidal (n := 8) (a := 4) (b := 0) (by omega)
  simp only [pow_zero, mul_one] at h
  rw [h, Fin.sum_univ_eight]
  have hc0 : Real.cos (circleTrapezoidalNode 8 0) = 1 := by
    simp [circleTrapezoidalNode_def]
  have hc1 : Real.cos (circleTrapezoidalNode 8 1) = √2 / 2 := by
    rw [show circleTrapezoidalNode 8 1 = Real.pi / 4 by simp [circleTrapezoidalNode_def]; ring,
      Real.cos_pi_div_four]
  have hc2 : Real.cos (circleTrapezoidalNode 8 2) = 0 := by
    rw [show circleTrapezoidalNode 8 2 = Real.pi / 2 by simp [circleTrapezoidalNode_def]; ring,
      Real.cos_pi_div_two]
  have hc3 : Real.cos (circleTrapezoidalNode 8 3) = -(√2 / 2) := by
    rw [show circleTrapezoidalNode 8 3 = Real.pi - Real.pi / 4 by
      simp [circleTrapezoidalNode_def]; ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hc4 : Real.cos (circleTrapezoidalNode 8 4) = -1 := by
    rw [show circleTrapezoidalNode 8 4 = Real.pi by simp [circleTrapezoidalNode_def]; ring,
      Real.cos_pi]
  have hc5 : Real.cos (circleTrapezoidalNode 8 5) = -(√2 / 2) := by
    rw [show circleTrapezoidalNode 8 5 = Real.pi / 4 + Real.pi by
      simp [circleTrapezoidalNode_def]; ring, Real.cos_add_pi, Real.cos_pi_div_four]
  have hc6 : Real.cos (circleTrapezoidalNode 8 6) = 0 := by
    rw [show circleTrapezoidalNode 8 6 = Real.pi / 2 + Real.pi by
      simp [circleTrapezoidalNode_def]; ring, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  have hc7 : Real.cos (circleTrapezoidalNode 8 7) = √2 / 2 := by
    rw [show circleTrapezoidalNode 8 7 = 2 * Real.pi - Real.pi / 4 by
      simp [circleTrapezoidalNode_def]; ring, Real.cos_two_pi_sub, Real.cos_pi_div_four]
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
  have hs : (√2 / 2 : ℝ) ^ 4 = 1 / 4 := by
    have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc (√2 / 2 : ℝ) ^ 4 = ((√2 : ℝ) ^ 2) ^ 2 / 16 := by ring
      _ = 1 / 4 := by rw [h2]; norm_num
  have hsn : (-(√2 / 2 : ℝ)) ^ 4 = 1 / 4 := by
    rw [show (-(√2 / 2 : ℝ)) ^ 4 = (√2 / 2 : ℝ) ^ 4 by ring, hs]
  rw [hs, hsn]
  ring

/-- Trigonometric polynomials of degree at most `d`, closed under monomials `c * cos^a θ * sin^b θ`
with `a + b ≤ d` and finite sums. -/
inductive IsTrigPolyDeg : ℕ → (ℝ → ℝ) → Prop
  | monomial {d a b : ℕ} (hab : a + b ≤ d) (c : ℝ) :
      IsTrigPolyDeg d (fun θ ↦ c * (Real.cos θ ^ a * Real.sin θ ^ b))
  | add {d : ℕ} {w₁ w₂ : ℝ → ℝ} :
      IsTrigPolyDeg d w₁ → IsTrigPolyDeg d w₂ → IsTrigPolyDeg d (fun θ ↦ w₁ θ + w₂ θ)

theorem IsTrigPolyDeg.mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {w : ℝ → ℝ} (hw : IsTrigPolyDeg d₁ w) :
    IsTrigPolyDeg d₂ w := by
  induction hw with
  | monomial hab c => exact IsTrigPolyDeg.monomial (hab.trans hd) c
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂

theorem isTrigPolyDeg_const (c : ℝ) (d : ℕ) : IsTrigPolyDeg d (fun _ ↦ c) := by
  simpa using IsTrigPolyDeg.monomial (a := 0) (b := 0) (Nat.zero_le d) c

theorem isTrigPolyDeg_cos : IsTrigPolyDeg 1 Real.cos := by
  simpa using IsTrigPolyDeg.monomial (d := 1) (a := 1) (b := 0) le_rfl 1

theorem isTrigPolyDeg_sin : IsTrigPolyDeg 1 Real.sin := by
  simpa using IsTrigPolyDeg.monomial (d := 1) (a := 0) (b := 1) le_rfl 1

theorem IsTrigPolyDeg.smul {d : ℕ} (c : ℝ) {w : ℝ → ℝ} (hw : IsTrigPolyDeg d w) :
    IsTrigPolyDeg d (fun θ ↦ c * w θ) := by
  induction hw with
  | monomial hab c' => simpa [mul_assoc] using IsTrigPolyDeg.monomial hab (c * c')
  | add _ _ ih₁ ih₂ => simpa [mul_add] using ih₁.add ih₂

theorem IsTrigPolyDeg.sub {d : ℕ} {w₁ w₂ : ℝ → ℝ} (h₁ : IsTrigPolyDeg d w₁)
    (h₂ : IsTrigPolyDeg d w₂) : IsTrigPolyDeg d (fun θ ↦ w₁ θ - w₂ θ) := by
  simpa [sub_eq_add_neg] using h₁.add (by simpa using h₂.smul (-1))

theorem IsTrigPolyDeg.mul {d₁ d₂ : ℕ} {w₁ w₂ : ℝ → ℝ}
    (h₁ : IsTrigPolyDeg d₁ w₁) (h₂ : IsTrigPolyDeg d₂ w₂) :
    IsTrigPolyDeg (d₁ + d₂) (fun θ ↦ w₁ θ * w₂ θ) := by
  induction h₁ generalizing d₂ w₂ with
  | monomial hab₁ c₁ =>
    rename_i a₁ b₁
    induction h₂ with
    | monomial hab₂ c₂ =>
      rename_i a₂ b₂
      have h_id : (fun θ ↦ c₁ * (Real.cos θ ^ a₁ * Real.sin θ ^ b₁) *
          (c₂ * (Real.cos θ ^ a₂ * Real.sin θ ^ b₂))) =
          fun θ ↦ (c₁ * c₂) * (Real.cos θ ^ (a₁ + a₂) * Real.sin θ ^ (b₁ + b₂)) := by
        funext θ; rw [pow_add, pow_add]; ring
      rw [h_id]
      exact IsTrigPolyDeg.monomial (by omega) (c₁ * c₂)
    | add _ _ ih₁ ih₂ => simpa [mul_add] using ih₁.add ih₂
  | add _ _ ih₁ ih₂ => simpa [add_mul] using (ih₁ h₂).add (ih₂ h₂)

theorem IsTrigPolyDeg.continuous {d : ℕ} {w : ℝ → ℝ} (hw : IsTrigPolyDeg d w) :
    Continuous w := by
  induction hw with
  | monomial _ _ => fun_prop
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂

theorem isTrigPolyDeg_two_cos_sq_sub_half :
    IsTrigPolyDeg 2 (fun θ ↦ 2 * Real.cos θ ^ 2 - 1 / 2) := by
  have h2c : IsTrigPolyDeg 2 (fun θ ↦ 2 * Real.cos θ ^ 2) := by
    simpa using IsTrigPolyDeg.monomial (d := 2) (a := 2) (b := 0) le_rfl 2
  exact h2c.sub (isTrigPolyDeg_const (1 / 2) 2)

theorem isTrigPolyDeg_two_sin_sq_sub_half :
    IsTrigPolyDeg 2 (fun θ ↦ 2 * Real.sin θ ^ 2 - 1 / 2) := by
  have h2s : IsTrigPolyDeg 2 (fun θ ↦ 2 * Real.sin θ ^ 2) := by
    simpa using IsTrigPolyDeg.monomial (d := 2) (a := 0) (b := 2) le_rfl 2
  exact h2s.sub (isTrigPolyDeg_const (1 / 2) 2)

theorem isTrigPolyDeg_two_sin_mul_cos :
    IsTrigPolyDeg 2 (fun θ ↦ 2 * Real.sin θ * Real.cos θ) := by
  have h : (fun θ ↦ 2 * Real.sin θ * Real.cos θ) =
      fun θ ↦ 2 * (Real.cos θ ^ 1 * Real.sin θ ^ 1) := by funext θ; ring
  rw [h]
  exact IsTrigPolyDeg.monomial (d := 2) (a := 1) (b := 1) le_rfl 2

theorem integral_trigPoly_eq_trapezoidal {n d : ℕ} {w : ℝ → ℝ} (hw : IsTrigPolyDeg d w)
    (hd : d < n) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), w θ) =
      ((2 * Real.pi) / (n : ℝ)) * ∑ k : Fin n, w (circleTrapezoidalNode n k) := by
  induction hw with
  | monomial hab c =>
    rw [intervalIntegral.integral_const_mul,
      integral_cos_pow_mul_sin_pow_eq_trapezoidal (lt_of_le_of_lt hab hd), ← Finset.mul_sum]
    ring
  | add h₁ h₂ ih₁ ih₂ =>
    rw [intervalIntegral.integral_add (h₁.continuous.intervalIntegrable 0 (2 * Real.pi))
      (h₂.continuous.intervalIntegrable 0 (2 * Real.pi)), ih₁, ih₂, Finset.sum_add_distrib]
    ring

end TrigExactness

end Quadrature
