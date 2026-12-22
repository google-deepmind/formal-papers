/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumericalAnalysis.Quadrature.CircleTrapezoidal
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Log
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Kress's Logarithmic Quadrature Rule on the Periodic Interval

This module formalizes R. Kress's (1995) spectrally accurate periodic quadrature rule for
logarithmic-kernel integrals on $[0, 2\pi]$:
$$
  \int_0^{2\pi} f(\theta)\,
    \log\bigl(2\bigl|\sin((\alpha_i - \theta)/2)\bigr|\bigr)\,\mathrm{d}\theta
  \approx \sum_{j=0}^{2m-1} q_{j - i}\,f(\alpha_j),
$$
with $2m$ equispaced nodes $\alpha_j = j\pi / m$ and symmetric $2m$-periodic weights
$$
  q_j = -\frac{\pi}{m} \sum_{k=1}^{m-1} \frac{1}{k}\cos\frac{k j \pi}{m}
        - \frac{(-1)^j \pi}{2 m^2}.
$$

1. **Nodes, Weights, and Quadrature Operator**: `Quadrature.kressLogNode`,
   `Quadrature.kressLogWeight`, and `Quadrature.kressLogQuadrature`, together with alignment with
   `Quadrature.circleTrapezoidalNode`, symmetry, $2m$-periodicity, and linearity.
2. **Discrete Orthogonality and Trigonometric Action**: exact evaluation of
   `Quadrature.kressLogQuadrature` on constants and on $\cos(r\theta)$ and $\sin(r\theta)$ for
   all $1 \le r \le m$.
3. **Continuous Logarithmic-Kernel Fourier Integrals**: integrability and exact closed forms of
   $\int_0^{2\pi} \log(2|\sin((\alpha-\theta)/2)|)\,\mathrm{d}\theta = 0$ and the Fourier moments
   with $\cos(r\theta)$ and $\sin(r\theta)$ for all $r \ge 1$.
4. **Exactness on Trigonometric Polynomials of Degree $\le m$**: Kress's exactness theorem for
   trigonometric polynomials of degree at most $m$
   (`Quadrature.kressLogQuadrature_eq_integral_trigPoly` and
   `Quadrature.kressLogQuadrature_eq_integral_of_isTrigPolyDeg`), together with concrete
   low-order weight and quadrature evaluations for $m = 1, 2$.

All results are proved under standard Lean axioms.

## Main declarations

- Definitions: `Quadrature.kressLogNode`, `Quadrature.kressLogWeight`,
  `Quadrature.kressLogQuadrature`.
- Basic API: `Quadrature.kressLogNode_eq_circleTrapezoidalNode`,
  `Quadrature.kressLogWeight_neg`, `Quadrature.kressLogWeight_natAbs`,
  `Quadrature.kressLogWeight_add_two_mul`, `Quadrature.kressLogQuadrature_eq_natAbs`,
  `Quadrature.kressLogQuadrature_add`, `Quadrature.kressLogQuadrature_sub`,
  `Quadrature.kressLogQuadrature_smul`, `Quadrature.kressLogQuadrature_finset_sum`.
- Discrete action: `Quadrature.kressLogQuadrature_const`, `Quadrature.kressLogQuadrature_cos`,
  `Quadrature.kressLogQuadrature_sin`.
- Continuous integrals: `Quadrature.intervalIntegrable_log_two_mul_abs_sin_sub_div_two`,
  `Quadrature.integral_log_two_mul_abs_sin_sub_div_two`,
  `Quadrature.integral_cos_mul_log_two_mul_abs_sin_sub_div_two`,
  `Quadrature.integral_sin_mul_log_two_mul_abs_sin_sub_div_two`.
- Exactness: `Quadrature.kressLogQuadrature_eq_integral_const`,
  `Quadrature.kressLogQuadrature_eq_integral_cos`,
  `Quadrature.kressLogQuadrature_eq_integral_sin`,
  `Quadrature.kressLogQuadrature_eq_integral_trigPoly`,
  `Quadrature.kressLogQuadrature_eq_integral_of_isTrigPolyDeg`.

## References

* Min-Jhe Lu, Wenrui Hao, Chun Liu, John Lowengrub, Shuwang Li, *Nonlinear simulation of
  vascular tumor growth with chemotaxis and the control of necrosis*, arXiv:2107.11701 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped Real

namespace Quadrature

/-! ### 1. Definitions and Basic API -/

section Defs

/-- Equidistant angular node $\alpha_j = j\pi / m$ for Kress's $2m$-point logarithmic quadrature
rule on $[0, 2\pi]$. -/
def kressLogNode (m j : ℕ) : ℝ :=
  Real.pi * (j : ℝ) / (m : ℝ)

/-- Kress logarithmic quadrature weight
$$
  q_j = -\frac{\pi}{m} \sum_{k=1}^{m-1} \frac{1}{k}\cos\frac{k j \pi}{m}
        - \frac{(-1)^j \pi}{2 m^2}
$$
for half-node count `m : ℕ` and integer offset `j : ℤ`. -/
def kressLogWeight (m : ℕ) (j : ℤ) : ℝ :=
  -(Real.pi / (m : ℝ)) *
      (∑ k ∈ Finset.Ico 1 m, (1 / (k : ℝ)) * Real.cos ((k : ℝ) * (j : ℝ) * Real.pi / (m : ℝ))) -
    ((-1 : ℝ) ^ j * Real.pi) / (2 * (m : ℝ) ^ 2)

/-- Kress's $2m$-point logarithmic quadrature approximation
$$
  \sum_{j=0}^{2m-1} q_{j - i}\,f(\alpha_j)
$$
to $\int_0^{2\pi} f(\theta)\log(2|\sin((\alpha_i - \theta)/2)|)\,\mathrm{d}\theta$ at node
index `i`. -/
def kressLogQuadrature (m : ℕ) (f : ℝ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (2 * m), kressLogWeight m ((j : ℤ) - (i : ℤ)) * f (kressLogNode m j)

/-- Definitional formula for `kressLogNode`. -/
theorem kressLogNode_def (m j : ℕ) :
    kressLogNode m j = Real.pi * (j : ℝ) / (m : ℝ) := by rfl

/-- Definitional formula for `kressLogWeight`. -/
theorem kressLogWeight_def (m : ℕ) (j : ℤ) :
    kressLogWeight m j =
      -(Real.pi / (m : ℝ)) *
          (∑ k ∈ Finset.Ico 1 m,
            (1 / (k : ℝ)) * Real.cos ((k : ℝ) * (j : ℝ) * Real.pi / (m : ℝ))) -
        ((-1 : ℝ) ^ j * Real.pi) / (2 * (m : ℝ) ^ 2) := by rfl

/-- Definitional formula for `kressLogQuadrature`. -/
theorem kressLogQuadrature_def (m : ℕ) (f : ℝ → ℝ) (i : ℕ) :
    kressLogQuadrature m f i =
      ∑ j ∈ Finset.range (2 * m),
        kressLogWeight m ((j : ℤ) - (i : ℤ)) * f (kressLogNode m j) := by rfl

/-- The initial Kress node $\alpha_0$ is $0$. -/
@[simp, grind =]
theorem kressLogNode_zero (m : ℕ) : kressLogNode m 0 = 0 := by
  simp [kressLogNode_def]

/-- The $2m$ Kress nodes coincide with the $2m$-point periodic trapezoidal nodes
`Quadrature.circleTrapezoidalNode`. -/
theorem kressLogNode_eq_circleTrapezoidalNode {m : ℕ} (k : Fin (2 * m)) :
    kressLogNode m k = circleTrapezoidalNode (2 * m) k := by
  rw [kressLogNode_def, circleTrapezoidalNode_def]
  push_cast
  ring

/-- Shifting a Kress node index by $2m$ advances the angle by $2\pi$. -/
theorem kressLogNode_add_two_mul {m : ℕ} (hm : m ≠ 0) (j : ℕ) :
    kressLogNode m (j + 2 * m) = kressLogNode m j + 2 * Real.pi := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [kressLogNode_def, kressLogNode_def]
  push_cast
  field_simp [hmR]

/-- For $m = 0$, every Kress weight vanishes by totalized real division. -/
@[simp, grind =]
theorem kressLogWeight_zero_count (j : ℤ) : kressLogWeight 0 j = 0 := by
  simp [kressLogWeight_def]

/-- Kress weights are even in the integer offset: $q_{-j} = q_j$. -/
@[simp, grind =]
theorem kressLogWeight_neg (m : ℕ) (j : ℤ) :
    kressLogWeight m (-j) = kressLogWeight m j := by
  rw [kressLogWeight_def, kressLogWeight_def]
  have hcos : ∀ k ∈ Finset.Ico 1 m,
      (1 / (k : ℝ)) * Real.cos ((k : ℝ) * ((-j : ℤ) : ℝ) * Real.pi / (m : ℝ)) =
        (1 / (k : ℝ)) * Real.cos ((k : ℝ) * (j : ℝ) * Real.pi / (m : ℝ)) := by
    intro k _
    congr 1
    rw [show (k : ℝ) * ((-j : ℤ) : ℝ) * Real.pi / (m : ℝ) =
        -((k : ℝ) * (j : ℝ) * Real.pi / (m : ℝ)) by push_cast; ring, Real.cos_neg]
  have hpow : (-1 : ℝ) ^ (-j) = (-1 : ℝ) ^ j := by
    rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
  rw [Finset.sum_congr rfl hcos, hpow]

/-- Kress weights depend only on the absolute offset $|j|$: $q_{|j|} = q_j$. -/
theorem kressLogWeight_natAbs (m : ℕ) (j : ℤ) :
    kressLogWeight m (j.natAbs : ℤ) = kressLogWeight m j := by
  rcases Int.natAbs_eq j with h | h
  · rw [← h]
  · rw [show (j.natAbs : ℤ) = -j by omega, kressLogWeight_neg]

/-- Kress weights are $2m$-periodic: $q_{j + 2m} = q_j$. -/
theorem kressLogWeight_add_two_mul (m : ℕ) (j : ℤ) :
    kressLogWeight m (j + 2 * (m : ℤ)) = kressLogWeight m j := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    rw [kressLogWeight_def, kressLogWeight_def]
    have hcos : ∀ k ∈ Finset.Ico 1 m,
        (1 / (k : ℝ)) * Real.cos ((k : ℝ) * ((j + 2 * (m : ℤ) : ℤ) : ℝ) * Real.pi / (m : ℝ)) =
          (1 / (k : ℝ)) * Real.cos ((k : ℝ) * (j : ℝ) * Real.pi / (m : ℝ)) := by
      intro k _
      congr 1
      have harg : (k : ℝ) * ((j + 2 * (m : ℤ) : ℤ) : ℝ) * Real.pi / (m : ℝ) =
          (k : ℝ) * (j : ℝ) * Real.pi / (m : ℝ) + (k : ℕ) * (2 * Real.pi) := by
        push_cast
        field_simp [hmR]
      rw [harg, Real.cos_add_nat_mul_two_pi]
    have hpow : (-1 : ℝ) ^ (j + 2 * (m : ℤ)) = (-1 : ℝ) ^ j := by
      rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul,
        show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, mul_one]
    rw [Finset.sum_congr rfl hcos, hpow]

/-- Kress quadrature written in symmetric absolute-index form
$\sum_{j=0}^{2m-1} q_{|j-i|} f(\alpha_j)$. -/
theorem kressLogQuadrature_eq_natAbs (m : ℕ) (f : ℝ → ℝ) (i : ℕ) :
    kressLogQuadrature m f i =
      ∑ j ∈ Finset.range (2 * m),
        kressLogWeight m (((j : ℤ) - (i : ℤ)).natAbs : ℤ) * f (kressLogNode m j) := by
  rw [kressLogQuadrature_def]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [kressLogWeight_natAbs]

/-- Zero half-node count gives a zero Kress quadrature sum. -/
@[simp, grind =]
theorem kressLogQuadrature_zero_count (f : ℝ → ℝ) (i : ℕ) :
    kressLogQuadrature 0 f i = 0 := by
  simp [kressLogQuadrature_def]

/-- Kress quadrature of the zero function vanishes. -/
@[simp]
theorem kressLogQuadrature_zero (m i : ℕ) :
    kressLogQuadrature m (fun _ ↦ 0) i = 0 := by
  simp [kressLogQuadrature_def]

/-- Additivity of `kressLogQuadrature` in the integrand. -/
theorem kressLogQuadrature_add (m : ℕ) (f g : ℝ → ℝ) (i : ℕ) :
    kressLogQuadrature m (fun θ ↦ f θ + g θ) i =
      kressLogQuadrature m f i + kressLogQuadrature m g i := by
  simp only [kressLogQuadrature_def, mul_add, Finset.sum_add_distrib]

/-- Subtractivity of `kressLogQuadrature` in the integrand. -/
theorem kressLogQuadrature_sub (m : ℕ) (f g : ℝ → ℝ) (i : ℕ) :
    kressLogQuadrature m (fun θ ↦ f θ - g θ) i =
      kressLogQuadrature m f i - kressLogQuadrature m g i := by
  simp only [kressLogQuadrature_def, mul_sub, Finset.sum_sub_distrib]

/-- Homogeneity of `kressLogQuadrature` in the integrand. -/
theorem kressLogQuadrature_smul (m : ℕ) (c : ℝ) (f : ℝ → ℝ) (i : ℕ) :
    kressLogQuadrature m (fun θ ↦ c * f θ) i = c * kressLogQuadrature m f i := by
  simp only [kressLogQuadrature_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Linearity of `kressLogQuadrature` over finite sums. -/
theorem kressLogQuadrature_finset_sum {ι : Type*} (s : Finset ι) (m : ℕ)
    (f : ι → ℝ → ℝ) (i : ℕ) :
    kressLogQuadrature m (fun θ ↦ ∑ r ∈ s, f r θ) i =
      ∑ r ∈ s, kressLogQuadrature m (f r) i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [kressLogQuadrature_add, ih]

end Defs

/-! ### 2. Discrete Trigonometric Orthogonality and Action on Basis Functions -/

section DiscreteOrthogonality

private lemma zpow_neg_one_eq_cos_mul_pi (z : ℤ) :
    (-1 : ℝ) ^ z = Real.cos ((z : ℝ) * Real.pi) := by
  rw [Real.cos_int_mul_pi]

private lemma sum_exp_I_mul_pi_div_eq_zero {m : ℕ} (hm : 0 < m) {n : ℤ}
    (hn : ¬ ((2 * (m : ℤ)) ∣ n)) :
    ∑ j ∈ Finset.range (2 * m),
      Complex.exp (Complex.I * (n : ℂ) * ((j : ℝ) * Real.pi / (m : ℝ) : ℂ)) = 0 := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  set ζ : ℂ := Complex.exp (Complex.I * (n : ℂ) * ((Real.pi / (m : ℝ) : ℝ) : ℂ))
  have hζpow : ζ ^ (2 * m) = 1 := by
    rw [← Complex.exp_natCast_mul, Complex.exp_eq_one_iff]
    refine ⟨n, ?_⟩
    push_cast
    field_simp [hmC]
  have hζne : ζ ≠ 1 := by
    intro hEq
    rw [Complex.exp_eq_one_iff] at hEq
    obtain ⟨q, hq⟩ := hEq
    have hpiI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hrat : (n : ℂ) / (2 * (m : ℂ)) = (q : ℂ) := by
      apply mul_right_cancel₀ hpiI
      push_cast at hq ⊢
      calc ((n : ℂ) / (2 * (m : ℂ))) * (2 * (Real.pi : ℂ) * Complex.I)
          = Complex.I * (n : ℂ) * ((Real.pi : ℂ) / (m : ℂ)) := by field_simp [hmC]
        _ = (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hq
    have hZ : (n : ℂ) = ((2 * (m : ℤ) * q : ℤ) : ℂ) := by
      push_cast
      field_simp [hmC] at hrat
      linear_combination hrat
    exact hn ⟨q, Int.cast_injective hZ⟩
  have hterm : ∀ j : ℕ,
      Complex.exp (Complex.I * (n : ℂ) * ((j : ℝ) * Real.pi / (m : ℝ) : ℂ)) = ζ ^ j := by
    intro j
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  rw [geom_sum_eq hζne (2 * m), hζpow, sub_self, zero_div]

private lemma sum_cos_mul_pi_div {m : ℕ} (hm : 0 < m) (n : ℤ) :
    ∑ j ∈ Finset.range (2 * m), Real.cos ((n : ℝ) * (j : ℝ) * Real.pi / (m : ℝ)) =
      if (2 * (m : ℤ)) ∣ n then (2 * m : ℝ) else 0 := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  split_ifs with hdiv
  · obtain ⟨q, rfl⟩ := hdiv
    have hterm : ∀ j ∈ Finset.range (2 * m),
        Real.cos (((2 * (m : ℤ) * q : ℤ) : ℝ) * (j : ℝ) * Real.pi / (m : ℝ)) = 1 := by
      intro j _
      have harg : ((2 * (m : ℤ) * q : ℤ) : ℝ) * (j : ℝ) * Real.pi / (m : ℝ) =
          ((q * (j : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast
        field_simp [hmR]
      rw [harg, Real.cos_int_mul_two_pi]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast; ring
  · have hC := congrArg Complex.re (sum_exp_I_mul_pi_div_eq_zero hm hdiv)
    rw [Complex.re_sum, Complex.zero_re] at hC
    rw [← hC]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have harg : Complex.I * (n : ℂ) * ((j : ℝ) * Real.pi / (m : ℝ) : ℂ) =
        (((n : ℝ) * (j : ℝ) * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    ring

private lemma sum_sin_mul_pi_div {m : ℕ} (hm : 0 < m) (n : ℤ) :
    ∑ j ∈ Finset.range (2 * m), Real.sin ((n : ℝ) * (j : ℝ) * Real.pi / (m : ℝ)) = 0 := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  by_cases hdiv : (2 * (m : ℤ)) ∣ n
  · obtain ⟨q, rfl⟩ := hdiv
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have harg : ((2 * (m : ℤ) * q : ℤ) : ℝ) * (j : ℝ) * Real.pi / (m : ℝ) =
        ((2 * q * (j : ℤ) : ℤ) : ℝ) * Real.pi := by
      push_cast
      field_simp [hmR]
    rw [harg, Real.sin_int_mul_pi]
  · have hC := congrArg Complex.im (sum_exp_I_mul_pi_div_eq_zero hm hdiv)
    rw [Complex.im_sum, Complex.zero_im] at hC
    rw [← hC]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have harg : Complex.I * (n : ℂ) * ((j : ℝ) * Real.pi / (m : ℝ) : ℂ) =
        (((n : ℝ) * (j : ℝ) * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I]
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.cos_ofReal_im, Complex.sin_ofReal_re]
    ring

private lemma sum_cos_sub_shift {m : ℕ} (hm : 0 < m) (n : ℤ) (φ : ℝ) :
    ∑ j ∈ Finset.range (2 * m), Real.cos ((n : ℝ) * (j : ℝ) * Real.pi / (m : ℝ) - φ) =
      (if (2 * (m : ℤ)) ∣ n then (2 * m : ℝ) else 0) * Real.cos φ := by
  simp_rw [Real.cos_sub, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_cos_mul_pi_div hm n, sum_sin_mul_pi_div hm n, zero_mul, add_zero]

private lemma sum_sin_sub_shift {m : ℕ} (hm : 0 < m) (n : ℤ) (φ : ℝ) :
    ∑ j ∈ Finset.range (2 * m), Real.sin ((n : ℝ) * (j : ℝ) * Real.pi / (m : ℝ) - φ) =
      -(if (2 * (m : ℤ)) ∣ n then (2 * m : ℝ) else 0) * Real.sin φ := by
  simp_rw [Real.sin_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_sin_mul_pi_div hm n, sum_cos_mul_pi_div hm n, zero_mul, zero_sub, neg_mul]

private lemma sum_cos_shift_mul_cos {m : ℕ} (hm : 0 < m) (k r i : ℕ) :
    ∑ j ∈ Finset.range (2 * m),
        Real.cos ((k : ℝ) * ((j : ℤ) - (i : ℤ) : ℝ) * Real.pi / (m : ℝ)) *
          Real.cos ((r : ℝ) * kressLogNode m j) =
      (((if (2 * (m : ℤ)) ∣ ((k : ℤ) - (r : ℤ)) then (2 * m : ℝ) else 0) +
        (if (2 * (m : ℤ)) ∣ ((k : ℤ) + (r : ℤ)) then (2 * m : ℝ) else 0)) / 2) *
        Real.cos ((k : ℝ) * kressLogNode m i) := by
  have hterm : ∀ j : ℕ,
      Real.cos ((k : ℝ) * ((j : ℤ) - (i : ℤ) : ℝ) * Real.pi / (m : ℝ)) *
          Real.cos ((r : ℝ) * kressLogNode m j) =
        (Real.cos ((((k : ℤ) - (r : ℤ) : ℤ) : ℝ) * (j : ℝ) * Real.pi / (m : ℝ) -
            (k : ℝ) * kressLogNode m i) +
          Real.cos ((((k : ℤ) + (r : ℤ) : ℤ) : ℝ) * (j : ℝ) * Real.pi / (m : ℝ) -
            (k : ℝ) * kressLogNode m i)) / 2 := by
    intro j
    have h2 := Real.two_mul_cos_mul_cos
      ((k : ℝ) * ((j : ℤ) - (i : ℤ) : ℝ) * Real.pi / (m : ℝ))
      ((r : ℝ) * kressLogNode m j)
    have hsub : (k : ℝ) * ((j : ℤ) - (i : ℤ) : ℝ) * Real.pi / (m : ℝ) -
        (r : ℝ) * kressLogNode m j =
        (((k : ℤ) - (r : ℤ) : ℤ) : ℝ) * (j : ℝ) * Real.pi / (m : ℝ) -
          (k : ℝ) * kressLogNode m i := by
      rw [kressLogNode_def, kressLogNode_def]; push_cast; ring
    have hadd : (k : ℝ) * ((j : ℤ) - (i : ℤ) : ℝ) * Real.pi / (m : ℝ) +
        (r : ℝ) * kressLogNode m j =
        (((k : ℤ) + (r : ℤ) : ℤ) : ℝ) * (j : ℝ) * Real.pi / (m : ℝ) -
          (k : ℝ) * kressLogNode m i := by
      rw [kressLogNode_def, kressLogNode_def]; push_cast; ring
    rw [hsub, hadd] at h2
    linarith
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib,
    sum_cos_sub_shift hm ((k : ℤ) - (r : ℤ)), sum_cos_sub_shift hm ((k : ℤ) + (r : ℤ))]
  ring

private lemma sum_cos_shift_mul_sin {m : ℕ} (hm : 0 < m) (k r i : ℕ) :
    ∑ j ∈ Finset.range (2 * m),
        Real.cos ((k : ℝ) * ((j : ℤ) - (i : ℤ) : ℝ) * Real.pi / (m : ℝ)) *
          Real.sin ((r : ℝ) * kressLogNode m j) =
      (((if (2 * (m : ℤ)) ∣ ((k : ℤ) - (r : ℤ)) then (2 * m : ℝ) else 0) -
        (if (2 * (m : ℤ)) ∣ ((k : ℤ) + (r : ℤ)) then (2 * m : ℝ) else 0)) / 2) *
        Real.sin ((k : ℝ) * kressLogNode m i) := by
  have hterm : ∀ j : ℕ,
      Real.cos ((k : ℝ) * ((j : ℤ) - (i : ℤ) : ℝ) * Real.pi / (m : ℝ)) *
          Real.sin ((r : ℝ) * kressLogNode m j) =
        (Real.sin ((((k : ℤ) + (r : ℤ) : ℤ) : ℝ) * (j : ℝ) * Real.pi / (m : ℝ) -
            (k : ℝ) * kressLogNode m i) -
          Real.sin ((((k : ℤ) - (r : ℤ) : ℤ) : ℝ) * (j : ℝ) * Real.pi / (m : ℝ) -
            (k : ℝ) * kressLogNode m i)) / 2 := by
    intro j
    have h2 := Real.two_mul_sin_mul_cos
      ((r : ℝ) * kressLogNode m j)
      ((k : ℝ) * ((j : ℤ) - (i : ℤ) : ℝ) * Real.pi / (m : ℝ))
    have hsub : (r : ℝ) * kressLogNode m j -
        (k : ℝ) * ((j : ℤ) - (i : ℤ) : ℝ) * Real.pi / (m : ℝ) =
        -((((k : ℤ) - (r : ℤ) : ℤ) : ℝ) * (j : ℝ) * Real.pi / (m : ℝ) -
          (k : ℝ) * kressLogNode m i) := by
      rw [kressLogNode_def, kressLogNode_def]; push_cast; ring
    have hadd : (r : ℝ) * kressLogNode m j +
        (k : ℝ) * ((j : ℤ) - (i : ℤ) : ℝ) * Real.pi / (m : ℝ) =
        (((k : ℤ) + (r : ℤ) : ℤ) : ℝ) * (j : ℝ) * Real.pi / (m : ℝ) -
          (k : ℝ) * kressLogNode m i := by
      rw [kressLogNode_def, kressLogNode_def]; push_cast; ring
    rw [hsub, hadd, Real.sin_neg] at h2
    linarith
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib,
    sum_sin_sub_shift hm ((k : ℤ) + (r : ℤ)), sum_sin_sub_shift hm ((k : ℤ) - (r : ℤ))]
  ring

private lemma kressLogQuadrature_expand {m : ℕ} (hm : 0 < m) (f : ℝ → ℝ) (i : ℕ) :
    kressLogQuadrature m f i =
      -(Real.pi / (m : ℝ)) *
          ∑ k ∈ Finset.Ico 1 m, (1 / (k : ℝ)) *
            (∑ j ∈ Finset.range (2 * m),
              Real.cos ((k : ℝ) * ((j : ℤ) - (i : ℤ) : ℝ) * Real.pi / (m : ℝ)) *
                f (kressLogNode m j)) -
        (Real.pi / (2 * (m : ℝ) ^ 2)) *
          (∑ j ∈ Finset.range (2 * m),
            Real.cos ((m : ℝ) * ((j : ℤ) - (i : ℤ) : ℝ) * Real.pi / (m : ℝ)) *
              f (kressLogNode m j)) := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [kressLogQuadrature_def]
  have hterm : ∀ j ∈ Finset.range (2 * m),
      kressLogWeight m ((j : ℤ) - (i : ℤ)) * f (kressLogNode m j) =
        (-(Real.pi / (m : ℝ)) *
            ∑ k ∈ Finset.Ico 1 m, (1 / (k : ℝ)) *
              (Real.cos ((k : ℝ) * ((j : ℤ) - (i : ℤ) : ℝ) * Real.pi / (m : ℝ)) *
                f (kressLogNode m j))) -
          (Real.pi / (2 * (m : ℝ) ^ 2)) *
            (Real.cos ((m : ℝ) * ((j : ℤ) - (i : ℤ) : ℝ) * Real.pi / (m : ℝ)) *
              f (kressLogNode m j)) := by
    intro j _
    rw [kressLogWeight_def, sub_mul]
    have hcos_m : (-1 : ℝ) ^ ((j : ℤ) - (i : ℤ)) =
        Real.cos ((m : ℝ) * ((j : ℤ) - (i : ℤ) : ℝ) * Real.pi / (m : ℝ)) := by
      rw [zpow_neg_one_eq_cos_mul_pi]
      congr 1
      push_cast
      field_simp [hmR]
    rw [hcos_m]
    congr 1
    · rw [mul_assoc, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
    · ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.mul_sum]

private lemma not_two_mul_dvd_of_lt {m : ℕ} {n : ℤ} (hlo : -(2 * (m : ℤ)) < n)
    (hhi : n < 2 * (m : ℤ)) (hne : n ≠ 0) : ¬ ((2 * (m : ℤ)) ∣ n) := by
  rintro ⟨q, rfl⟩
  have hq : q ≠ 0 := by intro h0; exact hne (by simp [h0])
  have h1 : q ≤ -1 ∨ 1 ≤ q := by omega
  rcases h1 with hle | hge <;> nlinarith

/-- Kress's logarithmic quadrature vanishes on every constant function for $m \ge 1$. -/
theorem kressLogQuadrature_const {m : ℕ} (hm : 1 ≤ m) (c : ℝ) (i : ℕ) :
    kressLogQuadrature m (fun _ ↦ c) i = 0 := by
  have hm0 : 0 < m := by omega
  rw [show (fun _ : ℝ ↦ c) = fun θ ↦ c * (Real.cos ((0 : ℕ) * θ)) by ext; simp,
    kressLogQuadrature_smul, kressLogQuadrature_expand hm0]
  have hIco : ∑ k ∈ Finset.Ico 1 m, (1 / (k : ℝ)) *
      (∑ j ∈ Finset.range (2 * m),
        Real.cos ((k : ℝ) * ((j : ℤ) - (i : ℤ) : ℝ) * Real.pi / (m : ℝ)) *
          Real.cos ((0 : ℕ) * kressLogNode m j)) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    rw [sum_cos_shift_mul_cos hm0 k 0 i]
    have hnd : ¬ ((2 * (m : ℤ)) ∣ (k : ℤ)) :=
      not_two_mul_dvd_of_lt (by omega) (by omega) (by omega)
    simp [hnd]
  have htop : ∑ j ∈ Finset.range (2 * m),
      Real.cos ((m : ℝ) * ((j : ℤ) - (i : ℤ) : ℝ) * Real.pi / (m : ℝ)) *
        Real.cos ((0 : ℕ) * kressLogNode m j) = 0 := by
    rw [sum_cos_shift_mul_cos hm0 m 0 i]
    have hnd : ¬ ((2 * (m : ℤ)) ∣ (m : ℤ)) :=
      not_two_mul_dvd_of_lt (by omega) (by omega) (by omega)
    simp [hnd]
  rw [hIco, htop]
  ring

/-- Exact discrete action of Kress's logarithmic quadrature on $\cos(r\theta)$ for $1 \le r \le m$:
$$
  \sum_{j=0}^{2m-1} q_{j - i} \cos(r \alpha_j) = -\frac{\pi}{r}\cos(r\alpha_i).
$$ -/
theorem kressLogQuadrature_cos {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) (i : ℕ) :
    kressLogQuadrature m (fun θ ↦ Real.cos ((r : ℝ) * θ)) i =
      -(Real.pi / (r : ℝ)) * Real.cos ((r : ℝ) * kressLogNode m i) := by
  have hm0 : 0 < m := by omega
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
  rw [kressLogQuadrature_expand hm0]
  by_cases hlt : r < m
  · have hIco : ∑ k ∈ Finset.Ico 1 m, (1 / (k : ℝ)) *
        (∑ j ∈ Finset.range (2 * m),
          Real.cos ((k : ℝ) * ((j : ℤ) - (i : ℤ) : ℝ) * Real.pi / (m : ℝ)) *
            Real.cos ((r : ℝ) * kressLogNode m j)) =
        ((m : ℝ) / (r : ℝ)) * Real.cos ((r : ℝ) * kressLogNode m i) := by
      rw [Finset.sum_eq_single r]
      · rw [sum_cos_shift_mul_cos hm0 r r i]
        have hsum_nd : ¬ ((2 * (m : ℤ)) ∣ ((r : ℤ) + (r : ℤ))) :=
          not_two_mul_dvd_of_lt (by omega) (by omega) (by omega)
        simp only [sub_self, dvd_zero, ↓reduceIte, hsum_nd, add_zero]
        ring
      · intro k hk hne
        rw [Finset.mem_Ico] at hk
        rw [sum_cos_shift_mul_cos hm0 k r i]
        have hsub_nd : ¬ ((2 * (m : ℤ)) ∣ ((k : ℤ) - (r : ℤ))) :=
          not_two_mul_dvd_of_lt (by omega) (by omega) (by omega)
        have hadd_nd : ¬ ((2 * (m : ℤ)) ∣ ((k : ℤ) + (r : ℤ))) :=
          not_two_mul_dvd_of_lt (by omega) (by omega) (by omega)
        simp [hsub_nd, hadd_nd]
      · intro hrnot
        exact absurd (Finset.mem_Ico.mpr ⟨hr1, hlt⟩) hrnot
    have htop : ∑ j ∈ Finset.range (2 * m),
        Real.cos ((m : ℝ) * ((j : ℤ) - (i : ℤ) : ℝ) * Real.pi / (m : ℝ)) *
          Real.cos ((r : ℝ) * kressLogNode m j) = 0 := by
      rw [sum_cos_shift_mul_cos hm0 m r i]
      have hsub_nd : ¬ ((2 * (m : ℤ)) ∣ ((m : ℤ) - (r : ℤ))) :=
        not_two_mul_dvd_of_lt (by omega) (by omega) (by omega)
      have hadd_nd : ¬ ((2 * (m : ℤ)) ∣ ((m : ℤ) + (r : ℤ))) :=
        not_two_mul_dvd_of_lt (by omega) (by omega) (by omega)
      simp [hsub_nd, hadd_nd]
    rw [hIco, htop]
    field_simp [hmR]
    ring
  · have hreq : r = m := by omega
    subst hreq
    have hIco : ∑ k ∈ Finset.Ico 1 r, (1 / (k : ℝ)) *
        (∑ j ∈ Finset.range (2 * r),
          Real.cos ((k : ℝ) * ((j : ℤ) - (i : ℤ) : ℝ) * Real.pi / (r : ℝ)) *
            Real.cos ((r : ℝ) * kressLogNode r j)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      rw [sum_cos_shift_mul_cos hm0 k r i]
      have hsub_nd : ¬ ((2 * (r : ℤ)) ∣ ((k : ℤ) - (r : ℤ))) :=
        not_two_mul_dvd_of_lt (by omega) (by omega) (by omega)
      have hadd_nd : ¬ ((2 * (r : ℤ)) ∣ ((k : ℤ) + (r : ℤ))) :=
        not_two_mul_dvd_of_lt (by omega) (by omega) (by omega)
      simp [hsub_nd, hadd_nd]
    have htop : ∑ j ∈ Finset.range (2 * r),
        Real.cos ((r : ℝ) * ((j : ℤ) - (i : ℤ) : ℝ) * Real.pi / (r : ℝ)) *
          Real.cos ((r : ℝ) * kressLogNode r j) =
        (2 * (r : ℝ)) * Real.cos ((r : ℝ) * kressLogNode r i) := by
      rw [sum_cos_shift_mul_cos hm0 r r i]
      have hadd : (2 * (r : ℤ)) ∣ ((r : ℤ) + (r : ℤ)) := ⟨1, by ring⟩
      simp only [sub_self, dvd_zero, ↓reduceIte, hadd]
      ring
    rw [hIco, htop]
    field_simp [hmR]
    ring

/-- Exact discrete action of Kress's logarithmic quadrature on $\sin(r\theta)$ for $1 \le r \le m$:
$$
  \sum_{j=0}^{2m-1} q_{j - i} \sin(r \alpha_j) = -\frac{\pi}{r}\sin(r\alpha_i).
$$ -/
theorem kressLogQuadrature_sin {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) (i : ℕ) :
    kressLogQuadrature m (fun θ ↦ Real.sin ((r : ℝ) * θ)) i =
      -(Real.pi / (r : ℝ)) * Real.sin ((r : ℝ) * kressLogNode m i) := by
  have hm0 : 0 < m := by omega
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
  by_cases hlt : r < m
  · rw [kressLogQuadrature_expand hm0]
    have hIco : ∑ k ∈ Finset.Ico 1 m, (1 / (k : ℝ)) *
        (∑ j ∈ Finset.range (2 * m),
          Real.cos ((k : ℝ) * ((j : ℤ) - (i : ℤ) : ℝ) * Real.pi / (m : ℝ)) *
            Real.sin ((r : ℝ) * kressLogNode m j)) =
        ((m : ℝ) / (r : ℝ)) * Real.sin ((r : ℝ) * kressLogNode m i) := by
      rw [Finset.sum_eq_single r]
      · rw [sum_cos_shift_mul_sin hm0 r r i]
        have hsum_nd : ¬ ((2 * (m : ℤ)) ∣ ((r : ℤ) + (r : ℤ))) :=
          not_two_mul_dvd_of_lt (by omega) (by omega) (by omega)
        simp only [sub_self, dvd_zero, ↓reduceIte, hsum_nd, sub_zero]
        ring
      · intro k hk hne
        rw [Finset.mem_Ico] at hk
        rw [sum_cos_shift_mul_sin hm0 k r i]
        have hsub_nd : ¬ ((2 * (m : ℤ)) ∣ ((k : ℤ) - (r : ℤ))) :=
          not_two_mul_dvd_of_lt (by omega) (by omega) (by omega)
        have hadd_nd : ¬ ((2 * (m : ℤ)) ∣ ((k : ℤ) + (r : ℤ))) :=
          not_two_mul_dvd_of_lt (by omega) (by omega) (by omega)
        simp [hsub_nd, hadd_nd]
      · intro hrnot
        exact absurd (Finset.mem_Ico.mpr ⟨hr1, hlt⟩) hrnot
    have htop : ∑ j ∈ Finset.range (2 * m),
        Real.cos ((m : ℝ) * ((j : ℤ) - (i : ℤ) : ℝ) * Real.pi / (m : ℝ)) *
          Real.sin ((r : ℝ) * kressLogNode m j) = 0 := by
      rw [sum_cos_shift_mul_sin hm0 m r i]
      have hsub_nd : ¬ ((2 * (m : ℤ)) ∣ ((m : ℤ) - (r : ℤ))) :=
        not_two_mul_dvd_of_lt (by omega) (by omega) (by omega)
      have hadd_nd : ¬ ((2 * (m : ℤ)) ∣ ((m : ℤ) + (r : ℤ))) :=
        not_two_mul_dvd_of_lt (by omega) (by omega) (by omega)
      simp [hsub_nd, hadd_nd]
    rw [hIco, htop]
    field_simp [hmR]
    ring
  · have hreq : r = m := by omega
    subst hreq
    have hsin_node : ∀ n : ℕ, Real.sin ((r : ℝ) * kressLogNode r n) = 0 := by
      intro n
      rw [kressLogNode_def, show (r : ℝ) * (Real.pi * (n : ℝ) / (r : ℝ)) = (n : ℝ) * Real.pi by
        field_simp [hmR]]
      exact Real.sin_nat_mul_pi n
    rw [kressLogQuadrature_def, hsin_node i, mul_zero]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hsin_node j, mul_zero]

end DiscreteOrthogonality

/-! ### 3. Continuous Logarithmic-Kernel Fourier Integrals -/

section ContinuousIntegrals

private lemma log_two_mul_abs_sin_eq (x : ℝ) :
    Real.log (2 * |Real.sin x|) = Real.log (2 * Real.sin x) := by
  have h : 2 * |Real.sin x| = |2 * Real.sin x| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [h, Real.log_abs]

private lemma periodic_log_two_mul_abs_sin_div_two :
    Function.Periodic (fun u : ℝ ↦ Real.log (2 * |Real.sin (u / 2)|)) (2 * Real.pi) := by
  intro u
  dsimp only
  have harg : (u + 2 * Real.pi) / 2 = u / 2 + Real.pi := by ring
  rw [harg, Real.sin_add_pi, abs_neg]

private lemma sin_two_mul_eq_sum_cos (r : ℕ) (t : ℝ) :
    Real.sin (2 * (r : ℝ) * t) =
      (∑ k ∈ Finset.range r, Real.cos ((2 * (k : ℝ) + 1) * t)) * (2 * Real.sin t) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, add_mul, ← ih]
    have hstep : Real.cos ((2 * (r : ℝ) + 1) * t) * (2 * Real.sin t) =
        Real.sin (2 * ((r + 1 : ℕ) : ℝ) * t) - Real.sin (2 * (r : ℝ) * t) := by
      have h := Real.two_mul_sin_mul_cos t ((2 * (r : ℝ) + 1) * t)
      have h1 : t + (2 * (r : ℝ) + 1) * t = 2 * ((r + 1 : ℕ) : ℝ) * t := by push_cast; ring
      have h2 : t - (2 * (r : ℝ) + 1) * t = -(2 * (r : ℝ) * t) := by ring
      rw [h1, h2, Real.sin_neg] at h
      linarith
    linarith

private lemma sum_cos_odd_mul_cos (r : ℕ) (t : ℝ) :
    2 * (∑ k ∈ Finset.range r, Real.cos ((2 * (k : ℝ) + 1) * t)) * Real.cos t =
      ∑ k ∈ Finset.range r,
        (Real.cos (2 * ((k + 1 : ℕ) : ℝ) * t) + Real.cos (2 * (k : ℝ) * t)) := by
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h := Real.two_mul_cos_mul_cos ((2 * (k : ℝ) + 1) * t) t
  have h1 : (2 * (k : ℝ) + 1) * t + t = 2 * ((k + 1 : ℕ) : ℝ) * t := by push_cast; ring
  have h2 : (2 * (k : ℝ) + 1) * t - t = 2 * (k : ℝ) * t := by ring
  rw [h1, h2] at h
  linarith

private lemma integral_cos_two_nat_mul_zero_pi (n : ℕ) :
    ∫ t in (0 : ℝ)..Real.pi, Real.cos (2 * (n : ℝ) * t) = if n = 0 then Real.pi else 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  · have h2n : (2 * (n : ℝ)) ≠ 0 := by positivity
    simp only [hn, ↓reduceIte]
    have h := intervalIntegral.integral_comp_mul_left (f := Real.cos) h2n
      (a := (0 : ℝ)) (b := Real.pi)
    simpa [mul_zero, integral_cos, Real.sin_nat_mul_pi,
      show 2 * (n : ℝ) * Real.pi = ((2 * n : ℕ) : ℝ) * Real.pi by push_cast; ring] using h

private lemma integral_sum_cos_even_zero_pi {r : ℕ} (hr : 1 ≤ r) :
    ∫ t in (0 : ℝ)..Real.pi,
        (∑ k ∈ Finset.range r,
          (Real.cos (2 * ((k + 1 : ℕ) : ℝ) * t) + Real.cos (2 * (k : ℝ) * t))) = Real.pi := by
  rw [intervalIntegral.integral_finsetSum]
  · have hterm : ∀ k ∈ Finset.range r,
        (∫ t in (0 : ℝ)..Real.pi,
            (Real.cos (2 * ((k + 1 : ℕ) : ℝ) * t) + Real.cos (2 * (k : ℝ) * t))) =
          if k = 0 then Real.pi else 0 := by
      intro k _
      have hc1 : IntervalIntegrable (fun t ↦ Real.cos (2 * ((k + 1 : ℕ) : ℝ) * t))
          volume 0 Real.pi :=
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
      have hc2 : IntervalIntegrable (fun t ↦ Real.cos (2 * (k : ℝ) * t)) volume 0 Real.pi :=
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hc1 hc2,
        integral_cos_two_nat_mul_zero_pi (k + 1), integral_cos_two_nat_mul_zero_pi k]
      simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [show 0 < r by omega]
  · intro k _
    exact ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).add
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _

/-- The logarithmic kernel $\theta \mapsto \log(2|\sin((\alpha - \theta)/2)|)$ is interval
integrable on every compact interval $[a, b]$. -/
theorem intervalIntegrable_log_two_mul_abs_sin_sub_div_two (α a b : ℝ) :
    IntervalIntegrable (fun θ ↦ Real.log (2 * |Real.sin ((α - θ) / 2)|)) volume a b := by
  have heq : (fun θ ↦ Real.log (2 * |Real.sin ((α - θ) / 2)|)) =
      Real.log ∘ (fun θ ↦ 2 * Real.sin ((α - θ) / 2)) := by
    ext θ
    exact log_two_mul_abs_sin_eq ((α - θ) / 2)
  rw [heq]
  have hlin : AnalyticOnNhd ℝ (fun θ ↦ (α - θ) / 2) (Set.uIcc a b) :=
    ((analyticOnNhd_const.sub analyticOnNhd_id).div analyticOnNhd_const fun _ _ ↦ by norm_num)
  have hsin : AnalyticOnNhd ℝ (fun θ ↦ 2 * Real.sin ((α - θ) / 2)) (Set.uIcc a b) :=
    analyticOnNhd_const.mul (Real.analyticOnNhd_sin.comp hlin (Set.mapsTo_univ _ _))
  exact hsin.meromorphicOn.intervalIntegrable_log

private lemma intervalIntegrable_log_two_mul_sin (a b : ℝ) :
    IntervalIntegrable (fun t ↦ Real.log (2 * Real.sin t)) volume a b := by
  have hsin : AnalyticOnNhd ℝ (fun t ↦ 2 * Real.sin t) (Set.uIcc a b) :=
    analyticOnNhd_const.mul Real.analyticOnNhd_sin
  exact hsin.meromorphicOn.intervalIntegrable_log

private lemma integral_cos_two_mul_log_two_mul_sin_zero_pi {r : ℕ} (hr : 1 ≤ r) :
    ∫ t in (0 : ℝ)..Real.pi, Real.cos (2 * (r : ℝ) * t) * Real.log (2 * Real.sin t) =
      -(Real.pi / (2 * (r : ℝ))) := by
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have h2r : (2 * (r : ℝ)) ≠ 0 := by positivity
  let S : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range r, Real.cos ((2 * (k : ℝ) + 1) * t)
  let F : ℝ → ℝ := fun t ↦
    (1 / (2 * (r : ℝ))) * S t * ((2 * Real.sin t) * Real.log (2 * Real.sin t))
  let G : ℝ → ℝ := fun t ↦
    ∑ k ∈ Finset.range r, (Real.cos (2 * ((k + 1 : ℕ) : ℝ) * t) + Real.cos (2 * (k : ℝ) * t))
  let F' : ℝ → ℝ := fun t ↦
    Real.cos (2 * (r : ℝ) * t) * Real.log (2 * Real.sin t) + (1 / (2 * (r : ℝ))) * G t
  have hF_eq : ∀ t : ℝ,
      F t = (Real.sin (2 * (r : ℝ) * t) / (2 * (r : ℝ))) * Real.log (2 * Real.sin t) := by
    intro t
    simp only [F, S]
    rw [sin_two_mul_eq_sum_cos r t]
    ring
  have hS_cont : Continuous S :=
    continuous_finsetSum _ fun k _ ↦
      Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hF_cont : ContinuousOn F (Set.Icc 0 Real.pi) :=
    (((continuous_const.mul hS_cont).mul
      (Real.continuous_mul_log.comp (continuous_const.mul Real.continuous_sin)))).continuousOn
  have hF_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) Real.pi, HasDerivAt F (F' t) t := by
    intro t ht
    have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
    have h2sin_ne : 2 * Real.sin t ≠ 0 := by positivity
    have h1 : HasDerivAt (fun x ↦ Real.sin (2 * (r : ℝ) * x) / (2 * (r : ℝ)))
        (Real.cos (2 * (r : ℝ) * t)) t := by
      have ha : HasDerivAt (fun x ↦ 2 * (r : ℝ) * x) (2 * (r : ℝ)) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * (r : ℝ))
      have hb : HasDerivAt (fun x ↦ Real.sin (2 * (r : ℝ) * x))
          (Real.cos (2 * (r : ℝ) * t) * (2 * (r : ℝ))) t :=
        (Real.hasDerivAt_sin (2 * (r : ℝ) * t)).comp t ha
      have hc := hb.div_const (2 * (r : ℝ))
      rwa [mul_div_cancel_right₀ _ h2r] at hc
    have h2 : HasDerivAt (fun x ↦ Real.log (2 * Real.sin x)) (Real.cos t / Real.sin t) t := by
      have ha : HasDerivAt (fun x ↦ 2 * Real.sin x) (2 * Real.cos t) t :=
        (Real.hasDerivAt_sin t).const_mul 2
      have hb := ha.log h2sin_ne
      convert hb using 1
      field_simp [hsin_pos.ne']
    have hprod : HasDerivAt
        (fun x ↦ (Real.sin (2 * (r : ℝ) * x) / (2 * (r : ℝ))) * Real.log (2 * Real.sin x))
        (Real.cos (2 * (r : ℝ) * t) * Real.log (2 * Real.sin t) +
          (Real.sin (2 * (r : ℝ) * t) / (2 * (r : ℝ))) * (Real.cos t / Real.sin t)) t :=
      h1.mul h2
    have hF_eq_fn : F = fun x ↦
        (Real.sin (2 * (r : ℝ) * x) / (2 * (r : ℝ))) * Real.log (2 * Real.sin x) :=
      funext hF_eq
    rw [hF_eq_fn]
    have hmul : (Real.sin (2 * (r : ℝ) * t) / (2 * (r : ℝ))) * (Real.cos t / Real.sin t) =
        (1 / (2 * (r : ℝ))) * G t := by
      have hsin_eq : Real.sin (2 * (r : ℝ) * t) = S t * (2 * Real.sin t) :=
        sin_two_mul_eq_sum_cos r t
      have hG_eq : G t = 2 * S t * Real.cos t := (sum_cos_odd_mul_cos r t).symm
      rw [hsin_eq, hG_eq]
      field_simp [h2r, hsin_pos.ne']
    simpa only [F', hmul] using hprod
  have hI1 : IntervalIntegrable (fun t ↦ Real.cos (2 * (r : ℝ) * t) * Real.log (2 * Real.sin t))
      volume 0 Real.pi :=
    (intervalIntegrable_log_two_mul_sin 0 Real.pi).continuousOn_mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
  have hI2 : IntervalIntegrable (fun t ↦ (1 / (2 * (r : ℝ))) * G t) volume 0 Real.pi :=
    (continuous_const.mul (continuous_finsetSum _ fun k _ ↦
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).add
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le hF_cont
    hF_deriv (hI1.add hI2)
  have hF0 : F 0 = 0 := by simp [F]
  have hFpi : F Real.pi = 0 := by simp [F]
  rw [hF0, hFpi, sub_self] at hFTC
  have hsplit : (∫ t in (0 : ℝ)..Real.pi, F' t) =
      (∫ t in (0 : ℝ)..Real.pi, Real.cos (2 * (r : ℝ) * t) * Real.log (2 * Real.sin t)) +
        (1 / (2 * (r : ℝ))) * (∫ t in (0 : ℝ)..Real.pi, G t) := by
    rw [intervalIntegral.integral_add hI1 hI2, intervalIntegral.integral_const_mul]
  rw [hsplit, integral_sum_cos_even_zero_pi hr] at hFTC
  have hpi : 1 / (2 * (r : ℝ)) * Real.pi = Real.pi / (2 * (r : ℝ)) := by ring
  linarith

private lemma integral_cos_mul_log_two_mul_abs_sin_div_two {r : ℕ} (hr : 1 ≤ r) :
    ∫ u in (0 : ℝ)..(2 * Real.pi),
        Real.cos ((r : ℝ) * u) * Real.log (2 * |Real.sin (u / 2)|) =
      -(Real.pi / (r : ℝ)) := by
  have hsub := intervalIntegral.integral_comp_mul_left
    (f := fun u ↦ Real.cos ((r : ℝ) * u) * Real.log (2 * |Real.sin (u / 2)|))
    (a := (0 : ℝ)) (b := Real.pi) (two_ne_zero (α := ℝ))
  simp only [mul_zero, smul_eq_mul] at hsub
  have hinner : (∫ t in (0 : ℝ)..Real.pi,
      Real.cos ((r : ℝ) * (2 * t)) * Real.log (2 * |Real.sin (2 * t / 2)|)) =
      -(Real.pi / (2 * (r : ℝ))) := by
    have hfn : ∀ t : ℝ,
        Real.cos ((r : ℝ) * (2 * t)) * Real.log (2 * |Real.sin (2 * t / 2)|) =
          Real.cos (2 * (r : ℝ) * t) * Real.log (2 * Real.sin t) := by
      intro t
      rw [show (r : ℝ) * (2 * t) = 2 * (r : ℝ) * t by ring,
        show (2 * t / 2 : ℝ) = t by ring, log_two_mul_abs_sin_eq]
    simp_rw [hfn]
    exact integral_cos_two_mul_log_two_mul_sin_zero_pi hr
  rw [hinner] at hsub
  have hpi : Real.pi / (2 * (r : ℝ)) = 2⁻¹ * (Real.pi / (r : ℝ)) := by ring
  linarith

private lemma integral_sin_mul_log_two_mul_abs_sin_div_two (r : ℕ) :
    ∫ u in (0 : ℝ)..(2 * Real.pi),
        Real.sin ((r : ℝ) * u) * Real.log (2 * |Real.sin (u / 2)|) = 0 := by
  let g : ℝ → ℝ := fun u ↦ Real.sin ((r : ℝ) * u) * Real.log (2 * |Real.sin (u / 2)|)
  have hsym : ∀ u : ℝ, g (2 * Real.pi - u) = -g u := by
    intro u
    simp only [g]
    have h1 : (r : ℝ) * (2 * Real.pi - u) = (r : ℕ) * (2 * Real.pi) - (r : ℝ) * u := by ring
    have hsin : Real.sin ((r : ℝ) * (2 * Real.pi - u)) = -Real.sin ((r : ℝ) * u) := by
      rw [h1, sub_eq_add_neg, add_comm, Real.sin_add_nat_mul_two_pi, Real.sin_neg]
    have h2 : (2 * Real.pi - u) / 2 = Real.pi - u / 2 := by ring
    rw [hsin, h2, Real.sin_pi_sub]
    ring
  have hcomp := intervalIntegral.integral_comp_sub_left g (2 * Real.pi) (a := (0 : ℝ))
    (b := 2 * Real.pi)
  simp only [sub_self, sub_zero] at hcomp
  have hneg : (∫ u in (0 : ℝ)..(2 * Real.pi), g (2 * Real.pi - u)) =
      -(∫ u in (0 : ℝ)..(2 * Real.pi), g u) := by
    simp_rw [hsym, intervalIntegral.integral_neg]
  linarith

/-- The periodic integral of the logarithmic kernel $\log(2|\sin((\alpha - \theta)/2)|)$ over
$[0, 2\pi]$ vanishes identically for every $\alpha \in \mathbb{R}$. -/
theorem integral_log_two_mul_abs_sin_sub_div_two (α : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log (2 * |Real.sin ((α - θ) / 2)|) = 0 := by
  let k : ℝ → ℝ := fun u ↦ Real.log (2 * |Real.sin (u / 2)|)
  have hshift : (∫ θ in (0 : ℝ)..(2 * Real.pi), k (α - θ)) =
      ∫ u in (0 : ℝ)..(2 * Real.pi), k u := by
    rw [intervalIntegral.integral_comp_sub_left k α, sub_zero,
      show α = (α - 2 * Real.pi) + 2 * Real.pi by ring]
    simpa [zero_add] using
      periodic_log_two_mul_abs_sin_div_two.intervalIntegral_add_eq (α - 2 * Real.pi) 0
  rw [show (fun θ ↦ Real.log (2 * |Real.sin ((α - θ) / 2)|)) = fun θ ↦ k (α - θ) from rfl, hshift]
  have hsub := intervalIntegral.integral_comp_mul_left k (a := (0 : ℝ)) (b := Real.pi)
    (two_ne_zero (α := ℝ))
  simp only [mul_zero, smul_eq_mul] at hsub
  have hzero_pi : (∫ t in (0 : ℝ)..Real.pi, k (2 * t)) = 0 := by
    have hcongr : ∀ t ∈ Set.Ioo (0 : ℝ) Real.pi,
        k (2 * t) = Real.log 2 + Real.log (Real.sin t) := by
      intro t ht
      have hpos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
      simp only [k, show (2 * t / 2 : ℝ) = t by ring, abs_of_pos hpos]
      exact Real.log_mul (by norm_num) hpos.ne'
    have hEq : (∫ t in (0 : ℝ)..Real.pi, k (2 * t)) =
        ∫ t in (0 : ℝ)..Real.pi, (Real.log 2 + Real.log (Real.sin t)) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ t ∂volume, t ≠ Real.pi := by simp [ae_iff]
      filter_upwards [hne] with t ht hmem
      rw [Set.uIoc_of_le Real.pi_pos.le] at hmem
      exact hcongr t ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩
    have hlogsin : IntervalIntegrable (fun t ↦ Real.log (Real.sin t)) volume 0 Real.pi :=
      intervalIntegrable_log_sin
    rw [hEq, intervalIntegral.integral_add intervalIntegrable_const hlogsin,
      intervalIntegral.integral_const, smul_eq_mul, integral_log_sin_zero_pi]
    ring
  rw [hzero_pi] at hsub
  linarith

/-- Exact continuous Fourier cosine moment of the logarithmic kernel for every $r \ge 1$:
$$
  \int_0^{2\pi} \cos(r\theta)\,
    \log\bigl(2\bigl|\sin((\alpha - \theta)/2)\bigr|\bigr)\,\mathrm{d}\theta
  = -\frac{\pi}{r}\cos(r\alpha).
$$ -/
theorem integral_cos_mul_log_two_mul_abs_sin_sub_div_two {r : ℕ} (hr : 1 ≤ r) (α : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.cos ((r : ℝ) * θ) * Real.log (2 * |Real.sin ((α - θ) / 2)|) =
      -(Real.pi / (r : ℝ)) * Real.cos ((r : ℝ) * α) := by
  let k : ℝ → ℝ := fun u ↦ Real.log (2 * |Real.sin (u / 2)|)
  let h : ℝ → ℝ := fun u ↦ Real.cos ((r : ℝ) * (α - u)) * k u
  have hper : Function.Periodic h (2 * Real.pi) := by
    intro u
    simp only [h]
    have hcos : Real.cos ((r : ℝ) * (α - (u + 2 * Real.pi))) = Real.cos ((r : ℝ) * (α - u)) := by
      have harg : (r : ℝ) * (α - (u + 2 * Real.pi)) =
          (r : ℝ) * (α - u) + (-(r : ℤ) : ℤ) * (2 * Real.pi) := by push_cast; ring
      rw [harg, Real.cos_add_int_mul_two_pi]
    have hkper : k (u + 2 * Real.pi) = k u := periodic_log_two_mul_abs_sin_div_two u
    rw [hcos, hkper]
  have hshift : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.cos ((r : ℝ) * θ) * Real.log (2 * |Real.sin ((α - θ) / 2)|)) =
      ∫ u in (0 : ℝ)..(2 * Real.pi), h u := by
    have hcomp := intervalIntegral.integral_comp_sub_left h α (a := (0 : ℝ)) (b := 2 * Real.pi)
    simp only [sub_zero] at hcomp
    have hfun : (fun θ ↦ h (α - θ)) =
        fun θ ↦ Real.cos ((r : ℝ) * θ) * Real.log (2 * |Real.sin ((α - θ) / 2)|) := by
      ext θ; simp [h, k]
    rw [hfun] at hcomp
    rw [hcomp, show α = (α - 2 * Real.pi) + 2 * Real.pi by ring]
    simpa [zero_add] using hper.intervalIntegral_add_eq (α - 2 * Real.pi) 0
  rw [hshift]
  have hexpand : ∀ u : ℝ, h u =
      Real.cos ((r : ℝ) * α) * (Real.cos ((r : ℝ) * u) * k u) +
        Real.sin ((r : ℝ) * α) * (Real.sin ((r : ℝ) * u) * k u) := by
    intro u
    simp only [h]
    rw [mul_sub, Real.cos_sub]
    ring
  simp_rw [hexpand]
  have hkint : IntervalIntegrable k volume 0 (2 * Real.pi) := by
    have h0 := intervalIntegrable_log_two_mul_abs_sin_sub_div_two 0 0 (2 * Real.pi)
    refine h0.congr fun u _ ↦ ?_
    simp [k, neg_div, Real.sin_neg, abs_neg]
  have hcint : IntervalIntegrable (fun u ↦ Real.cos ((r : ℝ) * u) * k u) volume 0 (2 * Real.pi) :=
    hkint.continuousOn_mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
  have hsint : IntervalIntegrable (fun u ↦ Real.sin ((r : ℝ) * u) * k u) volume 0 (2 * Real.pi) :=
    hkint.continuousOn_mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
  rw [intervalIntegral.integral_add (hcint.const_mul _) (hsint.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_mul_log_two_mul_abs_sin_div_two hr,
    integral_sin_mul_log_two_mul_abs_sin_div_two r]
  ring

/-- Exact continuous Fourier sine moment of the logarithmic kernel for every $r \ge 1$:
$$
  \int_0^{2\pi} \sin(r\theta)\,
    \log\bigl(2\bigl|\sin((\alpha - \theta)/2)\bigr|\bigr)\,\mathrm{d}\theta
  = -\frac{\pi}{r}\sin(r\alpha).
$$ -/
theorem integral_sin_mul_log_two_mul_abs_sin_sub_div_two {r : ℕ} (hr : 1 ≤ r) (α : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.sin ((r : ℝ) * θ) * Real.log (2 * |Real.sin ((α - θ) / 2)|) =
      -(Real.pi / (r : ℝ)) * Real.sin ((r : ℝ) * α) := by
  let k : ℝ → ℝ := fun u ↦ Real.log (2 * |Real.sin (u / 2)|)
  let h : ℝ → ℝ := fun u ↦ Real.sin ((r : ℝ) * (α - u)) * k u
  have hper : Function.Periodic h (2 * Real.pi) := by
    intro u
    simp only [h]
    have hsin : Real.sin ((r : ℝ) * (α - (u + 2 * Real.pi))) = Real.sin ((r : ℝ) * (α - u)) := by
      have harg : (r : ℝ) * (α - (u + 2 * Real.pi)) =
          (r : ℝ) * (α - u) + (-(r : ℤ) : ℤ) * (2 * Real.pi) := by push_cast; ring
      rw [harg, Real.sin_add_int_mul_two_pi]
    have hkper : k (u + 2 * Real.pi) = k u := periodic_log_two_mul_abs_sin_div_two u
    rw [hsin, hkper]
  have hshift : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.sin ((r : ℝ) * θ) * Real.log (2 * |Real.sin ((α - θ) / 2)|)) =
      ∫ u in (0 : ℝ)..(2 * Real.pi), h u := by
    have hcomp := intervalIntegral.integral_comp_sub_left h α (a := (0 : ℝ)) (b := 2 * Real.pi)
    simp only [sub_zero] at hcomp
    have hfun : (fun θ ↦ h (α - θ)) =
        fun θ ↦ Real.sin ((r : ℝ) * θ) * Real.log (2 * |Real.sin ((α - θ) / 2)|) := by
      ext θ; simp [h, k]
    rw [hfun] at hcomp
    rw [hcomp, show α = (α - 2 * Real.pi) + 2 * Real.pi by ring]
    simpa [zero_add] using hper.intervalIntegral_add_eq (α - 2 * Real.pi) 0
  rw [hshift]
  have hexpand : ∀ u : ℝ, h u =
      Real.sin ((r : ℝ) * α) * (Real.cos ((r : ℝ) * u) * k u) -
        Real.cos ((r : ℝ) * α) * (Real.sin ((r : ℝ) * u) * k u) := by
    intro u
    simp only [h]
    rw [mul_sub, Real.sin_sub]
    ring
  simp_rw [hexpand]
  have hkint : IntervalIntegrable k volume 0 (2 * Real.pi) := by
    have h0 := intervalIntegrable_log_two_mul_abs_sin_sub_div_two 0 0 (2 * Real.pi)
    refine h0.congr fun u _ ↦ ?_
    simp [k, neg_div, Real.sin_neg, abs_neg]
  have hcint : IntervalIntegrable (fun u ↦ Real.cos ((r : ℝ) * u) * k u) volume 0 (2 * Real.pi) :=
    hkint.continuousOn_mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
  have hsint : IntervalIntegrable (fun u ↦ Real.sin ((r : ℝ) * u) * k u) volume 0 (2 * Real.pi) :=
    hkint.continuousOn_mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
  rw [intervalIntegral.integral_sub (hcint.const_mul _) (hsint.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_mul_log_two_mul_abs_sin_div_two hr,
    integral_sin_mul_log_two_mul_abs_sin_div_two r]
  ring

end ContinuousIntegrals

/-! ### 4. Kress's Exactness Theorem on Trigonometric Polynomials of Degree $\le m$ -/

section Exactness

/-- Exactness of Kress's logarithmic quadrature on constant functions for $m \ge 1$. -/
theorem kressLogQuadrature_eq_integral_const {m : ℕ} (hm : 1 ≤ m) (c : ℝ) (i : ℕ) :
    kressLogQuadrature m (fun _ ↦ c) i =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        c * Real.log (2 * |Real.sin ((kressLogNode m i - θ) / 2)|) := by
  rw [kressLogQuadrature_const hm, intervalIntegral.integral_const_mul,
    integral_log_two_mul_abs_sin_sub_div_two, mul_zero]

/-- Exactness of Kress's logarithmic quadrature on $\cos(r\theta)$ for $1 \le r \le m$. -/
theorem kressLogQuadrature_eq_integral_cos {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) (i : ℕ) :
    kressLogQuadrature m (fun θ ↦ Real.cos ((r : ℝ) * θ)) i =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.cos ((r : ℝ) * θ) * Real.log (2 * |Real.sin ((kressLogNode m i - θ) / 2)|) := by
  rw [kressLogQuadrature_cos hr1 hrm i,
    integral_cos_mul_log_two_mul_abs_sin_sub_div_two hr1 (kressLogNode m i)]

/-- Exactness of Kress's logarithmic quadrature on $\sin(r\theta)$ for $1 \le r \le m$. -/
theorem kressLogQuadrature_eq_integral_sin {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) (i : ℕ) :
    kressLogQuadrature m (fun θ ↦ Real.sin ((r : ℝ) * θ)) i =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.sin ((r : ℝ) * θ) * Real.log (2 * |Real.sin ((kressLogNode m i - θ) / 2)|) := by
  rw [kressLogQuadrature_sin hr1 hrm i,
    integral_sin_mul_log_two_mul_abs_sin_sub_div_two hr1 (kressLogNode m i)]

/-- **Kress (1995) exactness theorem**: for $m \ge 1$ and any trigonometric polynomial
$f(\theta) = a_0 + \sum_{r=1}^m (a_r \cos(r\theta) + b_r \sin(r\theta))$ of degree at most $m$,
Kress's $2m$-point logarithmic quadrature rule integrates
$f(\theta)\log(2|\sin((\alpha_i - \theta)/2)|)$ over $[0, 2\pi]$ with zero error. -/
theorem kressLogQuadrature_eq_integral_trigPoly {m : ℕ} (hm : 1 ≤ m)
    (a₀ : ℝ) (a b : ℕ → ℝ) (i : ℕ) :
    kressLogQuadrature m
        (fun θ ↦ a₀ + ∑ r ∈ Finset.Icc 1 m,
          (a r * Real.cos ((r : ℝ) * θ) + b r * Real.sin ((r : ℝ) * θ))) i =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (a₀ + ∑ r ∈ Finset.Icc 1 m,
          (a r * Real.cos ((r : ℝ) * θ) + b r * Real.sin ((r : ℝ) * θ))) *
          Real.log (2 * |Real.sin ((kressLogNode m i - θ) / 2)|) := by
  let K : ℝ → ℝ := fun θ ↦ Real.log (2 * |Real.sin ((kressLogNode m i - θ) / 2)|)
  have hK : IntervalIntegrable K volume 0 (2 * Real.pi) :=
    intervalIntegrable_log_two_mul_abs_sin_sub_div_two (kressLogNode m i) 0 (2 * Real.pi)
  have hcos_int : ∀ r : ℕ,
      IntervalIntegrable (fun θ ↦ a r * Real.cos ((r : ℝ) * θ) * K θ) volume 0 (2 * Real.pi) :=
    fun r ↦ hK.continuousOn_mul
      (continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).continuousOn
  have hsin_int : ∀ r : ℕ,
      IntervalIntegrable (fun θ ↦ b r * Real.sin ((r : ℝ) * θ) * K θ) volume 0 (2 * Real.pi) :=
    fun r ↦ hK.continuousOn_mul
      (continuous_const.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))).continuousOn
  have hsum_int : IntervalIntegrable
      (fun θ ↦ (∑ r ∈ Finset.Icc 1 m,
        (a r * Real.cos ((r : ℝ) * θ) + b r * Real.sin ((r : ℝ) * θ))) * K θ)
      volume 0 (2 * Real.pi) :=
    hK.continuousOn_mul (continuous_finsetSum _ fun r _ ↦
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).add
      (continuous_const.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).continuousOn
  rw [kressLogQuadrature_add, kressLogQuadrature_finset_sum]
  have hLHS_terms : ∀ r ∈ Finset.Icc 1 m,
      kressLogQuadrature m
          (fun θ ↦ a r * Real.cos ((r : ℝ) * θ) + b r * Real.sin ((r : ℝ) * θ)) i =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (a r * Real.cos ((r : ℝ) * θ) + b r * Real.sin ((r : ℝ) * θ)) * K θ := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    rw [kressLogQuadrature_add, kressLogQuadrature_smul, kressLogQuadrature_smul,
      kressLogQuadrature_eq_integral_cos hr.1 hr.2 i,
      kressLogQuadrature_eq_integral_sin hr.1 hr.2 i,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    simp_rw [← mul_assoc]
    rw [← intervalIntegral.integral_add (hcos_int r) (hsin_int r)]
    refine intervalIntegral.integral_congr fun θ _ ↦ by ring
  rw [kressLogQuadrature_eq_integral_const hm a₀ i, Finset.sum_congr rfl hLHS_terms]
  have hRHS_sum : (∑ r ∈ Finset.Icc 1 m,
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (a r * Real.cos ((r : ℝ) * θ) + b r * Real.sin ((r : ℝ) * θ)) * K θ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (∑ r ∈ Finset.Icc 1 m,
          (a r * Real.cos ((r : ℝ) * θ) + b r * Real.sin ((r : ℝ) * θ))) * K θ := by
    rw [← intervalIntegral.integral_finsetSum]
    · refine intervalIntegral.integral_congr fun θ _ ↦ by rw [Finset.sum_mul]
    · intro r _
      simpa only [add_mul] using (hcos_int r).add (hsin_int r)
  rw [hRHS_sum, ← intervalIntegral.integral_add (hK.const_mul a₀) hsum_int]
  refine intervalIntegral.integral_congr fun θ _ ↦ by ring

private lemma sum_Icc_shift_up (d : ℕ) (g f : ℕ → ℝ) (hg : ∀ r, ¬ (1 ≤ r ∧ r ≤ d) → g r = 0) :
    (∑ r ∈ Finset.Icc 1 d, g r * f (r + 1)) =
      ∑ r ∈ Finset.Icc 1 (d + 1), g (r - 1) * f r := by
  have hsplit : Finset.Icc 1 (d + 1) = insert 1 (Finset.Icc 2 (d + 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), hg 0 (by omega), zero_mul, zero_add]
  refine Finset.sum_bij (fun r _ ↦ r + 1)
    (fun r hr ↦ by rw [Finset.mem_Icc] at hr ⊢; omega)
    (fun r₁ _ r₂ _ h ↦ by omega)
    (fun r hr ↦ ⟨r - 1, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hr; omega), by
      rw [Finset.mem_Icc] at hr; omega⟩)
    (fun r _ ↦ by simp)

private lemma sum_Icc_shift_dn (d : ℕ) (g f : ℕ → ℝ) (hg : ∀ r, ¬ (1 ≤ r ∧ r ≤ d) → g r = 0) :
    (∑ r ∈ Finset.Icc 1 d, g r * f (r - 1)) =
      g 1 * f 0 + ∑ r ∈ Finset.Icc 1 (d + 1), g (r + 1) * f r := by
  by_cases hd0 : d = 0
  · subst hd0
    simp [hg 1 (by omega), hg 2 (by omega)]
  · have h1 : Finset.Icc 1 d = insert 1 (Finset.Icc 2 d) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h2 : Finset.Icc 1 (d + 1) =
        Finset.Icc 1 (d - 1) ∪ Finset.Icc d (d + 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [h1, Finset.sum_insert (by simp), h2, Finset.sum_union
      (Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
        rw [Finset.mem_Icc] at hx₁ hx₂; omega)]
    have htail : ∑ r ∈ Finset.Icc d (d + 1), g (r + 1) * f r = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        rw [Finset.mem_Icc] at hr
        rw [hg (r + 1) (by omega), zero_mul]
    rw [htail, add_zero]
    congr 1
    refine Finset.sum_bij (fun r _ ↦ r - 1)
      (fun r hr ↦ by rw [Finset.mem_Icc] at hr ⊢; omega)
      (fun r₁ hr₁ r₂ hr₂ h ↦ by rw [Finset.mem_Icc] at hr₁ hr₂; omega)
      (fun r hr ↦ ⟨r + 1, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hr; omega), by omega⟩)
      (fun r hr ↦ by rw [Finset.mem_Icc] at hr; congr 2; omega)

private lemma trigPoly_exact_of_monomial :
    ∀ d a b : ℕ, a + b ≤ d →
      ∃ (a₀ : ℝ) (ac as : ℕ → ℝ), ∀ θ : ℝ,
        Real.cos θ ^ a * Real.sin θ ^ b =
          a₀ + ∑ r ∈ Finset.Icc 1 d,
            (ac r * Real.cos ((r : ℝ) * θ) + as r * Real.sin ((r : ℝ) * θ))
  | 0, a, b, hab => by
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    exact ⟨1, 0, 0, fun θ ↦ by simp⟩
  | d + 1, a, b, hab => by
    have mul_cos_step :
        ∀ (w : ℝ → ℝ),
          (∃ (a₀ : ℝ) (ac as : ℕ → ℝ), ∀ θ : ℝ,
            w θ = a₀ + ∑ r ∈ Finset.Icc 1 d,
              (ac r * Real.cos ((r : ℝ) * θ) + as r * Real.sin ((r : ℝ) * θ))) →
          ∃ (a₀' : ℝ) (ac' as' : ℕ → ℝ), ∀ θ : ℝ,
            w θ * Real.cos θ = a₀' + ∑ r ∈ Finset.Icc 1 (d + 1),
              (ac' r * Real.cos ((r : ℝ) * θ) + as' r * Real.sin ((r : ℝ) * θ)) := by
      rintro w ⟨a₀, ac, as, hw⟩
      let ac_e : ℕ → ℝ := fun r ↦ if 1 ≤ r ∧ r ≤ d then ac r else 0
      let as_e : ℕ → ℝ := fun r ↦ if 1 ≤ r ∧ r ≤ d then as r else 0
      refine ⟨ac_e 1 / 2,
        fun r ↦ (if r = 1 then a₀ else 0) + ac_e (r - 1) / 2 + ac_e (r + 1) / 2,
        fun r ↦ as_e (r - 1) / 2 + as_e (r + 1) / 2, fun θ ↦ ?_⟩
      have hterm : ∀ r ∈ Finset.Icc 1 d,
          (ac r * Real.cos ((r : ℝ) * θ) + as r * Real.sin ((r : ℝ) * θ)) * Real.cos θ =
            (ac_e r / 2) * Real.cos (((r + 1 : ℕ) : ℝ) * θ) +
            (ac_e r / 2) * Real.cos (((r - 1 : ℕ) : ℝ) * θ) +
            (as_e r / 2) * Real.sin (((r + 1 : ℕ) : ℝ) * θ) +
            (as_e r / 2) * Real.sin (((r - 1 : ℕ) : ℝ) * θ) := by
        intro r hr
        rw [Finset.mem_Icc] at hr
        have hce : ac_e r = ac r := by simp [ac_e, hr]
        have hse : as_e r = as r := by simp [as_e, hr]
        have hcc := Real.two_mul_cos_mul_cos ((r : ℝ) * θ) θ
        have hsc := Real.two_mul_sin_mul_cos ((r : ℝ) * θ) θ
        have h1 : (r : ℝ) * θ + θ = ((r + 1 : ℕ) : ℝ) * θ := by push_cast; ring
        have h2 : (r : ℝ) * θ - θ = ((r - 1 : ℕ) : ℝ) * θ := by
          rw [Nat.cast_sub hr.1]; push_cast; ring
        rw [h1, h2] at hcc hsc
        rw [hce, hse]
        linear_combination (ac r / 2) * hcc + (as r / 2) * hsc
      have hac0 : ∀ r, ¬ (1 ≤ r ∧ r ≤ d) → ac_e r / 2 = 0 := fun r hr ↦ by simp [ac_e, hr]
      have has0 : ∀ r, ¬ (1 ≤ r ∧ r ≤ d) → as_e r / 2 = 0 := fun r hr ↦ by simp [as_e, hr]
      rw [hw θ, add_mul, Finset.sum_mul, Finset.sum_congr rfl hterm]
      simp only [Finset.sum_add_distrib]
      rw [sum_Icc_shift_up d (fun r ↦ ac_e r / 2) (fun r ↦ Real.cos ((r : ℝ) * θ)) hac0,
        sum_Icc_shift_dn d (fun r ↦ ac_e r / 2) (fun r ↦ Real.cos ((r : ℝ) * θ)) hac0,
        sum_Icc_shift_up d (fun r ↦ as_e r / 2) (fun r ↦ Real.sin ((r : ℝ) * θ)) has0,
        sum_Icc_shift_dn d (fun r ↦ as_e r / 2) (fun r ↦ Real.sin ((r : ℝ) * θ)) has0]
      have ha₀_sum : a₀ * Real.cos θ =
          ∑ r ∈ Finset.Icc 1 (d + 1), (if r = 1 then a₀ else 0) * Real.cos ((r : ℝ) * θ) := by
        rw [Finset.sum_eq_single 1]
        · simp
        · intro r _ hne; simp [hne]
        · intro h1; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) h1
      simp only [Nat.cast_zero, zero_mul, Real.cos_zero, Real.sin_zero, mul_one, mul_zero,
        zero_add]
      rw [ha₀_sum]
      set S0 := ∑ r ∈ Finset.Icc 1 (d + 1), (if r = 1 then a₀ else 0) * Real.cos ((r : ℝ) * θ)
      set S1 := ∑ r ∈ Finset.Icc 1 (d + 1), ac_e (r - 1) / 2 * Real.cos ((r : ℝ) * θ)
      set S2 := ∑ r ∈ Finset.Icc 1 (d + 1), ac_e (r + 1) / 2 * Real.cos ((r : ℝ) * θ)
      set S3 := ∑ r ∈ Finset.Icc 1 (d + 1), as_e (r - 1) / 2 * Real.sin ((r : ℝ) * θ)
      set S4 := ∑ r ∈ Finset.Icc 1 (d + 1), as_e (r + 1) / 2 * Real.sin ((r : ℝ) * θ)
      have hcomb : S0 + S1 + S2 + S3 + S4 =
          ∑ r ∈ Finset.Icc 1 (d + 1),
            (((if r = 1 then a₀ else 0) + ac_e (r - 1) / 2 + ac_e (r + 1) / 2) *
              Real.cos ((r : ℝ) * θ) +
            (as_e (r - 1) / 2 + as_e (r + 1) / 2) * Real.sin ((r : ℝ) * θ)) := by
        simp only [S0, S1, S2, S3, S4, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      rw [Finset.sum_add_distrib] at hcomb
      linarith
    have mul_sin_step :
        ∀ (w : ℝ → ℝ),
          (∃ (a₀ : ℝ) (ac as : ℕ → ℝ), ∀ θ : ℝ,
            w θ = a₀ + ∑ r ∈ Finset.Icc 1 d,
              (ac r * Real.cos ((r : ℝ) * θ) + as r * Real.sin ((r : ℝ) * θ))) →
          ∃ (a₀' : ℝ) (ac' as' : ℕ → ℝ), ∀ θ : ℝ,
            w θ * Real.sin θ = a₀' + ∑ r ∈ Finset.Icc 1 (d + 1),
              (ac' r * Real.cos ((r : ℝ) * θ) + as' r * Real.sin ((r : ℝ) * θ)) := by
      rintro w ⟨a₀, ac, as, hw⟩
      let ac_e : ℕ → ℝ := fun r ↦ if 1 ≤ r ∧ r ≤ d then ac r else 0
      let as_e : ℕ → ℝ := fun r ↦ if 1 ≤ r ∧ r ≤ d then as r else 0
      refine ⟨as_e 1 / 2,
        fun r ↦ -(as_e (r - 1) / 2) + as_e (r + 1) / 2,
        fun r ↦ (if r = 1 then a₀ else 0) + ac_e (r - 1) / 2 - ac_e (r + 1) / 2, fun θ ↦ ?_⟩
      have hterm : ∀ r ∈ Finset.Icc 1 d,
          (ac r * Real.cos ((r : ℝ) * θ) + as r * Real.sin ((r : ℝ) * θ)) * Real.sin θ =
            (ac_e r / 2) * Real.sin (((r + 1 : ℕ) : ℝ) * θ) -
            (ac_e r / 2) * Real.sin (((r - 1 : ℕ) : ℝ) * θ) +
            (as_e r / 2) * Real.cos (((r - 1 : ℕ) : ℝ) * θ) -
            (as_e r / 2) * Real.cos (((r + 1 : ℕ) : ℝ) * θ) := by
        intro r hr
        rw [Finset.mem_Icc] at hr
        have hce : ac_e r = ac r := by simp [ac_e, hr]
        have hse : as_e r = as r := by simp [as_e, hr]
        have hcs := Real.two_mul_sin_mul_cos θ ((r : ℝ) * θ)
        have hss := Real.two_mul_sin_mul_sin ((r : ℝ) * θ) θ
        have h1 : θ + (r : ℝ) * θ = ((r + 1 : ℕ) : ℝ) * θ := by push_cast; ring
        have h1' : (r : ℝ) * θ + θ = ((r + 1 : ℕ) : ℝ) * θ := by push_cast; ring
        have h2 : θ - (r : ℝ) * θ = -(((r - 1 : ℕ) : ℝ) * θ) := by
          rw [Nat.cast_sub hr.1]; push_cast; ring
        have h2' : (r : ℝ) * θ - θ = ((r - 1 : ℕ) : ℝ) * θ := by
          rw [Nat.cast_sub hr.1]; push_cast; ring
        rw [h1, h2, Real.sin_neg] at hcs
        rw [h1', h2'] at hss
        rw [hce, hse]
        linear_combination (ac r / 2) * hcs + (as r / 2) * hss
      have hac0 : ∀ r, ¬ (1 ≤ r ∧ r ≤ d) → ac_e r / 2 = 0 := fun r hr ↦ by simp [ac_e, hr]
      have has0 : ∀ r, ¬ (1 ≤ r ∧ r ≤ d) → as_e r / 2 = 0 := fun r hr ↦ by simp [as_e, hr]
      rw [hw θ, add_mul, Finset.sum_mul, Finset.sum_congr rfl hterm]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [sum_Icc_shift_up d (fun r ↦ ac_e r / 2) (fun r ↦ Real.sin ((r : ℝ) * θ)) hac0,
        sum_Icc_shift_dn d (fun r ↦ ac_e r / 2) (fun r ↦ Real.sin ((r : ℝ) * θ)) hac0,
        sum_Icc_shift_dn d (fun r ↦ as_e r / 2) (fun r ↦ Real.cos ((r : ℝ) * θ)) has0,
        sum_Icc_shift_up d (fun r ↦ as_e r / 2) (fun r ↦ Real.cos ((r : ℝ) * θ)) has0]
      have ha₀_sum : a₀ * Real.sin θ =
          ∑ r ∈ Finset.Icc 1 (d + 1), (if r = 1 then a₀ else 0) * Real.sin ((r : ℝ) * θ) := by
        rw [Finset.sum_eq_single 1]
        · simp
        · intro r _ hne; simp [hne]
        · intro h1; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) h1
      simp only [Nat.cast_zero, zero_mul, Real.cos_zero, Real.sin_zero, mul_one, mul_zero,
        zero_add]
      rw [ha₀_sum]
      set S0 := ∑ r ∈ Finset.Icc 1 (d + 1), (if r = 1 then a₀ else 0) * Real.sin ((r : ℝ) * θ)
      set S1 := ∑ r ∈ Finset.Icc 1 (d + 1), ac_e (r - 1) / 2 * Real.sin ((r : ℝ) * θ)
      set S2 := ∑ r ∈ Finset.Icc 1 (d + 1), ac_e (r + 1) / 2 * Real.sin ((r : ℝ) * θ)
      set S3 := ∑ r ∈ Finset.Icc 1 (d + 1), as_e (r + 1) / 2 * Real.cos ((r : ℝ) * θ)
      set S4 := ∑ r ∈ Finset.Icc 1 (d + 1), as_e (r - 1) / 2 * Real.cos ((r : ℝ) * θ)
      have hcomb : S0 + (S1 - S2) + S3 - S4 =
          ∑ r ∈ Finset.Icc 1 (d + 1),
            ((-(as_e (r - 1) / 2) + as_e (r + 1) / 2) * Real.cos ((r : ℝ) * θ) +
            ((if r = 1 then a₀ else 0) + ac_e (r - 1) / 2 - ac_e (r + 1) / 2) *
              Real.sin ((r : ℝ) * θ)) := by
        simp only [S0, S1, S2, S3, S4, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      rw [Finset.sum_add_distrib] at hcomb
      linarith
    cases a with
    | zero =>
      cases b with
      | zero =>
        exact ⟨1, 0, 0, fun θ ↦ by simp⟩
      | succ b' =>
        obtain ⟨a₀', ac', as', h⟩ := mul_sin_step (fun θ ↦ Real.cos θ ^ 0 * Real.sin θ ^ b')
          (trigPoly_exact_of_monomial d 0 b' (by omega))
        refine ⟨a₀', ac', as', fun θ ↦ ?_⟩
        rw [pow_succ, ← mul_assoc]
        exact h θ
    | succ a' =>
      obtain ⟨a₀', ac', as', h⟩ := mul_cos_step (fun θ ↦ Real.cos θ ^ a' * Real.sin θ ^ b)
        (trigPoly_exact_of_monomial d a' b (by omega))
      refine ⟨a₀', ac', as', fun θ ↦ ?_⟩
      rw [show Real.cos θ ^ (a' + 1) * Real.sin θ ^ b =
          (Real.cos θ ^ a' * Real.sin θ ^ b) * Real.cos θ by rw [pow_succ]; ring]
      exact h θ

/-- Exactness of Kress's logarithmic quadrature on every `Quadrature.IsTrigPolyDeg` polynomial of
degree $d \le m$. -/
theorem kressLogQuadrature_eq_integral_of_isTrigPolyDeg {m d : ℕ} (hm : 1 ≤ m) (hd : d ≤ m)
    {f : ℝ → ℝ} (hf : IsTrigPolyDeg d f) (i : ℕ) :
    kressLogQuadrature m f i =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        f θ * Real.log (2 * |Real.sin ((kressLogNode m i - θ) / 2)|) := by
  induction hf with
  | @monomial a b hab c =>
    obtain ⟨a₀, ac, as, hmon⟩ := trigPoly_exact_of_monomial m a b (hab.trans hd)
    have hf_eq : (fun θ ↦ c * (Real.cos θ ^ a * Real.sin θ ^ b)) =
        fun θ ↦ (c * a₀) + ∑ r ∈ Finset.Icc 1 m,
          ((c * ac r) * Real.cos ((r : ℝ) * θ) + (c * as r) * Real.sin ((r : ℝ) * θ)) := by
      ext θ
      rw [hmon θ, mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hf_eq]
    exact kressLogQuadrature_eq_integral_trigPoly hm (c * a₀) (fun r ↦ c * ac r)
      (fun r ↦ c * as r) i
  | @add f₁ f₂ h₁ h₂ ih₁ ih₂ =>
    have hK := intervalIntegrable_log_two_mul_abs_sin_sub_div_two (kressLogNode m i) 0 (2 * Real.pi)
    have hi₁ : IntervalIntegrable
        (fun θ ↦ f₁ θ * Real.log (2 * |Real.sin ((kressLogNode m i - θ) / 2)|))
        volume 0 (2 * Real.pi) :=
      hK.continuousOn_mul h₁.continuous.continuousOn
    have hi₂ : IntervalIntegrable
        (fun θ ↦ f₂ θ * Real.log (2 * |Real.sin ((kressLogNode m i - θ) / 2)|))
        volume 0 (2 * Real.pi) :=
      hK.continuousOn_mul h₂.continuous.continuousOn
    rw [kressLogQuadrature_add, ih₁, ih₂, ← intervalIntegral.integral_add hi₁ hi₂]
    refine intervalIntegral.integral_congr fun θ _ ↦ by ring

end Exactness

/-! ### 5. Concrete Low-Order Evaluations -/

section ConcreteChecks

/-- For $m = 1$, the diagonal Kress weight is $q_0 = -\pi / 2$. -/
theorem kressLogWeight_one_zero : kressLogWeight 1 0 = -(Real.pi / 2) := by
  rw [kressLogWeight_def]
  norm_num

/-- For $m = 1$, the off-diagonal Kress weight is $q_1 = \pi / 2$. -/
theorem kressLogWeight_one_one : kressLogWeight 1 1 = Real.pi / 2 := by
  rw [kressLogWeight_def]
  norm_num
  ring

/-- For $m = 2$, the diagonal Kress weight is $q_0 = -5\pi / 8$. -/
theorem kressLogWeight_two_zero : kressLogWeight 2 0 = -(5 * Real.pi / 8) := by
  rw [kressLogWeight_def, show Finset.Ico 1 2 = {1} by decide]
  simp
  ring

/-- For $m = 2$, the unit-offset Kress weight is $q_1 = \pi / 8$. -/
theorem kressLogWeight_two_one : kressLogWeight 2 1 = Real.pi / 8 := by
  rw [kressLogWeight_def, show Finset.Ico 1 2 = {1} by decide]
  simp [Real.cos_pi_div_two]
  ring

/-- For $m = 2$, the antipodal Kress weight is $q_2 = 3\pi / 8$. -/
theorem kressLogWeight_two_two : kressLogWeight 2 2 = 3 * Real.pi / 8 := by
  rw [kressLogWeight_def, show Finset.Ico 1 2 = {1} by decide]
  simp
  ring

/-- Concrete check: for $m = 2$ at $i = 0$, Kress quadrature of $\cos$ evaluates to $-\pi$. -/
theorem kressLogQuadrature_two_cos_zero :
    kressLogQuadrature 2 Real.cos 0 = -Real.pi := by
  simpa using kressLogQuadrature_cos (m := 2) (r := 1) le_rfl (by decide) 0

end ConcreteChecks

end Quadrature

end
