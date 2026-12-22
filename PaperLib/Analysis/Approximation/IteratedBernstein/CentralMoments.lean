module

public import PaperLib.Analysis.Approximation.DitzianTotikBernstein
public import Mathlib.Algebra.Group.ForwardDiff

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Central Moments, Iterated Derivatives, and Tail Bounds for Bernstein Operators

Algebraic and probabilistic estimates on $[0, 1]$ for the Bernstein operator
$B_m = B_m^{[0, 1]}$: exact central moments $\mu_{m, 0}(x) = 1$, $\mu_{m, 1}(x) = 0$, and
$\mu_{m, 2}(x) = x(1 - x)/m$, positivity, reflection equivariance under $t \mapsto 1 - t$, the
iterated forward-difference formula for $(B_m f)^{(k)}(x)$, binomial basis absorption from degree
$m - k$ to $m + k$, and sub-Gaussian tail decay of Bernstein basis sums.

## Main declarations
- `Approximation.bernsteinCentralMoment`, `Approximation.bernsteinCentralMoment_zero`,
  `Approximation.bernsteinCentralMoment_succ_one`, `Approximation.bernsteinCentralMoment_one`,
  `Approximation.bernsteinCentralMoment_two`: central moments $\mu_{m, s}(x)$ on $[0, 1]$.
- `Approximation.intervalBernsteinApprox_unit_eq_eval`,
  `Approximation.intervalBernsteinApprox_unit_nonneg`,
  `Approximation.abs_intervalBernsteinApprox_unit_le`,
  `Approximation.intervalBernsteinApprox_unit_one_sub`: unit-interval positivity, modulus
  domination, and reflection equivariance.
- `Approximation.iteratedDeriv_intervalBernsteinApprox_unit_of_le`,
  `Approximation.iteratedDeriv_intervalBernsteinApprox_unit_of_gt`,
  `Approximation.abs_fwdDiff_iter_le_two_pow_mul_sup`: iterated derivative representation in terms
  of forward differences $\Delta_{1/m}^k f$ and uniform forward-difference bounds.
- `Approximation.pow_mul_bernsteinPolynomial_le_absorb`,
  `Approximation.sum_bernsteinPolynomial_tail_le_exp`,
  `Approximation.sum_bernsteinPolynomial_tail_le_pow_inv`: binomial absorption and exponential /
  algebraic Bernstein tail bounds.

## References

* Luisa Fermo, Domenico Mezzanotte, Donatella Occorsio, *A product integration rule on
  equispaced nodes for highly oscillating integrals*, arXiv:2207.08881 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Finset Polynomial Set
open PaperLib.Polynomial

namespace Approximation

/-! ### Central Moments of the Unit-Interval Bernstein Operator -/

/-- The $s$-th central moment $\mu_{m, s}(x) = \sum_{j = 0}^m (j / m - x)^s b_{m, j}(x)$ of the
degree-$m$ Bernstein operator on $[0, 1]$ (with $0 / 0 = 0$ when $m = 0$). -/
noncomputable def bernsteinCentralMoment (m s : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1),
    ((j : ℝ) / (m : ℝ) - x) ^ s * (bernsteinPolynomial ℝ m j).eval x

/-- Definitional unfolding of `Approximation.bernsteinCentralMoment`. -/
lemma bernsteinCentralMoment_def (m s : ℕ) (x : ℝ) :
    bernsteinCentralMoment m s x =
      ∑ j ∈ Finset.range (m + 1),
        ((j : ℝ) / (m : ℝ) - x) ^ s * (bernsteinPolynomial ℝ m j).eval x := rfl

private lemma sum_eval_bernsteinPolynomial_range (m : ℕ) (x : ℝ) :
    ∑ j ∈ Finset.range (m + 1), (bernsteinPolynomial ℝ m j).eval x = 1 := by
  rw [← Polynomial.eval_finsetSum, bernsteinPolynomial.sum, Polynomial.eval_one]

private lemma bernsteinCentralMoment_eq_eval (m s : ℕ) (x : ℝ) :
    bernsteinCentralMoment m s x =
      (bernsteinOperator m (fun u ↦ (u - x) ^ s)).eval x := by
  rw [bernsteinCentralMoment_def, PaperLib.Polynomial.eval_bernsteinOperator,
    Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
      ((j : ℝ) / (m : ℝ) - x) ^ s * (bernsteinPolynomial ℝ m j).eval x)]

/-- Zeroth central moment identity $\mu_{m, 0}(x) = 1$. -/
@[simp]
theorem bernsteinCentralMoment_zero (m : ℕ) (x : ℝ) :
    bernsteinCentralMoment m 0 x = 1 := by
  simp only [bernsteinCentralMoment_def, pow_zero, one_mul]
  exact sum_eval_bernsteinPolynomial_range m x

/-- First central moment identity $\mu_{m, 1}(x) = 0$ for $m \ge 1$. -/
theorem bernsteinCentralMoment_one {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    bernsteinCentralMoment m 1 x = 0 := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  rw [bernsteinCentralMoment_eq_eval]
  have hlin : (fun u : ℝ ↦ (u - x) ^ 1) = fun u : ℝ ↦ 1 * u + (-x) := by
    ext u
    ring
  rw [hlin, bernsteinOperator_affine hm0 1 (-x)]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  ring

/-- Simp normal form $\mu_{m + 1, 1}(x) = 0$ at positive degrees. -/
@[simp]
theorem bernsteinCentralMoment_succ_one (m : ℕ) (x : ℝ) :
    bernsteinCentralMoment (m + 1) 1 x = 0 := by
  exact bernsteinCentralMoment_one (Nat.succ_pos m) x

/-- Exact second central moment $\mu_{m, 2}(x) = x(1 - x) / m$ for $m \ge 1$ and $x \in \mathbb{R}$.
-/
theorem bernsteinCentralMoment_two {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    bernsteinCentralMoment m 2 x = x * (1 - x) / (m : ℝ) := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  rw [bernsteinCentralMoment_eq_eval]
  have hquad : (fun u : ℝ ↦ (u - x) ^ 2) =
      (fun u : ℝ ↦ u ^ 2) + (fun u : ℝ ↦ (-2 * x) * u + x ^ 2) := by
    ext u
    simp only [Pi.add_apply]
    ring
  rw [hquad, map_add, bernsteinOperator_sq hm0, bernsteinOperator_affine hm0 (-2 * x) (x ^ 2)]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one]
  field_simp [hm_ne]
  ring

/-! ### Positivity, Modulus Domination, and Reflection Equivariance on $[0, 1]$ -/

/-- Agreement on $\mathbb{R}$ between `Polynomial.intervalBernsteinApprox 0 1 m f` and polynomial
evaluation of `PaperLib.Polynomial.bernsteinOperator m f`. -/
theorem intervalBernsteinApprox_unit_eq_eval (m : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    Polynomial.intervalBernsteinApprox 0 1 m f x = (bernsteinOperator m f).eval x := by
  rw [Polynomial.intervalBernsteinApprox_def]
  have hfun : (fun t : ℝ ↦ f (0 + t * (1 - 0))) = f := by
    ext t
    congr 1
    ring
  have harg : (x - 0) / (1 - 0) = x := by ring
  rw [hfun, harg]

/-- Positivity of $B_m f(x)$ on $[0, 1]$ when $f \ge 0$ on $[0, 1]$. -/
theorem intervalBernsteinApprox_unit_nonneg {m : ℕ} {f : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ Polynomial.intervalBernsteinApprox 0 1 m f x := by
  rw [Polynomial.intervalBernsteinApprox_apply]
  refine Finset.sum_nonneg fun j hj ↦ ?_
  have hb : 0 ≤ Polynomial.intervalBernstein 0 1 m j x :=
    Polynomial.intervalBernstein_nonneg zero_lt_one m j hx
  refine mul_nonneg ?_ hb
  split_ifs with hm0
  · exact hf 0 ⟨le_rfl, zero_le_one⟩
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    have hjm : (j : ℝ) ≤ m := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    have hnode : (0 : ℝ) + (j : ℝ) / m * (1 - 0) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      have hdiv : (j : ℝ) / m ≤ 1 := (div_le_one hm_pos).mpr hjm
      linarith
    exact hf _ hnode

/-- Pointwise modulus domination $|B_m f(x)| \le B_m(|f|)(x)$ for $x \in [0, 1]$. -/
theorem abs_intervalBernsteinApprox_unit_le (m : ℕ) (f : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |Polynomial.intervalBernsteinApprox 0 1 m f x| ≤
      Polynomial.intervalBernsteinApprox 0 1 m (fun t ↦ |f t|) x := by
  rw [Polynomial.intervalBernsteinApprox_apply, Polynomial.intervalBernsteinApprox_apply]
  calc |∑ j ∈ Finset.range (m + 1),
          f (if m = 0 then 0 else 0 + (j : ℝ) / m * (1 - 0)) *
            Polynomial.intervalBernstein 0 1 m j x|
      ≤ ∑ j ∈ Finset.range (m + 1),
          |f (if m = 0 then 0 else 0 + (j : ℝ) / m * (1 - 0)) *
            Polynomial.intervalBernstein 0 1 m j x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ Finset.range (m + 1),
          |f (if m = 0 then 0 else 0 + (j : ℝ) / m * (1 - 0))| *
            Polynomial.intervalBernstein 0 1 m j x := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (Polynomial.intervalBernstein_nonneg zero_lt_one m j hx)]

/-- Reflection equivariance $B_m(f \circ (1 - \cdot))(x) = B_m f(1 - x)$ for $m \ge 1$. -/
theorem intervalBernsteinApprox_unit_one_sub {m : ℕ} (hm : 1 ≤ m) (f : ℝ → ℝ) (x : ℝ) :
    Polynomial.intervalBernsteinApprox 0 1 m (fun t ↦ f (1 - t)) x =
      Polynomial.intervalBernsteinApprox 0 1 m f (1 - x) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  rw [intervalBernsteinApprox_unit_eq_eval, intervalBernsteinApprox_unit_eq_eval,
    eval_bernsteinOperator, eval_bernsteinOperator,
    Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
      f (1 - (j : ℝ) / m) * (bernsteinPolynomial ℝ m j).eval x),
    Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
      f ((j : ℝ) / m) * (bernsteinPolynomial ℝ m j).eval (1 - x)),
    ← Finset.sum_range_reflect (fun i ↦
      f ((i : ℝ) / m) * (bernsteinPolynomial ℝ m i).eval (1 - x)) (m + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : m + 1 - 1 - j = m - j := by omega
  rw [hsub]
  have hnode : 1 - (j : ℝ) / m = ((m - j : ℕ) : ℝ) / m := by
    rw [Nat.cast_sub hjm]
    field_simp [hm_ne]
  have hbasis : (bernsteinPolynomial ℝ m j).eval x =
      (bernsteinPolynomial ℝ m (m - j)).eval (1 - x) :=
    (Polynomial.bernsteinPolynomial_eval_one_sub hjm x).symm
  rw [hnode, hbasis]

/-! ### Iterated Derivatives via Forward Differences -/

private lemma iteratedDeriv_eval_polynomial (k : ℕ) (P : ℝ[X]) (x : ℝ) :
    iteratedDeriv k (fun t ↦ P.eval t) x = (Polynomial.derivative^[k] P).eval x := by
  induction k generalizing P x with
  | zero => simp
  | succ k ih =>
      have hderiv : deriv (fun t ↦ P.eval t) = fun t ↦ P.derivative.eval t := by
        ext t
        exact P.deriv
      rw [iteratedDeriv_succ', hderiv, ih P.derivative x, Function.iterate_succ_apply]

private lemma derivative_sum_bernsteinPolynomial (n : ℕ) (c : ℕ → ℝ) :
    (∑ j ∈ Finset.range (n + 2), C (c j) * bernsteinPolynomial ℝ (n + 1) j).derivative =
      ((n : ℝ[X]) + 1) * ∑ j ∈ Finset.range (n + 1),
        C (c (j + 1) - c j) * bernsteinPolynomial ℝ n j := by
  rw [derivative_sum]
  have hterm : ∀ j : ℕ,
      (C (c j) * bernsteinPolynomial ℝ (n + 1) j).derivative =
        ((n : ℝ[X]) + 1) *
          (C (c j) * bernsteinInt ℝ n ((j : ℤ) - 1) -
            C (c j) * bernsteinInt ℝ n (j : ℤ)) := fun j ↦ by
    rw [derivative_C_mul, ← bernsteinInt_natCast ℝ (n + 1) j, derivative_bernsteinInt]
    push_cast
    ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
  congr 1
  have h1 :
      ∑ j ∈ Finset.range (n + 2), C (c j) * bernsteinInt ℝ n ((j : ℤ) - 1) =
        ∑ j ∈ Finset.range (n + 1), C (c (j + 1)) * bernsteinPolynomial ℝ n j := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_sub,
      bernsteinInt_of_neg ℝ n (by omega : (-1 : ℤ) < 0), mul_zero, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [add_sub_cancel_right]
  have h2 :
      ∑ j ∈ Finset.range (n + 2), C (c j) * bernsteinInt ℝ n (j : ℤ) =
        ∑ j ∈ Finset.range (n + 1), C (c j) * bernsteinPolynomial ℝ n j := by
    rw [Finset.sum_range_succ,
      bernsteinInt_of_gt ℝ (by omega : (n : ℤ) < ((n + 1 : ℕ) : ℤ)), mul_zero, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [bernsteinInt_natCast]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← sub_mul, C_sub]

private lemma iterate_derivative_sum_bernsteinPolynomial {m k : ℕ} (hkm : k ≤ m) (c : ℕ → ℝ) :
    Polynomial.derivative^[k]
        (∑ j ∈ Finset.range (m + 1), C (c j) * bernsteinPolynomial ℝ m j) =
      C (Nat.descFactorial m k : ℝ) *
        ∑ j ∈ Finset.range (m - k + 1),
          C (((fwdDiff 1)^[k] c) j) * bernsteinPolynomial ℝ (m - k) j := by
  induction k with
  | zero =>
      simp
  | succ k ih =>
      have hkm' : k ≤ m := Nat.le_of_succ_le hkm
      rw [Function.iterate_succ_apply', ih hkm', derivative_C_mul]
      have hsub : m - k = (m - (k + 1)) + 1 := by omega
      have hsub2 : m - k + 1 = (m - (k + 1)) + 2 := by omega
      rw [hsub2, hsub, derivative_sum_bernsteinPolynomial (m - (k + 1))]
      have hcast : C (Nat.descFactorial m k : ℝ) * (((m - (k + 1) : ℕ) : ℝ[X]) + 1) =
          C (Nat.descFactorial m (k + 1) : ℝ) := by
        rw [Nat.descFactorial_succ, Nat.cast_mul, C_mul]
        have hm1 : (((m - (k + 1) : ℕ) : ℝ[X]) + 1) = C ((m - k : ℕ) : ℝ) := by
          rw [← map_natCast C, ← C_1, ← C_add]
          congr 1
          exact_mod_cast hsub.symm
        rw [hm1]
        ring
      rw [← mul_assoc, hcast]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Function.iterate_succ_apply']
      rfl

private lemma fwdDiff_nat_eq_fwdDiff_div (m k j : ℕ) (f : ℝ → ℝ) :
    ((fwdDiff 1)^[k] (fun i : ℕ ↦ f ((i : ℝ) / (m : ℝ)))) j =
      ((fwdDiff (1 / (m : ℝ)))^[k] f) ((j : ℝ) / (m : ℝ)) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change ((fwdDiff 1)^[k] (fun i : ℕ ↦ f ((i : ℝ) / (m : ℝ)))) (j + 1) -
          ((fwdDiff 1)^[k] (fun i : ℕ ↦ f ((i : ℝ) / (m : ℝ)))) j =
        ((fwdDiff (1 / (m : ℝ)))^[k] f) ((j : ℝ) / (m : ℝ) + 1 / (m : ℝ)) -
          ((fwdDiff (1 / (m : ℝ)))^[k] f) ((j : ℝ) / (m : ℝ))
      rw [ih (j + 1), ih j]
      have harg : ((j + 1 : ℕ) : ℝ) / (m : ℝ) = (j : ℝ) / (m : ℝ) + 1 / (m : ℝ) := by
        push_cast
        ring
      rw [harg]

/-- Iterated $k$-th derivative of $B_m f$ on $\mathbb{R}$ for $k \le m$:
$(B_m f)^{(k)}(x) = \frac{m!}{(m - k)!} \sum_{j = 0}^{m - k}
(\Delta_{1/m}^k f)(j / m) b_{m - k, j}(x)$. -/
theorem iteratedDeriv_intervalBernsteinApprox_unit_of_le {m k : ℕ} (hkm : k ≤ m) (f : ℝ → ℝ)
    (x : ℝ) :
    iteratedDeriv k (Polynomial.intervalBernsteinApprox 0 1 m f) x =
      (Nat.descFactorial m k : ℝ) *
        ∑ j ∈ Finset.range (m - k + 1),
          ((fwdDiff (1 / (m : ℝ)))^[k] f) ((j : ℝ) / (m : ℝ)) *
            (bernsteinPolynomial ℝ (m - k) j).eval x := by
  have heq : Polynomial.intervalBernsteinApprox 0 1 m f =
      fun t ↦ (bernsteinOperator m f).eval t := by
    ext t
    exact intervalBernsteinApprox_unit_eq_eval m f t
  rw [heq, iteratedDeriv_eval_polynomial, bernsteinOperator_apply,
    Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
      C (f ((j : ℝ) / (m : ℝ))) * bernsteinPolynomial ℝ m j),
    iterate_derivative_sum_bernsteinPolynomial hkm (fun j : ℕ ↦ f ((j : ℝ) / (m : ℝ)))]
  simp only [eval_mul, eval_C, eval_finsetSum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fwdDiff_nat_eq_fwdDiff_div]

/-- Vanishing of $(B_m f)^{(k)}(x)$ whenever $m < k$. -/
theorem iteratedDeriv_intervalBernsteinApprox_unit_of_gt {m k : ℕ} (hmk : m < k) (f : ℝ → ℝ)
    (x : ℝ) :
    iteratedDeriv k (Polynomial.intervalBernsteinApprox 0 1 m f) x = 0 := by
  have heq : Polynomial.intervalBernsteinApprox 0 1 m f =
      fun t ↦ (bernsteinOperator m f).eval t := by
    ext t
    exact intervalBernsteinApprox_unit_eq_eval m f t
  rw [heq, iteratedDeriv_eval_polynomial]
  have hdeg : (bernsteinOperator m f).degree < (k : WithBot ℕ) :=
    lt_of_le_of_lt (degree_bernsteinOperator_le m f) (WithBot.coe_lt_coe.mpr hmk)
  rw [Polynomial.iterate_derivative_eq_zero_of_degree_lt hdeg, eval_zero]

/-- Uniform bound $|(\Delta_\delta^k f)(a)| \le 2^k M$ when $[a, a + k\delta] \subseteq [0, 1]$ and
$|f| \le M$ on $[0, 1]$. -/
theorem abs_fwdDiff_iter_le_two_pow_mul_sup {f : ℝ → ℝ} {M a δ : ℝ} (hδ : 0 ≤ δ)
    (k : ℕ) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hab : a + (k : ℝ) * δ ≤ 1)
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t| ≤ M) :
    |((fwdDiff δ)^[k] f) a| ≤ (2 : ℝ) ^ k * M := by
  rw [fwdDiff_iter_eq_sum_shift]
  calc |∑ i ∈ Finset.range (k + 1), ((-1 : ℤ) ^ (k - i) * (k.choose i : ℤ)) • f (a + i • δ)|
      ≤ ∑ i ∈ Finset.range (k + 1),
          |((-1 : ℤ) ^ (k - i) * (k.choose i : ℤ)) • f (a + i • δ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * M := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hik : (i : ℝ) ≤ k := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
        have hmem : a + i • δ ∈ Set.Icc (0 : ℝ) 1 := by
          rw [nsmul_eq_mul]
          refine ⟨add_nonneg ha.1 (mul_nonneg (Nat.cast_nonneg i) hδ), ?_⟩
          have hle : (i : ℝ) * δ ≤ (k : ℝ) * δ := mul_le_mul_of_nonneg_right hik hδ
          linarith [hab]
        rw [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
          Int.cast_natCast, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (Nat.cast_nonneg (k.choose i))]
        exact mul_le_mul_of_nonneg_left (hf _ hmem) (Nat.cast_nonneg _)
    _ = (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) * M := (Finset.sum_mul _ _ _).symm
    _ = (2 : ℝ) ^ k * M := by
        have hsum : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = (2 : ℝ) ^ k := by
          exact_mod_cast Nat.sum_range_choose k
        rw [hsum]

/-! ### Binomial Absorption and Sub-Gaussian Tail Bounds -/

private lemma factorial_add_le_pow_mul_factorial {a : ℕ} (ha : 1 ≤ a) (k : ℕ) :
    (a + k).factorial ≤ (k + 1) ^ k * a ^ k * a.factorial := by
  have hstep : ∀ i ≤ k, (a + i).factorial ≤ (a + k) ^ i * a.factorial := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
        have hi' : i ≤ k := Nat.le_of_succ_le hi
        calc (a + (i + 1)).factorial
            = (a + i + 1) * (a + i).factorial := by
              rw [← Nat.add_assoc, Nat.factorial_succ]
          _ ≤ (a + k) * ((a + k) ^ i * a.factorial) :=
              Nat.mul_le_mul (by omega) (ih hi')
          _ = (a + k) ^ (i + 1) * a.factorial := by
              rw [pow_succ', Nat.mul_assoc]
  have hk := hstep k le_rfl
  have hak : a + k ≤ (k + 1) * a := by
    calc a + k ≤ a + k * a := Nat.add_le_add_left (Nat.le_mul_of_pos_right k ha) a
      _ = (k + 1) * a := by ring
  calc (a + k).factorial
      ≤ (a + k) ^ k * a.factorial := hk
    _ ≤ ((k + 1) * a) ^ k * a.factorial :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hak k)
    _ = (k + 1) ^ k * a ^ k * a.factorial := by
        rw [Nat.mul_pow, Nat.mul_assoc]

private lemma pow_mul_sub_factorial_le {m k : ℕ} (hm : 2 * k ≤ m) :
    m ^ (2 * k) * (m - k).factorial ≤ 2 ^ (2 * k) * (m + k).factorial := by
  have hstep : ∀ i : ℕ, m ^ i * (m - k).factorial ≤ 2 ^ i * (m - k + i).factorial := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
        have hle : m ≤ 2 * (m - k + i + 1) := by omega
        calc m ^ (i + 1) * (m - k).factorial
            = m * (m ^ i * (m - k).factorial) := by
              rw [pow_succ', Nat.mul_assoc]
          _ ≤ (2 * (m - k + i + 1)) * (2 ^ i * (m - k + i).factorial) :=
              Nat.mul_le_mul hle ih
          _ = 2 ^ (i + 1) * (m - k + (i + 1)).factorial := by
              rw [← Nat.add_assoc (m - k) i 1, Nat.factorial_succ, pow_succ']
              ring
  have h2k := hstep (2 * k)
  rwa [show m - k + 2 * k = m + k by omega] at h2k

private lemma choose_absorb_nat_le {m k j : ℕ} (hm : 2 * k ≤ m) (hj1 : 1 ≤ j)
    (hjm : j + 1 ≤ m - k) :
    m ^ (2 * k) * (m - k).choose j ≤
      (2 * (k + 1)) ^ (2 * k) * j ^ k * (m - k - j) ^ k * (m + k).choose (j + k) := by
  let r : ℕ := m - k - j
  have hr1 : 1 ≤ r := by omega
  have hj_le : j ≤ m - k := by omega
  have hjk_le : j + k ≤ m + k := by omega
  have hsub_eq : (m + k) - (j + k) = r + k := by omega
  have hch1 : (m - k).choose j * j.factorial * r.factorial = (m - k).factorial :=
    Nat.choose_mul_factorial_mul_factorial hj_le
  have hch2 : (m + k).choose (j + k) * (j + k).factorial * (r + k).factorial =
      (m + k).factorial := by
    rw [← hsub_eq]
    exact Nat.choose_mul_factorial_mul_factorial hjk_le
  have hpos : 0 < j.factorial * r.factorial * (j + k).factorial * (r + k).factorial := by
    positivity
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  have hlhs : m ^ (2 * k) * (m - k).choose j *
        (j.factorial * r.factorial * (j + k).factorial * (r + k).factorial) =
      (m ^ (2 * k) * (m - k).factorial) * (j + k).factorial * (r + k).factorial := by
    calc m ^ (2 * k) * (m - k).choose j *
          (j.factorial * r.factorial * (j + k).factorial * (r + k).factorial)
        = m ^ (2 * k) * ((m - k).choose j * j.factorial * r.factorial) *
            (j + k).factorial * (r + k).factorial := by ring
      _ = (m ^ (2 * k) * (m - k).factorial) * (j + k).factorial * (r + k).factorial := by
          rw [hch1]
  have hrhs : (2 * (k + 1)) ^ (2 * k) * j ^ k * r ^ k * (m + k).choose (j + k) *
        (j.factorial * r.factorial * (j + k).factorial * (r + k).factorial) =
      (2 ^ (2 * k) * (m + k).factorial) *
        ((k + 1) ^ k * j ^ k * j.factorial) *
        ((k + 1) ^ k * r ^ k * r.factorial) := by
    have hpow : (2 * (k + 1)) ^ (2 * k) = 2 ^ (2 * k) * (k + 1) ^ k * (k + 1) ^ k := by
      rw [Nat.mul_pow, pow_mul, sq]
      ring
    calc (2 * (k + 1)) ^ (2 * k) * j ^ k * r ^ k * (m + k).choose (j + k) *
          (j.factorial * r.factorial * (j + k).factorial * (r + k).factorial)
        = (2 * (k + 1)) ^ (2 * k) * j ^ k * r ^ k * j.factorial * r.factorial *
            ((m + k).choose (j + k) * (j + k).factorial * (r + k).factorial) := by ring
      _ = (2 ^ (2 * k) * (m + k).factorial) *
            ((k + 1) ^ k * j ^ k * j.factorial) *
            ((k + 1) ^ k * r ^ k * r.factorial) := by
          rw [hch2, hpow]
          ring
  rw [hlhs, hrhs]
  exact Nat.mul_le_mul
    (Nat.mul_le_mul (pow_mul_sub_factorial_le hm) (factorial_add_le_pow_mul_factorial hj1 k))
    (factorial_add_le_pow_mul_factorial hr1 k)

/-- Binomial absorption inequality for interior Bernstein basis functions ($1 \le j \le m - k - 1$):
$\bigl(\frac{m^2 x(1 - x)}{j(m - k - j)}\bigr)^k b_{m - k, j}(x) \le
(2(k + 1))^{2k} b_{m + k, j + k}(x)$ on $[0, 1]$ whenever $2k \le m$. -/
theorem pow_mul_bernsteinPolynomial_le_absorb {m k j : ℕ} (hm : 2 * k ≤ m) (hj1 : 1 ≤ j)
    (hjm : j + 1 ≤ m - k) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((m : ℝ) ^ 2 * (x * (1 - x)) / ((j : ℝ) * ((m - k - j : ℕ) : ℝ))) ^ k *
        (bernsteinPolynomial ℝ (m - k) j).eval x ≤
      ((2 * (k + 1) : ℝ) ^ (2 * k)) * (bernsteinPolynomial ℝ (m + k) (j + k)).eval x := by
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
  have hr_pos : (0 : ℝ) < (m - k - j : ℕ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : (0 : ℝ) < ((j : ℝ) * ((m - k - j : ℕ) : ℝ)) ^ k :=
    pow_pos (mul_pos hj_pos hr_pos) k
  have hnat := choose_absorb_nat_le hm hj1 hjm
  have hreal : (m : ℝ) ^ (2 * k) * ((m - k).choose j : ℝ) ≤
      (2 * (k + 1) : ℝ) ^ (2 * k) * (j : ℝ) ^ k * ((m - k - j : ℕ) : ℝ) ^ k *
        ((m + k).choose (j + k) : ℝ) := by
    exact_mod_cast hnat
  have hcoeff : ((m : ℝ) ^ 2 / ((j : ℝ) * ((m - k - j : ℕ) : ℝ))) ^ k *
        ((m - k).choose j : ℝ) ≤
      (2 * (k + 1) : ℝ) ^ (2 * k) * ((m + k).choose (j + k) : ℝ) := by
    rw [div_pow, ← pow_mul, div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    calc (m : ℝ) ^ (2 * k) * ((m - k).choose j : ℝ)
        ≤ (2 * (k + 1) : ℝ) ^ (2 * k) * (j : ℝ) ^ k * ((m - k - j : ℕ) : ℝ) ^ k *
            ((m + k).choose (j + k) : ℝ) := hreal
      _ = (2 * (k + 1) : ℝ) ^ (2 * k) * ((m + k).choose (j + k) : ℝ) *
            ((j : ℝ) * ((m - k - j : ℕ) : ℝ)) ^ k := by
          rw [mul_pow]
          ring
  simp only [bernsteinPolynomial, eval_mul, eval_natCast, eval_pow, eval_sub, eval_one, eval_X]
  have hsub_exp : (m + k) - (j + k) = (m - k - j) + k := by omega
  have hpoly_nonneg : 0 ≤ x ^ (j + k) * (1 - x) ^ ((m + k) - (j + k)) :=
    mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.mpr hx.2) _)
  have hlhs :
      ((m : ℝ) ^ 2 * (x * (1 - x)) / ((j : ℝ) * ((m - k - j : ℕ) : ℝ))) ^ k *
        (((m - k).choose j : ℝ) * x ^ j * (1 - x) ^ (m - k - j)) =
      (((m : ℝ) ^ 2 / ((j : ℝ) * ((m - k - j : ℕ) : ℝ))) ^ k * ((m - k).choose j : ℝ)) *
        (x ^ (j + k) * (1 - x) ^ ((m + k) - (j + k))) := by
    rw [hsub_exp, pow_add x j k, pow_add (1 - x) (m - k - j) k, mul_div_right_comm, mul_pow,
      mul_pow x (1 - x) k]
    ring
  rw [hlhs]
  calc (((m : ℝ) ^ 2 / ((j : ℝ) * ((m - k - j : ℕ) : ℝ))) ^ k * ((m - k).choose j : ℝ)) *
        (x ^ (j + k) * (1 - x) ^ ((m + k) - (j + k)))
      ≤ ((2 * (k + 1) : ℝ) ^ (2 * k) * ((m + k).choose (j + k) : ℝ)) *
          (x ^ (j + k) * (1 - x) ^ ((m + k) - (j + k))) :=
        mul_le_mul_of_nonneg_right hcoeff hpoly_nonneg
    _ = (2 * (k + 1) : ℝ) ^ (2 * k) *
          (((m + k).choose (j + k) : ℝ) * x ^ (j + k) * (1 - x) ^ ((m + k) - (j + k))) := by
        ring

private lemma exp_le_quadratic_of_le_one {u : ℝ} (hu : u ≤ 1) :
    Real.exp u ≤ 1 + u + (3 / 2 : ℝ) * u ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ 1 + t + (3 / 2 : ℝ) * t ^ 2 - Real.exp t
  let dg : ℝ → ℝ := fun t ↦ 1 + 3 * t - Real.exp t
  have hdg_has : ∀ t : ℝ, HasDerivAt dg (3 - Real.exp t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + 3 * s) 3 t := by
      simpa using ((hasDerivAt_id t).const_mul 3).const_add 1
    exact h1.sub (Real.hasDerivAt_exp t)
  have hg_has : ∀ t : ℝ, HasDerivAt g (dg t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add 1
    have h2 : HasDerivAt (fun s : ℝ ↦ (3 / 2 : ℝ) * s ^ 2) (3 * t) t := by
      have hp := (hasDerivAt_pow 2 t).const_mul (3 / 2 : ℝ)
      exact hp.congr_deriv (by ring)
    exact (h1.add h2).sub (Real.hasDerivAt_exp t)
  have hdg_mono : MonotoneOn dg (Set.Iic 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic 1)
      (by fun_prop) (fun t _ ↦ (hdg_has t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [(hdg_has t).deriv]
    have ht1 : t ≤ 1 := interior_subset ht
    have hexp_le : Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.mpr ht1
    have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  have hdg0 : dg 0 = 0 := by simp [dg]
  have hg0 : g 0 = 0 := by simp [g]
  suffices h0 : 0 ≤ g u by
    dsimp only [g] at h0
    linarith
  by_cases hu0 : 0 ≤ u
  · have hg_mono : MonotoneOn g (Set.Icc 0 u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
        (by fun_prop) (fun t _ ↦ (hg_has t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      rw [(hg_has t).deriv, ← hdg0]
      have ht_cc : t ∈ Set.Icc 0 u := interior_subset ht
      exact hdg_mono (show (0 : ℝ) ≤ 1 by norm_num) (ht_cc.2.trans hu) ht_cc.1
    rw [← hg0]
    exact hg_mono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  · push Not at hu0
    have hng_has : ∀ t : ℝ, HasDerivAt (fun s ↦ -g s) (-dg t) t := fun t ↦ (hg_has t).neg
    have hng_mono : MonotoneOn (fun s ↦ -g s) (Set.Icc u 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc u 0)
        (by fun_prop) (fun t _ ↦ (hng_has t).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      rw [(hng_has t).deriv]
      have ht_cc : t ∈ Set.Icc u 0 := interior_subset ht
      have hle : dg t ≤ dg 0 :=
        hdg_mono (ht_cc.2.trans (by norm_num)) (show (0 : ℝ) ≤ 1 by norm_num) ht_cc.2
      linarith [hdg0]
    have hle := hng_mono ⟨le_rfl, hu0.le⟩ ⟨hu0.le, le_rfl⟩ hu0.le
    dsimp only at hle
    linarith [hg0]

private lemma sum_exp_mul_bernsteinPolynomial_le (N : ℕ) {t x : ℝ} (ht : |t| ≤ 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∑ j ∈ Finset.range (N + 1),
        Real.exp (t * ((j : ℝ) - (N : ℝ) * x)) * (bernsteinPolynomial ℝ N j).eval x ≤
      Real.exp ((3 / 8 : ℝ) * t ^ 2 * (N : ℝ)) := by
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have hu1 : t * (1 - x) ≤ 1 := by
    have habs : |t * (1 - x)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg h1x]
      nlinarith [hx.1, hx.2, abs_nonneg t]
    exact le_of_abs_le habs
  have hu2 : -t * x ≤ 1 := by
    have habs : |-t * x| ≤ 1 := by
      rw [abs_mul, abs_neg, abs_of_nonneg hx.1]
      nlinarith [hx.1, hx.2, abs_nonneg t]
    exact le_of_abs_le habs
  have hbin : ∑ j ∈ Finset.range (N + 1),
        Real.exp (t * ((j : ℝ) - (N : ℝ) * x)) * (bernsteinPolynomial ℝ N j).eval x =
      (x * Real.exp (t * (1 - x)) + (1 - x) * Real.exp (-t * x)) ^ N := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [bernsteinPolynomial, eval_mul, eval_natCast, eval_pow, eval_sub, eval_one, eval_X]
    rw [mul_pow, mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
    have hexp_eq : Real.exp (t * ((j : ℝ) - (N : ℝ) * x)) =
        Real.exp ((j : ℝ) * (t * (1 - x))) * Real.exp (((N - j : ℕ) : ℝ) * (-t * x)) := by
      rw [← Real.exp_add, Nat.cast_sub hjN]
      congr 1
      ring
    rw [hexp_eq]
    ring
  rw [hbin]
  have hbase_nonneg : 0 ≤ x * Real.exp (t * (1 - x)) + (1 - x) * Real.exp (-t * x) :=
    add_nonneg (mul_nonneg hx.1 (Real.exp_nonneg _)) (mul_nonneg h1x (Real.exp_nonneg _))
  have hbase_le : x * Real.exp (t * (1 - x)) + (1 - x) * Real.exp (-t * x) ≤
      Real.exp ((3 / 8 : ℝ) * t ^ 2) := by
    have he1 := exp_le_quadratic_of_le_one hu1
    have he2 := exp_le_quadratic_of_le_one hu2
    have hq : x * (1 + t * (1 - x) + (3 / 2 : ℝ) * (t * (1 - x)) ^ 2) +
          (1 - x) * (1 + (-t * x) + (3 / 2 : ℝ) * (-t * x) ^ 2) =
        1 + (3 / 2 : ℝ) * t ^ 2 * (x * (1 - x)) := by ring
    have hx_q : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * x - 1)]
    calc x * Real.exp (t * (1 - x)) + (1 - x) * Real.exp (-t * x)
        ≤ x * (1 + t * (1 - x) + (3 / 2 : ℝ) * (t * (1 - x)) ^ 2) +
            (1 - x) * (1 + (-t * x) + (3 / 2 : ℝ) * (-t * x) ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left he1 hx.1) (mul_le_mul_of_nonneg_left he2 h1x)
      _ = 1 + (3 / 2 : ℝ) * t ^ 2 * (x * (1 - x)) := hq
      _ ≤ 1 + (3 / 8 : ℝ) * t ^ 2 := by nlinarith [sq_nonneg t]
      _ ≤ Real.exp ((3 / 8 : ℝ) * t ^ 2) := by
          linarith [Real.add_one_le_exp ((3 / 8 : ℝ) * t ^ 2)]
  calc (x * Real.exp (t * (1 - x)) + (1 - x) * Real.exp (-t * x)) ^ N
      ≤ (Real.exp ((3 / 8 : ℝ) * t ^ 2)) ^ N := pow_le_pow_left₀ hbase_nonneg hbase_le N
    _ = Real.exp ((3 / 8 : ℝ) * t ^ 2 * (N : ℝ)) := by
        rw [← Real.exp_natCast_mul]
        congr 1
        ring

private lemma sum_bernsteinPolynomial_upper_tail_le (N : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Finset.range (N + 1)) {δ x : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (htail : ∀ j ∈ S, δ * (N : ℝ) ≤ (j : ℝ) - (N : ℝ) * x) :
    (∑ j ∈ S, (bernsteinPolynomial ℝ N j).eval x) ≤
      Real.exp (-(5 / 8 : ℝ) * δ ^ 2 * (N : ℝ)) := by
  have hexp_pos : 0 < Real.exp (δ ^ 2 * (N : ℝ)) := Real.exp_pos _
  rw [← mul_le_mul_iff_right₀ hexp_pos]
  calc Real.exp (δ ^ 2 * (N : ℝ)) * ∑ j ∈ S, (bernsteinPolynomial ℝ N j).eval x
      = ∑ j ∈ S, Real.exp (δ ^ 2 * (N : ℝ)) * (bernsteinPolynomial ℝ N j).eval x :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ j ∈ S, Real.exp (δ * ((j : ℝ) - (N : ℝ) * x)) * (bernsteinPolynomial ℝ N j).eval x := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hcond := htail j hj
        have hb := bernsteinPolynomial_eval_nonneg (n := N) (k := j) hx.1 hx.2
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hb
        nlinarith
    _ ≤ ∑ j ∈ Finset.range (N + 1),
          Real.exp (δ * ((j : ℝ) - (N : ℝ) * x)) * (bernsteinPolynomial ℝ N j).eval x := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hS fun j _ _ ↦ ?_
        exact mul_nonneg (Real.exp_nonneg _) (bernsteinPolynomial_eval_nonneg hx.1 hx.2)
    _ ≤ Real.exp ((3 / 8 : ℝ) * δ ^ 2 * (N : ℝ)) :=
        sum_exp_mul_bernsteinPolynomial_le N (by rwa [abs_of_pos hδ0]) hx
    _ = Real.exp (δ ^ 2 * (N : ℝ)) * Real.exp (-(5 / 8 : ℝ) * δ ^ 2 * (N : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        ring

private lemma sum_bernsteinPolynomial_lower_tail_le (N : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Finset.range (N + 1)) {δ x : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (htail : ∀ j ∈ S, δ * (N : ℝ) ≤ (N : ℝ) * x - (j : ℝ)) :
    (∑ j ∈ S, (bernsteinPolynomial ℝ N j).eval x) ≤
      Real.exp (-(5 / 8 : ℝ) * δ ^ 2 * (N : ℝ)) := by
  have hexp_pos : 0 < Real.exp (δ ^ 2 * (N : ℝ)) := Real.exp_pos _
  rw [← mul_le_mul_iff_right₀ hexp_pos]
  calc Real.exp (δ ^ 2 * (N : ℝ)) * ∑ j ∈ S, (bernsteinPolynomial ℝ N j).eval x
      = ∑ j ∈ S, Real.exp (δ ^ 2 * (N : ℝ)) * (bernsteinPolynomial ℝ N j).eval x :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ j ∈ S,
          Real.exp ((-δ) * ((j : ℝ) - (N : ℝ) * x)) * (bernsteinPolynomial ℝ N j).eval x := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hcond := htail j hj
        have hb := bernsteinPolynomial_eval_nonneg (n := N) (k := j) hx.1 hx.2
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hb
        nlinarith
    _ ≤ ∑ j ∈ Finset.range (N + 1),
          Real.exp ((-δ) * ((j : ℝ) - (N : ℝ) * x)) * (bernsteinPolynomial ℝ N j).eval x := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hS fun j _ _ ↦ ?_
        exact mul_nonneg (Real.exp_nonneg _) (bernsteinPolynomial_eval_nonneg hx.1 hx.2)
    _ ≤ Real.exp ((3 / 8 : ℝ) * (-δ) ^ 2 * (N : ℝ)) :=
        sum_exp_mul_bernsteinPolynomial_le N
          (by rwa [abs_neg, abs_of_pos hδ0]) hx
    _ = Real.exp (δ ^ 2 * (N : ℝ)) * Real.exp (-(5 / 8 : ℝ) * δ ^ 2 * (N : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        ring

/-- Two-sided sub-Gaussian Bernstein tail bound on $[0, 1]$: for $0 < \delta \le 1$ and any node
set $S \subseteq \{0, \dots, N\}$ with $|j - N x| \ge \delta N$ on $S$,
$\sum_{j \in S} b_{N, j}(x) \le 2 \exp(-\frac{5}{8}\delta^2 N)$. -/
theorem sum_bernsteinPolynomial_tail_le_exp {N : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.range (N + 1)) {δ x : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (htail : ∀ j ∈ S, δ * (N : ℝ) ≤ |(j : ℝ) - (N : ℝ) * x|) :
    (∑ j ∈ S, (bernsteinPolynomial ℝ N j).eval x) ≤
      2 * Real.exp (-(5 / 8 : ℝ) * δ ^ 2 * (N : ℝ)) := by
  classical
  let S₁ : Finset ℕ := S.filter (fun j : ℕ ↦ δ * (N : ℝ) ≤ (j : ℝ) - (N : ℝ) * x)
  let S₂ : Finset ℕ := S.filter (fun j : ℕ ↦ δ * (N : ℝ) ≤ (N : ℝ) * x - (j : ℝ))
  have hsub : S ⊆ S₁ ∪ S₂ := by
    intro j hj
    rcases le_abs.mp (htail j hj) with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, h1⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, ?_⟩)
      linarith
  have hinter_nonneg : 0 ≤ ∑ j ∈ S₁ ∩ S₂, (bernsteinPolynomial ℝ N j).eval x :=
    Finset.sum_nonneg fun j _ ↦ bernsteinPolynomial_eval_nonneg hx.1 hx.2
  have hunion_le : ∑ j ∈ S₁ ∪ S₂, (bernsteinPolynomial ℝ N j).eval x ≤
      (∑ j ∈ S₁, (bernsteinPolynomial ℝ N j).eval x) +
        ∑ j ∈ S₂, (bernsteinPolynomial ℝ N j).eval x := by
    linarith [Finset.sum_union_inter (s₁ := S₁) (s₂ := S₂)
      (f := fun j : ℕ ↦ (bernsteinPolynomial ℝ N j).eval x)]
  calc ∑ j ∈ S, (bernsteinPolynomial ℝ N j).eval x
      ≤ ∑ j ∈ S₁ ∪ S₂, (bernsteinPolynomial ℝ N j).eval x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun j _ _ ↦ bernsteinPolynomial_eval_nonneg hx.1 hx.2)
    _ ≤ (∑ j ∈ S₁, (bernsteinPolynomial ℝ N j).eval x) +
          ∑ j ∈ S₂, (bernsteinPolynomial ℝ N j).eval x := hunion_le
    _ ≤ Real.exp (-(5 / 8 : ℝ) * δ ^ 2 * (N : ℝ)) +
          Real.exp (-(5 / 8 : ℝ) * δ ^ 2 * (N : ℝ)) :=
        add_le_add
          (sum_bernsteinPolynomial_upper_tail_le N S₁ ((Finset.filter_subset _ S).trans hS)
            hδ0 hδ1 hx fun j hj ↦ (Finset.mem_filter.mp hj).2)
          (sum_bernsteinPolynomial_lower_tail_le N S₂ ((Finset.filter_subset _ S).trans hS)
            hδ0 hδ1 hx fun j hj ↦ (Finset.mem_filter.mp hj).2)
    _ = 2 * Real.exp (-(5 / 8 : ℝ) * δ ^ 2 * (N : ℝ)) := by ring

/-- Algebraic tail decay of arbitrary order $s \in \mathbb{N}$ for Bernstein basis sums: for
$N \ge 1$, $0 < \delta \le 1$, $x \in [0, 1]$, and $S \subseteq \{0, \dots, N\}$ with
$|j - N x| \ge \delta N$ on $S$,
$\sum_{j \in S} b_{N, j}(x) \le \frac{2 s!}{((5 / 8) \delta^2)^s N^s}$. -/
theorem sum_bernsteinPolynomial_tail_le_pow_inv {N : ℕ} (hN : 1 ≤ N) {S : Finset ℕ}
    (hS : S ⊆ Finset.range (N + 1)) {δ x : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (s : ℕ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (htail : ∀ j ∈ S, δ * (N : ℝ) ≤ |(j : ℝ) - (N : ℝ) * x|) :
    (∑ j ∈ S, (bernsteinPolynomial ℝ N j).eval x) ≤
      2 * (s.factorial : ℝ) / ((5 / 8 : ℝ) * δ ^ 2) ^ s / (N : ℝ) ^ s := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hc_pos : 0 < (5 / 8 : ℝ) * δ ^ 2 := by positivity
  let y : ℝ := (5 / 8 : ℝ) * δ ^ 2 * (N : ℝ)
  have hy_pos : 0 < y := mul_pos hc_pos hN_pos
  have hpow_exp : y ^ s / (s.factorial : ℝ) ≤ Real.exp y :=
    Real.pow_div_factorial_le_exp (x := y) hy_pos.le s
  have hexp_inv : Real.exp (-y) ≤ (s.factorial : ℝ) / y ^ s := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos y)
      (div_pos (Nat.cast_pos.mpr s.factorial_pos) (pow_pos hy_pos s)),
      inv_div]
    exact hpow_exp
  have hc_ne : ((5 / 8 : ℝ) * δ ^ 2) ^ s ≠ 0 := pow_ne_zero s hc_pos.ne'
  have hN_ne : (N : ℝ) ^ s ≠ 0 := pow_ne_zero s hN_pos.ne'
  calc ∑ j ∈ S, (bernsteinPolynomial ℝ N j).eval x
      ≤ 2 * Real.exp (-(5 / 8 : ℝ) * δ ^ 2 * (N : ℝ)) :=
        sum_bernsteinPolynomial_tail_le_exp hS hδ0 hδ1 hx htail
    _ = 2 * Real.exp (-y) := by
        dsimp only [y]
        congr 2
        ring
    _ ≤ 2 * ((s.factorial : ℝ) / y ^ s) := mul_le_mul_of_nonneg_left hexp_inv zero_le_two
    _ = 2 * (s.factorial : ℝ) / ((5 / 8 : ℝ) * δ ^ 2) ^ s / (N : ℝ) ^ s := by
        dsimp only [y]
        rw [mul_pow]
        field_simp [hc_ne, hN_ne]

end Approximation
