module

public import PaperLib.Analysis.Approximation.LegendreProjection
public import PaperLib.Analysis.Polynomial.Bernstein
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre

import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Bernstein–Durrmeyer Operators and Derriennic's Shifted-Legendre Spectral Theory

This module develops the classical Bernstein–Durrmeyer integral operators $M_n$ on $[0, 1]$
(Durrmeyer 1967), their Banach-space extension as norm-$1$ positive contractions on $L^1([0, 1])$,
and their diagonalization in the $L^2([0, 1])$-orthonormal shifted Legendre basis together with
Ditzian–Ivanov operator commutativity (Derriennic 1981; Ditzian–Ivanov 1989), proved under
standard Lean axioms.

## Main declarations

- `Polynomial.bernsteinDurrmeyerKernel`, `Polynomial.bernsteinDurrmeyerKernel_comm`,
  `Polynomial.bernsteinDurrmeyerKernel_nonneg`, `Polynomial.bernsteinDurrmeyerKernel_le`,
  `Polynomial.integral_bernsteinDurrmeyerKernel_right`,
  `Polynomial.integral_bernsteinDurrmeyerKernel_left`.
- `Polynomial.bernsteinDurrmeyerPoly`, `Polynomial.bernsteinDurrmeyerPoly_mem_degreeLE`,
  `Polynomial.bernsteinDurrmeyer`, `Polynomial.eval_bernsteinDurrmeyerPoly`,
  `Polynomial.bernsteinDurrmeyer_const`, `Polynomial.integral_bernsteinDurrmeyer`.
- `MeasureTheory.bernsteinDurrmeyerToDegreeLE`, `MeasureTheory.bernsteinDurrmeyerCLM`,
  `MeasureTheory.coeFn_bernsteinDurrmeyerCLM`, `MeasureTheory.norm_bernsteinDurrmeyerCLM`.
- `Polynomial.shiftedLegendreRodrigues`,
  `Polynomial.shiftedLegendreRodrigues_eq_sum_bernsteinPolynomial`,
  `Polynomial.eval_shiftedLegendreRodrigues_eq_neg_one_pow_mul_shiftedLegendreOrthonormal`,
  `Polynomial.eq_sum_shiftedLegendreRodrigues_of_mem_degreeLE`,
  `Polynomial.bernsteinDurrmeyerEigenval`.
- `Polynomial.bernsteinDurrmeyerPoly_pow_mem_degreeLE`,
  `Polynomial.coeff_bernsteinDurrmeyerPoly_pow_self`,
  `Polynomial.bernsteinDurrmeyerPoly_shiftedLegendreRodrigues`,
  `Polynomial.bernsteinDurrmeyer_shiftedLegendreRodrigues`,
  `Polynomial.bernsteinDurrmeyerKernel_eq_sum_shiftedLegendreRodrigues`,
  `Polynomial.bernsteinDurrmeyer_eq_sum_shiftedLegendreRodrigues`,
  `Polynomial.bernsteinDurrmeyer_comp_eq_sum_shiftedLegendreRodrigues`,
  `Polynomial.bernsteinDurrmeyer_comm`, `MeasureTheory.bernsteinDurrmeyerCLM_comm`.

## References

* Ulrich Abel, Ana Maria Acu, Margareta Heilmann, Ioan Raşa, *Kernels for composition of
  positive linear operators*, arXiv:2506.23579 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Polynomial

section Kernel

private lemma setIntegral_Icc_eq_intervalIntegral (f : ℝ → ℝ) :
    ∫ y in Set.Icc (0 : ℝ) 1, f y = ∫ y in (0 : ℝ)..1, f y := by
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]

private lemma setIntegral_eval_bernsteinPolynomial {n k : ℕ} (hkn : k ≤ n) :
    ∫ y in Set.Icc (0 : ℝ) 1, (bernsteinPolynomial ℝ n k).eval y = 1 / ((n : ℝ) + 1) := by
  rw [setIntegral_Icc_eq_intervalIntegral, integral_eval_bernsteinPolynomial n k hkn]

private lemma bernsteinPolynomial_mem_degreeLE {n k : ℕ} (hkn : k ≤ n) :
    bernsteinPolynomial ℝ n k ∈ Polynomial.degreeLE ℝ n := by
  rw [mem_degreeLE]
  refine degree_le_of_natDegree_le ?_
  rw [bernsteinPolynomial]
  have h1X : (1 - (X : ℝ[X])).natDegree ≤ 1 := (natDegree_sub_le 1 X).trans (by simp)
  have hpow : ((1 - (X : ℝ[X])) ^ (n - k)).natDegree ≤ n - k :=
    natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (n - k) h1X)
  have hXk : ((n.choose k : ℝ[X]) * X ^ k).natDegree ≤ k := natDegree_mul_le.trans (by simp)
  exact natDegree_mul_le.trans (by omega)

/-- The symmetric degree-$n$ Bernstein–Durrmeyer kernel
$K_n(x, y) = (n + 1) \sum_{k=0}^n b_{n,k}(x)\,b_{n,k}(y)$ on $\mathbb{R} \times \mathbb{R}$. -/
def bernsteinDurrmeyerKernel (n : ℕ) (x y : ℝ) : ℝ :=
  ((n : ℝ) + 1) * ∑ k ∈ Finset.range (n + 1),
    (bernsteinPolynomial ℝ n k).eval x * (bernsteinPolynomial ℝ n k).eval y

/-- Unapplied unfolding of `Polynomial.bernsteinDurrmeyerKernel`. -/
theorem bernsteinDurrmeyerKernel_def (n : ℕ) :
    bernsteinDurrmeyerKernel n = fun x y ↦
      ((n : ℝ) + 1) * ∑ k ∈ Finset.range (n + 1),
        (bernsteinPolynomial ℝ n k).eval x * (bernsteinPolynomial ℝ n k).eval y := by
  ext x y; rfl

/-- Pointwise evaluation of `Polynomial.bernsteinDurrmeyerKernel`. -/
@[grind =]
theorem bernsteinDurrmeyerKernel_apply (n : ℕ) (x y : ℝ) :
    bernsteinDurrmeyerKernel n x y =
      ((n : ℝ) + 1) * ∑ k ∈ Finset.range (n + 1),
        (bernsteinPolynomial ℝ n k).eval x * (bernsteinPolynomial ℝ n k).eval y := by rfl

/-- At degree $n = 0$, the Bernstein–Durrmeyer kernel is identically $1$. -/
@[simp, grind =]
theorem bernsteinDurrmeyerKernel_zero (x y : ℝ) : bernsteinDurrmeyerKernel 0 x y = 1 := by
  simp [bernsteinDurrmeyerKernel_apply, bernsteinPolynomial]

/-- Symmetry $K_n(x, y) = K_n(y, x)$ of the Bernstein–Durrmeyer kernel. -/
theorem bernsteinDurrmeyerKernel_comm (n : ℕ) (x y : ℝ) :
    bernsteinDurrmeyerKernel n x y = bernsteinDurrmeyerKernel n y x := by
  simp only [bernsteinDurrmeyerKernel_apply]
  exact congrArg (((n : ℝ) + 1) * ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

/-- Pointwise nonnegativity $K_n(x, y) \ge 0$ for $x, y \in [0, 1]$. -/
theorem bernsteinDurrmeyerKernel_nonneg (n : ℕ) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ bernsteinDurrmeyerKernel n x y := by
  rw [bernsteinDurrmeyerKernel_apply]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (bernsteinPolynomial_eval_nonneg hx.1 hx.2)
      (bernsteinPolynomial_eval_nonneg hy.1 hy.2))

/-- Joint continuity of `bernsteinDurrmeyerKernel n` under continuous compositions. -/
@[fun_prop]
theorem Continuous.bernsteinDurrmeyerKernel {α : Type*} [TopologicalSpace α] (n : ℕ)
    {g h : α → ℝ} (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun a ↦ Polynomial.bernsteinDurrmeyerKernel n (g a) (h a)) := by
  simp_rw [bernsteinDurrmeyerKernel_apply]
  exact continuous_const.mul (continuous_finsetSum _ fun k _ ↦
    ((bernsteinPolynomial ℝ n k).continuous.comp hg).mul
      ((bernsteinPolynomial ℝ n k).continuous.comp hh))

/-- Joint continuity of $(x, y) \mapsto K_n(x, y)$ on $\mathbb{R} \times \mathbb{R}$. -/
@[fun_prop]
theorem continuous_bernsteinDurrmeyerKernel_uncurry (n : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ bernsteinDurrmeyerKernel n p.1 p.2) := by fun_prop

/-- Continuity of $x \mapsto K_n(x, y)$ for fixed $y \in \mathbb{R}$. -/
@[fun_prop]
theorem continuous_bernsteinDurrmeyerKernel_left (n : ℕ) (y : ℝ) :
    Continuous (fun x ↦ bernsteinDurrmeyerKernel n x y) := by fun_prop

/-- Continuity of $y \mapsto K_n(x, y)$ for fixed $x \in \mathbb{R}$. -/
@[fun_prop]
theorem continuous_bernsteinDurrmeyerKernel_right (n : ℕ) (x : ℝ) :
    Continuous (bernsteinDurrmeyerKernel n x) := by fun_prop

/-- Uniform upper bound $K_n(x, y) \le n + 1$ for $(x, y) \in [0, 1] \times [0, 1]$. -/
theorem bernsteinDurrmeyerKernel_le (n : ℕ) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    bernsteinDurrmeyerKernel n x y ≤ (n : ℝ) + 1 := by
  rw [bernsteinDurrmeyerKernel_apply]
  have hsum (z : ℝ) : ∑ k ∈ Finset.range (n + 1), (bernsteinPolynomial ℝ n k).eval z = 1 := by
    rw [← eval_finsetSum, bernsteinPolynomial.sum, eval_one]
  have hle : ∑ k ∈ Finset.range (n + 1),
      (bernsteinPolynomial ℝ n k).eval x * (bernsteinPolynomial ℝ n k).eval y ≤ 1 :=
    (Finset.sum_le_sum fun k hk ↦ mul_le_of_le_one_right
      (bernsteinPolynomial_eval_nonneg hx.1 hx.2)
      ((Finset.single_le_sum (f := fun j ↦ (bernsteinPolynomial ℝ n j).eval y)
        (fun _ _ ↦ bernsteinPolynomial_eval_nonneg hy.1 hy.2) hk).trans_eq (hsum y))).trans_eq
      (hsum x)
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (mul_one _)

/-- Uniform absolute bound $|K_n(x, y)| \le n + 1$ on $[0, 1] \times [0, 1]$. -/
theorem abs_bernsteinDurrmeyerKernel_le (n : ℕ) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |bernsteinDurrmeyerKernel n x y| ≤ (n : ℝ) + 1 := by
  rw [abs_of_nonneg (bernsteinDurrmeyerKernel_nonneg n hx hy)]
  exact bernsteinDurrmeyerKernel_le n hx hy

/-- Right interval-integral Markov normalization $\int_0^1 K_n(x, y)\,\mathrm{d}y = 1$. -/
@[simp]
theorem intervalIntegral_bernsteinDurrmeyerKernel_right (n : ℕ) (x : ℝ) :
    ∫ y in (0 : ℝ)..1, bernsteinDurrmeyerKernel n x y = 1 := by
  simp_rw [bernsteinDurrmeyerKernel_apply]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (f := fun k y ↦
      (bernsteinPolynomial ℝ n k).eval x * (bernsteinPolynomial ℝ n k).eval y) fun k _ ↦
      (continuous_const.mul (bernsteinPolynomial ℝ n k).continuous).intervalIntegrable 0 1,
    show (∑ k ∈ Finset.range (n + 1), ∫ y in (0 : ℝ)..1,
        (bernsteinPolynomial ℝ n k).eval x * (bernsteinPolynomial ℝ n k).eval y) =
      ∑ k ∈ Finset.range (n + 1), (bernsteinPolynomial ℝ n k).eval x * (1 / ((n : ℝ) + 1)) from
      Finset.sum_congr rfl fun k hk ↦ by
        rw [intervalIntegral.integral_const_mul,
          integral_eval_bernsteinPolynomial n k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))],
    ← Finset.sum_mul, ← eval_finsetSum, bernsteinPolynomial.sum, eval_one, one_mul,
    mul_one_div_cancel (by positivity)]

/-- Right set-integral Markov normalization $\int_{[0, 1]} K_n(x, y)\,\mathrm{d}y = 1$. -/
@[simp]
theorem integral_bernsteinDurrmeyerKernel_right (n : ℕ) (x : ℝ) :
    ∫ y in Set.Icc (0 : ℝ) 1, bernsteinDurrmeyerKernel n x y = 1 := by
  rw [setIntegral_Icc_eq_intervalIntegral, intervalIntegral_bernsteinDurrmeyerKernel_right]

/-- Left interval-integral Markov normalization $\int_0^1 K_n(x, y)\,\mathrm{d}x = 1$. -/
@[simp]
theorem intervalIntegral_bernsteinDurrmeyerKernel_left (n : ℕ) (y : ℝ) :
    ∫ x in (0 : ℝ)..1, bernsteinDurrmeyerKernel n x y = 1 := by
  simp_rw [bernsteinDurrmeyerKernel_comm n _ y]
  exact intervalIntegral_bernsteinDurrmeyerKernel_right n y

/-- Left set-integral Markov normalization $\int_{[0, 1]} K_n(x, y)\,\mathrm{d}x = 1$. -/
@[simp]
theorem integral_bernsteinDurrmeyerKernel_left (n : ℕ) (y : ℝ) :
    ∫ x in Set.Icc (0 : ℝ) 1, bernsteinDurrmeyerKernel n x y = 1 := by
  rw [setIntegral_Icc_eq_intervalIntegral, intervalIntegral_bernsteinDurrmeyerKernel_left]

end Kernel

section Operator

/-- Algebraic Bernstein–Durrmeyer polynomial
$M_n^{\mathrm{poly}}(f) = (n + 1) \sum_{k=0}^n \bigl(\int_{[0, 1]} f(y)\,b_{n,k}(y)\,\mathrm{d}y
\bigr) b_{n,k}(X) \in \mathbb{R}[X]$. -/
def bernsteinDurrmeyerPoly (n : ℕ) (f : ℝ → ℝ) : ℝ[X] :=
  C ((n : ℝ) + 1) * ∑ k ∈ Finset.range (n + 1),
    C (∫ y in Set.Icc (0 : ℝ) 1, f y * (bernsteinPolynomial ℝ n k).eval y) *
      bernsteinPolynomial ℝ n k

/-- Unapplied unfolding of `Polynomial.bernsteinDurrmeyerPoly`. -/
theorem bernsteinDurrmeyerPoly_def (n : ℕ) :
    bernsteinDurrmeyerPoly n = fun f ↦
      C ((n : ℝ) + 1) * ∑ k ∈ Finset.range (n + 1),
        C (∫ y in Set.Icc (0 : ℝ) 1, f y * (bernsteinPolynomial ℝ n k).eval y) *
          bernsteinPolynomial ℝ n k := by ext1 f; rfl

/-- Evaluation of `Polynomial.bernsteinDurrmeyerPoly`. -/
@[grind =]
theorem bernsteinDurrmeyerPoly_apply (n : ℕ) (f : ℝ → ℝ) :
    bernsteinDurrmeyerPoly n f =
      C ((n : ℝ) + 1) * ∑ k ∈ Finset.range (n + 1),
        C (∫ y in Set.Icc (0 : ℝ) 1, f y * (bernsteinPolynomial ℝ n k).eval y) *
          bernsteinPolynomial ℝ n k := by rfl

/-- `bernsteinDurrmeyerPoly n f` has degree at most $n$. -/
theorem bernsteinDurrmeyerPoly_mem_degreeLE (n : ℕ) (f : ℝ → ℝ) :
    bernsteinDurrmeyerPoly n f ∈ Polynomial.degreeLE ℝ n := by
  rw [bernsteinDurrmeyerPoly_apply, ← smul_eq_C_mul]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k hk ↦ ?_)
  rw [← smul_eq_C_mul]
  exact Submodule.smul_mem _ _
    (bernsteinPolynomial_mem_degreeLE (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))

/-- Pointwise Bernstein–Durrmeyer integral operator
$(M_n f)(x) = \int_{[0, 1]} f(y)\,K_n(x, y)\,\mathrm{d}y$. -/
def bernsteinDurrmeyer (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Set.Icc (0 : ℝ) 1, f y * bernsteinDurrmeyerKernel n x y

/-- Unapplied unfolding of `Polynomial.bernsteinDurrmeyer`. -/
theorem bernsteinDurrmeyer_def (n : ℕ) :
    bernsteinDurrmeyer n = fun f x ↦
      ∫ y in Set.Icc (0 : ℝ) 1, f y * bernsteinDurrmeyerKernel n x y := by ext f x; rfl

/-- Pointwise evaluation of `Polynomial.bernsteinDurrmeyer`. -/
@[grind =]
theorem bernsteinDurrmeyer_apply (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    bernsteinDurrmeyer n f x =
      ∫ y in Set.Icc (0 : ℝ) 1, f y * bernsteinDurrmeyerKernel n x y := by rfl

/-- Interval-integral representation of `bernsteinDurrmeyer n f x` over $[0, 1]$. -/
theorem bernsteinDurrmeyer_eq_intervalIntegral (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    bernsteinDurrmeyer n f x = ∫ y in (0 : ℝ)..1, f y * bernsteinDurrmeyerKernel n x y :=
  setIntegral_Icc_eq_intervalIntegral _

/-- Almost-everywhere invariance of `bernsteinDurrmeyerPoly n` on $[0, 1]$. -/
theorem bernsteinDurrmeyerPoly_congr_ae (n : ℕ) {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] g) :
    bernsteinDurrmeyerPoly n f = bernsteinDurrmeyerPoly n g := by
  simp only [bernsteinDurrmeyerPoly_apply]
  refine congrArg (C ((n : ℝ) + 1) * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  congr 2
  exact integral_congr_ae (by filter_upwards [h] with y hy; rw [hy])

/-- Almost-everywhere invariance of `bernsteinDurrmeyer n` on $[0, 1]$. -/
theorem bernsteinDurrmeyer_congr_ae (n : ℕ) {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] g) (x : ℝ) :
    bernsteinDurrmeyer n f x = bernsteinDurrmeyer n g x := by
  rw [bernsteinDurrmeyer_apply, bernsteinDurrmeyer_apply]
  exact integral_congr_ae (by filter_upwards [h] with y hy; rw [hy])

/-- For $f \in L^1([0, 1])$, evaluating `bernsteinDurrmeyerPoly n f` at $x \in \mathbb{R}$
coincides with `bernsteinDurrmeyer n f x`. -/
theorem eval_bernsteinDurrmeyerPoly (n : ℕ) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume) (x : ℝ) :
    (bernsteinDurrmeyerPoly n f).eval x = bernsteinDurrmeyer n f x := by
  have hint (k : ℕ) (_ : k ∈ Finset.range (n + 1)) : IntegrableOn
      (fun y ↦ f y * ((bernsteinPolynomial ℝ n k).eval x * (bernsteinPolynomial ℝ n k).eval y))
      (Set.Icc (0 : ℝ) 1) volume :=
    hf.mul_continuousOn
      (continuous_const.mul (bernsteinPolynomial ℝ n k).continuous).continuousOn isCompact_Icc
  rw [bernsteinDurrmeyer_apply, show (fun y ↦ f y * bernsteinDurrmeyerKernel n x y) = fun y ↦
      ((n : ℝ) + 1) * ∑ k ∈ Finset.range (n + 1),
        f y * ((bernsteinPolynomial ℝ n k).eval x * (bernsteinPolynomial ℝ n k).eval y) by
      ext y; rw [bernsteinDurrmeyerKernel_apply, ← mul_assoc, mul_comm (f y), mul_assoc,
        Finset.mul_sum],
    integral_const_mul, integral_finsetSum _ hint, bernsteinDurrmeyerPoly_apply, eval_mul, eval_C,
    eval_finsetSum]
  refine congrArg (((n : ℝ) + 1) * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [eval_mul, eval_C, show (fun y ↦
      f y * ((bernsteinPolynomial ℝ n k).eval x * (bernsteinPolynomial ℝ n k).eval y)) =
      fun y ↦ (bernsteinPolynomial ℝ n k).eval x * (f y * (bernsteinPolynomial ℝ n k).eval y) by
      ext y; ring, integral_const_mul, mul_comm]

/-- For $f \in L^1([0, 1])$, `bernsteinDurrmeyer n f` is continuous on all of $\mathbb{R}$. -/
theorem continuous_bernsteinDurrmeyer (n : ℕ) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume) :
    Continuous (bernsteinDurrmeyer n f) :=
  (bernsteinDurrmeyerPoly n f).continuous.congr (eval_bernsteinDurrmeyerPoly n hf)

/-- For $f \in L^1([0, 1])$, `bernsteinDurrmeyer n f` is integrable on $[0, 1]$. -/
theorem integrableOn_bernsteinDurrmeyer (n : ℕ) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume) :
    IntegrableOn (bernsteinDurrmeyer n f) (Set.Icc (0 : ℝ) 1) volume :=
  (continuous_bernsteinDurrmeyer n hf).integrableOn_Icc

/-- Additivity of `bernsteinDurrmeyerPoly n` on $L^1([0, 1])$. -/
theorem bernsteinDurrmeyerPoly_add (n : ℕ) {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume)
    (hg : IntegrableOn g (Set.Icc (0 : ℝ) 1) volume) :
    bernsteinDurrmeyerPoly n (f + g) =
      bernsteinDurrmeyerPoly n f + bernsteinDurrmeyerPoly n g := by
  simp only [bernsteinDurrmeyerPoly_apply, Pi.add_apply]
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine congrArg (C ((n : ℝ) + 1) * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  have hk := (bernsteinPolynomial ℝ n k).continuous.continuousOn (s := Set.Icc 0 1)
  rw [show (fun y ↦ (f y + g y) * (bernsteinPolynomial ℝ n k).eval y) =
      fun y ↦ f y * (bernsteinPolynomial ℝ n k).eval y +
        g y * (bernsteinPolynomial ℝ n k).eval y by ext y; ring,
    integral_add (hf.mul_continuousOn hk isCompact_Icc) (hg.mul_continuousOn hk isCompact_Icc),
    C_add, add_mul]

/-- Scalar homogeneity of `bernsteinDurrmeyerPoly n`. -/
theorem bernsteinDurrmeyerPoly_smul (n : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    bernsteinDurrmeyerPoly n (c • f) = c • bernsteinDurrmeyerPoly n f := by
  simp only [bernsteinDurrmeyerPoly_apply, Pi.smul_apply, smul_eq_mul]
  rw [smul_eq_C_mul, ← mul_assoc, mul_comm (C c), mul_assoc]
  refine congrArg (C ((n : ℝ) + 1) * ·) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (fun y ↦ c * f y * (bernsteinPolynomial ℝ n k).eval y) =
      fun y ↦ c * (f y * (bernsteinPolynomial ℝ n k).eval y) by ext y; ring,
    integral_const_mul, C_mul, mul_assoc]

/-- Additivity of `bernsteinDurrmeyer n` on $L^1([0, 1])$. -/
theorem bernsteinDurrmeyer_add (n : ℕ) {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume)
    (hg : IntegrableOn g (Set.Icc (0 : ℝ) 1) volume) (x : ℝ) :
    bernsteinDurrmeyer n (f + g) x =
      bernsteinDurrmeyer n f x + bernsteinDurrmeyer n g x := by
  rw [← eval_bernsteinDurrmeyerPoly n (hf.add hg), bernsteinDurrmeyerPoly_add n hf hg, eval_add,
    eval_bernsteinDurrmeyerPoly n hf, eval_bernsteinDurrmeyerPoly n hg]

/-- Scalar homogeneity of `bernsteinDurrmeyer n`. -/
theorem bernsteinDurrmeyer_smul (n : ℕ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    bernsteinDurrmeyer n (c • f) x = c * bernsteinDurrmeyer n f x := by
  simp only [bernsteinDurrmeyer_apply, Pi.smul_apply, smul_eq_mul]
  rw [show (fun y ↦ c * f y * bernsteinDurrmeyerKernel n x y) =
      fun y ↦ c * (f y * bernsteinDurrmeyerKernel n x y) by ext y; ring, integral_const_mul]

/-- Positivity of `bernsteinDurrmeyer n` under a.e. nonnegativity on $[0, 1]$. -/
theorem bernsteinDurrmeyer_nonneg_ae (n : ℕ) {f : ℝ → ℝ}
    (hf : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] f) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ bernsteinDurrmeyer n f x := by
  rw [bernsteinDurrmeyer_apply]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hf, ae_restrict_mem measurableSet_Icc] with y hy hyIcc
  exact mul_nonneg hy (bernsteinDurrmeyerKernel_nonneg n hx hyIcc)

/-- Pointwise positivity of `bernsteinDurrmeyer n` on $[0, 1]$. -/
theorem bernsteinDurrmeyer_nonneg (n : ℕ) {f : ℝ → ℝ}
    (hf : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f y) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ bernsteinDurrmeyer n f x :=
  bernsteinDurrmeyer_nonneg_ae n
    ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hf)) hx

/-- Reproduction of constant functions by `bernsteinDurrmeyer n`. -/
@[simp]
theorem bernsteinDurrmeyer_const (n : ℕ) (c x : ℝ) :
    bernsteinDurrmeyer n (fun _ ↦ c) x = c := by
  rw [bernsteinDurrmeyer_apply, integral_const_mul, integral_bernsteinDurrmeyerKernel_right,
    mul_one]

/-- Reproduction of constant polynomials by `bernsteinDurrmeyerPoly n`. -/
@[simp]
theorem bernsteinDurrmeyerPoly_const (n : ℕ) (c : ℝ) :
    bernsteinDurrmeyerPoly n (fun _ ↦ c) = C c :=
  Polynomial.funext fun x ↦ by
    rw [eval_bernsteinDurrmeyerPoly n continuous_const.integrableOn_Icc, bernsteinDurrmeyer_const,
      eval_C]

/-- Conservation of mass $\int_{[0, 1]} (M_n f)(x)\,\mathrm{d}x = \int_{[0, 1]} f(y)\,\mathrm{d}y$
for $f \in L^1([0, 1])$. -/
theorem integral_bernsteinDurrmeyer (n : ℕ) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume) :
    ∫ x in Set.Icc (0 : ℝ) 1, bernsteinDurrmeyer n f x = ∫ y in Set.Icc (0 : ℝ) 1, f y := by
  simp_rw [← eval_bernsteinDurrmeyerPoly n hf, bernsteinDurrmeyerPoly_apply, eval_mul, eval_C,
    eval_finsetSum, eval_mul, eval_C]
  rw [integral_const_mul,
    integral_finsetSum (f := fun k x ↦
      (∫ y in Set.Icc (0 : ℝ) 1, f y * (bernsteinPolynomial ℝ n k).eval y) *
        (bernsteinPolynomial ℝ n k).eval x) _ fun k _ ↦
      (continuous_const.mul (bernsteinPolynomial ℝ n k).continuous).integrableOn_Icc,
    show (∑ k ∈ Finset.range (n + 1), ∫ x in Set.Icc (0 : ℝ) 1,
        (∫ y in Set.Icc (0 : ℝ) 1, f y * (bernsteinPolynomial ℝ n k).eval y) *
          (bernsteinPolynomial ℝ n k).eval x) =
      (∑ k ∈ Finset.range (n + 1),
        ∫ y in Set.Icc (0 : ℝ) 1, f y * (bernsteinPolynomial ℝ n k).eval y) *
          (1 / ((n : ℝ) + 1)) by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [integral_const_mul,
        setIntegral_eval_bernsteinPolynomial (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))],
    ← mul_assoc, mul_comm ((n : ℝ) + 1), mul_assoc, mul_one_div_cancel (by positivity), mul_one,
    ← integral_finsetSum (f := fun k y ↦ f y * (bernsteinPolynomial ℝ n k).eval y) _ fun k _ ↦
      hf.mul_continuousOn (bernsteinPolynomial ℝ n k).continuous.continuousOn isCompact_Icc]
  refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
  rw [← Finset.mul_sum, ← eval_finsetSum, bernsteinPolynomial.sum, eval_one, mul_one]

end Operator

end Polynomial

namespace MeasureTheory

section L1Operator

private lemma integrableOn_Icc_coeFn (f : Lp ℝ 1 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    IntegrableOn f (Set.Icc (0 : ℝ) 1) volume := L1.integrable_coeFn f

private lemma memLp_bernsteinDurrmeyer_coeFn (n : ℕ)
    (f : Lp ℝ 1 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    MemLp (Polynomial.bernsteinDurrmeyer n f) 1 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  memLp_one_iff_integrable.mpr
    (Polynomial.integrableOn_bernsteinDurrmeyer n (integrableOn_Icc_coeFn f))

/-- Linear Bernstein–Durrmeyer map from $L^1([0, 1])$ into `Polynomial.degreeLE ℝ n`. -/
def bernsteinDurrmeyerToDegreeLE (n : ℕ) :
    Lp ℝ 1 (volume.restrict (Set.Icc (0 : ℝ) 1)) →ₗ[ℝ] Polynomial.degreeLE ℝ n where
  toFun f := ⟨Polynomial.bernsteinDurrmeyerPoly n f,
    Polynomial.bernsteinDurrmeyerPoly_mem_degreeLE n f⟩
  map_add' f g := Subtype.ext <|
    (Polynomial.bernsteinDurrmeyerPoly_congr_ae n (Lp.coeFn_add f g)).trans
      (Polynomial.bernsteinDurrmeyerPoly_add n
        (integrableOn_Icc_coeFn f) (integrableOn_Icc_coeFn g))
  map_smul' c f := Subtype.ext <| by
    simpa only [SetLike.val_smul, RingHom.id_apply] using
      (Polynomial.bernsteinDurrmeyerPoly_congr_ae n (Lp.coeFn_smul c f)).trans
        (Polynomial.bernsteinDurrmeyerPoly_smul n c f)

/-- Unapplied coercion unfolding of `MeasureTheory.bernsteinDurrmeyerToDegreeLE`. -/
theorem bernsteinDurrmeyerToDegreeLE_def (n : ℕ) :
    (bernsteinDurrmeyerToDegreeLE n :
        Lp ℝ 1 (volume.restrict (Set.Icc (0 : ℝ) 1)) → Polynomial.degreeLE ℝ n) =
      fun f ↦ ⟨Polynomial.bernsteinDurrmeyerPoly n f,
        Polynomial.bernsteinDurrmeyerPoly_mem_degreeLE n f⟩ := by ext1 f; rfl

/-- Polynomial coercion of `MeasureTheory.bernsteinDurrmeyerToDegreeLE`. -/
@[simp, grind =]
theorem coe_bernsteinDurrmeyerToDegreeLE_apply (n : ℕ)
    (f : Lp ℝ 1 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    ((bernsteinDurrmeyerToDegreeLE n f : Polynomial.degreeLE ℝ n) : Polynomial ℝ) =
      Polynomial.bernsteinDurrmeyerPoly n f := by rfl

private def bernsteinDurrmeyerLM (n : ℕ) :
    Lp ℝ 1 (volume.restrict (Set.Icc (0 : ℝ) 1)) →ₗ[ℝ]
      Lp ℝ 1 (volume.restrict (Set.Icc (0 : ℝ) 1)) where
  toFun f := (memLp_bernsteinDurrmeyer_coeFn n f).toLp (Polynomial.bernsteinDurrmeyer n f)
  map_add' f g := by
    rw [Lp.ext_iff]
    let uf := (memLp_bernsteinDurrmeyer_coeFn n f).toLp (Polynomial.bernsteinDurrmeyer n f)
    let ug := (memLp_bernsteinDurrmeyer_coeFn n g).toLp (Polynomial.bernsteinDurrmeyer n g)
    filter_upwards [(memLp_bernsteinDurrmeyer_coeFn n (f + g)).coeFn_toLp, Lp.coeFn_add uf ug,
      (memLp_bernsteinDurrmeyer_coeFn n f).coeFn_toLp,
      (memLp_bernsteinDurrmeyer_coeFn n g).coeFn_toLp] with x hx1 hx2 hx3 hx4
    rw [hx1, hx2, Pi.add_apply, hx3, hx4,
      Polynomial.bernsteinDurrmeyer_congr_ae n (Lp.coeFn_add f g) x,
      Polynomial.bernsteinDurrmeyer_add n (integrableOn_Icc_coeFn f) (integrableOn_Icc_coeFn g) x]
  map_smul' c f := by
    rw [Lp.ext_iff]
    let uf := (memLp_bernsteinDurrmeyer_coeFn n f).toLp (Polynomial.bernsteinDurrmeyer n f)
    filter_upwards [(memLp_bernsteinDurrmeyer_coeFn n (c • f)).coeFn_toLp, Lp.coeFn_smul c uf,
      (memLp_bernsteinDurrmeyer_coeFn n f).coeFn_toLp] with x hx1 hx2 hx3
    rw [RingHom.id_apply, hx1, hx2, Pi.smul_apply, smul_eq_mul, hx3,
      Polynomial.bernsteinDurrmeyer_congr_ae n (Lp.coeFn_smul c f) x,
      Polynomial.bernsteinDurrmeyer_smul n c f x]

private lemma norm_bernsteinDurrmeyerLM_le (n : ℕ)
    (f : Lp ℝ 1 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    ‖bernsteinDurrmeyerLM n f‖ ≤ 1 * ‖f‖ := by
  have hf_int := integrableOn_Icc_coeFn f
  have hf_abs : IntegrableOn (fun y ↦ |f y|) (Set.Icc (0 : ℝ) 1) volume := hf_int.norm
  have hcoe : bernsteinDurrmeyerLM n f =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      Polynomial.bernsteinDurrmeyer n f := (memLp_bernsteinDurrmeyer_coeFn n f).coeFn_toLp
  rw [one_mul, L1.norm_eq_integral_norm, L1.norm_eq_integral_norm,
    show ∫ x, ‖bernsteinDurrmeyerLM n f x‖ ∂volume.restrict (Set.Icc (0 : ℝ) 1) =
      ∫ x in Set.Icc (0 : ℝ) 1, |Polynomial.bernsteinDurrmeyer n f x| from
      integral_congr_ae (by filter_upwards [hcoe] with x hx; rw [hx, Real.norm_eq_abs])]
  refine (setIntegral_mono_on
    (Polynomial.continuous_bernsteinDurrmeyer n hf_int).abs.integrableOn_Icc
    (Polynomial.integrableOn_bernsteinDurrmeyer n hf_abs)
    measurableSet_Icc fun x hx ↦ ?_).trans_eq (Polynomial.integral_bernsteinDurrmeyer n hf_abs)
  rw [Polynomial.bernsteinDurrmeyer_apply, Polynomial.bernsteinDurrmeyer_apply, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
    (hf_int.mul_continuousOn
      (Polynomial.continuous_bernsteinDurrmeyerKernel_right n x).continuousOn isCompact_Icc).norm
    (hf_abs.mul_continuousOn
      (Polynomial.continuous_bernsteinDurrmeyerKernel_right n x).continuousOn isCompact_Icc)
    measurableSet_Icc fun y hy ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Polynomial.bernsteinDurrmeyerKernel_nonneg n hx hy)]

/-- The continuous linear Bernstein–Durrmeyer operator on $L^1([0, 1])$. -/
def bernsteinDurrmeyerCLM (n : ℕ) :
    Lp ℝ 1 (volume.restrict (Set.Icc (0 : ℝ) 1)) →L[ℝ]
      Lp ℝ 1 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  (bernsteinDurrmeyerLM n).mkContinuous 1 (norm_bernsteinDurrmeyerLM_le n)

/-- Almost-everywhere evaluation of `bernsteinDurrmeyerCLM n f` on $[0, 1]$. -/
theorem coeFn_bernsteinDurrmeyerCLM (n : ℕ)
    (f : Lp ℝ 1 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    bernsteinDurrmeyerCLM n f =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      Polynomial.bernsteinDurrmeyer n f :=
  (memLp_bernsteinDurrmeyer_coeFn n f).coeFn_toLp

/-- $L^1([0, 1])$ contractivity `‖bernsteinDurrmeyerCLM n f‖ ≤ ‖f‖`. -/
theorem norm_bernsteinDurrmeyerCLM_apply_le (n : ℕ)
    (f : Lp ℝ 1 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    ‖bernsteinDurrmeyerCLM n f‖ ≤ ‖f‖ := by
  change ‖bernsteinDurrmeyerLM n f‖ ≤ ‖f‖
  simpa only [one_mul] using norm_bernsteinDurrmeyerLM_le n f

/-- Exact operator norm `‖bernsteinDurrmeyerCLM n‖ = 1` on $L^1([0, 1])$. -/
@[simp]
theorem norm_bernsteinDurrmeyerCLM (n : ℕ) : ‖bernsteinDurrmeyerCLM n‖ = 1 := by
  refine ContinuousLinearMap.opNorm_eq_of_bounds zero_le_one
    (fun f ↦ by simpa only [one_mul] using norm_bernsteinDurrmeyerCLM_apply_le n f) fun N _ hN ↦ ?_
  let μ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hu_mem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 1 μ :=
    memLp_one_iff_integrable.mpr continuous_const.integrableOn_Icc
  let u : Lp ℝ 1 μ := hu_mem.toLp (fun _ ↦ 1)
  have hu_coe : u =ᵐ[μ] fun _ ↦ (1 : ℝ) := hu_mem.coeFn_toLp
  have hu_norm : ‖u‖ = 1 := by
    rw [L1.norm_eq_integral_norm, show ∫ x, ‖u x‖ ∂μ = ∫ _ in Set.Icc (0 : ℝ) 1, (1 : ℝ) from
      integral_congr_ae (by filter_upwards [hu_coe] with x hx; simp [hx]),
      setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le zero_le_one, sub_zero]
  have hMu : bernsteinDurrmeyerCLM n u = u := by
    rw [Lp.ext_iff]
    filter_upwards [coeFn_bernsteinDurrmeyerCLM n u, hu_coe] with x hx1 hx2
    rw [hx1, Polynomial.bernsteinDurrmeyer_congr_ae n hu_coe x,
      Polynomial.bernsteinDurrmeyer_const, hx2]
  have h1 := hN u
  rwa [hMu, hu_norm, mul_one] at h1

end L1Operator

end MeasureTheory

namespace Polynomial

section RodriguesAndEigenvalues

/-- The $k$-th Rodrigues-normalized shifted Legendre polynomial on $[0, 1]$:
$L_k(X) = \frac{\sqrt{2k + 1}}{k!}\,\frac{\mathrm{d}^k}{\mathrm{d}X^k}\bigl(X^k (1 - X)^k\bigr)$. -/
def shiftedLegendreRodrigues (k : ℕ) : ℝ[X] :=
  C (Real.sqrt (2 * (k : ℝ) + 1) / (k.factorial : ℝ)) *
    Polynomial.derivative^[k] (X ^ k * (1 - X) ^ k)

/-- Unapplied unfolding of `Polynomial.shiftedLegendreRodrigues`. -/
theorem shiftedLegendreRodrigues_def :
    shiftedLegendreRodrigues = fun (k : ℕ) ↦
      C (Real.sqrt (2 * (k : ℝ) + 1) / (k.factorial : ℝ)) *
        Polynomial.derivative^[k] (X ^ k * (1 - X) ^ k) := by ext1 k; rfl

/-- Evaluation of `Polynomial.shiftedLegendreRodrigues`. -/
@[grind =]
theorem shiftedLegendreRodrigues_apply (k : ℕ) :
    shiftedLegendreRodrigues k =
      C (Real.sqrt (2 * (k : ℝ) + 1) / (k.factorial : ℝ)) *
        Polynomial.derivative^[k] (X ^ k * (1 - X) ^ k) := by rfl

/-- At degree $k = 0$, `shiftedLegendreRodrigues 0 = 1`. -/
@[simp, grind =]
theorem shiftedLegendreRodrigues_zero : shiftedLegendreRodrigues 0 = 1 := by
  simp [shiftedLegendreRodrigues_apply]

/-- At degree $k = 1$, `shiftedLegendreRodrigues 1 = C (Real.sqrt 3) * (1 - 2 * X)`. -/
theorem shiftedLegendreRodrigues_one :
    shiftedLegendreRodrigues 1 = C (Real.sqrt 3) * (1 - 2 * X) := by
  rw [shiftedLegendreRodrigues_apply]
  simp only [Nat.cast_one, mul_one, show (2 : ℝ) + 1 = 3 by norm_num, Nat.factorial_one, div_one,
    Function.iterate_one, pow_one]
  rw [show (X : ℝ[X]) * (1 - X) = X - X ^ 2 by ring, derivative_sub, derivative_X, derivative_X_pow]
  norm_num; rfl

/-- Algebraic bridge `shiftedLegendreRodrigues k = √(2k + 1) * (shiftedLegendre k).map (ℤ → ℝ)`. -/
theorem shiftedLegendreRodrigues_eq_C_mul_map_shiftedLegendre (k : ℕ) :
    shiftedLegendreRodrigues k =
      C (Real.sqrt (2 * (k : ℝ) + 1)) * (shiftedLegendre k).map (algebraMap ℤ ℝ) := by
  have hmap := congrArg (Polynomial.map (algebraMap ℤ ℝ)) (factorial_mul_shiftedLegendre_eq k)
  rw [Polynomial.map_mul, ← C_eq_natCast, map_C, eq_intCast, Int.cast_natCast,
    ← iterate_derivative_map] at hmap
  simp only [Polynomial.map_mul, Polynomial.map_pow, map_X, Polynomial.map_sub,
    Polynomial.map_one] at hmap
  rw [shiftedLegendreRodrigues_apply, ← hmap, ← mul_assoc, ← C_mul,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]

/-- Pointwise bridge:
`(shiftedLegendreRodrigues k).eval x = √(2k + 1) * aeval x (shiftedLegendre k)`. -/
theorem eval_shiftedLegendreRodrigues_eq_sqrt_mul_aeval_shiftedLegendre (k : ℕ) (x : ℝ) :
    (shiftedLegendreRodrigues k).eval x =
      Real.sqrt (2 * (k : ℝ) + 1) * aeval x (shiftedLegendre k) := by
  rw [shiftedLegendreRodrigues_eq_C_mul_map_shiftedLegendre, eval_mul, eval_C, eval_map_algebraMap]

/-- Sign-exact bridge:
`(shiftedLegendreRodrigues k).eval x = (-1)^k * shiftedLegendreOrthonormal k x`. -/
theorem eval_shiftedLegendreRodrigues_eq_neg_one_pow_mul_shiftedLegendreOrthonormal
    (k : ℕ) (x : ℝ) :
    (shiftedLegendreRodrigues k).eval x = (-1 : ℝ) ^ k * shiftedLegendreOrthonormal k x := by
  rw [eval_shiftedLegendreRodrigues_eq_sqrt_mul_aeval_shiftedLegendre,
    shiftedLegendreOrthonormal_apply,
    legendre_eval_eq_neg_one_pow_mul_aeval_add_one_div_two k (2 * x - 1),
    show (2 * x - 1 + 1) / 2 = x by ring]
  have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← mul_pow, show (-1 : ℝ) * -1 = 1 by norm_num, one_pow]
  calc Real.sqrt (2 * (k : ℝ) + 1) * (aeval x) (shiftedLegendre k)
    _ = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
          (Real.sqrt (2 * (k : ℝ) + 1) * (aeval x) (shiftedLegendre k)) := by rw [hsign, one_mul]
    _ = (-1 : ℝ) ^ k *
          (Real.sqrt (2 * (k : ℝ) + 1) * ((-1 : ℝ) ^ k * (aeval x) (shiftedLegendre k))) := by ring

private lemma iterate_derivative_one_sub_X_pow (k : ℕ) :
    ∀ j : ℕ, Polynomial.derivative^[j] ((1 - (X : ℝ[X])) ^ k) =
      C ((-1 : ℝ) ^ j * (k.descFactorial j : ℝ)) * (1 - X) ^ (k - j)
  | 0 => by simp
  | j + 1 => by
    rw [Function.iterate_succ_apply', iterate_derivative_one_sub_X_pow k j, derivative_C_mul]
    by_cases hjk : j < k
    · have hsub : k - j = (k - (j + 1)) + 1 := by omega
      rw [hsub, derivative_pow, derivative_sub, derivative_one, derivative_X, zero_sub,
        Nat.add_one_sub_one, Nat.descFactorial_succ, ← hsub, pow_succ (-1 : ℝ) j]
      push_cast; simp only [C_mul, C_neg, map_one]; ring
    · rw [show k - j = 0 by omega, pow_zero, derivative_one, mul_zero,
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, mul_zero, map_zero,
        zero_mul]

/-- Leibniz expansion of `shiftedLegendreRodrigues k` in the degree-$k$ Bernstein basis:
$L_k(X) = \sqrt{2k + 1} \sum_{j=0}^k (-1)^j \binom{k}{j} b_{k,j}(X)$. -/
theorem shiftedLegendreRodrigues_eq_sum_bernsteinPolynomial (k : ℕ) :
    shiftedLegendreRodrigues k =
      C (Real.sqrt (2 * (k : ℝ) + 1)) * ∑ j ∈ Finset.range (k + 1),
        C ((-1 : ℝ) ^ j * (k.choose j : ℝ)) * bernsteinPolynomial ℝ k j := by
  rw [shiftedLegendreRodrigues_apply, mul_comm (X ^ k),
    iterate_derivative_mul_X_pow k k ((1 - X) ^ k), min_self]
  have hrew : ∑ i ∈ Finset.range (k + 1),
      (k.choose i * k.descFactorial i) •
        (Polynomial.derivative^[k - i] ((1 - (X : ℝ[X])) ^ k) * X ^ (k - i)) =
      ∑ j ∈ Finset.range (k + 1),
        C ((k.factorial : ℝ) * ((-1 : ℝ) ^ j * (k.choose j : ℝ))) * bernsteinPolynomial ℝ k j := by
    refine Finset.sum_bij (fun i _ ↦ k - i) (fun _ _ ↦ Finset.mem_range.mpr (by omega))
      (fun _ hi₁ _ hi₂ _ ↦ by
        have := Finset.mem_range.mp hi₁; have := Finset.mem_range.mp hi₂; omega)
      (fun j hj ↦ ⟨k - j, Finset.mem_range.mpr (by omega), by
        have := Finset.mem_range.mp hj; omega⟩) fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    set j := k - i
    have hij : k - j = i := by omega
    have hfac := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le k i)
    rw [Nat.sub_sub_self hik] at hfac
    have hcomb : ((k.choose i : ℝ) * (k.descFactorial i : ℝ) * (k.descFactorial j : ℝ)) =
        (k.factorial : ℝ) * (k.choose j : ℝ) * (k.choose j : ℝ) := by
      exact_mod_cast (calc
        k.choose i * k.descFactorial i * k.descFactorial j
          = (k.choose j * j.factorial * i.factorial) * k.choose j * k.choose j := by
            rw [Nat.descFactorial_eq_factorial_mul_choose k i,
              Nat.descFactorial_eq_factorial_mul_choose k j, ← Nat.choose_symm hik]; ring
        _ = k.factorial * k.choose j * k.choose j := by rw [hfac])
    rw [iterate_derivative_one_sub_X_pow, hij, nsmul_eq_mul, bernsteinPolynomial,
      ← C_eq_natCast (k.choose j), ← map_natCast C (k.choose i * k.descFactorial i), hij]
    calc C ((k.choose i * k.descFactorial i : ℕ) : ℝ) *
          (C ((-1 : ℝ) ^ j * (k.descFactorial j : ℝ)) * (1 - X) ^ i * X ^ j)
      _ = C (((k.choose i : ℝ) * (k.descFactorial i : ℝ) * (k.descFactorial j : ℝ)) *
            (-1 : ℝ) ^ j) * (X ^ j * (1 - X) ^ i) := by push_cast; simp only [C_mul]; ring
      _ = C ((k.factorial : ℝ) * ((-1 : ℝ) ^ j * (k.choose j : ℝ))) *
            (C (k.choose j : ℝ) * X ^ j * (1 - X) ^ i) := by rw [hcomb]; simp only [C_mul]; ring
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [hrew, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_assoc, ← C_mul, show Real.sqrt (2 * (k : ℝ) + 1) / (k.factorial : ℝ) *
      ((k.factorial : ℝ) * ((-1 : ℝ) ^ j * (k.choose j : ℝ))) =
      Real.sqrt (2 * (k : ℝ) + 1) * ((-1 : ℝ) ^ j * (k.choose j : ℝ)) by field_simp [hfac],
    C_mul, mul_assoc]

/-- Pointwise Bernstein-basis expansion of `(shiftedLegendreRodrigues k).eval x`. -/
theorem eval_shiftedLegendreRodrigues_eq_sum_bernsteinPolynomial (k : ℕ) (x : ℝ) :
    (shiftedLegendreRodrigues k).eval x =
      Real.sqrt (2 * (k : ℝ) + 1) * ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * (k.choose j : ℝ) * (bernsteinPolynomial ℝ k j).eval x := by
  rw [shiftedLegendreRodrigues_eq_sum_bernsteinPolynomial, eval_mul, eval_C, eval_finsetSum]
  exact congrArg (Real.sqrt (2 * (k : ℝ) + 1) * ·)
    (Finset.sum_congr rfl fun _ _ ↦ by rw [eval_mul, eval_C])

/-- Exact degree `(shiftedLegendreRodrigues k).natDegree = k`. -/
@[simp]
theorem natDegree_shiftedLegendreRodrigues (k : ℕ) :
    (shiftedLegendreRodrigues k).natDegree = k := by
  rw [shiftedLegendreRodrigues_eq_C_mul_map_shiftedLegendre,
    natDegree_C_mul (Real.sqrt_pos.mpr (by positivity)).ne',
    natDegree_map_eq_of_injective (RingHom.injective_int (algebraMap ℤ ℝ)),
    natDegree_shiftedLegendre]

/-- Nonvanishing `shiftedLegendreRodrigues k ≠ 0` for all $k \in \mathbb{N}$. -/
theorem shiftedLegendreRodrigues_ne_zero (k : ℕ) : shiftedLegendreRodrigues k ≠ 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · intro h0
    exact hk (by simpa using congrArg natDegree h0)

/-- Membership `shiftedLegendreRodrigues k ∈ Polynomial.degreeLE ℝ n` for $k \le n$. -/
theorem shiftedLegendreRodrigues_mem_degreeLE {k n : ℕ} (h : k ≤ n) :
    shiftedLegendreRodrigues k ∈ Polynomial.degreeLE ℝ n := by
  rw [mem_degreeLE]
  exact degree_le_of_natDegree_le (by simpa using h)

/-- Membership `shiftedLegendreRodrigues k ∈ Polynomial.degreeLE ℝ k`. -/
theorem shiftedLegendreRodrigues_mem_degreeLE_self (k : ℕ) :
    shiftedLegendreRodrigues k ∈ Polynomial.degreeLE ℝ k :=
  shiftedLegendreRodrigues_mem_degreeLE le_rfl

/-- Interval-integral $L^2([0, 1])$-orthonormality of `shiftedLegendreRodrigues`. -/
theorem intervalIntegral_eval_shiftedLegendreRodrigues_mul (j k : ℕ) :
    ∫ t in (0 : ℝ)..1,
        (shiftedLegendreRodrigues j).eval t * (shiftedLegendreRodrigues k).eval t =
      if j = k then 1 else 0 := by
  rw [show (fun t : ℝ ↦ (shiftedLegendreRodrigues j).eval t * (shiftedLegendreRodrigues k).eval t) =
      fun t ↦ ((-1 : ℝ) ^ j * (-1 : ℝ) ^ k) *
        (shiftedLegendreOrthonormal j t * shiftedLegendreOrthonormal k t) by
      ext t
      rw [eval_shiftedLegendreRodrigues_eq_neg_one_pow_mul_shiftedLegendreOrthonormal,
        eval_shiftedLegendreRodrigues_eq_neg_one_pow_mul_shiftedLegendreOrthonormal]
      ring,
    intervalIntegral.integral_const_mul, integral_shiftedLegendreOrthonormal_mul]
  split_ifs with hjk
  · subst hjk; rw [← mul_pow, show (-1 : ℝ) * -1 = 1 by norm_num, one_pow, mul_one]
  · simp

/-- Set-integral $L^2([0, 1])$-orthonormality of `shiftedLegendreRodrigues`. -/
theorem integral_eval_shiftedLegendreRodrigues_mul (j k : ℕ) :
    ∫ t in Set.Icc (0 : ℝ) 1,
        (shiftedLegendreRodrigues j).eval t * (shiftedLegendreRodrigues k).eval t =
      if j = k then 1 else 0 := by
  rw [setIntegral_Icc_eq_intervalIntegral, intervalIntegral_eval_shiftedLegendreRodrigues_mul]

/-- Orthonormal shifted-Legendre basis expansion of any polynomial $P \in \mathcal{P}_n$. -/
theorem eq_sum_shiftedLegendreRodrigues_of_mem_degreeLE {n : ℕ} {P : ℝ[X]}
    (hP : P ∈ Polynomial.degreeLE ℝ n) :
    P = ∑ k ∈ Finset.range (n + 1),
      C (∫ t in Set.Icc (0 : ℝ) 1, (shiftedLegendreRodrigues k).eval t * P.eval t) *
        shiftedLegendreRodrigues k := by
  have hdeg : P.degree < ((n + 1 : ℕ) : WithBot ℕ) :=
    (mem_degreeLE.mp hP).trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self n))
  refine Polynomial.funext fun x ↦ ?_
  rw [← legendreProj_eval_eq_of_degree_lt hdeg x, legendreProj_apply, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hint : ∫ t in (0 : ℝ)..1, (shiftedLegendreRodrigues k).eval t * P.eval t =
      (-1 : ℝ) ^ k * ∫ t in (0 : ℝ)..1, P.eval t * shiftedLegendreOrthonormal k t := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext t
    rw [eval_shiftedLegendreRodrigues_eq_neg_one_pow_mul_shiftedLegendreOrthonormal]; ring
  rw [eval_mul, eval_C, setIntegral_Icc_eq_intervalIntegral, legendreCoeff_def,
    eval_shiftedLegendreRodrigues_eq_neg_one_pow_mul_shiftedLegendreOrthonormal k x, hint]
  calc (∫ t in (0 : ℝ)..1, P.eval t * shiftedLegendreOrthonormal k t) *
        shiftedLegendreOrthonormal k x
    _ = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
          ((∫ t in (0 : ℝ)..1, P.eval t * shiftedLegendreOrthonormal k t) *
            shiftedLegendreOrthonormal k x) := by
          rw [← mul_pow, show (-1 : ℝ) * -1 = 1 by norm_num, one_pow, one_mul]
    _ = (-1 : ℝ) ^ k * (∫ t in (0 : ℝ)..1, P.eval t * shiftedLegendreOrthonormal k t) *
          ((-1 : ℝ) ^ k * shiftedLegendreOrthonormal k x) := by ring

/-- Derriennic's $k$-th eigenvalue of the degree-$n$ Bernstein–Durrmeyer operator:
$\lambda_{n, k} = \frac{n^{\underline{k}}}{(n + k + 1)^{\underline{k}}}$. -/
def bernsteinDurrmeyerEigenval (n k : ℕ) : ℝ :=
  (n.descFactorial k : ℝ) / ((n + k + 1).descFactorial k : ℝ)

/-- Unapplied unfolding of `Polynomial.bernsteinDurrmeyerEigenval`. -/
theorem bernsteinDurrmeyerEigenval_def :
    bernsteinDurrmeyerEigenval = fun (n k : ℕ) ↦
      (n.descFactorial k : ℝ) / ((n + k + 1).descFactorial k : ℝ) := by ext n k; rfl

/-- Evaluation of `Polynomial.bernsteinDurrmeyerEigenval`. -/
@[grind =]
theorem bernsteinDurrmeyerEigenval_apply (n k : ℕ) :
    bernsteinDurrmeyerEigenval n k =
      (n.descFactorial k : ℝ) / ((n + k + 1).descFactorial k : ℝ) := by rfl

/-- Unit eigenvalue $\lambda_{n, 0} = 1$ at mode $k = 0$. -/
@[simp, grind =]
theorem bernsteinDurrmeyerEigenval_zero_right (n : ℕ) :
    bernsteinDurrmeyerEigenval n 0 = 1 := by simp [bernsteinDurrmeyerEigenval_apply]

/-- Vanishing $\lambda_{n, k} = 0$ for modes $k > n$. -/
theorem bernsteinDurrmeyerEigenval_of_lt {n k : ℕ} (h : n < k) :
    bernsteinDurrmeyerEigenval n k = 0 := by
  rw [bernsteinDurrmeyerEigenval_apply, Nat.descFactorial_eq_zero_iff_lt.mpr h, Nat.cast_zero,
    zero_div]

/-- Strict positivity $\lambda_{n, k} > 0$ for modes $k \le n$. -/
theorem bernsteinDurrmeyerEigenval_pos_of_le {n k : ℕ} (h : k ≤ n) :
    0 < bernsteinDurrmeyerEigenval n k := by
  rw [bernsteinDurrmeyerEigenval_apply]
  have := Nat.descFactorial_pos.mpr h
  have := Nat.descFactorial_pos.mpr (by omega : k ≤ n + k + 1)
  positivity

/-- Nonnegativity $\lambda_{n, k} \ge 0$ for all $n, k \in \mathbb{N}$. -/
theorem bernsteinDurrmeyerEigenval_nonneg (n k : ℕ) :
    0 ≤ bernsteinDurrmeyerEigenval n k := by rw [bernsteinDurrmeyerEigenval_apply]; positivity

/-- Contraction bound $\lambda_{n, k} \le 1$ for all $n, k \in \mathbb{N}$. -/
theorem bernsteinDurrmeyerEigenval_le_one (n k : ℕ) :
    bernsteinDurrmeyerEigenval n k ≤ 1 := by
  rw [bernsteinDurrmeyerEigenval_apply,
    div_le_one (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega)))]
  exact_mod_cast Nat.descFactorial_le k (by omega : n ≤ n + k + 1)

/-- Diagonal eigenvalue $\lambda_{k, k} = k! / (2k + 1)^{\underline{k}}$. -/
theorem bernsteinDurrmeyerEigenval_self (k : ℕ) :
    bernsteinDurrmeyerEigenval k k =
      (k.factorial : ℝ) / ((2 * k + 1).descFactorial k : ℝ) := by
  rw [bernsteinDurrmeyerEigenval_apply, Nat.descFactorial_self, show k + k = 2 * k by omega]

/-- Reciprocal central-binomial form $\lambda_{k, k} = \binom{2k + 1}{k}^{-1}$. -/
theorem bernsteinDurrmeyerEigenval_self_eq_inv_choose (k : ℕ) :
    bernsteinDurrmeyerEigenval k k = (((2 * k + 1).choose k : ℝ))⁻¹ := by
  rw [bernsteinDurrmeyerEigenval_self, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
    div_mul_eq_div_div, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_div]

end RodriguesAndEigenvalues

section DerriennicSpectral

private lemma sum_choose_mul_bernsteinPolynomial (n i : ℕ) :
    ∑ ν ∈ Finset.range (n + 1), C (ν.choose i : ℝ) * bernsteinPolynomial ℝ n ν =
      C (n.choose i : ℝ) * X ^ i := by
  by_cases hin : i ≤ n
  · have hsplit : ∑ ν ∈ Finset.range (n + 1), C (ν.choose i : ℝ) * bernsteinPolynomial ℝ n ν =
        ∑ j ∈ Finset.range (n - i + 1),
          C (n.choose i : ℝ) * X ^ i * bernsteinPolynomial ℝ (n - i) j := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun ν ↦ i ≤ ν),
        Finset.sum_eq_zero (s := (Finset.range (n + 1)).filter fun ν ↦ ¬ i ≤ ν) fun ν hν ↦ by
          rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge (Finset.mem_filter.mp hν).2),
            Nat.cast_zero, map_zero, zero_mul], add_zero]
      symm
      refine Finset.sum_bij (fun j _ ↦ i + j)
        (fun j hj ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), Nat.le_add_right i j⟩)
        (fun _ _ _ _ _ ↦ by omega)
        (fun ν hν ↦ ⟨ν - i, Finset.mem_range.mpr
          (by have h := Finset.mem_filter.mp hν; have := Finset.mem_range.mp h.1; omega),
          by have := (Finset.mem_filter.mp hν).2; omega⟩) fun j _ ↦ ?_
      have hch : n.choose (i + j) * (i + j).choose i = n.choose i * (n - i).choose j := by
        simpa [Nat.add_sub_cancel_left] using
          Nat.choose_mul (n := n) (k := i + j) (s := i) (Nat.le_add_right i j)
      have hchR : (n.choose (i + j) : ℝ) * ((i + j).choose i : ℝ) =
          (n.choose i : ℝ) * ((n - i).choose j : ℝ) := by exact_mod_cast hch
      simp only [bernsteinPolynomial, ← C_eq_natCast, Nat.sub_add_eq, pow_add X i j]
      calc C (n.choose i : ℝ) * X ^ i *
            (C ((n - i).choose j : ℝ) * X ^ j * (1 - X) ^ (n - i - j))
        _ = C ((n.choose i : ℝ) * ((n - i).choose j : ℝ)) *
              (X ^ i * X ^ j * (1 - X) ^ (n - i - j)) := by simp only [C_mul]; ring
        _ = C ((i + j).choose i : ℝ) *
              (C (n.choose (i + j) : ℝ) * (X ^ i * X ^ j) * (1 - X) ^ (n - i - j)) := by
            rw [← hchR]; simp only [C_mul]; ring
    rw [hsplit, ← Finset.mul_sum, bernsteinPolynomial.sum, mul_one]
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hin), Nat.cast_zero, map_zero, zero_mul]
    exact Finset.sum_eq_zero fun ν hν ↦ by
      rw [Nat.choose_eq_zero_of_lt (by have := Finset.mem_range.mp hν; omega),
        Nat.cast_zero, map_zero, zero_mul]

private lemma choose_mul_add_choose {n ν m : ℕ} (hν : ν ≤ n) :
    n.choose ν * (n + m).choose m = (n + m).choose (ν + m) * (ν + m).choose m := by
  have hpos : 0 < ν.factorial * (n - ν).factorial * m.factorial := by positivity
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  have h4 := Nat.choose_mul_factorial_mul_factorial (by omega : ν + m ≤ n + m)
  rw [show n + m - (ν + m) = n - ν by omega] at h4
  calc n.choose ν * (n + m).choose m * (ν.factorial * (n - ν).factorial * m.factorial)
    _ = (n + m).choose m * (n.choose ν * ν.factorial * (n - ν).factorial) * m.factorial := by ring
    _ = (n + m).factorial := by
          rw [Nat.choose_mul_factorial_mul_factorial hν, Nat.add_choose_mul_factorial_mul_factorial]
    _ = (n + m).choose (ν + m) * (ν + m).factorial * (n - ν).factorial := h4.symm
    _ = (n + m).choose (ν + m) * ((ν + m).choose m * ν.factorial * m.factorial) *
          (n - ν).factorial := by rw [Nat.add_choose_mul_factorial_mul_factorial]
    _ = (n + m).choose (ν + m) * (ν + m).choose m *
          (ν.factorial * (n - ν).factorial * m.factorial) := by ring

/-- Exact monomial expansion of `bernsteinDurrmeyerPoly n (fun y ↦ y ^ m)` via Vandermonde's
identity. -/
theorem bernsteinDurrmeyerPoly_pow_eq (n m : ℕ) :
    bernsteinDurrmeyerPoly n (fun y ↦ y ^ m) =
      C (((n : ℝ) + 1) / (((n + m : ℝ) + 1) * ((n + m).choose m : ℝ))) *
        ∑ i ∈ Finset.range (m + 1), C ((m.choose i * n.choose i : ℝ)) * X ^ i := by
  have hint_term (ν : ℕ) (hν : ν ∈ Finset.range (n + 1)) :
      ∫ y in Set.Icc (0 : ℝ) 1, y ^ m * (bernsteinPolynomial ℝ n ν).eval y =
        ((ν + m).choose m : ℝ) / (((n + m : ℝ) + 1) * ((n + m).choose m : ℝ)) := by
    have hνn : ν ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hν)
    rw [setIntegral_Icc_eq_intervalIntegral,
      show (fun y : ℝ ↦ y ^ m * (bernsteinPolynomial ℝ n ν).eval y) =
        fun y ↦ (bernsteinPolynomial ℝ n ν).eval y * (bernsteinPolynomial ℝ m m).eval y by
        ext y; simp [bernsteinPolynomial, mul_comm],
      integral_eval_bernsteinPolynomial_mul hνn le_rfl, Nat.choose_self, Nat.cast_one, mul_one]
    have hden1 : ((n + m).choose (ν + m) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : ν + m ≤ n + m)).ne'
    have hden2 : ((n + m).choose m : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left m n)).ne'
    have hden3 : ((n + m : ℝ) + 1) ≠ 0 := by positivity
    have hch : (n.choose ν : ℝ) * ((n + m).choose m : ℝ) =
        ((n + m).choose (ν + m) : ℝ) * ((ν + m).choose m : ℝ) := by
      exact_mod_cast choose_mul_add_choose hνn
    rw [div_eq_div_iff (mul_ne_zero hden3 hden1) (mul_ne_zero hden3 hden2)]
    linear_combination ((n + m : ℝ) + 1) * hch
  rw [bernsteinDurrmeyerPoly_apply]
  have hsum1 : ∑ k ∈ Finset.range (n + 1),
      C (∫ y in Set.Icc (0 : ℝ) 1, y ^ m * (bernsteinPolynomial ℝ n k).eval y) *
        bernsteinPolynomial ℝ n k =
      C (1 / (((n + m : ℝ) + 1) * ((n + m).choose m : ℝ))) * ∑ ν ∈ Finset.range (n + 1),
        C ((ν + m).choose m : ℝ) * bernsteinPolynomial ℝ n ν := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν hν ↦ ?_
    rw [hint_term ν hν, show ∀ a b : ℝ, a / b = (1 / b) * a by intro a b; ring, C_mul, mul_assoc]
  have hvand : ∑ ν ∈ Finset.range (n + 1),
      C ((ν + m).choose m : ℝ) * bernsteinPolynomial ℝ n ν =
      ∑ i ∈ Finset.range (m + 1), C ((m.choose i * n.choose i : ℝ)) * X ^ i := by
    have hexp (ν : ℕ) : ((ν + m).choose m : ℝ) =
        ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (ν.choose i : ℝ) := by
      rw [Nat.add_choose_eq ν m m, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ ν.choose i * m.choose j) m, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), Nat.cast_mul, mul_comm]
    simp_rw [hexp, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [C_mul, mul_assoc, ← Finset.mul_sum, sum_choose_mul_bernsteinPolynomial]
  rw [hsum1, hvand, ← mul_assoc, ← C_mul, mul_one_div]

/-- Degree preservation `bernsteinDurrmeyerPoly n (fun y ↦ y ^ m) ∈ Polynomial.degreeLE ℝ m`
for all $n, m \in \mathbb{N}$. -/
theorem bernsteinDurrmeyerPoly_pow_mem_degreeLE (n m : ℕ) :
    bernsteinDurrmeyerPoly n (fun y ↦ y ^ m) ∈ Polynomial.degreeLE ℝ m := by
  rw [bernsteinDurrmeyerPoly_pow_eq, ← smul_eq_C_mul]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i hi ↦ ?_)
  rw [← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (mem_degreeLE.mpr <| degree_le_of_natDegree_le <|
    (natDegree_X_pow_le i).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

/-- The degree-$m$ leading coefficient of `bernsteinDurrmeyerPoly n (fun y ↦ y ^ m)` equals
`bernsteinDurrmeyerEigenval n m`. -/
theorem coeff_bernsteinDurrmeyerPoly_pow_self (n m : ℕ) :
    (bernsteinDurrmeyerPoly n (fun y ↦ y ^ m)).coeff m = bernsteinDurrmeyerEigenval n m := by
  rw [bernsteinDurrmeyerPoly_pow_eq, coeff_C_mul, finsetSum_coeff, Finset.sum_eq_single m
    (fun i _ him ↦ by
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ (him h.symm).elim, mul_zero])
    (fun hm ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm)]
  simp only [Nat.choose_self, Nat.cast_one, one_mul, coeff_C_mul, coeff_X_pow_self, mul_one]
  rw [bernsteinDurrmeyerEigenval_apply]
  have hstep : (n + 1) * (n + m + 1).descFactorial m =
      (n + m + 1) * (n + m).descFactorial m := by
    have h1 := Nat.descFactorial_succ (n + m + 1) m
    rw [show n + m + 1 - m = n + 1 by omega] at h1
    exact h1.symm.trans (Nat.succ_descFactorial_succ (n + m) m)
  have hden1 : (((n + m : ℝ) + 1) * ((n + m).choose m : ℝ)) ≠ 0 :=
    mul_ne_zero (by positivity) (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left m n)).ne')
  have hden2 : ((n + m + 1).descFactorial m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega)).ne'
  rw [div_mul_eq_mul_div, div_eq_div_iff hden1 hden2]
  refine mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)) ?_
  have hd1 : (m.factorial : ℝ) * (n.choose m : ℝ) = (n.descFactorial m : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n m).symm
  have hd2 : (m.factorial : ℝ) * ((n + m).choose m : ℝ) = ((n + m).descFactorial m : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (n + m) m).symm
  have hstepR : ((n : ℝ) + 1) * ((n + m + 1).descFactorial m : ℝ) =
      ((n + m : ℝ) + 1) * ((n + m).descFactorial m : ℝ) := by
    simpa [Nat.cast_add, add_assoc] using congrArg (Nat.cast (R := ℝ)) hstep
  calc ((n : ℝ) + 1) * (n.choose m : ℝ) * ((n + m + 1).descFactorial m : ℝ) * (m.factorial : ℝ)
    _ = ((n : ℝ) + 1) * ((n + m + 1).descFactorial m : ℝ) *
          ((m.factorial : ℝ) * (n.choose m : ℝ)) := by ring
    _ = ((n + m : ℝ) + 1) * ((n + m).descFactorial m : ℝ) * (n.descFactorial m : ℝ) := by
          rw [hstepR, hd1]
    _ = (n.descFactorial m : ℝ) * (((n + m : ℝ) + 1) * ((n + m).choose m : ℝ)) *
          (m.factorial : ℝ) := by rw [← hd2]; ring

private lemma bernsteinDurrmeyerPoly_finset_sum (n : ℕ) {ι : Type*} (s : Finset ι)
    (g : ι → ℝ → ℝ) (hg : ∀ i ∈ s, IntegrableOn (g i) (Set.Icc (0 : ℝ) 1) volume) :
    bernsteinDurrmeyerPoly n (fun y ↦ ∑ i ∈ s, g i y) =
      ∑ i ∈ s, bernsteinDurrmeyerPoly n (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have ha := hg a (Finset.mem_insert_self a s)
    have hs := integrable_finsetSum s fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [show (fun y ↦ ∑ i ∈ insert a s, g i y) = g a + fun y ↦ ∑ i ∈ s, g i y by
        ext y; simp [Finset.sum_insert has],
      bernsteinDurrmeyerPoly_add n ha hs, Finset.sum_insert has,
      ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))]

private lemma eval_eq_sum_of_mem_degreeLE {m : ℕ} {P : ℝ[X]} (hP : P ∈ Polynomial.degreeLE ℝ m) :
    P.eval = fun y ↦ ∑ i ∈ Finset.range (m + 1), P.coeff i * y ^ i := by
  ext y
  by_cases hP0 : P = 0
  · simp [hP0]
  · have h1 := mem_degreeLE.mp hP
    rw [degree_eq_natDegree hP0, Nat.cast_le] at h1
    exact P.eval_eq_sum_range' (by omega) y

/-- `bernsteinDurrmeyerPoly n` preserves `Polynomial.degreeLE ℝ m` for every $n, m \in \mathbb{N}$.
-/
theorem bernsteinDurrmeyerPoly_eval_mem_degreeLE (n : ℕ) {m : ℕ} {P : ℝ[X]}
    (hP : P ∈ Polynomial.degreeLE ℝ m) :
    bernsteinDurrmeyerPoly n P.eval ∈ Polynomial.degreeLE ℝ m := by
  rw [eval_eq_sum_of_mem_degreeLE hP, bernsteinDurrmeyerPoly_finset_sum n _
    (fun i y ↦ P.coeff i * y ^ i) fun i _ ↦
      (continuous_const.mul (continuous_pow i)).integrableOn_Icc]
  refine Submodule.sum_mem _ fun i hi ↦ ?_
  change bernsteinDurrmeyerPoly n (P.coeff i • fun t : ℝ ↦ t ^ i) ∈ Polynomial.degreeLE ℝ m
  rw [bernsteinDurrmeyerPoly_smul]
  exact Submodule.smul_mem _ _ <| Polynomial.degreeLE_mono
    (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
    (bernsteinDurrmeyerPoly_pow_mem_degreeLE n i)

/-- For $P \in \mathcal{P}_m$, the degree-$m$ coefficient of `bernsteinDurrmeyerPoly n P.eval`
equals $\lambda_{n, m} P_m$. -/
theorem coeff_bernsteinDurrmeyerPoly_eval_self (n : ℕ) {m : ℕ} {P : ℝ[X]}
    (hP : P ∈ Polynomial.degreeLE ℝ m) :
    (bernsteinDurrmeyerPoly n P.eval).coeff m = bernsteinDurrmeyerEigenval n m * P.coeff m := by
  rw [eval_eq_sum_of_mem_degreeLE hP, bernsteinDurrmeyerPoly_finset_sum n _
    (fun i y ↦ P.coeff i * y ^ i) fun i _ ↦
      (continuous_const.mul (continuous_pow i)).integrableOn_Icc,
    finsetSum_coeff, Finset.sum_eq_single m (fun i hi _ ↦ by
      change (bernsteinDurrmeyerPoly n (P.coeff i • fun t : ℝ ↦ t ^ i)).coeff m = 0
      rw [bernsteinDurrmeyerPoly_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
        coeff_eq_zero_of_degree_lt ((mem_degreeLE.mp (bernsteinDurrmeyerPoly_pow_mem_degreeLE n i)
          ).trans_lt (Nat.cast_lt.mpr (by have := Finset.mem_range.mp hi; omega))), mul_zero])
      (fun hm ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm)]
  change (bernsteinDurrmeyerPoly n (P.coeff m • fun t : ℝ ↦ t ^ m)).coeff m = _
  rw [bernsteinDurrmeyerPoly_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
    coeff_bernsteinDurrmeyerPoly_pow_self, mul_comm]

/-- $L^2([0, 1])$ self-adjointness $\langle M_n f, g \rangle = \langle f, M_n g \rangle$
for all $f, g \in L^1([0, 1])$. -/
theorem integral_bernsteinDurrmeyer_mul (n : ℕ) {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume)
    (hg : IntegrableOn g (Set.Icc (0 : ℝ) 1) volume) :
    ∫ x in Set.Icc (0 : ℝ) 1, bernsteinDurrmeyer n f x * g x =
      ∫ x in Set.Icc (0 : ℝ) 1, f x * bernsteinDurrmeyer n g x := by
  have hexp {u v : ℝ → ℝ} (hu : IntegrableOn u (Set.Icc (0 : ℝ) 1) volume)
      (hv : IntegrableOn v (Set.Icc (0 : ℝ) 1) volume) :
      ∫ x in Set.Icc (0 : ℝ) 1, bernsteinDurrmeyer n u x * v x =
        ((n : ℝ) + 1) * ∑ k ∈ Finset.range (n + 1),
          (∫ y in Set.Icc (0 : ℝ) 1, u y * (bernsteinPolynomial ℝ n k).eval y) *
            (∫ x in Set.Icc (0 : ℝ) 1, v x * (bernsteinPolynomial ℝ n k).eval x) := by
    rw [show (fun x ↦ bernsteinDurrmeyer n u x * v x) = fun x ↦
        ((n : ℝ) + 1) * ∑ k ∈ Finset.range (n + 1),
          (∫ y in Set.Icc (0 : ℝ) 1, u y * (bernsteinPolynomial ℝ n k).eval y) *
            (v x * (bernsteinPolynomial ℝ n k).eval x) by
        ext x
        rw [← eval_bernsteinDurrmeyerPoly n hu x, bernsteinDurrmeyerPoly_apply, eval_mul, eval_C,
          eval_finsetSum, mul_assoc, Finset.sum_mul]
        exact congrArg (((n : ℝ) + 1) * ·)
          (Finset.sum_congr rfl fun _ _ ↦ by rw [eval_mul, eval_C]; ring),
      integral_const_mul, integral_finsetSum _ fun k _ ↦
        (hv.mul_continuousOn (bernsteinPolynomial ℝ n k).continuous.continuousOn
          isCompact_Icc).const_mul _]
    exact congrArg (((n : ℝ) + 1) * ·)
      (Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _)
  rw [hexp hf hg, show (fun x ↦ f x * bernsteinDurrmeyer n g x) =
      fun x ↦ bernsteinDurrmeyer n g x * f x by ext x; ring, hexp hg hf]
  exact congrArg (((n : ℝ) + 1) * ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

/-- Interval-integral $L^2([0, 1])$ self-adjointness of `bernsteinDurrmeyer n`. -/
theorem intervalIntegral_bernsteinDurrmeyer_mul (n : ℕ) {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume)
    (hg : IntegrableOn g (Set.Icc (0 : ℝ) 1) volume) :
    ∫ x in (0 : ℝ)..1, bernsteinDurrmeyer n f x * g x =
      ∫ x in (0 : ℝ)..1, f x * bernsteinDurrmeyer n g x := by
  rw [← setIntegral_Icc_eq_intervalIntegral, ← setIntegral_Icc_eq_intervalIntegral,
    integral_bernsteinDurrmeyer_mul n hf hg]

/-- **Derriennic's Eigenfunction Theorem** (polynomial form):
$M_n^{\mathrm{poly}}(L_k) = \lambda_{n, k} L_k$ for all $n, k \in \mathbb{N}$. -/
theorem bernsteinDurrmeyerPoly_shiftedLegendreRodrigues (n k : ℕ) :
    bernsteinDurrmeyerPoly n (shiftedLegendreRodrigues k).eval =
      C (bernsteinDurrmeyerEigenval n k) * shiftedLegendreRodrigues k := by
  let Q := bernsteinDurrmeyerPoly n (shiftedLegendreRodrigues k).eval
  have horth (j : ℕ) (hjk : j < k) :
      ∫ t in Set.Icc (0 : ℝ) 1, (shiftedLegendreRodrigues j).eval t * Q.eval t = 0 := by
    have hj_int : IntegrableOn (shiftedLegendreRodrigues j).eval (Set.Icc (0 : ℝ) 1) volume :=
      (shiftedLegendreRodrigues j).continuous.integrableOn_Icc
    have hk_int : IntegrableOn (shiftedLegendreRodrigues k).eval (Set.Icc (0 : ℝ) 1) volume :=
      (shiftedLegendreRodrigues k).continuous.integrableOn_Icc
    let R := bernsteinDurrmeyerPoly n (shiftedLegendreRodrigues j).eval
    have hR_deg : R ∈ Polynomial.degreeLE ℝ j := bernsteinDurrmeyerPoly_eval_mem_degreeLE n
      (shiftedLegendreRodrigues_mem_degreeLE_self j)
    have hsym : ∫ t in Set.Icc (0 : ℝ) 1, (shiftedLegendreRodrigues j).eval t * Q.eval t =
        ∫ t in Set.Icc (0 : ℝ) 1, R.eval t * (shiftedLegendreRodrigues k).eval t := by
      simp_rw [Q, R, eval_bernsteinDurrmeyerPoly n hk_int, eval_bernsteinDurrmeyerPoly n hj_int]
      rw [show (fun t ↦ (shiftedLegendreRodrigues j).eval t *
            bernsteinDurrmeyer n (shiftedLegendreRodrigues k).eval t) =
          fun t ↦ bernsteinDurrmeyer n (shiftedLegendreRodrigues k).eval t *
            (shiftedLegendreRodrigues j).eval t by ext t; ring,
        integral_bernsteinDurrmeyer_mul n hk_int hj_int]
      exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ mul_comm _ _
    rw [hsym, eq_sum_shiftedLegendreRodrigues_of_mem_degreeLE hR_deg]
    simp_rw [eval_finsetSum, Finset.sum_mul, eval_mul, eval_C, mul_assoc]
    rw [integral_finsetSum (f := fun i t ↦
      (∫ s in Set.Icc (0 : ℝ) 1, (shiftedLegendreRodrigues i).eval s * R.eval s) *
        ((shiftedLegendreRodrigues i).eval t * (shiftedLegendreRodrigues k).eval t)) _ fun i _ ↦
      (continuous_const.mul ((shiftedLegendreRodrigues i).continuous.mul
        (shiftedLegendreRodrigues k).continuous)).integrableOn_Icc]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hik : i ≠ k := by have := Finset.mem_range.mp hi; omega
    rw [integral_const_mul, integral_eval_shiftedLegendreRodrigues_mul,
      ite_eq_right_iff.mpr fun h ↦ (hik h).elim, mul_zero]
  have hQ_deg : Q ∈ Polynomial.degreeLE ℝ k :=
    bernsteinDurrmeyerPoly_eval_mem_degreeLE n (shiftedLegendreRodrigues_mem_degreeLE_self k)
  have hQ_exp' : Q = ∑ j ∈ Finset.range (k + 1),
      C (∫ t in Set.Icc (0 : ℝ) 1, (shiftedLegendreRodrigues j).eval t * Q.eval t) *
        shiftedLegendreRodrigues j := eq_sum_shiftedLegendreRodrigues_of_mem_degreeLE hQ_deg
  rw [Finset.sum_range_succ,
    Finset.sum_eq_zero fun j hj ↦ by rw [horth j (Finset.mem_range.mp hj), map_zero, zero_mul],
    zero_add] at hQ_exp'
  set c := ∫ t in Set.Icc (0 : ℝ) 1, (shiftedLegendreRodrigues k).eval t * Q.eval t
  have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff k) hQ_exp'
  rw [coeff_C_mul, show Q.coeff k =
      bernsteinDurrmeyerEigenval n k * (shiftedLegendreRodrigues k).coeff k from
      coeff_bernsteinDurrmeyerPoly_eval_self n (shiftedLegendreRodrigues_mem_degreeLE_self k)]
    at hcoeff
  have hlead_ne : (shiftedLegendreRodrigues k).coeff k ≠ 0 := by
    have hlead := leadingCoeff_ne_zero.mpr (shiftedLegendreRodrigues_ne_zero k)
    rwa [leadingCoeff, natDegree_shiftedLegendreRodrigues] at hlead
  rwa [(mul_left_inj' hlead_ne).mp hcoeff.symm] at hQ_exp'

/-- **Derriennic's Eigenfunction Theorem** (pointwise form):
$(M_n L_k)(x) = \lambda_{n, k} L_k(x)$ for all $n, k \in \mathbb{N}$ and $x \in \mathbb{R}$. -/
theorem bernsteinDurrmeyer_shiftedLegendreRodrigues (n k : ℕ) (x : ℝ) :
    bernsteinDurrmeyer n (shiftedLegendreRodrigues k).eval x =
      bernsteinDurrmeyerEigenval n k * (shiftedLegendreRodrigues k).eval x := by
  rw [← eval_bernsteinDurrmeyerPoly n (shiftedLegendreRodrigues k).continuous.integrableOn_Icc,
    bernsteinDurrmeyerPoly_shiftedLegendreRodrigues, eval_mul, eval_C]

/-- **Derriennic's Spectral Expansion** (polynomial form) for $f \in L^1([0, 1])$. -/
theorem bernsteinDurrmeyerPoly_eq_sum_shiftedLegendreRodrigues (n : ℕ) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume) :
    bernsteinDurrmeyerPoly n f =
      ∑ k ∈ Finset.range (n + 1),
        C (bernsteinDurrmeyerEigenval n k *
            ∫ t in Set.Icc (0 : ℝ) 1, (shiftedLegendreRodrigues k).eval t * f t) *
          shiftedLegendreRodrigues k := by
  rw [eq_sum_shiftedLegendreRodrigues_of_mem_degreeLE (bernsteinDurrmeyerPoly_mem_degreeLE n f)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 2
  simp_rw [eval_bernsteinDurrmeyerPoly n hf]
  rw [show (fun t ↦ (shiftedLegendreRodrigues k).eval t * bernsteinDurrmeyer n f t) =
      fun t ↦ bernsteinDurrmeyer n f t * (shiftedLegendreRodrigues k).eval t by ext t; ring,
    integral_bernsteinDurrmeyer_mul n hf (shiftedLegendreRodrigues k).continuous.integrableOn_Icc]
  simp_rw [bernsteinDurrmeyer_shiftedLegendreRodrigues]
  rw [show (fun t ↦ f t * (bernsteinDurrmeyerEigenval n k * (shiftedLegendreRodrigues k).eval t)) =
      fun t ↦ bernsteinDurrmeyerEigenval n k * ((shiftedLegendreRodrigues k).eval t * f t) by
      ext t; ring, integral_const_mul]

/-- **Derriennic's Spectral Expansion** (pointwise form) for $f \in L^1([0, 1])$:
$(M_n f)(x) = \sum_{k=0}^n \lambda_{n, k} \langle L_k, f \rangle_{L^2([0, 1])}\, L_k(x)$. -/
theorem bernsteinDurrmeyer_eq_sum_shiftedLegendreRodrigues (n : ℕ) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume) (x : ℝ) :
    bernsteinDurrmeyer n f x =
      ∑ k ∈ Finset.range (n + 1),
        bernsteinDurrmeyerEigenval n k *
          (∫ t in Set.Icc (0 : ℝ) 1, (shiftedLegendreRodrigues k).eval t * f t) *
          (shiftedLegendreRodrigues k).eval x := by
  rw [← eval_bernsteinDurrmeyerPoly n hf,
    bernsteinDurrmeyerPoly_eq_sum_shiftedLegendreRodrigues n hf, eval_finsetSum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [eval_mul, eval_C]

/-- **Mercer Kernel Expansion** of the Bernstein–Durrmeyer kernel:
$K_n(x, y) = \sum_{k=0}^n \lambda_{n, k} L_k(x)\,L_k(y)$ for all $x, y \in \mathbb{R}$. -/
theorem bernsteinDurrmeyerKernel_eq_sum_shiftedLegendreRodrigues (n : ℕ) (x y : ℝ) :
    bernsteinDurrmeyerKernel n x y =
      ∑ k ∈ Finset.range (n + 1),
        bernsteinDurrmeyerEigenval n k *
          (shiftedLegendreRodrigues k).eval x * (shiftedLegendreRodrigues k).eval y := by
  let Ky : ℝ[X] := C ((n : ℝ) + 1) * ∑ j ∈ Finset.range (n + 1),
    C ((bernsteinPolynomial ℝ n j).eval y) * bernsteinPolynomial ℝ n j
  have hKy_deg : Ky ∈ Polynomial.degreeLE ℝ n := by
    dsimp only [Ky]; rw [← smul_eq_C_mul]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j hj ↦ ?_)
    rw [← smul_eq_C_mul]
    exact Submodule.smul_mem _ _
      (bernsteinPolynomial_mem_degreeLE (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  have hKy_eval (z : ℝ) : Ky.eval z = bernsteinDurrmeyerKernel n z y := by
    simp only [Ky, bernsteinDurrmeyerKernel_apply, eval_mul, eval_C, eval_finsetSum]
    exact congrArg (((n : ℝ) + 1) * ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  rw [← hKy_eval x, eq_sum_shiftedLegendreRodrigues_of_mem_degreeLE hKy_deg, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eval_mul, eval_C]
  have hint : ∫ t in Set.Icc (0 : ℝ) 1, (shiftedLegendreRodrigues k).eval t * Ky.eval t =
      bernsteinDurrmeyerEigenval n k * (shiftedLegendreRodrigues k).eval y := by
    simp_rw [hKy_eval, bernsteinDurrmeyerKernel_comm n _ y]
    rw [← bernsteinDurrmeyer_apply, bernsteinDurrmeyer_shiftedLegendreRodrigues]
  rw [hint]; ring

private lemma bernsteinDurrmeyer_finset_sum (m : ℕ) {ι : Type*} (s : Finset ι)
    (g : ι → ℝ → ℝ) (hg : ∀ i ∈ s, IntegrableOn (g i) (Set.Icc (0 : ℝ) 1) volume) (x : ℝ) :
    bernsteinDurrmeyer m (fun y ↦ ∑ i ∈ s, g i y) x =
      ∑ i ∈ s, bernsteinDurrmeyer m (g i) x := by
  rw [← eval_bernsteinDurrmeyerPoly m (integrable_finsetSum s hg),
    bernsteinDurrmeyerPoly_finset_sum m s g hg, eval_finsetSum]
  exact Finset.sum_congr rfl fun i hi ↦ eval_bernsteinDurrmeyerPoly m (hg i hi) x

/-- **Ditzian–Ivanov Composition Formula**: spectral expansion of $(M_m (M_n f))(x)$ for
$f \in L^1([0, 1])$. -/
theorem bernsteinDurrmeyer_comp_eq_sum_shiftedLegendreRodrigues (m n : ℕ) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume) (x : ℝ) :
    bernsteinDurrmeyer m (bernsteinDurrmeyer n f) x =
      ∑ k ∈ Finset.range (min m n + 1),
        bernsteinDurrmeyerEigenval m k * bernsteinDurrmeyerEigenval n k *
          (∫ t in Set.Icc (0 : ℝ) 1, (shiftedLegendreRodrigues k).eval t * f t) *
          (shiftedLegendreRodrigues k).eval x := by
  have hexp : bernsteinDurrmeyer n f = fun y ↦ ∑ k ∈ Finset.range (n + 1),
      (bernsteinDurrmeyerEigenval n k *
          ∫ t in Set.Icc (0 : ℝ) 1, (shiftedLegendreRodrigues k).eval t * f t) *
        (shiftedLegendreRodrigues k).eval y := by
    ext y; exact bernsteinDurrmeyer_eq_sum_shiftedLegendreRodrigues n hf y
  rw [hexp, bernsteinDurrmeyer_finset_sum m _ (fun k y ↦
      (bernsteinDurrmeyerEigenval n k *
          ∫ t in Set.Icc (0 : ℝ) 1, (shiftedLegendreRodrigues k).eval t * f t) *
        (shiftedLegendreRodrigues k).eval y) fun k _ ↦
      (continuous_const.mul (shiftedLegendreRodrigues k).continuous).integrableOn_Icc,
    show (∑ k ∈ Finset.range (n + 1), bernsteinDurrmeyer m (fun y ↦
        (bernsteinDurrmeyerEigenval n k *
            ∫ t in Set.Icc (0 : ℝ) 1, (shiftedLegendreRodrigues k).eval t * f t) *
          (shiftedLegendreRodrigues k).eval y) x) =
      ∑ k ∈ Finset.range (n + 1),
        bernsteinDurrmeyerEigenval m k * bernsteinDurrmeyerEigenval n k *
          (∫ t in Set.Icc (0 : ℝ) 1, (shiftedLegendreRodrigues k).eval t * f t) *
          (shiftedLegendreRodrigues k).eval x from
      Finset.sum_congr rfl fun k _ ↦ by
        change bernsteinDurrmeyer m
          ((bernsteinDurrmeyerEigenval n k *
              ∫ t in Set.Icc (0 : ℝ) 1, (shiftedLegendreRodrigues k).eval t * f t) •
            (shiftedLegendreRodrigues k).eval) x = _
        rw [bernsteinDurrmeyer_smul, bernsteinDurrmeyer_shiftedLegendreRodrigues]; ring]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot ↦ ?_
  rw [bernsteinDurrmeyerEigenval_of_lt
    (by simp only [Finset.mem_range] at hk hnot; omega : m < k)]; ring

/-- **Ditzian–Ivanov Commutativity** (pointwise form): $M_m (M_n f) = M_n (M_m f)$ on $\mathbb{R}$
for every $f \in L^1([0, 1])$. -/
theorem bernsteinDurrmeyer_comm (m n : ℕ) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume) (x : ℝ) :
    bernsteinDurrmeyer m (bernsteinDurrmeyer n f) x =
      bernsteinDurrmeyer n (bernsteinDurrmeyer m f) x := by
  rw [bernsteinDurrmeyer_comp_eq_sum_shiftedLegendreRodrigues m n hf x,
    bernsteinDurrmeyer_comp_eq_sum_shiftedLegendreRodrigues n m hf x, min_comm m n]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end DerriennicSpectral

end Polynomial

namespace MeasureTheory

/-- **Ditzian–Ivanov Commutativity** ($L^1([0, 1])$ operator form):
`bernsteinDurrmeyerCLM m ∘L bernsteinDurrmeyerCLM n =
bernsteinDurrmeyerCLM n ∘L bernsteinDurrmeyerCLM m`. -/
theorem bernsteinDurrmeyerCLM_comm (m n : ℕ) :
    bernsteinDurrmeyerCLM m ∘L bernsteinDurrmeyerCLM n =
      bernsteinDurrmeyerCLM n ∘L bernsteinDurrmeyerCLM m := by
  ext1 f
  rw [Lp.ext_iff]
  filter_upwards [coeFn_bernsteinDurrmeyerCLM m (bernsteinDurrmeyerCLM n f),
    coeFn_bernsteinDurrmeyerCLM n (bernsteinDurrmeyerCLM m f)] with x hx1 hx2
  simp only [ContinuousLinearMap.comp_apply] at hx1 hx2 ⊢
  rw [hx1, hx2, Polynomial.bernsteinDurrmeyer_congr_ae m (coeFn_bernsteinDurrmeyerCLM n f) x,
    Polynomial.bernsteinDurrmeyer_congr_ae n (coeFn_bernsteinDurrmeyerCLM m f) x,
    Polynomial.bernsteinDurrmeyer_comm m n (integrableOn_Icc_coeFn f) x]

end MeasureTheory
