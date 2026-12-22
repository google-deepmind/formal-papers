module

public import PaperLib.Analysis.ODE.ConstCoeffODE.Operator
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank

import PaperLib.Analysis.ODE.ConstCoeffODE.Companion
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Exponential Monomials, Polynomial Differential Operators, and Fundamental Solution Bases

Exponential monomials `e_{λ, j}(t) = t^j e^{λ t}` over `[RCLike 𝕜]`, polynomial differential
operators `p(d/dt)` (algebra homomorphism, exponential conjugation, divisibility annihilation),
linear independence on nonempty open subsets of `ℝ`, fundamental exponential-monomial bases
(including general complex splitting via the fundamental theorem of algebra), and real sinusoidal
bases for real characteristic polynomials.

## Main declarations

* Exponential monomials: `PaperLib.ODE.expMonomial` (`_def`, `_apply`, `_zero`, `_at_zero`,
  `_real`, `_complex`, `_ofReal`, `_conj`, `_re_complex`, `_im_complex`, `contDiff_expMonomial`,
  `hasDerivAt_expMonomial`, `iteratedDeriv_expMonomial_zero`).
* Polynomial differential operators: `PaperLib.ODE.constCoeffPolyOp` (`_def`, `_apply`,
  `_constCoeffCharPoly`, `_add`, `_smul`, `_fun_add`, `_fun_smul`, `_fun_sum`, `_mul`, `_pow`,
  `_dvd_eq_zero`, `_sub_X_C_pow_exp_mul`, `_sub_X_C_pow_expMonomial`,
  `PaperLib.ODE.expMonomial_mem_constCoeffSolSpace`).
* Fundamental bases: `PaperLib.ODE.linearIndependent_expMonomial_on`,
  `PaperLib.ODE.linearIndependent_expMonomial`, `PaperLib.ODE.expMonomialBasisOn`,
  `PaperLib.ODE.expMonomialBasis`, `PaperLib.ODE.exists_expMonomialBasis_complex_on`,
  `PaperLib.ODE.exists_expMonomialBasis_complex`, `PaperLib.ODE.sinusoidalFamily`,
  `PaperLib.ODE.linearIndependent_sinusoidal_on`, `PaperLib.ODE.linearIndependent_sinusoidal`,
  `PaperLib.ODE.sinusoidalBasisOn`, `PaperLib.ODE.sinusoidalBasis`.

## References

* W. Walter, *Ordinary Differential Equations*, Springer, 1998, `doi:10.1007/978-1-4612-0601-9`.
* E. J. Putzer, *Avoiding the Jordan Canonical Form in the Discussion of Linear Systems with
  Constant Coefficients*, Amer. Math. Monthly **73** (1966), 2–7,
  `doi:10.1080/00029890.1966.11970714`.
* R. Puystjens and R. E. Hartwig, *The group inverse of a companion matrix*, Linear and Multilinear
  Algebra **43** (1997), 137–150, `doi:10.1080/03081089708818521`.
* Ali Hasan Ali, Zsolt Páles, *Hermite-type interpolation in terms of exponential polynomials*,
  arXiv:2412.07925 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace PaperLib.ODE

/-! ### 1. Exponential Monomials -/

section ExpMonomial

/-- The **exponential monomial** `e_{λ, j}(t) = t ^ j * NormedSpace.exp (t • lam)`. -/
noncomputable def expMonomial {𝕜 : Type*} [RCLike 𝕜] (lam : 𝕜) (j : ℕ) (t : ℝ) : 𝕜 :=
  (t : 𝕜) ^ j * NormedSpace.exp (t • lam)

/-- Explicit defining formula for `PaperLib.ODE.expMonomial`. -/
theorem expMonomial_def {𝕜 : Type*} [RCLike 𝕜] (lam : 𝕜) (j : ℕ) :
    expMonomial lam j = fun t : ℝ ↦ (t : 𝕜) ^ j * NormedSpace.exp (t • lam) := by rfl

/-- Pointwise evaluation formula for `PaperLib.ODE.expMonomial`. -/
@[simp, grind =] theorem expMonomial_apply {𝕜 : Type*} [RCLike 𝕜] (lam : 𝕜) (j : ℕ) (t : ℝ) :
    expMonomial lam j t = (t : 𝕜) ^ j * NormedSpace.exp (t • lam) := by rfl

/-- Degree-zero specialization of `PaperLib.ODE.expMonomial`. -/
theorem expMonomial_zero {𝕜 : Type*} [RCLike 𝕜] (lam : 𝕜) (t : ℝ) :
    expMonomial lam 0 t = NormedSpace.exp (t • lam) := by simp

/-- Evaluation of `PaperLib.ODE.expMonomial` at `t = 0`. -/
theorem expMonomial_at_zero {𝕜 : Type*} [RCLike 𝕜] (lam : 𝕜) (j : ℕ) :
    expMonomial lam j 0 = if j = 0 then 1 else 0 := by
  simp only [expMonomial_apply, RCLike.ofReal_zero, zero_smul, NormedSpace.exp_zero, mul_one]
  cases j <;> simp

/-- Real specialization of `PaperLib.ODE.expMonomial`. -/
theorem expMonomial_real (lam : ℝ) (j : ℕ) (t : ℝ) :
    expMonomial lam j t = t ^ j * Real.exp (lam * t) := by simp [Real.exp_eq_exp_ℝ, mul_comm]

/-- Complex specialization of `PaperLib.ODE.expMonomial`. -/
theorem expMonomial_complex (lam : ℂ) (j : ℕ) (t : ℝ) :
    expMonomial lam j t = (t : ℂ) ^ j * Complex.exp (lam * t) := by
  simp [Complex.exp_eq_exp_ℂ, Complex.real_smul, mul_comm]

/-- Compatibility of `PaperLib.ODE.expMonomial` with `RCLike.ofReal`. -/
theorem expMonomial_ofReal {𝕜 : Type*} [RCLike 𝕜] (lam : ℝ) (j : ℕ) (t : ℝ) :
    (RCLike.ofReal (expMonomial lam j t) : 𝕜) = expMonomial (lam : 𝕜) j t := by
  rw [expMonomial_real, expMonomial_apply, RCLike.ofReal_mul, RCLike.ofReal_pow,
    RCLike.real_smul_eq_coe_mul, ← RCLike.ofReal_mul, RCLike.exp_ofReal, mul_comm t lam]

/-- Complex conjugation compatibility of `PaperLib.ODE.expMonomial`. -/
theorem expMonomial_conj (lam : ℂ) (j : ℕ) (t : ℝ) :
    starRingEnd ℂ (expMonomial lam j t) = expMonomial (starRingEnd ℂ lam) j t := by
  rw [expMonomial_complex, expMonomial_complex, map_mul, map_pow, Complex.conj_ofReal,
    ← Complex.exp_conj, map_mul, Complex.conj_ofReal]

private lemma expMonomial_complex_split (α β : ℝ) (j : ℕ) (t : ℝ) :
    expMonomial ((α : ℂ) + (β : ℂ) * Complex.I) j t =
      ((t ^ j * Real.exp (α * t) : ℝ) : ℂ) *
        ((Real.cos (β * t) : ℂ) + (Real.sin (β * t) : ℂ) * Complex.I) := by
  rw [expMonomial_complex, show ((α : ℂ) + (β : ℂ) * Complex.I) * (t : ℂ) =
      ((α * t : ℝ) : ℂ) + ((β * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, ← Complex.ofReal_pow]; push_cast; ring

/-- Real part of the complex exponential monomial at `α + β * I`. -/
theorem expMonomial_re_complex (α β : ℝ) (j : ℕ) (t : ℝ) :
    (expMonomial ((α : ℂ) + (β : ℂ) * Complex.I) j t).re =
      t ^ j * Real.exp (α * t) * Real.cos (β * t) := by
  rw [expMonomial_complex_split]; simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    mul_one, add_zero, zero_mul, zero_add]

/-- Imaginary part of the complex exponential monomial at `α + β * I`. -/
theorem expMonomial_im_complex (α β : ℝ) (j : ℕ) (t : ℝ) :
    (expMonomial ((α : ℂ) + (β : ℂ) * Complex.I) j t).im =
      t ^ j * Real.exp (α * t) * Real.sin (β * t) := by
  rw [expMonomial_complex_split]; simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.add_re, Complex.add_im, Complex.I_re,
    Complex.I_im, mul_one, add_zero, zero_mul, zero_add]

private lemma contDiff_exp_smul {𝕜 : Type*} [RCLike 𝕜] (lam : 𝕜) :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ NormedSpace.exp (t • lam)) :=
  (NormedSpace.contDiff_exp ℝ).comp (contDiff_id.smul contDiff_const)

private lemma hasDerivAt_exp_smul {𝕜 : Type*} [RCLike 𝕜] (lam : 𝕜) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • lam)) (lam * NormedSpace.exp (t • lam)) t :=
  hasDerivAt_exp_smul_const' lam t

private lemma iteratedDeriv_exp_smul {𝕜 : Type*} [RCLike 𝕜] (k : ℕ) (lam : 𝕜) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ NormedSpace.exp (s • lam)) t =
      lam ^ k * NormedSpace.exp (t • lam) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun s : ℝ ↦ NormedSpace.exp (s • lam)) =
      fun s : ℝ ↦ lam ^ k * NormedSpace.exp (s • lam) from funext ih,
      ((hasDerivAt_exp_smul lam t).const_mul (lam ^ k)).deriv, pow_succ']; ring

/-- Infinite smoothness of `PaperLib.ODE.expMonomial`. -/
theorem contDiff_expMonomial {𝕜 : Type*} [RCLike 𝕜] (lam : 𝕜) (j : ℕ) :
    ContDiff ℝ ⊤ (expMonomial lam j) := by
  rw [expMonomial_def]
  exact ((RCLike.ofRealCLM (K := 𝕜)).contDiff.pow j).mul (contDiff_exp_smul lam)

/-- First derivative of `PaperLib.ODE.expMonomial`. -/
theorem hasDerivAt_expMonomial {𝕜 : Type*} [RCLike 𝕜] (lam : 𝕜) (j : ℕ) (t : ℝ) :
    HasDerivAt (expMonomial lam j) ((if j = 0 then 0 else (j : 𝕜) *
      expMonomial lam (j - 1) t) + lam * expMonomial lam j t) t := by
  rw [expMonomial_def]; have hexp := hasDerivAt_exp_smul lam t
  cases j with
  | zero => simpa [expMonomial_apply] using hexp.congr_deriv (by ring)
  | succ j =>
    have hof : HasDerivAt (fun s : ℝ ↦ (s : 𝕜)) (1 : 𝕜) t := by
      simpa only [RCLike.ofRealCLM_apply, map_one] using
        (RCLike.ofRealCLM (K := 𝕜)).hasFDerivAt.hasDerivAt
    have hpow : HasDerivAt (fun s : ℝ ↦ (s : 𝕜) ^ (j + 1)) (((j + 1 : ℕ) : 𝕜) * (t : 𝕜) ^ j) t :=
      by simpa [Nat.add_sub_cancel] using hof.fun_pow (j + 1)
    refine (hpow.mul hexp).congr_deriv ?_
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      Nat.cast_add, Nat.cast_one, expMonomial_apply]; ring

private lemma iteratedDeriv_ofReal_pow {𝕜 : Type*} [RCLike 𝕜] (k j : ℕ) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ (s : 𝕜) ^ j) t = (j.descFactorial k : 𝕜) * (t : 𝕜) ^ (j - k) := by
  have hfn : (fun s : ℝ ↦ (s : 𝕜) ^ j) = RCLike.ofRealCLM ∘ (fun s : ℝ ↦ s ^ j) := by
    ext s; simp [RCLike.ofReal_pow]
  have hcd : ContDiffAt ℝ k (fun s : ℝ ↦ s ^ j) t := (contDiff_id.pow j).contDiffAt
  rw [hfn, iteratedDeriv_eq_iteratedFDeriv,
    (RCLike.ofRealCLM (K := 𝕜)).iteratedFDeriv_comp_left hcd le_rfl]
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    RCLike.ofRealCLM_apply, ← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_pow,
    RCLike.ofReal_mul, RCLike.ofReal_natCast, RCLike.ofReal_pow]

/-- Exact `k`-th derivative of `PaperLib.ODE.expMonomial lam j` at `t = 0`. -/
theorem iteratedDeriv_expMonomial_zero {𝕜 : Type*} [RCLike 𝕜] (lam : 𝕜) (j k : ℕ) :
    iteratedDeriv k (expMonomial lam j) 0 =
      if j ≤ k then (k.choose j : 𝕜) * (j.factorial : 𝕜) * lam ^ (k - j) else 0 := by
  have h1 : ContDiffAt ℝ k (fun s : ℝ ↦ (s : 𝕜) ^ j) 0 :=
    ((RCLike.ofRealCLM (K := 𝕜)).contDiff.pow j).contDiffAt.of_le le_top
  have h2 : ContDiffAt ℝ k (fun s : ℝ ↦ NormedSpace.exp (s • lam)) 0 :=
    (contDiff_exp_smul lam).contDiffAt.of_le le_top
  rw [expMonomial_def, show (fun s : ℝ ↦ (s : 𝕜) ^ j * NormedSpace.exp (s • lam)) =
      (fun s : ℝ ↦ (s : 𝕜) ^ j) * (fun s : ℝ ↦ NormedSpace.exp (s • lam)) from rfl,
    iteratedDeriv_mul h1 h2]
  simp_rw [iteratedDeriv_ofReal_pow, iteratedDeriv_exp_smul, zero_smul, NormedSpace.exp_zero,
    mul_one, RCLike.ofReal_zero]
  have hterm (i : ℕ) :
      (j.descFactorial i : 𝕜) * (0 : 𝕜) ^ (j - i) = if i = j then (j.factorial : 𝕜) else 0 := by
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [hij.ne, zero_pow (Nat.sub_ne_zero_of_lt hij)]
    · simp [Nat.descFactorial_self]
    · simp [hij.ne', Nat.descFactorial_eq_zero_iff_lt.mpr hij]
  simp_rw [hterm]; by_cases hjk : j ≤ k
  · simp only [hjk, ↓reduceIte]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (Nat.lt_succ_of_le hjk))] <;>
      simp_all [mul_assoc]
  · simp only [hjk, ↓reduceIte]; exact Finset.sum_eq_zero fun i hi ↦ by
      simp [show i ≠ j from fun h ↦ hjk (h ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

end ExpMonomial

/-! ### 2. Polynomial Differential Operators -/

section PolyDiffOp

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The **polynomial differential operator** `p(d/dt)` associated with `p : Polynomial 𝕜`. -/
noncomputable def constCoeffPolyOp (p : Polynomial 𝕜) (f : ℝ → 𝕜) (t : ℝ) : 𝕜 :=
  ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * iteratedDeriv k f t

/-- Explicit defining formula for `PaperLib.ODE.constCoeffPolyOp`. -/
theorem constCoeffPolyOp_def (p : Polynomial 𝕜) (f : ℝ → 𝕜) : constCoeffPolyOp p f = fun t ↦
    ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * iteratedDeriv k f t := by rfl

/-- Pointwise evaluation formula for `PaperLib.ODE.constCoeffPolyOp`. -/
@[simp, grind =] theorem constCoeffPolyOp_apply (p : Polynomial 𝕜) (f : ℝ → 𝕜) (t : ℝ) :
    constCoeffPolyOp p f t =
      ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * iteratedDeriv k f t := by rfl

/-- `PaperLib.ODE.constCoeffPolyOp p f t` equals the sum up to any upper bound `d ≥ p.natDegree`. -/
theorem constCoeffPolyOp_eq_sum_of_natDegree_le {p : Polynomial 𝕜} {d : ℕ} (hd : p.natDegree ≤ d)
    (f : ℝ → 𝕜) (t : ℝ) :
    constCoeffPolyOp p f t = ∑ k ∈ Finset.range (d + 1), p.coeff k * iteratedDeriv k f t := by
  rw [constCoeffPolyOp_apply]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ ?_
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Finset.mem_range, not_lt] at hk; omega),
    zero_mul]

/-- `PaperLib.ODE.constCoeffPolyOp` applied to `PaperLib.ODE.constCoeffCharPoly n c` equals
`PaperLib.ODE.constCoeffDiffOp n c`. -/
theorem constCoeffPolyOp_constCoeffCharPoly (n : ℕ) (c : Fin (n + 1) → 𝕜) (f : ℝ → 𝕜) (t : ℝ) :
    constCoeffPolyOp (constCoeffCharPoly n c) f t = constCoeffDiffOp n c f t := by
  rw [constCoeffPolyOp_eq_sum_of_natDegree_le (natDegree_constCoeffCharPoly_le n c),
    constCoeffDiffOp_apply, ← Fin.sum_univ_eq_sum_range fun k ↦
      (constCoeffCharPoly n c).coeff k * iteratedDeriv k f t]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [coeff_constCoeffCharPoly_of_le n c (Nat.le_of_lt_succ k.isLt)]

/-- `PaperLib.ODE.constCoeffPolyOp 0` is identically zero. -/
theorem constCoeffPolyOp_zero (f : ℝ → 𝕜) (t : ℝ) :
    constCoeffPolyOp (0 : Polynomial 𝕜) f t = 0 := by simp

/-- `PaperLib.ODE.constCoeffPolyOp` maps the zero function to `0`. -/
theorem constCoeffPolyOp_zero_fun (p : Polynomial 𝕜) (t : ℝ) : constCoeffPolyOp p 0 t = 0 := by simp

/-- `PaperLib.ODE.constCoeffPolyOp 1` acts as the identity. -/
theorem constCoeffPolyOp_one (f : ℝ → 𝕜) (t : ℝ) :
    constCoeffPolyOp (1 : Polynomial 𝕜) f t = f t := by simp

/-- `PaperLib.ODE.constCoeffPolyOp (Polynomial.C a)` acts as multiplication by `a`. -/
theorem constCoeffPolyOp_C (a : 𝕜) (f : ℝ → 𝕜) (t : ℝ) :
    constCoeffPolyOp (Polynomial.C a) f t = a * f t := by simp

/-- `PaperLib.ODE.constCoeffPolyOp Polynomial.X` acts as `deriv`. -/
theorem constCoeffPolyOp_X (f : ℝ → 𝕜) (t : ℝ) :
    constCoeffPolyOp (Polynomial.X : Polynomial 𝕜) f t = deriv f t := by
  simp [Finset.sum_range_succ, iteratedDeriv_one]

/-- `PaperLib.ODE.constCoeffPolyOp (Polynomial.X - Polynomial.C lam)` acts as
`deriv f t - lam * f t`. -/
theorem constCoeffPolyOp_X_sub_C (lam : 𝕜) (f : ℝ → 𝕜) (t : ℝ) :
    constCoeffPolyOp (Polynomial.X - Polynomial.C lam) f t = deriv f t - lam * f t := by
  rw [constCoeffPolyOp_eq_sum_of_natDegree_le
      (by simp : (Polynomial.X - Polynomial.C lam).natDegree ≤ 1),
    Finset.sum_range_succ, Finset.sum_range_one]; simp [iteratedDeriv_one]; ring

/-- Additivity of `PaperLib.ODE.constCoeffPolyOp` in the polynomial argument. -/
theorem constCoeffPolyOp_add (p q : Polynomial 𝕜) (f : ℝ → 𝕜) (t : ℝ) :
    constCoeffPolyOp (p + q) f t = constCoeffPolyOp p f t + constCoeffPolyOp q f t := by
  rw [constCoeffPolyOp_eq_sum_of_natDegree_le (Polynomial.natDegree_add_le p q),
    constCoeffPolyOp_eq_sum_of_natDegree_le (le_max_left p.natDegree q.natDegree) f t,
    constCoeffPolyOp_eq_sum_of_natDegree_le (le_max_right p.natDegree q.natDegree) f t,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Polynomial.coeff_add, add_mul]

/-- Scalar homogeneity of `PaperLib.ODE.constCoeffPolyOp` in the polynomial argument. -/
theorem constCoeffPolyOp_smul (a : 𝕜) (p : Polynomial 𝕜) (f : ℝ → 𝕜) (t : ℝ) :
    constCoeffPolyOp (a • p) f t = a * constCoeffPolyOp p f t := by
  rw [constCoeffPolyOp_eq_sum_of_natDegree_le (Polynomial.natDegree_smul_le a p),
    constCoeffPolyOp_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, mul_assoc]

/-- Pointwise additivity of `PaperLib.ODE.constCoeffPolyOp p` in the function argument. -/
theorem constCoeffPolyOp_fun_add (p : Polynomial 𝕜) {f g : ℝ → 𝕜} {t : ℝ}
    (hf : ContDiffAt ℝ p.natDegree f t) (hg : ContDiffAt ℝ p.natDegree g t) :
    constCoeffPolyOp p (f + g) t = constCoeffPolyOp p f t + constCoeffPolyOp p g t := by
  simp only [constCoeffPolyOp_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkp : (k : WithTop ℕ∞) ≤ (p.natDegree : WithTop ℕ∞) := by
    exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [iteratedDeriv_add (hf.of_le hkp) (hg.of_le hkp), mul_add]

/-- Pointwise `𝕜`-scalar homogeneity of `PaperLib.ODE.constCoeffPolyOp p` in the function
argument. -/
theorem constCoeffPolyOp_fun_smul (p : Polynomial 𝕜) (a : 𝕜) (f : ℝ → 𝕜) (t : ℝ) :
    constCoeffPolyOp p (a • f) t = a * constCoeffPolyOp p f t := by
  simp only [constCoeffPolyOp_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [iteratedDeriv_const_smul_field, smul_eq_mul]; ring

/-- Pointwise finite-sum additivity of `PaperLib.ODE.constCoeffPolyOp p` in the function
argument. -/
theorem constCoeffPolyOp_fun_sum {ι : Type*} (p : Polynomial 𝕜) (s : Finset ι) {fs : ι → ℝ → 𝕜}
    {t : ℝ} (hf : ∀ i ∈ s, ContDiffAt ℝ p.natDegree (fs i) t) :
    constCoeffPolyOp p (∑ i ∈ s, fs i) t = ∑ i ∈ s, constCoeffPolyOp p (fs i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfs : ∀ j ∈ s, ContDiffAt ℝ p.natDegree (fs j) t :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum : ContDiffAt ℝ p.natDegree (∑ j ∈ s, fs j) t := by
      rw [show (∑ j ∈ s, fs j) = fun τ ↦ ∑ j ∈ s, fs j τ from
        funext fun τ ↦ Finset.sum_apply τ s fs]
      exact ContDiffAt.sum fun j hj ↦ hfs j hj
    rw [Finset.sum_insert hi, constCoeffPolyOp_fun_add p (hf i (Finset.mem_insert_self i s)) hsum,
      ih hfs, Finset.sum_insert hi]

/-- Two functions agreeing on a neighborhood of `t` share the same
`PaperLib.ODE.constCoeffPolyOp` value. -/
theorem constCoeffPolyOp_congr_nhds (p : Polynomial 𝕜) {f g : ℝ → 𝕜} {t : ℝ} (h : f =ᶠ[𝓝 t] g) :
    constCoeffPolyOp p f t = constCoeffPolyOp p g t := by
  simp only [constCoeffPolyOp_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [h.iteratedDeriv_eq k]

/-- Translation equivariance of `PaperLib.ODE.constCoeffPolyOp`. -/
theorem constCoeffPolyOp_comp_add_const (p : Polynomial 𝕜) (f : ℝ → 𝕜) (a t : ℝ) :
    constCoeffPolyOp p (fun s ↦ f (s + a)) t = constCoeffPolyOp p f (t + a) := by
  simp only [constCoeffPolyOp_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [iteratedDeriv_comp_add_const]

private lemma contDiffAt_iteratedDeriv' {k : ℕ} {m : ℕ∞ω} {f : ℝ → 𝕜} {t : ℝ}
    (hf : ContDiffAt ℝ (k + m) f t) : ContDiffAt ℝ m (iteratedDeriv k f) t := by
  have h1 : ContDiffAt ℝ m (iteratedFDeriv ℝ k f) t := by
    refine hf.iteratedFDeriv_right ?_; rw [add_comm]
  rw [iteratedDeriv_eq_equiv_comp]
  exact ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) 𝕜).symm.toContinuousLinearEquiv
    ).toContinuousLinearMap.contDiff.contDiffAt.comp t h1

private lemma constCoeffPolyOp_sum_poly {ι : Type*} (s : Finset ι) (ps : ι → Polynomial 𝕜)
    (f : ℝ → 𝕜) (t : ℝ) :
    constCoeffPolyOp (∑ i ∈ s, ps i) f t = ∑ i ∈ s, constCoeffPolyOp (ps i) f t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, constCoeffPolyOp_add, ih, Finset.sum_insert hi]

private lemma constCoeffPolyOp_C_mul_X_pow_mul (a : 𝕜) (r : ℕ) (q : Polynomial 𝕜) {f : ℝ → 𝕜}
    {t : ℝ} (hf : ContDiffAt ℝ (r + q.natDegree) f t) :
    constCoeffPolyOp ((Polynomial.C a * Polynomial.X ^ r) * q) f t =
      a * iteratedDeriv r (constCoeffPolyOp q f) t := by
  have hdeg : ((Polynomial.C a * Polynomial.X ^ r) * q).natDegree ≤ r + q.natDegree :=
    (Polynomial.natDegree_mul_le).trans <| Nat.add_le_add_right
      ((Polynomial.natDegree_C_mul_X_pow_le a r).trans le_rfl) _
  rw [constCoeffPolyOp_eq_sum_of_natDegree_le hdeg,
    show r + q.natDegree + 1 = r + (q.natDegree + 1) by omega, Finset.sum_range_add,
    Finset.sum_eq_zero fun x hx ↦ by
      rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul',
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt (Finset.mem_range.mp hx)),
        mul_zero, zero_mul], zero_add,
    show constCoeffPolyOp q f = ∑ s ∈ Finset.range (q.natDegree + 1),
      fun τ ↦ q.coeff s * iteratedDeriv s f τ from by ext τ; simp [constCoeffPolyOp_apply],
    iteratedDeriv_sum fun s hs ↦ contDiffAt_const.mul (contDiffAt_iteratedDeriv' (hf.of_le (by
      have hsle : s ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      exact_mod_cast show s + r ≤ r + q.natDegree by omega))), Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul',
    ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.le_add_right r s) h),
    Nat.add_sub_cancel_left, iteratedDeriv_const_mul_field, mul_assoc]
  congr 2; simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]

/-- Composition law `constCoeffPolyOp (p * q) f t = constCoeffPolyOp p (constCoeffPolyOp q f) t`. -/
theorem constCoeffPolyOp_mul (p q : Polynomial 𝕜) {f : ℝ → 𝕜} {t : ℝ}
    (hf : ContDiffAt ℝ (p.natDegree + q.natDegree) f t) :
    constCoeffPolyOp (p * q) f t = constCoeffPolyOp p (constCoeffPolyOp q f) t := by
  have hp : p = ∑ r ∈ Finset.range (p.natDegree + 1), Polynomial.C (p.coeff r) * Polynomial.X ^ r :=
    by simpa only [Polynomial.C_mul_X_pow_eq_monomial] using p.as_sum_range
  conv_lhs => rw [hp, Finset.sum_mul, constCoeffPolyOp_sum_poly]
  rw [constCoeffPolyOp_apply]; refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrle : r ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  exact constCoeffPolyOp_C_mul_X_pow_mul (p.coeff r) r q
    (hf.of_le (by exact_mod_cast Nat.add_le_add_right hrle q.natDegree))

/-- Global composition law for `PaperLib.ODE.constCoeffPolyOp` on `C^∞` functions. -/
theorem constCoeffPolyOp_mul_of_contDiff (p q : Polynomial 𝕜) {f : ℝ → 𝕜} (hf : ContDiff ℝ ⊤ f) :
    constCoeffPolyOp (p * q) f = constCoeffPolyOp p (constCoeffPolyOp q f) :=
  funext fun _ ↦ constCoeffPolyOp_mul p q (hf.contDiffAt.of_le le_top)

/-- Power law for `PaperLib.ODE.constCoeffPolyOp` on `C^∞` functions. -/
theorem constCoeffPolyOp_pow (p : Polynomial 𝕜) (m : ℕ) {f : ℝ → 𝕜} (hf : ContDiff ℝ ⊤ f) :
    constCoeffPolyOp (p ^ m) f = (constCoeffPolyOp p)^[m] f := by
  induction m with
  | zero => ext t; simp
  | succ m ih => rw [pow_succ', constCoeffPolyOp_mul_of_contDiff p (p ^ m) hf, ih,
      Function.iterate_succ_apply']

/-- Divisibility annihilation on an open set `I`. -/
theorem constCoeffPolyOp_dvd_eq_zero {I : Set ℝ} (hI : IsOpen I) {p r : Polynomial 𝕜} (hdvd : p ∣ r)
    {f : ℝ → 𝕜} (hreg : ContDiffOn ℝ r.natDegree f I)
    (hzero : ∀ t ∈ I, constCoeffPolyOp p f t = 0) :
    ∀ t ∈ I, constCoeffPolyOp r f t = 0 := by
  rcases hdvd with ⟨q, rfl⟩; intro t ht; by_cases hqp : q * p = 0
  · rw [mul_comm, hqp, constCoeffPolyOp_zero]
  · have hdeg := Polynomial.natDegree_mul (left_ne_zero_of_mul hqp) (right_ne_zero_of_mul hqp)
    have hreg_t : ContDiffAt ℝ ((p * q).natDegree : ℕ) f t := hreg.contDiffAt (hI.mem_nhds ht)
    rw [mul_comm p q, hdeg] at hreg_t
    rw [mul_comm p q, constCoeffPolyOp_mul q p hreg_t, constCoeffPolyOp_congr_nhds q
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨I, hI.mem_nhds ht, hzero⟩)]
    exact constCoeffPolyOp_zero_fun q t

/-- Global divisibility annihilation for `C^∞` functions. -/
theorem constCoeffPolyOp_dvd_eq_zero_of_contDiff {p r : Polynomial 𝕜} (hdvd : p ∣ r) {f : ℝ → 𝕜}
    (hf : ContDiff ℝ ⊤ f) (hzero : ∀ t : ℝ, constCoeffPolyOp p f t = 0) (t : ℝ) :
    constCoeffPolyOp r f t = 0 :=
  constCoeffPolyOp_dvd_eq_zero isOpen_univ hdvd (hf.contDiffOn.of_le le_top) (fun s _ ↦ hzero s) t
    (Set.mem_univ t)

/-- Exponential conjugation identity:
`(d/dt - λ)^m (g(t) * exp(t • λ)) = g^{(m)}(t) * exp(t • λ)`. -/
theorem constCoeffPolyOp_sub_X_C_pow_exp_mul (lam : 𝕜) (m : ℕ) {g : ℝ → 𝕜} (hg : ContDiff ℝ m g)
    (t : ℝ) :
    constCoeffPolyOp ((Polynomial.X - Polynomial.C lam) ^ m)
        (fun s ↦ g s * NormedSpace.exp (s • lam)) t =
      iteratedDeriv m g t * NormedSpace.exp (t • lam) := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    have hdeg : ((Polynomial.X - Polynomial.C lam).natDegree +
        ((Polynomial.X - Polynomial.C lam) ^ m).natDegree : ℕ) ≤ m + 1 := by
      have hm := (Polynomial.natDegree_pow_le (p := Polynomial.X - Polynomial.C lam) (n := m)).trans
        (by rw [Polynomial.natDegree_X_sub_C, mul_one])
      rw [Polynomial.natDegree_X_sub_C]; omega
    have hfn : constCoeffPolyOp ((Polynomial.X - Polynomial.C lam) ^ m)
        (fun s ↦ g s * NormedSpace.exp (s • lam)) = fun s ↦
        iteratedDeriv m g s * NormedSpace.exp (s • lam) :=
      funext fun s ↦ ih (hg.of_le (by exact_mod_cast Nat.le_succ m)) s
    have hcd : ContDiffAt ℝ ((Polynomial.X - Polynomial.C lam).natDegree +
        ((Polynomial.X - Polynomial.C lam) ^ m).natDegree)
        (fun s ↦ g s * NormedSpace.exp (s • lam)) t :=
      (hg.mul ((contDiff_exp_smul lam).of_le le_top)).contDiffAt.of_le (by exact_mod_cast hdeg)
    rw [pow_succ', constCoeffPolyOp_mul _ _ hcd, hfn, constCoeffPolyOp_X_sub_C]
    have hderiv_g : HasDerivAt (iteratedDeriv m g) (iteratedDeriv (m + 1) g t) t := by
      rw [iteratedDeriv_succ]; exact ((contDiffAt_iteratedDeriv' (k := m) (m := 1)
        (hg.contDiffAt.of_le le_rfl)).differentiableAt one_ne_zero).hasDerivAt
    have hmul : deriv (fun s ↦ iteratedDeriv m g s * NormedSpace.exp (s • lam)) t =
        iteratedDeriv (m + 1) g t * NormedSpace.exp (t • lam) +
          iteratedDeriv m g t * (lam * NormedSpace.exp (t • lam)) :=
      (hderiv_g.mul (hasDerivAt_exp_smul lam t)).deriv
    rw [hmul]; ring

/-- Action of `(d/dt - λ)^m` on an exponential monomial `PaperLib.ODE.expMonomial lam j`. -/
theorem constCoeffPolyOp_sub_X_C_pow_expMonomial (lam : 𝕜) (m j : ℕ) (t : ℝ) :
    constCoeffPolyOp ((Polynomial.X - Polynomial.C lam) ^ m) (expMonomial lam j) t =
      if m ≤ j then (j.descFactorial m : 𝕜) * expMonomial lam (j - m) t else 0 := by
  have hg : ContDiff ℝ m (fun s : ℝ ↦ (s : 𝕜) ^ j) :=
    ((RCLike.ofRealCLM (K := 𝕜)).contDiff.pow j).of_le le_top
  have hconj := constCoeffPolyOp_sub_X_C_pow_exp_mul lam m hg t
  rw [show (fun s : ℝ ↦ (s : 𝕜) ^ j * NormedSpace.exp (s • lam)) = expMonomial lam j from
    (expMonomial_def lam j).symm] at hconj
  rw [hconj, iteratedDeriv_ofReal_pow]; by_cases hmj : m ≤ j
  · simp only [hmj, ↓reduceIte, expMonomial_apply]; ring
  · simp [hmj, Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp hmj)]

/-- Annihilation of `PaperLib.ODE.expMonomial lam j` by `(d/dt - λ)^m` for `j < m`. -/
theorem constCoeffPolyOp_sub_X_C_pow_expMonomial_eq_zero (lam : 𝕜) {m j : ℕ} (hjm : j < m) (t : ℝ) :
    constCoeffPolyOp ((Polynomial.X - Polynomial.C lam) ^ m) (expMonomial lam j) t = 0 := by
  rw [constCoeffPolyOp_sub_X_C_pow_expMonomial,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hjm)]

/-- Global homogeneous-solution membership of `PaperLib.ODE.expMonomial lam j` when
`(X - C lam)^m ∣ P_c`. -/
theorem isConstCoeffSol_expMonomial {n : ℕ} {c : Fin (n + 1) → 𝕜} {lam : 𝕜} {m j : ℕ}
    (hdvd : (Polynomial.X - Polynomial.C lam) ^ m ∣ constCoeffCharPoly n c) (hjm : j < m) :
    IsConstCoeffSol n c (expMonomial lam j) := by
  refine ⟨(contDiff_expMonomial lam j).of_le le_top, fun t ↦ ?_⟩
  rw [← constCoeffPolyOp_constCoeffCharPoly]
  exact constCoeffPolyOp_dvd_eq_zero_of_contDiff hdvd (contDiff_expMonomial lam j)
    (constCoeffPolyOp_sub_X_C_pow_expMonomial_eq_zero lam hjm) t

/-- Membership of `PaperLib.ODE.expMonomial lam j` in `PaperLib.ODE.constCoeffSolSpace n c`. -/
theorem expMonomial_mem_constCoeffSolSpace {n : ℕ} {c : Fin (n + 1) → 𝕜} {lam : 𝕜} {m j : ℕ}
    (hdvd : (Polynomial.X - Polynomial.C lam) ^ m ∣ constCoeffCharPoly n c) (hjm : j < m) :
    expMonomial lam j ∈ constCoeffSolSpace n c :=
  (mem_constCoeffSolSpace_iff n c _).mpr (isConstCoeffSol_expMonomial hdvd hjm)

/-- Membership of `I.domRestrict (expMonomial lam j)` in
`PaperLib.ODE.constCoeffSolSpaceOn n c I`. -/
theorem expMonomial_mem_constCoeffSolSpaceOn {n : ℕ} {c : Fin (n + 1) → 𝕜} {I : Set ℝ}
    (hI : IsOpen I) {lam : 𝕜} {m j : ℕ}
    (hdvd : (Polynomial.X - Polynomial.C lam) ^ m ∣ constCoeffCharPoly n c) (hjm : j < m) :
    I.domRestrict (expMonomial lam j) ∈ constCoeffSolSpaceOn n c I :=
  (mem_constCoeffSolSpaceOn_restrict_iff n c hI _).mpr
    ((isConstCoeffSol_expMonomial hdvd hjm).on I)
end PolyDiffOp

/-! ### 3. Linear Independence and Fundamental Solution Bases -/

section LinearIndependenceExp

variable {𝕜 : Type*} [RCLike 𝕜]

private noncomputable def polyShiftDeriv (α : 𝕜) (q : Polynomial 𝕜) : Polynomial 𝕜 :=
  Polynomial.C α * q + Polynomial.derivative q

private lemma polyShiftDeriv_injective {α : 𝕜} (hα : α ≠ 0) :
    Function.Injective (polyShiftDeriv α) := by
  intro q₁ q₂ heq
  have hsub : polyShiftDeriv α (q₁ - q₂) = 0 := by
    rw [polyShiftDeriv, polyShiftDeriv] at heq
    simp only [polyShiftDeriv, mul_sub, Polynomial.derivative_sub]
    linear_combination sub_eq_zero.mpr heq
  suffices h0 : q₁ - q₂ = 0 from sub_eq_zero.mp h0
  by_contra hne
  have hc := congrArg (fun p : Polynomial 𝕜 ↦ p.coeff (q₁ - q₂).natDegree) hsub
  rw [polyShiftDeriv, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_derivative,
    Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), zero_mul, add_zero,
    Polynomial.coeff_zero, mul_eq_zero] at hc
  exact hc.elim hα (Polynomial.leadingCoeff_ne_zero.mpr hne)

private lemma contDiff_eval_ofReal (q : Polynomial 𝕜) :
    ContDiff ℝ ⊤ (fun s : ℝ ↦ q.eval (s : 𝕜)) := by
  rw [show (fun s : ℝ ↦ q.eval (s : 𝕜)) = fun s : ℝ ↦ ∑ j ∈ Finset.range (q.natDegree + 1),
      q.coeff j * (RCLike.ofRealCLM (K := 𝕜) s) ^ j from
    by ext s; simp only [RCLike.ofRealCLM_apply, Polynomial.eval_eq_sum_range]]
  exact ContDiff.sum fun j _ ↦ contDiff_const.mul ((RCLike.ofRealCLM (K := 𝕜)).contDiff.pow j)

private lemma hasDerivAt_eval_ofReal (q : Polynomial 𝕜) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ q.eval (s : 𝕜)) (q.derivative.eval (t : 𝕜)) t := by
  have hof : HasDerivAt (fun s : ℝ ↦ (s : 𝕜)) (1 : 𝕜) t := by
    simpa only [RCLike.ofRealCLM_apply, map_one] using
      (RCLike.ofRealCLM (K := 𝕜)).hasFDerivAt.hasDerivAt
  simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
    (q.hasDerivAt (t : 𝕜)).hasFDerivAt.restrictScalars ℝ |>.comp_hasDerivAt t hof

private lemma constCoeffPolyOp_X_sub_C_eval_exp_mul (lam μ : 𝕜) (q : Polynomial 𝕜) (t : ℝ) :
    constCoeffPolyOp (Polynomial.X - Polynomial.C μ)
        (fun s : ℝ ↦ q.eval (s : 𝕜) * NormedSpace.exp (s • lam)) t =
      (polyShiftDeriv (lam - μ) q).eval (t : 𝕜) * NormedSpace.exp (t • lam) := by
  have hm : deriv (fun s : ℝ ↦ q.eval (s : 𝕜) * NormedSpace.exp (s • lam)) t =
      q.derivative.eval (t : 𝕜) * NormedSpace.exp (t • lam) +
        q.eval (t : 𝕜) * (lam * NormedSpace.exp (t • lam)) :=
    ((hasDerivAt_eval_ofReal q t).mul (hasDerivAt_exp_smul lam t)).deriv
  rw [constCoeffPolyOp_X_sub_C, hm]
  simp only [polyShiftDeriv, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; ring

private lemma constCoeffPolyOp_X_sub_C_pow_eval_exp_mul (lam μ : 𝕜) (m : ℕ) (q : Polynomial 𝕜)
    (t : ℝ) :
    constCoeffPolyOp ((Polynomial.X - Polynomial.C μ) ^ m)
        (fun s : ℝ ↦ q.eval (s : 𝕜) * NormedSpace.exp (s • lam)) t =
      ((polyShiftDeriv (lam - μ))^[m] q).eval (t : 𝕜) * NormedSpace.exp (t • lam) := by
  induction m generalizing q t with
  | zero => simp
  | succ m ih =>
    have hcd := (contDiff_eval_ofReal q).mul (contDiff_exp_smul lam)
    rw [pow_succ, constCoeffPolyOp_mul_of_contDiff _ _ hcd,
      show constCoeffPolyOp (Polynomial.X - Polynomial.C μ)
        (fun s : ℝ ↦ q.eval (s : 𝕜) * NormedSpace.exp (s • lam)) =
        fun s : ℝ ↦ (polyShiftDeriv (lam - μ) q).eval (s : 𝕜) * NormedSpace.exp (s • lam) from
      funext (constCoeffPolyOp_X_sub_C_eval_exp_mul lam μ q), ih (polyShiftDeriv (lam - μ) q) t,
      Function.iterate_succ_apply]

private lemma constCoeffPolyOp_prod_X_sub_C_pow_eval_exp_mul {k : ℕ} {lam : Fin k → 𝕜}
    (hlam : Function.Injective lam) (m : Fin k → ℕ) (r : Fin k) (s : Finset (Fin k))
    (hr : r ∉ s) (q : Polynomial 𝕜) :
    ∃ q' : Polynomial 𝕜,
      (∀ t : ℝ, constCoeffPolyOp (∏ i ∈ s, (Polynomial.X - Polynomial.C (lam i)) ^ (m i))
        (fun τ : ℝ ↦ q.eval (τ : 𝕜) * NormedSpace.exp (τ • lam r)) t =
      q'.eval (t : 𝕜) * NormedSpace.exp (t • lam r)) ∧ (q' = 0 → q = 0) := by
  classical
  induction s using Finset.induction_on generalizing q with
  | empty => exact ⟨q, fun t ↦ by simp, fun h ↦ h⟩
  | insert i s hi ih =>
    have hri : r ≠ i := fun h ↦ hr (h ▸ Finset.mem_insert_self i s)
    obtain ⟨q₁, hq₁_eq, hq₁_inj⟩ := ih (fun h ↦ hr (Finset.mem_insert_of_mem h)) q
    refine ⟨(polyShiftDeriv (lam r - lam i))^[m i] q₁, fun t ↦ ?_, fun h0 ↦ ?_⟩
    · rw [Finset.prod_insert hi, constCoeffPolyOp_mul_of_contDiff _ _
        ((contDiff_eval_ofReal q).mul (contDiff_exp_smul (lam r))), funext hq₁_eq,
        constCoeffPolyOp_X_sub_C_pow_eval_exp_mul]
    · have hzero : (polyShiftDeriv (lam r - lam i))^[m i] 0 = 0 := by
        clear h0 hq₁_eq hq₁_inj; induction m i with
        | zero => rfl
        | succ n ihn => rw [Function.iterate_succ_apply', ihn, polyShiftDeriv, mul_zero,
            Polynomial.derivative_zero, add_zero]
      exact hq₁_inj (((polyShiftDeriv_injective (sub_ne_zero.mpr
        fun heq ↦ hri (hlam heq))).iterate (m i)) (h0.trans hzero.symm))

private lemma poly_eq_zero_of_eqOn_open {I : Set ℝ} (hI_ne : I.Nonempty) (hI_open : IsOpen I)
    {q : Polynomial 𝕜} (hq : ∀ t ∈ I, q.eval (t : 𝕜) = 0) : q = 0 := by
  obtain ⟨t₀, ht₀⟩ := hI_ne; obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hI_open t₀ ht₀
  have hseq_inj : Function.Injective fun n : ℕ ↦ ((t₀ + ε / ((n : ℝ) + 2) : ℝ) : 𝕜) := by
    intro a b hab; have hdiv := add_left_cancel (RCLike.ofReal_injective hab)
    have ha : ((a : ℝ) + 2) ≠ 0 := by positivity
    have hb : ((b : ℝ) + 2) ≠ 0 := by positivity
    exact_mod_cast show (a : ℝ) = b by
      linarith [mul_left_cancel₀ (ne_of_gt hε) <| show ε * ((b : ℝ) + 2) = ε * ((a : ℝ) + 2) by
        calc ε * ((b : ℝ) + 2) = (ε / ((a : ℝ) + 2)) * ((a : ℝ) + 2) * ((b : ℝ) + 2) := by
              field_simp [ha]
          _ = (ε / ((b : ℝ) + 2)) * ((a : ℝ) + 2) * ((b : ℝ) + 2) := by rw [hdiv]
          _ = ε * ((a : ℝ) + 2) := by field_simp [hb]]
  exact Polynomial.eq_zero_of_infinite_isRoot q <|
    Set.infinite_of_injective_forall_mem hseq_inj fun n ↦ hq _ <| hball <| by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
      exact div_lt_self hε (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])

/-- **Linear independence of exponential monomials** on any nonempty open subset `I ⊆ ℝ`. -/
theorem linearIndependent_expMonomial_on {I : Set ℝ} (hI_ne : I.Nonempty) (hI_open : IsOpen I)
    {k : ℕ} {lam : Fin k → 𝕜} (hlam : Function.Injective lam) (m : Fin k → ℕ) :
    LinearIndependent 𝕜
      (fun p : (i : Fin k) × Fin (m i) ↦ I.domRestrict (expMonomial (lam p.1) p.2.val)) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro a hsum
  let p : Fin k → Polynomial 𝕜 := fun i ↦
    ∑ j : Fin (m i), Polynomial.C (a ⟨i, j⟩) * Polynomial.X ^ (j : ℕ)
  let F : ℝ → 𝕜 := fun t ↦ ∑ i : Fin k, (p i).eval (t : 𝕜) * NormedSpace.exp (t • lam i)
  have hF_zero : ∀ t ∈ I, F t = 0 := fun t ht ↦ by
    have hval := congrFun hsum ⟨t, ht⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Set.domRestrict_apply,
      Pi.zero_apply] at hval
    rw [← hval, Fintype.sum_sigma]; exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul_X_pow, Polynomial.eval_C,
        Finset.sum_mul, expMonomial_apply, mul_assoc]
  have hp_zero (r : Fin k) : p r = 0 := by
    let Q := ∏ i ∈ Finset.univ.erase r, (Polynomial.X - Polynomial.C (lam i)) ^ (m i)
    have hkill (i : Fin k) (hi : i ∈ Finset.univ.erase r) (t : ℝ) :
        constCoeffPolyOp Q (fun τ ↦ (p i).eval (τ : 𝕜) * NormedSpace.exp (τ • lam i)) t = 0 := by
      refine constCoeffPolyOp_dvd_eq_zero_of_contDiff (Finset.dvd_prod_of_mem _ hi)
        ((contDiff_eval_ofReal (p i)).mul (contDiff_exp_smul (lam i))) (fun τ ↦ ?_) t
      rw [show (fun s : ℝ ↦ (p i).eval (s : 𝕜) * NormedSpace.exp (s • lam i)) =
          ∑ j ∈ (Finset.univ : Finset (Fin (m i))),
            fun s : ℝ ↦ a ⟨i, j⟩ * expMonomial (lam i) (j : ℕ) s from by
          ext s; simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul_X_pow,
            Polynomial.eval_C, Finset.sum_mul, Finset.sum_apply, expMonomial_apply, mul_assoc],
        constCoeffPolyOp_fun_sum _ (Finset.univ : Finset (Fin (m i))) fun j _ ↦
          (contDiff_const.mul (contDiff_expMonomial (lam i) j)).contDiffAt.of_le le_top]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [show (fun s : ℝ ↦ a ⟨i, j⟩ * expMonomial (lam i) (j : ℕ) s) =
            a ⟨i, j⟩ • expMonomial (lam i) (j : ℕ) from rfl,
          constCoeffPolyOp_fun_smul,
          constCoeffPolyOp_sub_X_C_pow_expMonomial_eq_zero (lam i) j.isLt, mul_zero]
    have hQr : ∀ t ∈ I,
        constCoeffPolyOp Q (fun τ ↦ (p r).eval (τ : 𝕜) * NormedSpace.exp (τ • lam r)) t = 0 := by
      intro t ht; have hs : constCoeffPolyOp Q F t = ∑ i : Fin k,
          constCoeffPolyOp Q (fun τ ↦ (p i).eval (τ : 𝕜) * NormedSpace.exp (τ • lam i)) t := by
        rw [show F = ∑ i : Fin k, fun τ : ℝ ↦ (p i).eval (τ : 𝕜) * NormedSpace.exp (τ • lam i)
          from by ext τ; simp [F]]
        exact constCoeffPolyOp_fun_sum Q Finset.univ fun i _ ↦
          ((contDiff_eval_ofReal (p i)).mul (contDiff_exp_smul (lam i))).contDiffAt.of_le le_top
      rw [constCoeffPolyOp_congr_nhds Q (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨I, hI_open.mem_nhds ht, hF_zero⟩),
        show constCoeffPolyOp Q (fun _ ↦ 0) t = 0 from constCoeffPolyOp_zero_fun Q t,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ r),
        Finset.sum_eq_zero fun i hi ↦ hkill i hi t, add_zero] at hs; exact hs.symm
    obtain ⟨q', hq'_eq, hq'_inj⟩ := constCoeffPolyOp_prod_X_sub_C_pow_eval_exp_mul hlam m r
      (Finset.univ.erase r) (Finset.notMem_erase r Finset.univ) (p r)
    refine hq'_inj (poly_eq_zero_of_eqOn_open hI_ne hI_open fun t ht ↦ ?_)
    have h1 := hQr t ht; rw [hq'_eq t] at h1
    refine (mul_eq_zero.mp h1).resolve_right fun h0 ↦ ?_
    have hm : NormedSpace.exp (t • lam r) * NormedSpace.exp (-(t • lam r)) = 1 := by
      rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl _)), add_neg_cancel,
        NormedSpace.exp_zero]
    rw [h0, zero_mul] at hm; exact zero_ne_one hm
  intro ⟨r, j⟩
  have hc := congrArg (fun q : Polynomial 𝕜 ↦ q.coeff (j : ℕ)) (hp_zero r)
  simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)] at hc
  · simpa using hc
  · intro j' _ hj'; simp [show (j : ℕ) ≠ (j' : ℕ) from fun h ↦ hj' (Fin.ext h.symm)]

/-- **Global linear independence of exponential monomials** in `ℝ → 𝕜`. -/
theorem linearIndependent_expMonomial {k : ℕ} {lam : Fin k → 𝕜} (hlam : Function.Injective lam)
    (m : Fin k → ℕ) :
    LinearIndependent 𝕜 (fun p : (i : Fin k) × Fin (m i) ↦ expMonomial (lam p.1) p.2.val) := by
  let res : (ℝ → 𝕜) →ₗ[𝕜] (Set.univ → 𝕜) :=
    { toFun := Set.univ.domRestrict, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact (linearIndependent_expMonomial_on Set.univ_nonempty isOpen_univ hlam m).of_comp res

end LinearIndependenceExp

/-! ### 4. Fundamental Basis Theorems and Real Sinusoidal Bases -/

section FundamentalBasis

private lemma constCoeffSolSpaceOn_eq_scale {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {c : Fin (n + 1) → 𝕜} {a : 𝕜} (ha : a ≠ 0) (I : Set ℝ) :
    constCoeffSolSpaceOn n c I = constCoeffSolSpaceOn n (fun k ↦ a * c k) I := by
  ext g; simp only [mem_constCoeffSolSpaceOn_iff, isConstCoeffSolOn_iff]
  refine and_congr Iff.rfl (forall₂_congr fun t _ ↦ ?_)
  rw [show constCoeffDiffOp n (fun k ↦ a * c k) (extZero I g) t =
      a * constCoeffDiffOp n c (extZero I g) t from by
    simp only [constCoeffDiffOp_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
      ring, mul_eq_zero]; simp [ha]

private lemma constCoeffSolSpace_eq_scale {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {c : Fin (n + 1) → 𝕜} {a : 𝕜} (ha : a ≠ 0) :
    constCoeffSolSpace n c = constCoeffSolSpace n (fun k ↦ a * c k) := by
  ext f; simp only [mem_constCoeffSolSpace_iff, isConstCoeffSol_iff]
  refine and_congr Iff.rfl (forall_congr' fun t ↦ ?_)
  rw [show constCoeffDiffOp n (fun k ↦ a * c k) f t = a * constCoeffDiffOp n c f t from by
    simp only [constCoeffDiffOp_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
      ring, mul_eq_zero]; simp [ha]

/-- Dimension formula on a nonempty open convex set `I ⊆ ℝ` for nonzero leading coefficient. -/
theorem finrank_constCoeffSolSpaceOn_of_ne_zero {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 1 ≤ n)
    {c : Fin (n + 1) → 𝕜} (hc : c (Fin.last n) ≠ 0) {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty) :
    Module.finrank 𝕜 (constCoeffSolSpaceOn n c I) = n := by
  rw [constCoeffSolSpaceOn_eq_scale (inv_ne_zero hc) I]
  exact finrank_constCoeffSolSpaceOn hn (inv_mul_cancel₀ hc) hI_open hI_conv hI_ne

/-- Global dimension formula on `ℝ` for nonzero leading coefficient `c (Fin.last n) ≠ 0`. -/
theorem finrank_constCoeffSolSpace_of_ne_zero {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 1 ≤ n)
    {c : Fin (n + 1) → 𝕜} (hc : c (Fin.last n) ≠ 0) :
    Module.finrank 𝕜 (constCoeffSolSpace n c) = n := by
  rw [constCoeffSolSpace_eq_scale (inv_ne_zero hc)]
  exact finrank_constCoeffSolSpace hn (inv_mul_cancel₀ hc)

/-- Comparing degrees in a split factorization of `PaperLib.ODE.constCoeffCharPoly n c`. -/
theorem sum_natDegree_of_constCoeffCharPoly_split {𝕜 : Type*} [RCLike 𝕜] {n k : ℕ}
    {c : Fin (n + 1) → 𝕜} (hc : c (Fin.last n) ≠ 0) {lam : Fin k → 𝕜} {m : Fin k → ℕ}
    (hsplit : constCoeffCharPoly n c =
      Polynomial.C (c (Fin.last n)) * ∏ i : Fin k, (Polynomial.X - Polynomial.C (lam i)) ^ (m i)) :
    ∑ i : Fin k, m i = n := by
  have hdeg := congrArg Polynomial.natDegree hsplit
  rw [natDegree_constCoeffCharPoly_of_ne_zero hc, Polynomial.natDegree_C_mul hc,
    Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ (Polynomial.monic_X_sub_C (lam i)).pow (m i)]
    at hdeg
  rw [hdeg]; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
section ExpBasisNeZero
variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 1 ≤ n) {c : Fin (n + 1) → 𝕜}
  (hc : c (Fin.last n) ≠ 0) {k : ℕ} {lam : Fin k → 𝕜} (hlam : Function.Injective lam)
  (m : Fin k → ℕ) (hsplit : constCoeffCharPoly n c = Polynomial.C (c (Fin.last n)) *
    ∏ i : Fin k, (Polynomial.X - Polynomial.C (lam i)) ^ (m i))
/-- **Fundamental exponential-monomial basis** of `PaperLib.ODE.constCoeffSolSpaceOn n c I` when
`c (Fin.last n) ≠ 0` and `PaperLib.ODE.constCoeffCharPoly n c` splits. -/
noncomputable def expMonomialBasisOnOfNeZero {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty) :
    Module.Basis ((i : Fin k) × Fin (m i)) 𝕜 (constCoeffSolSpaceOn n c I) := by
  have hcard : Fintype.card ((i : Fin k) × Fin (m i)) = n := by
    simpa [Fintype.card_sigma, Fintype.card_fin] using
      sum_natDegree_of_constCoeffCharPoly_split hc hsplit
  have hne : Nonempty ((i : Fin k) × Fin (m i)) := Fintype.card_pos_iff.mp (hcard.symm ▸ hn)
  exact basisOfLinearIndependentOfCardEqFinrank (LinearIndependent.of_comp _
    (show LinearIndependent 𝕜 ((constCoeffSolSpaceOn n c I).subtype ∘ fun p ↦
      ⟨I.domRestrict (expMonomial (lam p.1) p.2.val), expMonomial_mem_constCoeffSolSpaceOn hI_open
        (hsplit ▸ dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ p.1)) _)
        p.2.isLt⟩) from linearIndependent_expMonomial_on hI_ne hI_open hlam m))
    (hcard.trans (finrank_constCoeffSolSpaceOn_of_ne_zero hn hc hI_open hI_conv hI_ne).symm)

/-- Evaluation formula for `PaperLib.ODE.expMonomialBasisOnOfNeZero`. -/
@[simp] theorem expMonomialBasisOnOfNeZero_apply {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty) (p : (i : Fin k) × Fin (m i)) :
    ((expMonomialBasisOnOfNeZero hn hc hlam m hsplit hI_open hI_conv hI_ne p :
      constCoeffSolSpaceOn n c I) : I → 𝕜) = I.domRestrict (expMonomial (lam p.1) p.2.val) := by
  simp [expMonomialBasisOnOfNeZero]

/-- **Fundamental global exponential-monomial basis** of `PaperLib.ODE.constCoeffSolSpace n c` when
`c (Fin.last n) ≠ 0` and `PaperLib.ODE.constCoeffCharPoly n c` splits. -/
noncomputable def expMonomialBasisOfNeZero :
    Module.Basis ((i : Fin k) × Fin (m i)) 𝕜 (constCoeffSolSpace n c) := by
  have hcard : Fintype.card ((i : Fin k) × Fin (m i)) = n := by
    simpa [Fintype.card_sigma, Fintype.card_fin] using
      sum_natDegree_of_constCoeffCharPoly_split hc hsplit
  have hne : Nonempty ((i : Fin k) × Fin (m i)) := Fintype.card_pos_iff.mp (hcard.symm ▸ hn)
  exact basisOfLinearIndependentOfCardEqFinrank (LinearIndependent.of_comp _
    (show LinearIndependent 𝕜 ((constCoeffSolSpace n c).subtype ∘ fun p ↦
      ⟨expMonomial (lam p.1) p.2.val, expMonomial_mem_constCoeffSolSpace
        (hsplit ▸ dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ p.1)) _)
        p.2.isLt⟩) from linearIndependent_expMonomial hlam m))
    (hcard.trans (finrank_constCoeffSolSpace_of_ne_zero hn hc).symm)

/-- Evaluation formula for `PaperLib.ODE.expMonomialBasisOfNeZero`. -/
@[simp] theorem expMonomialBasisOfNeZero_apply (p : (i : Fin k) × Fin (m i)) :
    ((expMonomialBasisOfNeZero hn hc hlam m hsplit p : constCoeffSolSpace n c) : ℝ → 𝕜) =
      expMonomial (lam p.1) p.2.val := by simp [expMonomialBasisOfNeZero]
end ExpBasisNeZero
section ExpBasisMonic
variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 1 ≤ n) {c : Fin (n + 1) → 𝕜}
  (hlast : c (Fin.last n) = 1) {k : ℕ} {lam : Fin k → 𝕜} (hlam : Function.Injective lam)
  (m : Fin k → ℕ)
  (hsplit : constCoeffCharPoly n c = ∏ i : Fin k, (Polynomial.X - Polynomial.C (lam i)) ^ (m i))
/-- **Fundamental exponential-monomial basis** of `PaperLib.ODE.constCoeffSolSpaceOn n c I`. -/
noncomputable def expMonomialBasisOn {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hI_ne : I.Nonempty) : Module.Basis ((i : Fin k) × Fin (m i)) 𝕜 (constCoeffSolSpaceOn n c I) :=
  expMonomialBasisOnOfNeZero hn (by rw [hlast]; exact one_ne_zero) hlam m
    (by rw [hlast, Polynomial.C_1, one_mul, hsplit]) hI_open hI_conv hI_ne

/-- Evaluation formula for `PaperLib.ODE.expMonomialBasisOn`. -/
@[simp] theorem expMonomialBasisOn_apply {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hI_ne : I.Nonempty) (p : (i : Fin k) × Fin (m i)) :
    ((expMonomialBasisOn hn hlast hlam m hsplit hI_open hI_conv hI_ne p :
      constCoeffSolSpaceOn n c I) : I → 𝕜) = I.domRestrict (expMonomial (lam p.1) p.2.val) := by
  simp [expMonomialBasisOn]

/-- **Fundamental global exponential-monomial basis** of `PaperLib.ODE.constCoeffSolSpace n c`. -/
noncomputable def expMonomialBasis : Module.Basis ((i : Fin k) × Fin (m i)) 𝕜
    (constCoeffSolSpace n c) := expMonomialBasisOfNeZero hn (by rw [hlast]; exact one_ne_zero)
  hlam m (by rw [hlast, Polynomial.C_1, one_mul, hsplit])

/-- Evaluation formula for `PaperLib.ODE.expMonomialBasis`. -/
@[simp] theorem expMonomialBasis_apply (p : (i : Fin k) × Fin (m i)) :
    ((expMonomialBasis hn hlast hlam m hsplit p : constCoeffSolSpace n c) : ℝ → 𝕜) =
      expMonomial (lam p.1) p.2.val := by simp [expMonomialBasis]
end ExpBasisMonic
private lemma exists_charPoly_splitting_complex {n : ℕ} {c : Fin (n + 1) → ℂ}
    (hc : c (Fin.last n) ≠ 0) : ∃ (k : ℕ) (lam : Fin k → ℂ) (m : Fin k → ℕ),
      Function.Injective lam ∧ (∀ i, 1 ≤ m i) ∧ ∑ i, m i = n ∧ constCoeffCharPoly n c =
        Polynomial.C (c (Fin.last n)) *
          ∏ i : Fin k, (Polynomial.X - Polynomial.C (lam i)) ^ (m i) := by
  classical
  let P := constCoeffCharPoly n c; let S := P.roots.toFinset
  let e : Fin S.card ≃ S := S.equivFin.symm; let lam : Fin S.card → ℂ := fun i ↦ (e i).val
  have hlam : Function.Injective lam := Subtype.val_injective.comp e.injective
  have hprod : P = Polynomial.C (c (Fin.last n)) *
      ∏ i : Fin S.card, (Polynomial.X - Polynomial.C (lam i)) ^ (P.roots.count (lam i)) := by
    rw [show c (Fin.last n) = P.leadingCoeff from by rw [Polynomial.leadingCoeff,
      natDegree_constCoeffCharPoly_of_ne_zero hc, coeff_constCoeffCharPoly_last]]
    conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots]
    congr 1; rw [Finset.prod_multiset_map_count]
    exact (Finset.prod_bij (fun (i : Fin S.card) _ ↦ lam i) (fun i _ ↦ (e i).property)
      (fun _ _ _ _ h ↦ hlam h) (fun x hx ↦ ⟨e.symm ⟨x, hx⟩, Finset.mem_univ _, by simp [lam]⟩)
      (fun _ _ ↦ rfl)).symm
  exact ⟨S.card, lam, fun i ↦ P.roots.count (lam i), hlam, fun i ↦ Multiset.count_pos.mpr
    (Multiset.mem_toFinset.mp
        (e i).property), sum_natDegree_of_constCoeffCharPoly_split hc hprod, hprod⟩

/-- **Existence of an exponential-monomial basis over `ℂ`** on any nonempty open convex set. -/
theorem exists_expMonomialBasis_complex_on {n : ℕ} (hn : 1 ≤ n) {c : Fin (n + 1) → ℂ}
    (hc : c (Fin.last n) ≠ 0) {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hI_ne : I.Nonempty) :
    ∃ (k : ℕ) (lam : Fin k → ℂ) (m : Fin k → ℕ)
      (b : Module.Basis ((i : Fin k) × Fin (m i)) ℂ (constCoeffSolSpaceOn n c I)),
      Function.Injective lam ∧ (∀ i, 1 ≤ m i) ∧ ∑ i, m i = n ∧
        ∀ p, (b p : I → ℂ) = I.domRestrict (expMonomial (lam p.1) p.2.val) := by
  obtain ⟨k, lam, m, hlam, hm, hsum, hsplit⟩ := exists_charPoly_splitting_complex hc
  exact ⟨k, lam, m, expMonomialBasisOnOfNeZero hn hc hlam m hsplit hI_open hI_conv hI_ne,
    hlam, hm, hsum, fun p ↦ by simp⟩

/-- **Global existence of an exponential-monomial basis over `ℂ`** on `ℝ`. -/
theorem exists_expMonomialBasis_complex {n : ℕ} (hn : 1 ≤ n) {c : Fin (n + 1) → ℂ}
    (hc : c (Fin.last n) ≠ 0) :
    ∃ (k : ℕ) (lam : Fin k → ℂ) (m : Fin k → ℕ)
      (b : Module.Basis ((i : Fin k) × Fin (m i)) ℂ (constCoeffSolSpace n c)),
      Function.Injective lam ∧ (∀ i, 1 ≤ m i) ∧ ∑ i, m i = n ∧
        ∀ p, (b p : ℝ → ℂ) = expMonomial (lam p.1) p.2.val := by
  obtain ⟨k, lam, m, hlam, hm, hsum, hsplit⟩ := exists_charPoly_splitting_complex hc
  exact ⟨k, lam, m, expMonomialBasisOfNeZero hn hc hlam m hsplit, hlam, hm, hsum, fun p ↦ by simp⟩

/-- The indexed family of real exponential, damped-cosine, and damped-sine monomials. -/
noncomputable def sinusoidalFamily {p q : ℕ} (ρ : Fin p → ℝ) (a : Fin p → ℕ)
    (α β : Fin q → ℝ) (b : Fin q → ℕ) :
    ((r : Fin p) × Fin (a r)) ⊕ ((s : Fin q) × Fin (b s)) ⊕ ((s : Fin q) × Fin (b s)) → ℝ → ℝ :=
  Sum.elim (fun x ↦ expMonomial (ρ x.1) x.2.val)
    (Sum.elim (fun x t ↦ t ^ (x.2 : ℕ) * Real.exp (α x.1 * t) * Real.cos (β x.1 * t))
      (fun x t ↦ t ^ (x.2 : ℕ) * Real.exp (α x.1 * t) * Real.sin (β x.1 * t)))

/-- Evaluation of `PaperLib.ODE.sinusoidalFamily` on a real-root index. -/
@[simp] theorem sinusoidalFamily_inl {p q : ℕ} (ρ : Fin p → ℝ) (a : Fin p → ℕ) (α β : Fin q → ℝ)
    (b : Fin q → ℕ) (x : (r : Fin p) × Fin (a r)) :
    sinusoidalFamily ρ a α β b (Sum.inl x) = expMonomial (ρ x.1) x.2.val := by rfl

/-- Evaluation of `PaperLib.ODE.sinusoidalFamily` on a damped-cosine index. -/
@[simp] theorem sinusoidalFamily_inr_inl {p q : ℕ} (ρ : Fin p → ℝ) (a : Fin p → ℕ) (α β : Fin q → ℝ)
    (b : Fin q → ℕ) (x : (s : Fin q) × Fin (b s)) :
    sinusoidalFamily ρ a α β b (Sum.inr (Sum.inl x)) =
      fun t ↦ t ^ (x.2 : ℕ) * Real.exp (α x.1 * t) * Real.cos (β x.1 * t) := by rfl

/-- Evaluation of `PaperLib.ODE.sinusoidalFamily` on a damped-sine index. -/
@[simp] theorem sinusoidalFamily_inr_inr {p q : ℕ} (ρ : Fin p → ℝ) (a : Fin p → ℕ) (α β : Fin q → ℝ)
    (b : Fin q → ℕ) (x : (s : Fin q) × Fin (b s)) :
    sinusoidalFamily ρ a α β b (Sum.inr (Sum.inr x)) =
      fun t ↦ t ^ (x.2 : ℕ) * Real.exp (α x.1 * t) * Real.sin (β x.1 * t) := by rfl

private lemma complex_re_coe_eq (z : ℂ) :
    (z.re : ℂ) = (1 / 2 : ℂ) * z + (1 / 2 : ℂ) * starRingEnd ℂ z := by
  apply Complex.ext; · simp; ring
  · simp

private lemma complex_im_coe_eq (z : ℂ) :
    (z.im : ℂ) = (-Complex.I / 2) * z + (Complex.I / 2) * starRingEnd ℂ z := by
  apply Complex.ext <;> simp <;> ring

private lemma linearIndependent_expMonomial_on_equiv {ι : Type*} {k : ℕ} (e : Fin k ≃ ι)
    {I : Set ℝ} (hI_ne : I.Nonempty) (hI_open : IsOpen I) {lam : ι → ℂ}
    (hlam : Function.Injective lam) (m : ι → ℕ) :
    LinearIndependent ℂ
      (fun p : (i : ι) × Fin (m i) ↦ I.domRestrict (expMonomial (lam p.1) p.2.val)) := by
  let σ : ((i : ι) × Fin (m i)) ≃ ((j : Fin k) × Fin (m (e j))) :=
    { toFun := fun p ↦ ⟨e.symm p.1, Fin.cast (by simp) p.2⟩, invFun := fun q ↦ ⟨e q.1, q.2⟩
      left_inv := fun ⟨i, j⟩ ↦ Sigma.ext (by simp) (by simp [Fin.heq_ext_iff])
      right_inv := fun ⟨j, r⟩ ↦ Sigma.ext (by simp) (by simp [Fin.heq_ext_iff]) }
  rw [show (fun p : (i : ι) × Fin (m i) ↦ I.domRestrict (expMonomial (lam p.1) p.2.val)) =
      (fun q : (j : Fin k) × Fin (m (e j)) ↦
        I.domRestrict (expMonomial (lam (e q.1)) q.2.val)) ∘ σ from
    by ext ⟨i, j⟩ ⟨t, ht⟩; simp [σ]]
  exact (linearIndependent_expMonomial_on hI_ne hI_open (hlam.comp e.injective) (m ∘ e)).comp σ
    σ.injective

/-- **Linear independence of the real sinusoidal family** on any nonempty open subset `I ⊆ ℝ`. -/
theorem linearIndependent_sinusoidal_on {I : Set ℝ} (hI_ne : I.Nonempty) (hI_open : IsOpen I)
    {p q : ℕ} {ρ : Fin p → ℝ} (hρ : Function.Injective ρ) (a : Fin p → ℕ)
    {α β : Fin q → ℝ} (hβ : ∀ s, 0 < β s) (hαβ : Function.Injective (fun s ↦ (α s, β s)))
    (b : Fin q → ℕ) :
    LinearIndependent ℝ (fun idx ↦ I.domRestrict (sinusoidalFamily ρ a α β b idx)) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro g hg
  let ζ : Fin q → ℂ := fun s ↦ (α s : ℂ) + (β s : ℂ) * Complex.I
  let ζ' : Fin q → ℂ := fun s ↦ (α s : ℂ) - (β s : ℂ) * Complex.I
  let rootSum : Fin p ⊕ Fin q ⊕ Fin q → ℂ := Sum.elim (fun r ↦ (ρ r : ℂ)) (Sum.elim ζ ζ')
  have hroot_inj : Function.Injective rootSum := by
    rintro (r₁ | s₁ | s₁) (r₂ | s₂ | s₂) heq
    · congr 1; exact hρ (RCLike.ofReal_injective heq)
    · linarith [hβ s₂, show (0 : ℝ) = β s₂ by simpa [rootSum, ζ] using congrArg Complex.im heq]
    · linarith [hβ s₂, show (0 : ℝ) = -β s₂ by simpa [rootSum, ζ'] using congrArg Complex.im heq]
    · linarith [hβ s₁, show β s₁ = 0 by simpa [rootSum, ζ] using congrArg Complex.im heq]
    · congr 2; exact hαβ (Prod.ext (by simpa [rootSum, ζ] using congrArg Complex.re heq)
        (by simpa [rootSum, ζ] using congrArg Complex.im heq))
    · linarith [hβ s₁, hβ s₂,
        show β s₁ = -β s₂ by simpa [rootSum, ζ, ζ'] using congrArg Complex.im heq]
    · linarith [hβ s₁, show -β s₁ = 0 by simpa [rootSum, ζ'] using congrArg Complex.im heq]
    · linarith [hβ s₁, hβ s₂,
        show -β s₁ = β s₂ by simpa [rootSum, ζ, ζ'] using congrArg Complex.im heq]
    · congr 2; exact hαβ (Prod.ext (by simpa [rootSum, ζ'] using congrArg Complex.re heq)
        (neg_inj.mp (by simpa [rootSum, ζ'] using congrArg Complex.im heq)))
  let multSum : Fin p ⊕ Fin q ⊕ Fin q → ℕ := Sum.elim a (Sum.elim b b)
  let coeffSum : ((k : Fin p ⊕ Fin q ⊕ Fin q) × Fin (multSum k)) → ℂ
    | ⟨Sum.inl r, j⟩ => (g (Sum.inl ⟨r, j⟩) : ℂ)
    | ⟨Sum.inr (Sum.inl s), j⟩ =>
        ((g (Sum.inr (Sum.inl ⟨s, j⟩)) : ℂ) - Complex.I * (g (Sum.inr (Sum.inr ⟨s, j⟩)) : ℂ)) / 2
    | ⟨Sum.inr (Sum.inr s), j⟩ =>
        ((g (Sum.inr (Sum.inl ⟨s, j⟩)) : ℂ) + Complex.I * (g (Sum.inr (Sum.inr ⟨s, j⟩)) : ℂ)) / 2
  have hcomplex_sum : ∑ idx : (k : Fin p ⊕ Fin q ⊕ Fin q) × Fin (multSum k),
      coeffSum idx • I.domRestrict (expMonomial (rootSum idx.1) idx.2.val) = 0 := by
    ext ⟨t, ht⟩; have hg_t := congrFun hg ⟨t, ht⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Set.domRestrict_apply,
      Pi.zero_apply] at hg_t ⊢
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma,
      Fintype.sum_sigma] at hg_t
    have hcoe_t := congrArg (fun x : ℝ ↦ (x : ℂ)) hg_t; rw [Complex.ofReal_zero] at hcoe_t
    rw [Fintype.sum_sigma, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [multSum, Sum.elim_inl, Sum.elim_inr]; rw [← hcoe_t]
    simp only [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul]; congr 1
    · refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hof : ((expMonomial (ρ r) (j : ℕ) t : ℝ) : ℂ) = expMonomial (ρ r : ℂ) (j : ℕ) t :=
        expMonomial_ofReal (𝕜 := ℂ) (ρ r) (j : ℕ) t
      simp only [coeffSum, rootSum, Sum.elim_inl, sinusoidalFamily_inl, hof]
    · have hpair (s : Fin q) :
          ∑ j : Fin (b s), coeffSum ⟨Sum.inr (Sum.inl s), j⟩ *
              expMonomial (rootSum (Sum.inr (Sum.inl s))) (j : ℕ) t +
            ∑ j : Fin (b s), coeffSum ⟨Sum.inr (Sum.inr s), j⟩ *
              expMonomial (rootSum (Sum.inr (Sum.inr s))) (j : ℕ) t =
          ∑ j : Fin (b s), (g (Sum.inr (Sum.inl ⟨s, j⟩)) : ℂ) *
              ((t ^ (j : ℕ) * Real.exp (α s * t) * Real.cos (β s * t) : ℝ) : ℂ) +
            ∑ j : Fin (b s), (g (Sum.inr (Sum.inr ⟨s, j⟩)) : ℂ) *
              ((t ^ (j : ℕ) * Real.exp (α s * t) * Real.sin (β s * t) : ℝ) : ℂ) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hconj : starRingEnd ℂ (ζ s) = ζ' s := by simp [ζ, ζ', sub_eq_add_neg]
        simp only [coeffSum, rootSum, Sum.elim_inr, Sum.elim_inl]
        rw [show ((t ^ (j : ℕ) * Real.exp (α s * t) * Real.cos (β s * t) : ℝ) : ℂ) =
            (1 / 2 : ℂ) * expMonomial (ζ s) (j : ℕ) t +
              (1 / 2 : ℂ) * expMonomial (ζ' s) (j : ℕ) t from by
          rw [← expMonomial_re_complex, complex_re_coe_eq, expMonomial_conj, hconj],
          show ((t ^ (j : ℕ) * Real.exp (α s * t) * Real.sin (β s * t) : ℝ) : ℂ) =
            (-Complex.I / 2) * expMonomial (ζ s) (j : ℕ) t +
              (Complex.I / 2) * expMonomial (ζ' s) (j : ℕ) t from by
          rw [← expMonomial_im_complex, complex_im_coe_eq, expMonomial_conj, hconj]]; ring
      conv_lhs => rw [← Finset.sum_add_distrib]
      conv_rhs => rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [sinusoidalFamily_inr_inl, sinusoidalFamily_inr_inr]; convert hpair s <;> rfl
  let eIdx : Fin (p + (q + q)) ≃ Fin p ⊕ Fin q ⊕ Fin q :=
    (((Equiv.refl (Fin p)).sumCongr (finSumFinEquiv (m := q) (n := q))).trans
      (finSumFinEquiv (m := p) (n := q + q))).symm
  have hli := (Fintype.linearIndependent_iff.mp (linearIndependent_expMonomial_on_equiv eIdx
    hI_ne hI_open hroot_inj multSum)) coeffSum hcomplex_sum
  rintro (⟨r, j⟩ | ⟨s, j⟩ | ⟨s, j⟩)
  · simpa [coeffSum] using hli ⟨Sum.inl r, j⟩
  · have h1 := hli ⟨Sum.inr (Sum.inl s), j⟩; have h2 := hli ⟨Sum.inr (Sum.inr s), j⟩
    simp only [coeffSum] at h1 h2; exact Complex.ofReal_eq_zero.mp (by linear_combination h1 + h2)
  · have h1 := hli ⟨Sum.inr (Sum.inl s), j⟩; have h2 := hli ⟨Sum.inr (Sum.inr s), j⟩
    simp only [coeffSum] at h1 h2
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp (show Complex.I * (g (Sum.inr (Sum.inr
      ⟨s, j⟩)) : ℂ) = 0 by linear_combination h2 - h1)).resolve_left Complex.I_ne_zero)

/-- **Global linear independence of the real sinusoidal family** in `ℝ → ℝ`. -/
theorem linearIndependent_sinusoidal {p q : ℕ} {ρ : Fin p → ℝ} (hρ : Function.Injective ρ)
    (a : Fin p → ℕ) {α β : Fin q → ℝ} (hβ : ∀ s, 0 < β s)
    (hαβ : Function.Injective (fun s ↦ (α s, β s))) (b : Fin q → ℕ) :
    LinearIndependent ℝ (sinusoidalFamily ρ a α β b) := by
  let res : (ℝ → ℝ) →ₗ[ℝ] (Set.univ → ℝ) :=
    { toFun := Set.univ.domRestrict, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact (linearIndependent_sinusoidal_on Set.univ_nonempty isOpen_univ hρ a hβ hαβ b).of_comp res

private lemma isConstCoeffSol_compCLM {n : ℕ} {c : Fin (n + 1) → ℝ} {f : ℝ → ℂ}
    (hf : IsConstCoeffSol n (fun k ↦ (c k : ℂ)) f) (L : ℂ →L[ℝ] ℝ)
    (hLmul : ∀ (r : ℝ) (z : ℂ), L ((r : ℂ) * z) = r * L z) :
    IsConstCoeffSol n c (fun t ↦ L (f t)) := by
  refine ⟨L.contDiff.comp hf.1, fun t ↦ ?_⟩
  have h0 := congrArg L (hf.2 t); simp only [constCoeffDiffOp_apply, map_sum, map_zero] at h0 ⊢
  rw [← h0]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show iteratedDeriv k (fun s ↦ L (f s)) t = L (iteratedDeriv k f t) from by
    rw [show (fun s ↦ L (f s)) = L ∘ f from rfl, iteratedDeriv_eq_iteratedFDeriv,
      L.iteratedFDeriv_comp_left (hf.1.contDiffAt.of_le
        (by exact_mod_cast Nat.le_of_lt_succ k.isLt)) le_rfl]
    simp [← iteratedDeriv_eq_iteratedFDeriv], hLmul]

private lemma isConstCoeffSol_re_im {n : ℕ} {c : Fin (n + 1) → ℝ} {f : ℝ → ℂ}
    (hf : IsConstCoeffSol n (fun k ↦ (c k : ℂ)) f) :
    IsConstCoeffSol n c (fun t ↦ (f t).re) ∧ IsConstCoeffSol n c (fun t ↦ (f t).im) :=
  ⟨isConstCoeffSol_compCLM hf Complex.reCLM fun _ _ ↦ by simp,
    isConstCoeffSol_compCLM hf Complex.imCLM fun _ _ ↦ by simp⟩

private lemma quad_monic_natDegree_two (α β : ℝ) :
    ((Polynomial.X - Polynomial.C α) ^ 2 + Polynomial.C (β ^ 2)).Monic ∧
      ((Polynomial.X - Polynomial.C α) ^ 2 + Polynomial.C (β ^ 2)).natDegree = 2 := by
  have hL : ((Polynomial.X - Polynomial.C α) ^ 2).Monic := (Polynomial.monic_X_sub_C α).pow 2
  have hLd : ((Polynomial.X - Polynomial.C α) ^ 2).natDegree = 2 := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hRd : (Polynomial.C (β ^ 2)).degree < ((Polynomial.X - Polynomial.C α) ^ 2).degree := by
    rw [Polynomial.degree_eq_natDegree hL.ne_zero, hLd]
    exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  exact ⟨hL.add_of_left hRd, by rw [Polynomial.natDegree_add_eq_left_of_degree_lt hRd, hLd]⟩

/-- Degree identity for real linear-and-quadratic splits of
`PaperLib.ODE.constCoeffCharPoly n c`. -/
theorem sum_natDegree_of_constCoeffCharPoly_real_split {n p q : ℕ} {c : Fin (n + 1) → ℝ}
    (hc : c (Fin.last n) ≠ 0) (ρ : Fin p → ℝ) (a : Fin p → ℕ) (α β : Fin q → ℝ) (b : Fin q → ℕ)
    (hsplit : constCoeffCharPoly n c = Polynomial.C (c (Fin.last n)) *
      (∏ r : Fin p, (Polynomial.X - Polynomial.C (ρ r)) ^ (a r)) *
      ∏ s : Fin q, ((Polynomial.X - Polynomial.C (α s)) ^ 2 + Polynomial.C (β s ^ 2)) ^ (b s)) :
    ∑ r : Fin p, a r + 2 * ∑ s : Fin q, b s = n := by
  have hmL : (∏ r : Fin p, (Polynomial.X - Polynomial.C (ρ r)) ^ (a r)).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun r _ ↦ (Polynomial.monic_X_sub_C (ρ r)).pow (a r)
  have hmR : (∏ s : Fin q, ((Polynomial.X - Polynomial.C (α s)) ^ 2 +
      Polynomial.C (β s ^ 2)) ^ (b s)).Monic := Polynomial.monic_prod_of_monic _ _
    fun s _ ↦ (quad_monic_natDegree_two (α s) (β s)).1.pow (b s)
  have hdeg := congrArg Polynomial.natDegree hsplit
  rw [mul_assoc, natDegree_constCoeffCharPoly_of_ne_zero hc, Polynomial.natDegree_C_mul hc,
    Polynomial.natDegree_mul hmL.ne_zero hmR.ne_zero, Polynomial.natDegree_prod_of_monic _ _
      fun r _ ↦ (Polynomial.monic_X_sub_C (ρ r)).pow (a r),
    Polynomial.natDegree_prod_of_monic _ _ fun s _ ↦
      (quad_monic_natDegree_two (α s) (β s)).1.pow (b s)] at hdeg
  rw [hdeg]; congr 1
  · exact Finset.sum_congr rfl fun r _ ↦ by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by
      rw [Polynomial.natDegree_pow, (quad_monic_natDegree_two (α s) (β s)).2, mul_comm]

private lemma complex_quad_dvd_charPoly {n p q : ℕ} {c : Fin (n + 1) → ℝ} (ρ : Fin p → ℝ)
    (a : Fin p → ℕ) (α β : Fin q → ℝ) (b : Fin q → ℕ)
    (hsplit : constCoeffCharPoly n c = Polynomial.C (c (Fin.last n)) *
      (∏ r : Fin p, (Polynomial.X - Polynomial.C (ρ r)) ^ (a r)) *
      ∏ s : Fin q, ((Polynomial.X - Polynomial.C (α s)) ^ 2 + Polynomial.C (β s ^ 2)) ^ (b s))
    (s : Fin q) : (Polynomial.X - Polynomial.C ((α s : ℂ) + (β s : ℂ) * Complex.I)) ^ (b s) ∣
      constCoeffCharPoly n (fun k ↦ (c k : ℂ)) := by
  have hqfactor : ((Polynomial.X - Polynomial.C (α s)) ^ 2 + Polynomial.C (β s ^ 2)).map
      (algebraMap ℝ ℂ) = (Polynomial.X - Polynomial.C ((α s : ℂ) + (β s : ℂ) * Complex.I)) *
        (Polynomial.X - Polynomial.C ((α s : ℂ) - (β s : ℂ) * Complex.I)) := by
    apply Polynomial.funext; intro z
    simp only [Polynomial.eval_map, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
      Polynomial.eval₂_X, Polynomial.eval₂_C, Complex.coe_algebraMap]; push_cast
    exact (show (z - ((α s : ℂ) + (β s : ℂ) * Complex.I)) *
        (z - ((α s : ℂ) - (β s : ℂ) * Complex.I)) = (z - (α s : ℂ)) ^ 2 + (β s : ℂ) ^ 2 by
      ring_nf; rw [Complex.I_sq]; ring).symm
  have hmap : constCoeffCharPoly n (fun k ↦ (c k : ℂ)) =
      (constCoeffCharPoly n c).map (algebraMap ℝ ℂ) :=
    (constCoeffCharPoly_map (algebraMap ℝ ℂ) n c).symm
  rw [hmap, hsplit, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_prod,
    Polynomial.map_prod]
  refine dvd_mul_of_dvd_right (dvd_trans ?_ (Finset.dvd_prod_of_mem
    (fun t : Fin q ↦ (((Polynomial.X - Polynomial.C (α t)) ^ 2 +
      Polynomial.C (β t ^ 2)) ^ (b t)).map (algebraMap ℝ ℂ)) (Finset.mem_univ s))) _
  rw [Polynomial.map_pow, hqfactor, mul_pow]; exact dvd_mul_right _ _

/-- Every member of `PaperLib.ODE.sinusoidalFamily ρ a α β b` is a global homogeneous solution of
`PaperLib.ODE.constCoeffDiffOp n c = 0`. -/
theorem sinusoidalFamily_mem_constCoeffSolSpace {n p q : ℕ} {c : Fin (n + 1) → ℝ}
    (ρ : Fin p → ℝ) (a : Fin p → ℕ) (α β : Fin q → ℝ) (b : Fin q → ℕ)
    (hsplit : constCoeffCharPoly n c = Polynomial.C (c (Fin.last n)) *
      (∏ r : Fin p, (Polynomial.X - Polynomial.C (ρ r)) ^ (a r)) *
      ∏ s : Fin q, ((Polynomial.X - Polynomial.C (α s)) ^ 2 + Polynomial.C (β s ^ 2)) ^ (b s))
    (idx : ((r : Fin p) × Fin (a r)) ⊕ ((s : Fin q) × Fin (b s)) ⊕ ((s : Fin q) × Fin (b s))) :
    sinusoidalFamily ρ a α β b idx ∈ constCoeffSolSpace n c := by
  rw [mem_constCoeffSolSpace_iff]; rcases idx with ⟨r, j⟩ | ⟨s, j⟩ | ⟨s, j⟩
  · refine isConstCoeffSol_expMonomial ?_ j.isLt
    rw [hsplit]; exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ r)) _) _
  · simpa only [sinusoidalFamily_inr_inl, expMonomial_re_complex] using (isConstCoeffSol_re_im
      (isConstCoeffSol_expMonomial (complex_quad_dvd_charPoly ρ a α β b hsplit s) j.isLt)).1
  · simpa only [sinusoidalFamily_inr_inr, expMonomial_im_complex] using (isConstCoeffSol_re_im
      (isConstCoeffSol_expMonomial (complex_quad_dvd_charPoly ρ a α β b hsplit s) j.isLt)).2
section SinusoidalBasis
variable {n p q : ℕ} (hn : 1 ≤ n) {c : Fin (n + 1) → ℝ} (hc : c (Fin.last n) ≠ 0)
  {ρ : Fin p → ℝ} (hρ : Function.Injective ρ) (a : Fin p → ℕ)
  {α β : Fin q → ℝ} (hβ : ∀ s, 0 < β s) (hαβ : Function.Injective (fun s ↦ (α s, β s)))
  (b : Fin q → ℕ) (hsplit : constCoeffCharPoly n c = Polynomial.C (c (Fin.last n)) *
    (∏ r : Fin p, (Polynomial.X - Polynomial.C (ρ r)) ^ (a r)) *
    ∏ s : Fin q, ((Polynomial.X - Polynomial.C (α s)) ^ 2 + Polynomial.C (β s ^ 2)) ^ (b s))
/-- **Real sinusoidal basis** of `PaperLib.ODE.constCoeffSolSpaceOn n c I`. -/
noncomputable def sinusoidalBasisOn {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hI_ne : I.Nonempty) : Module.Basis (((r : Fin p) × Fin (a r)) ⊕
      ((s : Fin q) × Fin (b s)) ⊕ ((s : Fin q) × Fin (b s))) ℝ (constCoeffSolSpaceOn n c I) := by
  have hcard : Fintype.card (((r : Fin p) × Fin (a r)) ⊕ ((s : Fin q) × Fin (b s)) ⊕
      ((s : Fin q) × Fin (b s))) = n := by
    have hsum := sum_natDegree_of_constCoeffCharPoly_real_split hc ρ a α β b hsplit
    simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]; omega
  have hne : Nonempty (((r : Fin p) × Fin (a r)) ⊕ ((s : Fin q) × Fin (b s)) ⊕
      ((s : Fin q) × Fin (b s))) := Fintype.card_pos_iff.mp (hcard.symm ▸ hn)
  exact basisOfLinearIndependentOfCardEqFinrank (LinearIndependent.of_comp _
    (show LinearIndependent ℝ ((constCoeffSolSpaceOn n c I).subtype ∘ fun idx ↦
      ⟨I.domRestrict (sinusoidalFamily ρ a α β b idx),
        (mem_constCoeffSolSpaceOn_restrict_iff n c hI_open _).mpr
          (((mem_constCoeffSolSpace_iff n c _).mp
            (sinusoidalFamily_mem_constCoeffSolSpace ρ a α β b hsplit idx)).on I)⟩) from
      linearIndependent_sinusoidal_on hI_ne hI_open hρ a hβ hαβ b))
    (hcard.trans (finrank_constCoeffSolSpaceOn_of_ne_zero hn hc hI_open hI_conv hI_ne).symm)

/-- Evaluation formula for `PaperLib.ODE.sinusoidalBasisOn`. -/
@[simp] theorem sinusoidalBasisOn_apply {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hI_ne : I.Nonempty)
    (idx : ((r : Fin p) × Fin (a r)) ⊕ ((s : Fin q) × Fin (b s)) ⊕ ((s : Fin q) × Fin (b s))) :
    ((sinusoidalBasisOn hn hc hρ a hβ hαβ b hsplit hI_open hI_conv hI_ne idx :
      constCoeffSolSpaceOn n c I) : I → ℝ) =
      I.domRestrict (sinusoidalFamily ρ a α β b idx) := by simp [sinusoidalBasisOn]

/-- **Global real sinusoidal basis** of `PaperLib.ODE.constCoeffSolSpace n c`. -/
noncomputable def sinusoidalBasis : Module.Basis (((r : Fin p) × Fin (a r)) ⊕
      ((s : Fin q) × Fin (b s)) ⊕ ((s : Fin q) × Fin (b s))) ℝ (constCoeffSolSpace n c) := by
  have hcard : Fintype.card (((r : Fin p) × Fin (a r)) ⊕ ((s : Fin q) × Fin (b s)) ⊕
      ((s : Fin q) × Fin (b s))) = n := by
    have hsum := sum_natDegree_of_constCoeffCharPoly_real_split hc ρ a α β b hsplit
    simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]; omega
  have hne : Nonempty (((r : Fin p) × Fin (a r)) ⊕ ((s : Fin q) × Fin (b s)) ⊕
      ((s : Fin q) × Fin (b s))) := Fintype.card_pos_iff.mp (hcard.symm ▸ hn)
  exact basisOfLinearIndependentOfCardEqFinrank (LinearIndependent.of_comp _
    (show LinearIndependent ℝ ((constCoeffSolSpace n c).subtype ∘ fun idx ↦
      ⟨sinusoidalFamily ρ a α β b idx,
        sinusoidalFamily_mem_constCoeffSolSpace ρ a α β b hsplit idx⟩) from
      linearIndependent_sinusoidal hρ a hβ hαβ b))
    (hcard.trans (finrank_constCoeffSolSpace_of_ne_zero hn hc).symm)

/-- Evaluation formula for `PaperLib.ODE.sinusoidalBasis`. -/
@[simp] theorem sinusoidalBasis_apply
    (idx : ((r : Fin p) × Fin (a r)) ⊕ ((s : Fin q) × Fin (b s)) ⊕ ((s : Fin q) × Fin (b s))) :
    ((sinusoidalBasis hn hc hρ a hβ hαβ b hsplit idx : constCoeffSolSpace n c) : ℝ → ℝ) =
      sinusoidalFamily ρ a α β b idx := by simp [sinusoidalBasis]
end SinusoidalBasis
end FundamentalBasis
/-! ### 5. Concrete Witnesses -/
section Witnesses
/-- Repeated-root basis witness for `y'' - 2y' + y = 0` (`P_c(X) = (X - 1)^2`) over `[RCLike 𝕜]`. -/
private theorem constCoeff_expBasis_witness (𝕜 : Type*) [RCLike 𝕜] :
    let c : Fin 3 → 𝕜 := ![1, -2, 1]
    ∃ b : Module.Basis ((i : Fin 1) × Fin (![2] i)) 𝕜 (constCoeffSolSpace 2 c),
      ((b ⟨0, ⟨0, Nat.zero_lt_two⟩⟩ : constCoeffSolSpace 2 c) : ℝ → 𝕜) = expMonomial (1 : 𝕜) 0 ∧
      ((b ⟨0, ⟨1, Nat.one_lt_two⟩⟩ : constCoeffSolSpace 2 c) : ℝ → 𝕜) = expMonomial (1 : 𝕜) 1 ∧
      expMonomial (1 : 𝕜) 2 ∉ constCoeffSolSpace 2 c := by
  intro c; have hlast : c (Fin.last 2) = 1 := rfl
  have hsplit : constCoeffCharPoly 2 c =
      ∏ i : Fin 1, (Polynomial.X - Polynomial.C ((![1] : Fin 1 → 𝕜) i)) ^ (![2] i) := by
    rw [constCoeffCharPoly_def, Fin.sum_univ_three, Fin.prod_univ_one]
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.val_zero,
      Fin.val_one, Fin.val_two, pow_zero, pow_one, mul_one, Polynomial.C_1, one_mul, map_neg,
      map_ofNat]; ring
  have hlam : Function.Injective (![1] : Fin 1 → 𝕜) := fun x y _ ↦ Subsingleton.elim x y
  refine ⟨expMonomialBasis (by decide) hlast hlam ![2] hsplit, by simp, by simp, fun hmem ↦ ?_⟩
  have h0 := (mem_constCoeffSolSpace_iff 2 c _).mp hmem |>.2 0
  rw [← constCoeffPolyOp_constCoeffCharPoly, hsplit, Fin.prod_univ_one] at h0
  simp only [Matrix.cons_val_zero, constCoeffPolyOp_sub_X_C_pow_expMonomial, le_refl, ↓reduceIte,
    Nat.descFactorial_self, Nat.factorial_two, Nat.cast_ofNat, expMonomial_at_zero, mul_one] at h0
  exact two_ne_zero h0

/-- Harmonic-oscillator sinusoidal basis witness for `y'' + y = 0` (`P_c(X) = X^2 + 1`) over `ℝ`. -/
private theorem constCoeff_sinusoidalBasis_witness :
    let c : Fin 3 → ℝ := ![1, 0, 1]
    ∃ b : Module.Basis (((r : Fin 0) × Fin (Fin.elim0 r)) ⊕ ((s : Fin 1) × Fin (![1] s)) ⊕
        ((s : Fin 1) × Fin (![1] s))) ℝ (constCoeffSolSpace 2 c),
      ((b (Sum.inr (Sum.inl ⟨0, ⟨0, Nat.one_pos⟩⟩)) : constCoeffSolSpace 2 c) : ℝ → ℝ) =
        Real.cos ∧ ((b (Sum.inr (Sum.inr ⟨0, ⟨0, Nat.one_pos⟩⟩)) : constCoeffSolSpace 2 c) :
        ℝ → ℝ) = Real.sin ∧ Real.exp ∉ constCoeffSolSpace 2 c := by
  intro c; have hc : c (Fin.last 2) ≠ 0 := by simp [c]
  have hsplit : constCoeffCharPoly 2 c = Polynomial.C (c (Fin.last 2)) *
      (∏ r : Fin 0, (Polynomial.X - Polynomial.C (Fin.elim0 r)) ^ (Fin.elim0 r)) *
      ∏ s : Fin 1, ((Polynomial.X - Polynomial.C ((![0] : Fin 1 → ℝ) s)) ^ 2 +
        Polynomial.C ((![1] : Fin 1 → ℝ) s ^ 2)) ^ (![1] s) := by
    rw [constCoeffCharPoly_def, Fin.sum_univ_three, Fin.prod_univ_zero, Fin.prod_univ_one]
    simp [c]; ring
  have hρ : Function.Injective (Fin.elim0 : Fin 0 → ℝ) := fun x ↦ x.elim0
  have hβ : ∀ s : Fin 1, (0 : ℝ) < ![1] s := fun _ ↦ by norm_num
  have hαβ : Function.Injective (fun s : Fin 1 ↦ ((![0] : Fin 1 → ℝ) s, (![1] : Fin 1 → ℝ) s)) :=
    fun x y _ ↦ Subsingleton.elim x y
  refine ⟨sinusoidalBasis (by decide) hc hρ Fin.elim0 hβ hαβ ![1] hsplit,
    by ext t; simp, by ext t; simp, fun h ↦ ?_⟩
  have h0 := (mem_constCoeffSolSpace_iff 2 c _).mp h |>.2 0
  rw [constCoeffDiffOp_apply, Fin.sum_univ_three] at h0
  simp [c, show iteratedDeriv 2 Real.exp 0 = 1 from by
    simpa using congrFun (iteratedDeriv_exp_const_mul 2 1) 0] at h0
end Witnesses
end PaperLib.ODE
