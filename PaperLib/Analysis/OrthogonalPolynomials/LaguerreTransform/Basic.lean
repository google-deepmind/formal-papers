module

public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.HilbertBasis
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Laguerre Finite Transform: Definitions, Basic Identities, and Generating Function

Develops algebraic `genLaguerre` identities, the formal Cauchy-product summation series
`PowerSeries.sigmaSeries`, the analytic Laguerre weight, Sturm–Liouville differential operator,
finite Laguerre transform and inverse transform, closure and orthogonality/inversion on
polynomials, complex and real exponential Laguerre transforms, and the Laguerre generating
function.

## Main declarations

* `Polynomial.X_mul_genLaguerre_succ_param`, `Polynomial.genLaguerre_eq_sum_sub_one`,
  `Polynomial.derivative_genLaguerre_eq_neg_sum`, `Polynomial.derivative_sub_genLaguerre`,
  `Polynomial.X_mul_genLaguerre`, `Polynomial.eval_zero_genLaguerre_zero`,
  `Polynomial.eval_zero_derivative_genLaguerre_zero`, `Polynomial.poly_eq_sum_genLaguerre`.
* `PowerSeries.sigmaSeries`, `PowerSeries.coeff_sigmaSeries`,
  `PowerSeries.one_sub_X_mul_sigmaSeries`, `PowerSeries.coeff_sigmaSeries_mul`,
  `PowerSeries.coeff_sigmaSeries_sq_mul`.
* `Polynomial.laguerreWeight`, `Polynomial.laguerreWeight_def`, `Polynomial.laguerreWeight_pos`,
  `Polynomial.laguerreWeight_nonneg`, `Polynomial.hasDerivAt_laguerreWeight`,
  `Polynomial.laguerreSturmLiouvilleOp`, `Polynomial.laguerreSturmLiouvilleOp_def`,
  `Polynomial.laguerreSturmLiouvilleOp_genLaguerre`,
  `Polynomial.laguerreWeight_mul_laguerreSturmLiouvilleOp_eq_deriv`,
  `Polynomial.HasLaguerreTransform`, `Polynomial.hasLaguerreTransform_iff`,
  `Polynomial.laguerreTransformCoeff`, `Polynomial.laguerreTransformCoeff_def`,
  `Polynomial.laguerreTransform`, `Polynomial.laguerreTransform_def`,
  `Polynomial.coeff_laguerreTransform`, `Polynomial.laguerreInvTransform`,
  `Polynomial.laguerreInvTransform_def`.
* `Polynomial.HasLaguerreTransform.integrableOn_poly_mul`, `Polynomial.hasLaguerreTransform_poly`,
  `Polynomial.hasLaguerreTransform_genLaguerre`, `Polynomial.HasLaguerreTransform.add`,
  `Polynomial.HasLaguerreTransform.smul`, `Polynomial.HasLaguerreTransform.add_one`,
  `Polynomial.HasLaguerreTransform.inv_smul`, `Polynomial.HasLaguerreTransform.id_smul`,
  `Polynomial.HasLaguerreTransform.const_mul`, `Polynomial.laguerreTransformCoeff_add`,
  `Polynomial.laguerreTransformCoeff_smul`, `Polynomial.laguerreTransformCoeff_sub`,
  `Polynomial.laguerreTransformCoeff_const_mul`, `Polynomial.laguerreTransform_add`,
  `Polynomial.laguerreTransform_const_mul`, `Polynomial.laguerreTransformCoeff_genLaguerre`,
  `Polynomial.hasLaguerreTransform_sum_genLaguerre`,
  `Polynomial.laguerreTransformCoeff_sum_genLaguerre`,
  `Polynomial.laguerreInvTransform_sum_genLaguerre`.
* `Polynomial.hasLaguerreTransform_cexp_mul`, `Polynomial.laguerreTransformCoeff_cexp_mul`,
  `Polynomial.hasLaguerreTransform_exp_mul`, `Polynomial.laguerreTransformCoeff_exp_mul`,
  `Polynomial.hasSum_genLaguerre_mul_pow`, `Polynomial.laguerreInvTransform_geom_pochhammer`,
  `Polynomial.laguerreInvTransform_geom_ascPochhammer`.

## References

* Gabriel López Garza, *Applications of Laguerre transform to solve Schr\"{o}dinger-type
  equations and Differential Equations of order four*, arXiv:2308.02428 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory
open scoped Nat

namespace Polynomial

/-! ### Section 1: Algebraic Shift, Summation, and Basis Identities -/

section AlgebraicShifts

variable (K : Type*) [Field K] [CharZero K]

/-- Ladder multiplication identity:
`X * L_n^{(ν + 1)} = (n + ν + 1) L_n^{(ν)} - (n + 1) L_{n + 1}^{(ν)}`. -/
theorem X_mul_genLaguerre_succ_param (ν : K) (n : ℕ) :
    X * genLaguerre K (ν + 1) n =
      C ((n : K) + ν + 1) * genLaguerre K ν n -
        C ((n : K) + 1) * genLaguerre K ν (n + 1) := by
  have h1 := X_mul_derivative_genLaguerre_succ K ν n
  rw [derivative_genLaguerre_succ] at h1
  linear_combination -h1

/-- Pascal parameter-sum identity:
`L_n^{(ν)} = ∑ k ∈ range (n + 1), L_k^{(ν - 1)}`. -/
theorem genLaguerre_eq_sum_sub_one (ν : K) (n : ℕ) :
    genLaguerre K ν n = ∑ k ∈ range (n + 1), genLaguerre K (ν - 1) k := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ← ih]
    have h := genLaguerre_succ_eq_sub K (ν - 1) m
    rw [sub_add_cancel] at h
    linear_combination -h

/-- Derivative-sum identity: `(L_n^{(ν)})' = - ∑ k ∈ range n, L_k^{(ν)}`. -/
theorem derivative_genLaguerre_eq_neg_sum (ν : K) (n : ℕ) :
    (genLaguerre K ν n).derivative = -∑ k ∈ range n, genLaguerre K ν k := by
  cases n with
  | zero => simp
  | succ m => rw [derivative_genLaguerre_succ, genLaguerre_eq_sum_sub_one K (ν + 1) m]; simp

/-- Difference between derivative and polynomial:
`(L_n^{(ν)})' - L_n^{(ν)} = - ∑ k ∈ range (n + 1), L_k^{(ν)}`. -/
theorem derivative_sub_genLaguerre (ν : K) (n : ℕ) :
    (genLaguerre K ν n).derivative - genLaguerre K ν n =
      -∑ k ∈ range (n + 1), genLaguerre K ν k := by
  rw [derivative_genLaguerre_eq_neg_sum, sum_range_succ]
  ring

/-- Three-term `X`-multiplication identity for all `n : ℕ`:
`X * L_n^{(ν)} = (2n + ν + 1) L_n^{(ν)} - (n + 1) L_{n + 1}^{(ν)} - (n + ν) L_{n - 1}^{(ν)}`
(with the `n = 0` last term equal to `0`). -/
theorem X_mul_genLaguerre (ν : K) (n : ℕ) :
    X * genLaguerre K ν n =
      C (2 * (n : K) + ν + 1) * genLaguerre K ν n -
        C ((n : K) + 1) * genLaguerre K ν (n + 1) -
        if n = 0 then 0 else C ((n : K) + ν) * genLaguerre K ν (n - 1) := by
  cases n with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_add, ↓reduceIte, sub_zero, genLaguerre_zero, mul_one,
      genLaguerre_one, one_mul, map_add, map_one]
    ring
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have h := genLaguerre_mul_add_two K ν m
    rw [show C (2 * ((m + 1 : ℕ) : K) + ν + 1) = C (2 * (m : K) + ν + 3) by
        congr 1; push_cast; ring,
      show C (((m + 1 : ℕ) : K) + 1) = C ((m : K) + 2) by congr 1; push_cast; ring,
      show C (((m + 1 : ℕ) : K) + ν) = C ((m : K) + ν + 1) by congr 1; push_cast; ring,
      show (m + 1) + 1 = m + 2 from rfl]
    linear_combination h

/-- Evaluation at `0` for order `0` Laguerre polynomials: `L_n^{(0)}(0) = 1`. -/
theorem eval_zero_genLaguerre_zero (n : ℕ) :
    (genLaguerre K 0 n).eval 0 = 1 := by
  rw [eval_zero_genLaguerre, zero_add, Ring.choose_natCast, Nat.choose_self, Nat.cast_one]

/-- Derivative at `0` for order `0` Laguerre polynomials: `(L_n^{(0)})'(0) = -n`. -/
@[simp]
theorem eval_zero_derivative_genLaguerre_zero (n : ℕ) :
    (genLaguerre K 0 n).derivative.eval 0 = -(n : K) := by
  rw [derivative_genLaguerre_eq_neg_sum, eval_neg, eval_finsetSum]
  simp_rw [eval_zero_genLaguerre_zero]
  simp

/-- Every polynomial `P : K[X]` is a finite `K`-linear combination of generalized Laguerre
polynomials `genLaguerre K ν k` (`k ≤ P.natDegree`). -/
theorem poly_eq_sum_genLaguerre (ν : K) (P : K[X]) :
    ∃ c : ℕ → K, P = ∑ k ∈ range (P.natDegree + 1), C (c k) * genLaguerre K ν k := by
  classical
  suffices h : ∀ d : ℕ, ∀ Q : K[X], Q.natDegree ≤ d →
      ∃ c : ℕ → K, Q = ∑ k ∈ range (d + 1), C (c k) * genLaguerre K ν k from
    h P.natDegree P le_rfl
  intro d
  induction d with
  | zero =>
    intro Q hQ
    refine ⟨fun k ↦ if k = 0 then Q.coeff 0 else 0, ?_⟩
    simpa [genLaguerre_zero] using eq_C_of_natDegree_le_zero hQ
  | succ m ih =>
    intro Q hQ
    let a : K := Q.coeff (m + 1) / (genLaguerre K ν (m + 1)).leadingCoeff
    let R : K[X] := Q - C a * genLaguerre K ν (m + 1)
    have hLne : (genLaguerre K ν (m + 1)).leadingCoeff ≠ 0 :=
      leadingCoeff_ne_zero.mpr (genLaguerre_ne_zero K ν (m + 1))
    have hRdeg : R.natDegree ≤ m := by
      have hle : R.natDegree ≤ m + 1 := natDegree_sub_le_iff_left
        ((natDegree_C_mul_le _ _).trans (by rw [natDegree_genLaguerre])) |>.mpr hQ
      refine Nat.le_of_lt_succ (lt_of_le_of_ne hle fun hRm ↦ ?_)
      have hL : (genLaguerre K ν (m + 1)).coeff (m + 1) =
          (genLaguerre K ν (m + 1)).leadingCoeff := by
        rw [leadingCoeff, natDegree_genLaguerre]
      have hRc : R.coeff (m + 1) = 0 := by
        rw [coeff_sub, coeff_C_mul, hL]
        dsimp only [a]
        rw [div_mul_cancel₀ _ hLne, sub_self]
      have hRne : R ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hRm; omega
      exact leadingCoeff_ne_zero.mpr hRne (by rw [leadingCoeff, hRm]; exact hRc)
    obtain ⟨cR, hcR⟩ := ih R hRdeg
    refine ⟨fun k ↦ if k = m + 1 then a else cR k, ?_⟩
    rw [sum_range_succ]
    simp only [↓reduceIte]
    have hsum :
        ∑ k ∈ range (m + 1), C (if k = m + 1 then a else cR k) * genLaguerre K ν k = R := by
      rw [hcR]
      exact sum_congr rfl fun k hk ↦ by simp [(mem_range.mp hk).ne]
    rw [hsum]
    dsimp only [R]
    ring

end AlgebraicShifts

end Polynomial

namespace PowerSeries

section OperationalShift

/-- The formal Cauchy-product summation series `σ = ∑_{k ≥ 0} X ^ k = (1 - X)⁻¹` in
`PowerSeries R`. -/
noncomputable def sigmaSeries (R : Type*) [Semiring R] : PowerSeries R :=
  PowerSeries.mk fun _ ↦ 1

/-- Definitional coefficient formula for `PowerSeries.sigmaSeries`. -/
@[simp, grind =]
theorem coeff_sigmaSeries (R : Type*) [Semiring R] (n : ℕ) :
    PowerSeries.coeff n (sigmaSeries R) = 1 :=
  PowerSeries.coeff_mk n _

/-- Inverse relation `(1 - X) * sigmaSeries R = 1` in `PowerSeries R`. -/
theorem one_sub_X_mul_sigmaSeries (R : Type*) [Ring R] :
    (1 - PowerSeries.X) * sigmaSeries R = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub]
  cases n with
  | zero => simp [PowerSeries.coeff_zero_X_mul]
  | succ m => simp [PowerSeries.coeff_succ_X_mul]

/-- Multiplication by `sigmaSeries R` yields partial sums of coefficients:
`coeff n (sigmaSeries R * c) = ∑ k ∈ range (n + 1), coeff k c`. -/
theorem coeff_sigmaSeries_mul {R : Type*} [Semiring R] (c : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (sigmaSeries R * c) = ∑ k ∈ range (n + 1), PowerSeries.coeff k c := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← sum_range_reflect (fun k ↦ PowerSeries.coeff k (sigmaSeries R) *
      PowerSeries.coeff (n - k) c) (n + 1)]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [show n + 1 - 1 - k = n - k by omega, coeff_sigmaSeries, one_mul, Nat.sub_sub_self hkn]

/-- Multiplication by `(sigmaSeries R) ^ 2` yields linearly weighted Cauchy convolutions:
`coeff n (sigmaSeries R ^ 2 * c) = ∑ k ∈ range (n + 1), ((k : R) + 1) * coeff (n - k) c`. -/
theorem coeff_sigmaSeries_sq_mul {R : Type*} [Semiring R] (c : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (sigmaSeries R ^ 2 * c) =
      ∑ k ∈ range (n + 1), ((k : R) + 1) * PowerSeries.coeff (n - k) c := by
  rw [pow_two, mul_assoc, coeff_sigmaSeries_mul, sum_congr rfl fun m _ ↦ coeff_sigmaSeries_mul c m]
  let F : ℕ → ℕ → R := fun j _ ↦ PowerSeries.coeff j c
  have hswap :
      ∑ m ∈ range (n + 1), ∑ j ∈ range (m + 1), PowerSeries.coeff j c =
        ∑ j ∈ range (n + 1), ∑ _m ∈ Ico j (n + 1), PowerSeries.coeff j c := by
    simpa only [range_eq_Ico, F] using (sum_Ico_Ico_comm 0 (n + 1) F).symm
  rw [hswap, ← sum_range_reflect
    (fun k ↦ ((k : R) + 1) * PowerSeries.coeff (n - k) c) (n + 1)]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [sum_const, Nat.card_Ico, show n + 1 - j = (n - j) + 1 by omega, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, show n + 1 - 1 - j = n - j by omega, Nat.sub_sub_self hjn]

end OperationalShift

end PowerSeries

namespace Polynomial

/-! ### Section 2: Laguerre Weight, Transform, and Inverse Transform -/

private lemma rpow_sub_one_mul_self {x : ℝ} (hx : 0 < x) (ν : ℝ) :
    x ^ (ν - 1) * x = x ^ ν := by
  calc x ^ (ν - 1) * x = x ^ (ν - 1) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = x ^ (ν - 1 + 1) := (Real.rpow_add hx (ν - 1) 1).symm
    _ = x ^ ν := by rw [sub_add_cancel]

private lemma rpow_add_one_eq_mul {x : ℝ} (hx : 0 < x) (ν : ℝ) :
    x ^ (ν + 1) = x * x ^ ν := by
  rw [Real.rpow_add hx, Real.rpow_one, mul_comm]

section Definitions

/-- The generalized Laguerre weight `x ^ ν * Real.exp (-x)` on `ℝ`. -/
noncomputable def laguerreWeight (ν x : ℝ) : ℝ :=
  x ^ ν * Real.exp (-x)

/-- Definitional expansion of `Polynomial.laguerreWeight`. -/
theorem laguerreWeight_def (ν x : ℝ) : laguerreWeight ν x = x ^ ν * Real.exp (-x) := rfl

/-- Positivity of `laguerreWeight ν x` for `0 < x`. -/
theorem laguerreWeight_pos (ν : ℝ) {x : ℝ} (hx : 0 < x) : 0 < laguerreWeight ν x :=
  mul_pos (Real.rpow_pos_of_pos hx ν) (Real.exp_pos (-x))

/-- Nonnegativity of `laguerreWeight ν x` for `0 ≤ x`. -/
theorem laguerreWeight_nonneg (ν : ℝ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ laguerreWeight ν x :=
  mul_nonneg (Real.rpow_nonneg hx ν) (Real.exp_pos (-x)).le

/-- Derivative of `laguerreWeight ν` at any `0 < x`:
`d/dx (x ^ ν * exp (-x)) = (ν / x - 1) * laguerreWeight ν x`. -/
theorem hasDerivAt_laguerreWeight (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (laguerreWeight ν) ((ν / x - 1) * laguerreWeight ν x) x := by
  have hr : HasDerivAt (fun t : ℝ ↦ t ^ ν) (ν * x ^ (ν - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_neg x).exp
  refine (hr.mul he).congr_deriv ?_
  have hxpow : x ^ (ν - 1) = x ^ ν / x := by
    rw [eq_div_iff hx.ne', rpow_sub_one_mul_self hx ν]
  rw [laguerreWeight_def, hxpow]
  field_simp [hx.ne']
  ring

/-- The weight-divided generalized Laguerre Sturm–Liouville differential operator
`ℒ^ν[f](x) = x f''(x) + (ν + 1 - x) f'(x)`. -/
noncomputable def laguerreSturmLiouvilleOp {𝕜 : Type*} [RCLike 𝕜]
    (ν : ℝ) (f : ℝ → 𝕜) (x : ℝ) : 𝕜 :=
  x • deriv (deriv f) x + (ν + 1 - x) • deriv f x

/-- Definitional expansion of `Polynomial.laguerreSturmLiouvilleOp`. -/
theorem laguerreSturmLiouvilleOp_def {𝕜 : Type*} [RCLike 𝕜] (ν : ℝ) (f : ℝ → 𝕜) (x : ℝ) :
    laguerreSturmLiouvilleOp ν f x = x • deriv (deriv f) x + (ν + 1 - x) • deriv f x := rfl

/-- Generalized Laguerre polynomials are eigenfunctions of `laguerreSturmLiouvilleOp ν` with
eigenvalue `-n`. -/
theorem laguerreSturmLiouvilleOp_genLaguerre (ν : ℝ) (n : ℕ) (x : ℝ) :
    laguerreSturmLiouvilleOp ν (fun t : ℝ ↦ (genLaguerre ℝ ν n).eval t) x =
      -(n : ℝ) * (genLaguerre ℝ ν n).eval x := by
  have h1 : deriv (fun t : ℝ ↦ (genLaguerre ℝ ν n).eval t) =
      fun t : ℝ ↦ (genLaguerre ℝ ν n).derivative.eval t :=
    _root_.funext fun t ↦ (genLaguerre ℝ ν n).hasDerivAt t |>.deriv
  have h2 : deriv (deriv (fun t : ℝ ↦ (genLaguerre ℝ ν n).eval t)) x =
      (genLaguerre ℝ ν n).derivative.derivative.eval x := by
    rw [h1]
    exact (genLaguerre ℝ ν n).derivative.hasDerivAt x |>.deriv
  rw [laguerreSturmLiouvilleOp_def, h2, h1, smul_eq_mul, smul_eq_mul]
  dsimp only
  have hode := congrArg (eval x) (genLaguerre_ode ℝ ν n)
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_zero] at hode
  linear_combination hode

/-- Divergence-form derivative identity for the Laguerre Sturm–Liouville operator at `0 < x`
when `deriv f` is differentiable at `x`:
`d/dx (laguerreWeight (ν + 1) x • deriv f x) =
laguerreWeight ν x • laguerreSturmLiouvilleOp ν f x`. -/
theorem laguerreWeight_mul_laguerreSturmLiouvilleOp_eq_deriv {𝕜 : Type*} [RCLike 𝕜]
    (ν : ℝ) {f : ℝ → 𝕜} {x : ℝ} (hx : 0 < x)
    (hf' : HasDerivAt (deriv f) (deriv (deriv f) x) x) :
    HasDerivAt (fun t : ℝ ↦ laguerreWeight (ν + 1) t • deriv f t)
      (laguerreWeight ν x • laguerreSturmLiouvilleOp ν f x) x := by
  have hw : HasDerivAt (laguerreWeight (ν + 1)) ((ν + 1 - x) * laguerreWeight ν x) x := by
    refine (hasDerivAt_laguerreWeight (ν + 1) hx).congr_deriv ?_
    rw [laguerreWeight_def, laguerreWeight_def, rpow_add_one_eq_mul hx ν]
    field_simp [hx.ne']
  refine (hw.smul hf').congr_deriv ?_
  rw [laguerreSturmLiouvilleOp_def, smul_add, laguerreWeight_def, laguerreWeight_def,
    rpow_add_one_eq_mul hx ν]
  simp only [smul_smul]
  congr 1 <;> congr 1 <;> ring

/-- Predicate asserting that `f : ℝ → 𝕜` admits a finite Laguerre transform of order `ν`, i.e.
`x ↦ (laguerreWeight ν x * (genLaguerre ℝ ν n).eval x) • f x` is integrable on `(0, ∞)` for every
`n : ℕ`. -/
def HasLaguerreTransform {𝕜 : Type*} [NormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜]
    (ν : ℝ) (f : ℝ → 𝕜) : Prop :=
  ∀ n : ℕ, IntegrableOn (fun x : ℝ ↦ (laguerreWeight ν x * (genLaguerre ℝ ν n).eval x) • f x)
    (Set.Ioi 0)

/-- Characterization of `Polynomial.HasLaguerreTransform`. -/
@[simp, grind =]
theorem hasLaguerreTransform_iff {𝕜 : Type*} [NormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜]
    (ν : ℝ) (f : ℝ → 𝕜) :
    HasLaguerreTransform ν f ↔
      ∀ n : ℕ, IntegrableOn
        (fun x : ℝ ↦ (laguerreWeight ν x * (genLaguerre ℝ ν n).eval x) • f x) (Set.Ioi 0) :=
  Iff.rfl

/-- The `n`-th Laguerre transform coefficient of `f : ℝ → 𝕜` of order `ν`:
`c_n^ν = ∫ x in (0, ∞), x ^ ν * exp (-x) * L_n^{(ν)}(x) • f x`. -/
noncomputable def laguerreTransformCoeff {𝕜 : Type*} [NormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜]
    (ν : ℝ) (f : ℝ → 𝕜) (n : ℕ) : 𝕜 :=
  ∫ x in Set.Ioi (0 : ℝ), (laguerreWeight ν x * (genLaguerre ℝ ν n).eval x) • f x

/-- Definitional expansion of `Polynomial.laguerreTransformCoeff`. -/
theorem laguerreTransformCoeff_def {𝕜 : Type*} [NormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜]
    (ν : ℝ) (f : ℝ → 𝕜) (n : ℕ) :
    laguerreTransformCoeff ν f n =
      ∫ x in Set.Ioi (0 : ℝ), (laguerreWeight ν x * (genLaguerre ℝ ν n).eval x) • f x := rfl

/-- The finite Laguerre transform of `f : ℝ → 𝕜` of order `ν` packaged as a formal power series
`∑_{n ≥ 0} c_n^ν s^n ∈ PowerSeries 𝕜`. -/
noncomputable def laguerreTransform {𝕜 : Type*} [RCLike 𝕜] (ν : ℝ) (f : ℝ → 𝕜) :
    PowerSeries 𝕜 :=
  PowerSeries.mk (laguerreTransformCoeff ν f)

/-- Definitional expansion of `Polynomial.laguerreTransform`. -/
theorem laguerreTransform_def {𝕜 : Type*} [RCLike 𝕜] (ν : ℝ) (f : ℝ → 𝕜) :
    laguerreTransform ν f = PowerSeries.mk (laguerreTransformCoeff ν f) := rfl

/-- The `n`-th coefficient of `laguerreTransform ν f` is `laguerreTransformCoeff ν f n`. -/
@[simp, grind =]
theorem coeff_laguerreTransform {𝕜 : Type*} [RCLike 𝕜] (ν : ℝ) (f : ℝ → 𝕜) (n : ℕ) :
    PowerSeries.coeff n (laguerreTransform ν f) = laguerreTransformCoeff ν f n :=
  PowerSeries.coeff_mk n _

/-- The normalized inverse Laguerre transform series of a coefficient sequence `c : ℕ → 𝕜`:
`∑' n : ℕ, (n ! / Γ(ν + n + 1)) • c n * L_n^{(ν)}(x)`. -/
noncomputable def laguerreInvTransform {𝕜 : Type*} [RCLike 𝕜] (ν : ℝ) (c : ℕ → 𝕜)
    (x : ℝ) : 𝕜 :=
  ∑' n : ℕ, ((n ! : ℝ) / Real.Gamma (ν + n + 1)) •
    (c n * (RCLike.ofReal ((genLaguerre ℝ ν n).eval x) : 𝕜))

/-- Definitional expansion of `Polynomial.laguerreInvTransform`. -/
theorem laguerreInvTransform_def {𝕜 : Type*} [RCLike 𝕜] (ν : ℝ) (c : ℕ → 𝕜) (x : ℝ) :
    laguerreInvTransform ν c x =
      ∑' n : ℕ, ((n ! : ℝ) / Real.Gamma (ν + n + 1)) •
        (c n * (RCLike.ofReal ((genLaguerre ℝ ν n).eval x) : 𝕜)) :=
  rfl

end Definitions

/-! ### Section 3: Integrability Closure, Linearity, and Orthogonality/Inversion -/

section BasicProperties

section Normed

variable {𝕜 : Type*} [NormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜]

/-- If `f` has a Laguerre transform of order `ν`, then `(laguerreWeight ν x * P.eval x) • f x`
is integrable on `(0, ∞)` for every real polynomial `P : ℝ[X]`. -/
theorem HasLaguerreTransform.integrableOn_poly_mul {ν : ℝ} {f : ℝ → 𝕜}
    (hf : HasLaguerreTransform ν f) (P : ℝ[X]) :
    IntegrableOn (fun x : ℝ ↦ (laguerreWeight ν x * P.eval x) • f x) (Set.Ioi 0) := by
  obtain ⟨c, hc⟩ := poly_eq_sum_genLaguerre ℝ ν P
  have hsum : IntegrableOn (fun x : ℝ ↦ ∑ k ∈ range (P.natDegree + 1),
      c k • ((laguerreWeight ν x * (genLaguerre ℝ ν k).eval x) • f x)) (Set.Ioi 0) :=
    integrable_finsetSum _ fun k _ ↦ (hf k).smul (c k)
  refine hsum.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  conv_rhs => rw [hc]
  rw [eval_finsetSum, mul_sum, Finset.sum_smul]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [eval_mul, eval_C, smul_smul]
  congr 1; ring

/-- Every real-valued polynomial has a Laguerre transform of order `ν` whenever `-1 < ν`. -/
theorem hasLaguerreTransform_poly {ν : ℝ} (hν : -1 < ν) (P : ℝ[X]) :
    HasLaguerreTransform ν (fun x : ℝ ↦ P.eval x) := fun n ↦
  (integrableOn_poly_mul_laguerreWeight hν (genLaguerre ℝ ν n * P)).congr_fun
    (fun x _ ↦ by simp only [smul_eq_mul, laguerreWeight_def, eval_mul]; ring) measurableSet_Ioi

/-- `HasLaguerreTransform` is closed under addition. -/
theorem HasLaguerreTransform.add {ν : ℝ} {f g : ℝ → 𝕜}
    (hf : HasLaguerreTransform ν f) (hg : HasLaguerreTransform ν g) :
    HasLaguerreTransform ν (fun x ↦ f x + g x) := fun n ↦
  ((hf n).add (hg n)).congr_fun (fun _ _ ↦ (smul_add _ _ _).symm) measurableSet_Ioi

/-- `HasLaguerreTransform` is closed under scalar multiplication. -/
theorem HasLaguerreTransform.smul {ν : ℝ} {f : ℝ → 𝕜} (c : ℝ)
    (hf : HasLaguerreTransform ν f) :
    HasLaguerreTransform ν (fun x ↦ c • f x) := fun n ↦
  IntegrableOn.congr_fun ((hf n).smul c) (fun _ _ ↦ smul_comm _ _ _) measurableSet_Ioi

/-- `HasLaguerreTransform ν f` implies `HasLaguerreTransform (ν + 1) f`. -/
theorem HasLaguerreTransform.add_one {ν : ℝ} {f : ℝ → 𝕜} (hf : HasLaguerreTransform ν f) :
    HasLaguerreTransform (ν + 1) f := fun n ↦
  (hf.integrableOn_poly_mul (X * genLaguerre ℝ (ν + 1) n)).congr_fun
    (fun x (hx : 0 < x) ↦ by
      simp only [laguerreWeight_def, eval_mul, eval_X, Real.rpow_add hx, Real.rpow_one]
      congr 1; ring) measurableSet_Ioi

/-- `HasLaguerreTransform (ν - 1) f` implies `HasLaguerreTransform ν (fun x ↦ x⁻¹ • f x)`. -/
theorem HasLaguerreTransform.inv_smul {ν : ℝ} {f : ℝ → 𝕜}
    (hf : HasLaguerreTransform (ν - 1) f) :
    HasLaguerreTransform ν (fun x ↦ x⁻¹ • f x) := fun n ↦
  (hf.integrableOn_poly_mul (genLaguerre ℝ ν n)).congr_fun (fun x (hx : 0 < x) ↦ by
    dsimp only
    rw [smul_smul, laguerreWeight_def, laguerreWeight_def, ← rpow_sub_one_mul_self hx ν]
    congr 1; field_simp [hx.ne']) measurableSet_Ioi

/-- `HasLaguerreTransform (ν + 1) f` implies `HasLaguerreTransform ν (fun x ↦ x • f x)`. -/
theorem HasLaguerreTransform.id_smul {ν : ℝ} {f : ℝ → 𝕜}
    (hf : HasLaguerreTransform (ν + 1) f) :
    HasLaguerreTransform ν (fun x ↦ x • f x) := fun n ↦
  (hf.integrableOn_poly_mul (genLaguerre ℝ ν n)).congr_fun (fun x (hx : 0 < x) ↦ by
    dsimp only
    rw [smul_smul, laguerreWeight_def, laguerreWeight_def, Real.rpow_add hx, Real.rpow_one]
    congr 1; ring) measurableSet_Ioi

/-- Linearity of `laguerreTransformCoeff` under addition. -/
theorem laguerreTransformCoeff_add {ν : ℝ} {f g : ℝ → 𝕜}
    (hf : HasLaguerreTransform ν f) (hg : HasLaguerreTransform ν g) (n : ℕ) :
    laguerreTransformCoeff ν (fun x ↦ f x + g x) n =
      laguerreTransformCoeff ν f n + laguerreTransformCoeff ν g n := by
  simp only [laguerreTransformCoeff_def, smul_add]
  exact integral_add (hf n) (hg n)

/-- Linearity of `laguerreTransformCoeff` under real scalar multiplication. -/
theorem laguerreTransformCoeff_smul {ν : ℝ} (c : ℝ) (f : ℝ → 𝕜) (n : ℕ) :
    laguerreTransformCoeff ν (fun x ↦ c • f x) n = c • laguerreTransformCoeff ν f n := by
  simp only [laguerreTransformCoeff_def, smul_comm _ c]
  exact integral_smul c _

/-- Linearity of `laguerreTransformCoeff` under subtraction. -/
theorem laguerreTransformCoeff_sub {ν : ℝ} {f g : ℝ → 𝕜}
    (hf : HasLaguerreTransform ν f) (hg : HasLaguerreTransform ν g) (n : ℕ) :
    laguerreTransformCoeff ν (fun x ↦ f x - g x) n =
      laguerreTransformCoeff ν f n - laguerreTransformCoeff ν g n := by
  simp only [laguerreTransformCoeff_def, smul_sub]
  exact integral_sub (hf n) (hg n)

end Normed

section RCLikeNormed

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Generalized Laguerre polynomials embedded into `𝕜` admit a Laguerre transform of order `ν`
whenever `-1 < ν`. -/
theorem hasLaguerreTransform_genLaguerre {ν : ℝ} (hν : -1 < ν) (k : ℕ) :
    HasLaguerreTransform ν (fun x : ℝ ↦ (RCLike.ofReal ((genLaguerre ℝ ν k).eval x) : 𝕜)) :=
  fun m ↦ ((hasLaguerreTransform_poly hν (genLaguerre ℝ ν k) m).ofReal (𝕜 := 𝕜)).congr_fun
    (fun t _ ↦ by simp [Algebra.smul_def]) measurableSet_Ioi

/-- `HasLaguerreTransform` is closed under `𝕜`-scalar multiplication. -/
theorem HasLaguerreTransform.const_mul {ν : ℝ} (c : 𝕜) {f : ℝ → 𝕜}
    (hf : HasLaguerreTransform ν f) :
    HasLaguerreTransform ν (fun x ↦ c * f x) := fun n ↦
  IntegrableOn.congr_fun ((hf n).const_mul c)
    (fun x _ ↦ by simp only [Algebra.smul_def]; ring) measurableSet_Ioi

/-- `laguerreTransformCoeff` commutes with `𝕜`-scalar multiplication. -/
theorem laguerreTransformCoeff_const_mul {ν : ℝ} (c : 𝕜) (f : ℝ → 𝕜) (n : ℕ) :
    laguerreTransformCoeff ν (fun x ↦ c * f x) n = c * laguerreTransformCoeff ν f n := by
  simp only [laguerreTransformCoeff_def, Algebra.smul_def]
  rw [← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring

/-- `laguerreTransform` commutes with addition. -/
theorem laguerreTransform_add {ν : ℝ} {f g : ℝ → 𝕜}
    (hf : HasLaguerreTransform ν f) (hg : HasLaguerreTransform ν g) :
    laguerreTransform ν (fun x ↦ f x + g x) = laguerreTransform ν f + laguerreTransform ν g := by
  ext n
  rw [map_add, coeff_laguerreTransform, coeff_laguerreTransform, coeff_laguerreTransform,
    laguerreTransformCoeff_add hf hg n]

/-- `laguerreTransform` commutes with `𝕜`-scalar multiplication. -/
theorem laguerreTransform_const_mul {ν : ℝ} (c : 𝕜) (f : ℝ → 𝕜) :
    laguerreTransform ν (fun x ↦ c * f x) = PowerSeries.C c * laguerreTransform ν f := by
  ext n
  rw [PowerSeries.coeff_C_mul, coeff_laguerreTransform, coeff_laguerreTransform,
    laguerreTransformCoeff_const_mul]

/-- Laguerre transform coefficients of a generalized Laguerre polynomial `L_k^{(ν)}`:
`c_n^ν(L_k^{(ν)}) = if k = n then Γ(ν + n + 1) / n! else 0` whenever `-1 < ν`. -/
theorem laguerreTransformCoeff_genLaguerre {ν : ℝ} (hν : -1 < ν) (k n : ℕ) :
    laguerreTransformCoeff ν (fun x : ℝ ↦ (RCLike.ofReal ((genLaguerre ℝ ν k).eval x) : 𝕜)) n =
      if k = n then (RCLike.ofReal (Real.Gamma (ν + n + 1) / (n ! : ℝ)) : 𝕜) else 0 := by
  have heq : laguerreTransformCoeff ν
        (fun x : ℝ ↦ (RCLike.ofReal ((genLaguerre ℝ ν k).eval x) : 𝕜)) n =
      (RCLike.ofReal (∫ x in Set.Ioi (0 : ℝ),
        (genLaguerre ℝ ν k).eval x * (genLaguerre ℝ ν n).eval x *
          (x ^ ν * Real.exp (-x))) : 𝕜) := by
    rw [laguerreTransformCoeff_def, ← integral_ofReal]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
      simp only [Algebra.smul_def, laguerreWeight_def, map_mul]; ring
  rw [heq, integral_genLaguerre_mul hν k n]; split_ifs <;> simp

/-- Any finite `𝕜`-linear combination of generalized Laguerre polynomials admits a Laguerre
transform of order `ν` whenever `-1 < ν`. -/
theorem hasLaguerreTransform_sum_genLaguerre {ν : ℝ} (hν : -1 < ν) (N : ℕ) (a : ℕ → 𝕜) :
    HasLaguerreTransform ν
      (fun t : ℝ ↦ ∑ k ∈ range N, a k * (RCLike.ofReal ((genLaguerre ℝ ν k).eval t) : 𝕜)) := by
  intro n
  have hterm : ∀ k ∈ range N, IntegrableOn (fun t : ℝ ↦
      (laguerreWeight ν t * (genLaguerre ℝ ν n).eval t) •
        (a k * (RCLike.ofReal ((genLaguerre ℝ ν k).eval t) : 𝕜))) (Set.Ioi 0) := fun k _ ↦
    ((hasLaguerreTransform_genLaguerre hν k).const_mul (a k)) n
  exact IntegrableOn.congr_fun (integrable_finsetSum _ hterm)
    (fun t _ ↦ by simp [smul_sum]) measurableSet_Ioi

/-- Laguerre transform coefficients of a finite `𝕜`-linear combination of generalized Laguerre
polynomials whenever `-1 < ν`. -/
theorem laguerreTransformCoeff_sum_genLaguerre {ν : ℝ} (hν : -1 < ν) (N : ℕ) (a : ℕ → 𝕜)
    (n : ℕ) :
    laguerreTransformCoeff ν
        (fun t : ℝ ↦ ∑ k ∈ range N, a k * (RCLike.ofReal ((genLaguerre ℝ ν k).eval t) : 𝕜)) n =
      if n < N then (RCLike.ofReal (Real.Gamma (ν + n + 1) / (n ! : ℝ)) : 𝕜) * a n else 0 := by
  have hfint : ∀ k ∈ range N, IntegrableOn (fun t : ℝ ↦
      (laguerreWeight ν t * (genLaguerre ℝ ν n).eval t) •
        (a k * (RCLike.ofReal ((genLaguerre ℝ ν k).eval t) : 𝕜))) (Set.Ioi 0) := fun k _ ↦
    ((hasLaguerreTransform_genLaguerre hν k).const_mul (a k)) n
  have hcoeff : laguerreTransformCoeff ν
        (fun t ↦ ∑ k ∈ range N, a k * (RCLike.ofReal ((genLaguerre ℝ ν k).eval t) : 𝕜)) n =
      ∑ k ∈ range N, a k * laguerreTransformCoeff ν
          (fun t : ℝ ↦ (RCLike.ofReal ((genLaguerre ℝ ν k).eval t) : 𝕜)) n := by
    rw [laguerreTransformCoeff_def, show ∫ t in Set.Ioi (0 : ℝ),
        (laguerreWeight ν t * (genLaguerre ℝ ν n).eval t) •
          ∑ k ∈ range N, a k * (RCLike.ofReal ((genLaguerre ℝ ν k).eval t) : 𝕜) =
        ∫ t in Set.Ioi (0 : ℝ), ∑ k ∈ range N,
          (laguerreWeight ν t * (genLaguerre ℝ ν n).eval t) •
            (a k * (RCLike.ofReal ((genLaguerre ℝ ν k).eval t) : 𝕜)) from
        setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp [smul_sum],
      integral_finsetSum _ hfint]
    exact sum_congr rfl fun k _ ↦ by
      rw [← laguerreTransformCoeff_const_mul (a k) _ n, laguerreTransformCoeff_def]
  rw [hcoeff]
  by_cases hn : n < N
  · rw [ite_eq_left hn, sum_eq_single n]
    · rw [laguerreTransformCoeff_genLaguerre hν n n, ite_eq_left rfl, mul_comm]
    · intro k _ hkn; rw [laguerreTransformCoeff_genLaguerre hν k n, ite_eq_right hkn, mul_zero]
    · intro hnot; exact absurd (mem_range.mpr hn) hnot
  · rw [ite_eq_right hn]
    refine sum_eq_zero fun k hk ↦ ?_
    have hkn : k ≠ n := fun (h : k = n) ↦ hn (h ▸ mem_range.mp hk)
    rw [laguerreTransformCoeff_genLaguerre hν k n, ite_eq_right hkn, mul_zero]

/-- Exact inversion of `laguerreInvTransform` on any finite linear combination of generalized
Laguerre polynomials whenever `-1 < ν`. -/
theorem laguerreInvTransform_sum_genLaguerre {ν : ℝ} (hν : -1 < ν) (N : ℕ) (a : ℕ → 𝕜)
    (x : ℝ) :
    laguerreInvTransform ν
        (laguerreTransformCoeff ν
          (fun t : ℝ ↦ ∑ k ∈ range N, a k * (RCLike.ofReal ((genLaguerre ℝ ν k).eval t) : 𝕜)))
        x =
      ∑ k ∈ range N, a k * (RCLike.ofReal ((genLaguerre ℝ ν k).eval x) : 𝕜) := by
  rw [laguerreInvTransform_def, tsum_eq_sum (s := range N)]
  · refine sum_congr rfl fun n hn ↦ ?_
    rw [laguerreTransformCoeff_sum_genLaguerre hν N a n, ite_eq_left (mem_range.mp hn),
      Algebra.smul_def, RCLike.algebraMap_eq_ofReal, RCLike.ofReal_div, RCLike.ofReal_div,
      RCLike.ofReal_natCast]
    have hΓ : (RCLike.ofReal (Real.Gamma (ν + n + 1)) : 𝕜) ≠ 0 := by
      exact_mod_cast (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
    have hnf : (n ! : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    field_simp [hΓ, hnf]
  · intro n hn
    have hnot : ¬ n < N := by simpa [mem_range] using hn
    rw [laguerreTransformCoeff_sum_genLaguerre hν N a n, ite_eq_right hnot]; simp

end RCLikeNormed

end BasicProperties

/-! ### Section 4: Complex/Real Exponential Transforms and Generating Function -/

section ExponentialAndGenerating

private lemma eval_orthonormalLaguerrePoly_one_rate (ν : ℝ) (n : ℕ) (x : ℝ) :
    (orthonormalLaguerrePoly (ν + 1) 1 n).eval x =
      ((-1 : ℝ) ^ n / Real.sqrt (Ring.choose (ν + n) n)) * (genLaguerre ℝ ν n).eval x := by
  rw [orthonormalLaguerrePoly_def, eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X,
    one_mul, add_sub_cancel_right, show (n : ℝ) + (ν + 1) - 1 = ν + n by ring]

/-- Complex exponential functions `x ↦ Complex.exp (s * x)` admit a finite Laguerre transform
of order `ν` whenever `-1 < ν` and `s.re < 1`. -/
theorem hasLaguerreTransform_cexp_mul {ν : ℝ} (hν : -1 < ν) {s : ℂ} (hs : s.re < 1) :
    HasLaguerreTransform ν (fun x : ℝ ↦ Complex.exp (s * (x : ℂ))) := by
  intro n
  have hr : 0 < ν + 1 := by linarith
  have hch_pos : 0 < Ring.choose (ν + n) n := by
    simpa only [show (n : ℝ) + (ν + 1) - 1 = ν + n by ring] using
      ring_choose_add_sub_one_pos hr n
  set c_n : ℝ := (-1 : ℝ) ^ n / Real.sqrt (Ring.choose (ν + n) n)
  have hint := integrable_cexp_neg_mul_orthonormalLaguerrePoly hr one_pos (s := -s)
    (by simpa using hs) n
  rw [TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi hr one_pos] at hint
  refine IntegrableOn.congr_fun (hint.const_mul ((Real.Gamma (ν + 1) / c_n : ℝ) : ℂ))
    (fun x _ ↦ ?_) measurableSet_Ioi
  dsimp only [c_n]
  rw [eval_orthonormalLaguerrePoly_one_rate, Complex.real_smul, Complex.real_smul, neg_neg,
    laguerreWeight_def, add_sub_cancel_right, Real.one_rpow, one_div, one_mul]
  have hΓ_ne : (Real.Gamma (ν + 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hr).ne'
  have hrt : (Real.sqrt (Ring.choose (ν + n) n) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hch_pos).ne'
  have h1n : ((-1 : ℂ) ^ n) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  push_cast; field_simp [hΓ_ne, hrt, h1n]

/-- Closed-form Laguerre transform coefficient of `x ↦ Complex.exp (s * x)` for `-1 < ν` and
`s.re < 1`. -/
theorem laguerreTransformCoeff_cexp_mul {ν : ℝ} (hν : -1 < ν) {s : ℂ} (hs : s.re < 1)
    (n : ℕ) :
    laguerreTransformCoeff ν (fun x : ℝ ↦ Complex.exp (s * (x : ℂ))) n =
      ((Real.Gamma (ν + n + 1) / (n ! : ℝ) : ℝ) : ℂ) * (-s) ^ n *
        (1 - s) ^ (-((ν + (n : ℝ) + 1 : ℝ) : ℂ)) := by
  have hr : 0 < ν + 1 := by linarith
  have hch_pos : 0 < Ring.choose (ν + n) n := by
    simpa only [show (n : ℝ) + (ν + 1) - 1 = ν + n by ring] using
      ring_choose_add_sub_one_pos hr n
  set c_n : ℝ := (-1 : ℝ) ^ n / Real.sqrt (Ring.choose (ν + n) n)
  have hc_ne : c_n ≠ 0 :=
    div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (Real.sqrt_pos.mpr hch_pos).ne'
  have hint := integral_cexp_neg_mul_orthonormalLaguerrePoly_gammaMeasure hr one_pos (s := -s)
    (by simpa using hs) n
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hr one_pos] at hint
  have hlhs : ∫ x in Set.Ioi (0 : ℝ),
        ((1 : ℝ) ^ (ν + 1) / Real.Gamma (ν + 1) * x ^ ((ν + 1) - 1) * Real.exp (-(1 * x))) •
          (Complex.exp (-(-s) * (x : ℂ)) *
            (((orthonormalLaguerrePoly (ν + 1) 1 n).eval x : ℝ) : ℂ)) =
      ((c_n / Real.Gamma (ν + 1) : ℝ) : ℂ) *
        laguerreTransformCoeff ν (fun x : ℝ ↦ Complex.exp (s * (x : ℂ))) n := by
    rw [laguerreTransformCoeff_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [eval_orthonormalLaguerrePoly_one_rate, neg_neg, Complex.real_smul, Complex.real_smul,
      laguerreWeight_def, add_sub_cancel_right, Real.one_rpow, one_div, one_mul]
    dsimp only [c_n]; push_cast; ring
  rw [hlhs] at hint
  have hmul := congrArg (((Real.Gamma (ν + 1) / c_n : ℝ) : ℂ) * ·) hint
  have hΓ_ne : (Real.Gamma (ν + 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hr).ne'
  have hc_neC : (c_n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_ne
  rw [show ((Real.Gamma (ν + 1) / c_n : ℝ) : ℂ) * (((c_n / Real.Gamma (ν + 1) : ℝ) : ℂ) *
      laguerreTransformCoeff ν (fun x : ℝ ↦ Complex.exp (s * (x : ℂ))) n) =
      laguerreTransformCoeff ν (fun x : ℝ ↦ Complex.exp (s * (x : ℂ))) n by
      push_cast; field_simp [hΓ_ne, hc_neC]] at hmul
  rw [hmul, show (n : ℝ) + (ν + 1) - 1 = ν + n by ring]
  have hcoeff_real :
      Real.Gamma (ν + 1) / c_n * ((-1 : ℝ) ^ n * Real.sqrt (Ring.choose (ν + n) n)) =
        Real.Gamma (ν + n + 1) / (n ! : ℝ) := by
    have hrt : Real.sqrt (Ring.choose (ν + n) n) ≠ 0 := (Real.sqrt_pos.mpr hch_pos).ne'
    dsimp only [c_n]
    rw [Gamma_add_nat_add_one_div_factorial hν n]
    field_simp [hrt]
    rw [Real.sq_sqrt hch_pos.le]
  set w : ℂ := 1 - s
  have hw_re : 0 < w.re := by simp only [w, Complex.sub_re, Complex.one_re]; linarith
  have hw_ne : w ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hw_re; exact lt_irrefl 0 hw_re
  have hw_arg : w.arg ≠ Real.pi := by
    linarith [Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hw_re), Real.pi_pos]
  have hpow_w : (-s / w) ^ n * ((1 / w) ^ ((ν + 1 : ℝ) : ℂ)) =
      (-s) ^ n * w ^ (-((ν + (n : ℝ) + 1 : ℝ) : ℂ)) := by
    rw [div_pow, one_div, Complex.inv_cpow w ((ν + 1 : ℝ) : ℂ) hw_arg, ← Complex.cpow_neg,
      div_eq_mul_inv, ← Complex.cpow_natCast w n, ← Complex.cpow_neg, mul_assoc,
      ← Complex.cpow_add _ _ hw_ne]
    congr 2; push_cast; ring
  have hw_add : (1 : ℂ) + -s = w := by simp [w, sub_eq_add_neg]
  calc ((Real.Gamma (ν + 1) / c_n : ℝ) : ℂ) *
        ((-1 : ℂ) ^ n * (Real.sqrt (Ring.choose (ν + n) n) : ℂ) *
          (-s / ((1 : ℂ) + -s)) ^ n * (((1 : ℂ) / ((1 : ℂ) + -s)) ^ ((ν + 1 : ℝ) : ℂ)))
      = ((Real.Gamma (ν + 1) / c_n * ((-1 : ℝ) ^ n * Real.sqrt (Ring.choose (ν + n) n)) : ℝ) :
          ℂ) * ((-s / w) ^ n * ((1 / w) ^ ((ν + 1 : ℝ) : ℂ))) := by
        rw [hw_add]; push_cast; ring
    _ = ((Real.Gamma (ν + n + 1) / (n ! : ℝ) : ℝ) : ℂ) * (-s) ^ n *
          w ^ (-((ν + (n : ℝ) + 1 : ℝ) : ℂ)) := by rw [hcoeff_real, hpow_w]; ring

/-- Real exponential functions `x ↦ Real.exp (a * x)` admit a finite Laguerre transform of order
`ν` whenever `-1 < ν` and `a < 1`. -/
theorem hasLaguerreTransform_exp_mul {ν : ℝ} (hν : -1 < ν) {a : ℝ} (ha : a < 1) :
    HasLaguerreTransform ν (fun x : ℝ ↦ Real.exp (a * x)) := fun n ↦
  IntegrableOn.congr_fun (Complex.reCLM.integrable_comp
      (hasLaguerreTransform_cexp_mul hν (s := (a : ℂ)) (by simpa using ha) n))
    (fun x _ ↦ by
      dsimp only [Function.comp_apply, Complex.reCLM_apply]
      rw [Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
        Complex.ofReal_re, smul_eq_mul]) measurableSet_Ioi

/-- Closed-form Laguerre transform coefficient of `x ↦ Real.exp (a * x)` for `-1 < ν` and
`a < 1`. -/
theorem laguerreTransformCoeff_exp_mul {ν : ℝ} (hν : -1 < ν) {a : ℝ} (ha : a < 1) (n : ℕ) :
    laguerreTransformCoeff ν (fun x : ℝ ↦ Real.exp (a * x)) n =
      Real.Gamma (ν + n + 1) / (n ! : ℝ) * (-a) ^ n * (1 - a) ^ (-(ν + n + 1)) := by
  have hC := congrArg Complex.re
    (laguerreTransformCoeff_cexp_mul hν (s := (a : ℂ)) (by simpa using ha) n)
  have hlhs : (laguerreTransformCoeff ν (fun x : ℝ ↦ Complex.exp ((a : ℂ) * (x : ℂ))) n).re =
      laguerreTransformCoeff ν (fun x : ℝ ↦ Real.exp (a * x)) n := by
    rw [laguerreTransformCoeff_def, laguerreTransformCoeff_def, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm
        (hasLaguerreTransform_cexp_mul hν (s := (a : ℂ)) (by simpa using ha) n)]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    dsimp only [Complex.reCLM_apply]
    rw [Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
      Complex.ofReal_re, smul_eq_mul]
  have hc : (1 - (a : ℂ)) ^ (-((ν + (n : ℝ) + 1 : ℝ) : ℂ)) =
      (((1 - a) ^ (-(ν + (n : ℝ) + 1)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_neg,
      ← Complex.ofReal_cpow (by linarith : (0 : ℝ) ≤ 1 - a)]
  have hrhs :
      (((Real.Gamma (ν + n + 1) / (n ! : ℝ) : ℝ) : ℂ) * (-(a : ℂ)) ^ n *
        (1 - (a : ℂ)) ^ (-((ν + (n : ℝ) + 1 : ℝ) : ℂ))).re =
      Real.Gamma (ν + n + 1) / (n ! : ℝ) * (-a) ^ n * (1 - a) ^ (-(ν + n + 1)) := by
    rw [hc]; norm_cast
  rwa [hlhs, hrhs] at hC

private lemma ring_choose_add_succ (a : ℝ) (k : ℕ) :
    Ring.choose (a + (k + 1 : ℕ)) (k + 1) =
      (a + k + 1) * Ring.choose (a + k) k / ((k + 1 : ℕ) : ℝ) := by
  have h := Ring.choose_smul_choose (a + (k + 1 : ℕ)) (show (1 : ℕ) ≤ k + 1 by omega)
  rw [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right, Nat.add_sub_cancel,
    Nat.cast_one, show a + ((k + 1 : ℕ) : ℝ) - 1 = a + k by push_cast; ring,
    show a + ((k + 1 : ℕ) : ℝ) = a + k + 1 by push_cast; ring] at h
  rw [← h, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)),
    show a + ((k + 1 : ℕ) : ℝ) = a + k + 1 by push_cast; ring]

private lemma abs_ring_choose_add_le_choose {a b : ℝ} (hab : |a| ≤ b) (m : ℕ) :
    |Ring.choose (a + m) m| ≤ Ring.choose (b + m) m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [ring_choose_add_succ, ring_choose_add_succ, abs_div, abs_mul, abs_of_pos hk_pos]
    refine div_le_div_of_nonneg_right ?_ hk_pos.le
    have h1 : |a + (k : ℝ) + 1| ≤ b + (k : ℝ) + 1 := by
      calc |a + (k : ℝ) + 1| ≤ |a| + |(k : ℝ) + 1| := by
            simpa only [add_assoc] using abs_add_le a ((k : ℝ) + 1)
        _ = |a| + ((k : ℝ) + 1) := by rw [abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
        _ ≤ b + (k : ℝ) + 1 := by linarith
    have h2 := ring_choose_add_sub_one_pos (r := b + 1) (by linarith [abs_nonneg a]) k
    rw [show (k : ℝ) + (b + 1) - 1 = b + k by ring] at h2
    exact mul_le_mul h1 ih (abs_nonneg _) (by linarith [abs_nonneg a])

private lemma hasSum_ring_choose_mul_pow (a : ℝ) {r : ℝ} (hr : |r| < 1) :
    HasSum (fun m : ℕ ↦ Ring.choose (a + m) m * r ^ m) ((1 - r) ^ (-(a + 1))) := by
  have h1r : 0 ≤ 1 - r := by linarith [(abs_lt.mp hr).2]
  have hball : r ∈ Metric.eball (0 : ℝ) 1 := by
    simpa [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs] using hr
  have hs := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (a + 1)).hasSum hball
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] at hs
  rw [one_div, ← Real.rpow_neg h1r] at hs
  exact hs.congr_fun fun m ↦ by rw [show a + 1 + (m : ℝ) - 1 = a + m by ring]

/-- **Laguerre generating function**: for all `ν : ℝ`, `|t| < 1`, and `x : ℝ`,
`∑_{n=0}^∞ L_n^{(ν)}(x) t^n = (1 - t)^{-(ν + 1)} exp(-x t / (1 - t))`. -/
theorem hasSum_genLaguerre_mul_pow (ν : ℝ) {t : ℝ} (ht : |t| < 1) (x : ℝ) :
    HasSum (fun n : ℕ ↦ (genLaguerre ℝ ν n).eval x * t ^ n)
      ((1 - t) ^ (-(ν + 1)) * Real.exp (-(x * t / (1 - t)))) := by
  let F : ℕ × ℕ → ℝ := fun km ↦
    ((-x * t) ^ km.1 / (km.1 ! : ℝ)) * (Ring.choose (ν + km.1 + km.2) km.2 * t ^ km.2)
  let G : ℕ × ℕ → ℝ := fun km ↦
    (|x * t| ^ km.1 / (km.1 ! : ℝ)) * (Ring.choose (|ν| + km.1 + km.2) km.2 * |t| ^ km.2)
  have h1t_abs : 0 < 1 - |t| := by linarith
  have h1t : 0 < 1 - t := by linarith [(abs_lt.mp ht).2]
  have hG_nonneg : ∀ km : ℕ × ℕ, 0 ≤ G km := fun km ↦ by
    have hch := ring_choose_add_sub_one_pos (r := |ν| + km.1 + 1) (by positivity) km.2
    rw [show (km.2 : ℝ) + (|ν| + km.1 + 1) - 1 = |ν| + km.1 + km.2 by ring] at hch
    dsimp only [G]; positivity
  have hF_le_G : ∀ km : ℕ × ℕ, ‖F km‖ ≤ G km := fun km ↦ by
    simp only [F, G, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, neg_mul, abs_neg,
      abs_of_pos (by positivity : 0 < (km.1 ! : ℝ))]
    have hle : |ν + (km.1 : ℝ)| ≤ |ν| + (km.1 : ℝ) :=
      (abs_add_le ν (km.1 : ℝ)).trans_eq (by rw [add_right_inj, abs_of_nonneg (Nat.cast_nonneg _)])
    have hch := abs_ring_choose_add_le_choose hle km.2
    rw [add_assoc] at hch ⊢; gcongr
  have hG_row : ∀ k : ℕ, HasSum (fun m : ℕ ↦ G (k, m))
      ((|x * t| ^ k / (k ! : ℝ)) * (1 - |t|) ^ (-(|ν| + k + 1))) := fun k ↦
    (hasSum_ring_choose_mul_pow (|ν| + k) (r := |t|) (by rwa [abs_abs])).mul_left
      (|x * t| ^ k / (k ! : ℝ))
  have hG_outer : Summable fun k : ℕ ↦ ∑' m : ℕ, G (k, m) := by
    have heq : (fun k : ℕ ↦ ∑' m : ℕ, G (k, m)) =
        fun k : ℕ ↦ (1 - |t|) ^ (-(|ν| + 1)) * ((|x * t| / (1 - |t|)) ^ k / (k ! : ℝ)) := by
      ext k
      rw [(hG_row k).tsum_eq, show -(|ν| + (k : ℝ) + 1) = -(|ν| + 1) - (k : ℝ) by ring,
        Real.rpow_sub h1t_abs, Real.rpow_natCast, div_pow]
      ring
    rw [heq]
    exact ((NormedSpace.expSeries_div_hasSum_exp (|x * t| / (1 - |t|))).mul_left
      ((1 - |t|) ^ (-(|ν| + 1)))).summable
  have hF_summable : Summable F := Summable.of_norm_bounded
    ((summable_prod_of_nonneg hG_nonneg).mpr ⟨fun k ↦ (hG_row k).summable, hG_outer⟩) hF_le_G
  have hF_row : ∀ k : ℕ, HasSum (fun m : ℕ ↦ F (k, m))
      (((-x * t) ^ k / (k ! : ℝ)) * (1 - t) ^ (-(ν + k + 1))) := fun k ↦
    (hasSum_ring_choose_mul_pow (ν + k) ht).mul_left ((-x * t) ^ k / (k ! : ℝ))
  have hF_outer : HasSum (fun k : ℕ ↦ ∑' m : ℕ, F (k, m))
      ((1 - t) ^ (-(ν + 1)) * Real.exp (-(x * t / (1 - t)))) := by
    have heq : (fun k : ℕ ↦ ∑' m : ℕ, F (k, m)) =
        fun k : ℕ ↦ (1 - t) ^ (-(ν + 1)) * ((-(x * t / (1 - t))) ^ k / (k ! : ℝ)) := by
      ext k
      rw [(hF_row k).tsum_eq, show -(ν + (k : ℝ) + 1) = -(ν + 1) - (k : ℝ) by ring,
        Real.rpow_sub h1t, Real.rpow_natCast, neg_pow (x * t / (1 - t)) k, div_pow,
        mul_pow, neg_pow x k, mul_pow x t k]
      ring
    rw [heq, Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (-(x * t / (1 - t)))).mul_left
      ((1 - t) ^ (-(ν + 1)))
  have heq : ∑' p : ℕ × ℕ, F p = (1 - t) ^ (-(ν + 1)) * Real.exp (-(x * t / (1 - t))) :=
    (hF_summable.hasSum.prod_fiberwise fun k ↦ (hF_row k).summable.hasSum).unique hF_outer
  have hsigma : HasSum (fun p : Σ n : ℕ, Finset.antidiagonal n ↦ F p.2)
      ((1 - t) ^ (-(ν + 1)) * Real.exp (-(x * t / (1 - t)))) :=
    (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff (f := F) |>.mpr
      (heq ▸ hF_summable.hasSum)
  have hanti : HasSum (fun n : ℕ ↦ ∑ kl ∈ Finset.antidiagonal n, F kl)
      ((1 - t) ^ (-(ν + 1)) * Real.exp (-(x * t / (1 - t)))) :=
    hsigma.sigma fun n ↦ by
      rw [← Finset.sum_coe_sort (Finset.antidiagonal n) (fun kl ↦ F kl)]
      exact hasSum_fintype fun kl : Finset.antidiagonal n ↦ F kl
  refine hanti.congr_fun fun n ↦ ?_
  rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun k m ↦ F (k, m)) n, genLaguerre_def,
    eval_finsetSum, sum_mul]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkm : k + (n - k) = n := Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hk))
  have hpow : t ^ n = t ^ k * t ^ (n - k) := by rw [← pow_add, hkm]
  dsimp only [F]; simp only [eval_mul, eval_C, eval_pow, eval_X]
  rw [add_assoc ν (k : ℝ), ← Nat.cast_add, hkm, neg_mul, neg_pow (x * t) k, mul_pow, hpow]
  ring

/-- Inverse Laguerre transform of the geometric Pochhammer sequence
`c n = (Γ(ν + n + 1) / n!) * t ^ n` for `-1 < ν` and `|t| < 1`. -/
theorem laguerreInvTransform_geom_pochhammer {ν : ℝ} (hν : -1 < ν) {t : ℝ} (ht : |t| < 1)
    (x : ℝ) :
    laguerreInvTransform (𝕜 := ℝ) ν (fun n ↦ (Real.Gamma (ν + n + 1) / (n ! : ℝ)) * t ^ n) x =
      (1 - t) ^ (-(ν + 1)) * Real.exp (-(x * t / (1 - t))) := by
  rw [laguerreInvTransform_def]
  refine ((hasSum_genLaguerre_mul_pow ν ht x).congr_fun fun n ↦ ?_).tsum_eq
  have hΓ : Real.Gamma (ν + n + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
  have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  simp only [smul_eq_mul, RCLike.ofReal_real_eq_id, id_eq]
  field_simp [hΓ, hnf]

/-- Inverse Laguerre transform over `ℂ` of the rising-factorial geometric sequence
`c n = (ascPochhammer ℂ n).eval ((ν : ℂ) + 1) / n! * t ^ n` for `-1 < ν` and `|t| < 1`. -/
theorem laguerreInvTransform_geom_ascPochhammer {ν : ℝ} (hν : -1 < ν) {t : ℝ} (ht : |t| < 1)
    (x : ℝ) :
    laguerreInvTransform (𝕜 := ℂ) ν
        (fun n : ℕ ↦ (ascPochhammer ℂ n).eval ((ν : ℂ) + 1) / (n ! : ℂ) * (t : ℂ) ^ n) x =
      (((Real.Gamma (ν + 1))⁻¹ * ((1 - t) ^ (-(ν + 1)) * Real.exp (-(x * t / (1 - t)))) : ℝ) :
        ℂ) := by
  have hC := Complex.ofRealCLM.hasSum
    ((hasSum_genLaguerre_mul_pow ν ht x).mul_left (Real.Gamma (ν + 1))⁻¹)
  rw [laguerreInvTransform_def]
  refine (hC.congr_fun fun n ↦ ?_).tsum_eq
  have hΓ_pos : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hpoch : (ascPochhammer ℂ n).eval ((ν : ℂ) + 1) =
      (((n ! : ℝ) * Ring.choose (ν + n) n : ℝ) : ℂ) := by
    have h1 : (n ! : ℂ) * Ring.multichoose ((ν : ℂ) + 1) n =
        (ascPochhammer ℕ n).smeval ((ν : ℂ) + 1) := by
      simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer ((ν : ℂ) + 1) n
    rw [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1
    rw [← h1, show (ν : ℂ) + 1 + (n : ℂ) - 1 = ((ν + n : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_choose (ν + n) n]
    simp
  have hchR : Ring.choose (ν + n) n = Real.Gamma (ν + n + 1) / (n ! : ℝ) / Real.Gamma (ν + 1) := by
    rw [Gamma_add_nat_add_one_div_factorial hν n, mul_div_cancel_left₀ _ hΓ_pos.ne']
  have hΓ_ne : (Real.Gamma (ν + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΓ_pos.ne'
  have hΓn_ne : (Real.Gamma (ν + n + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
  have hnfC : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  dsimp only [Complex.ofRealCLM_apply]
  rw [hpoch, hchR, Complex.real_smul, RCLike.ofReal_eq_complex_ofReal]
  push_cast; field_simp [hΓ_ne, hΓn_ne, hnfC]

end ExponentialAndGenerating

end Polynomial

end
