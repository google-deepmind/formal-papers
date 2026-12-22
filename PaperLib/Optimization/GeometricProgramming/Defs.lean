/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.FinCases

/-!
# Geometric Programming: Positive Orthant, Generalized Monomials, Posynomials, and Signomials

This module develops the foundational functional hierarchy of geometric and signomial programming
on the finite-dimensional strictly positive orthant
`StrictPosOrthant ι = {x : ι → ℝ | ∀ i, 0 < x i}`
(following Duffin, Peterson, and Zener (1967), Chiang (2005), and Boyd, Kim, Vandenberghe, and
Hassibi (2007)):

1. **Strictly positive orthant and logarithmic/exponential homeomorphism**:
   `Optimization.IsPositiveVec`, `Optimization.StrictPosOrthant`, `Optimization.expVec`, and
   `Optimization.logVec`, together with exact inversion (`Optimization.logVec_expVec`,
   `Optimization.expVec_logVec`) and multiplicative/additive transport.
2. **Generalized monomials**: `Optimization.evalMonomial c a x = c * ∏ i, x i ^ a i` and the
   orthant-level predicate `Optimization.IsMonomialFun`, with positivity, algebraic closure under
   multiplication, division, positive scaling, and real powers, exponential-affine representation
   `evalMonomial c a (expVec y) = c * Real.exp (∑ i, a i * y i)`, and log-space convexity
   `Optimization.convexOn_evalMonomial_expVec`.
3. **Posynomials, strict posynomials, and signomials**: `Optimization.IsPosynomialFun`,
   `Optimization.IsStrictPosynomialFun`, and `Optimization.IsSignomialFun`, their inclusion
   hierarchy, semiring/algebra closure operations (`add`, `sum`, `smul_nonneg`, `mul`, `pow`,
   `div_monomial`, `sub`, `neg`, `smul`), and convexity under exponential reparameterization
   (`Optimization.IsPosynomialFun.convexOn_expVec`).
4. **Posynomial positivity dichotomy and signomial DC decomposition**: on `StrictPosOrthant ι`,
   every posynomial is either identically zero or strictly positive everywhere
   (`Optimization.IsPosynomialFun.eq_zero_or_pos`), yielding the non-posynomiality criterion
   `Optimization.not_isPosynomialFun_of_eq_zero_of_ne_zero`; every signomial decomposes on
   `StrictPosOrthant ι` as a difference of two nonnegative posynomials
   (`Optimization.IsSignomialFun.exists_posynomial_sub`).
5. **Two-variable separation witness**: `Optimization.sqSubTwo x = (x 0 - x 1) ^ 2` on
   `Fin 2 → ℝ` is a nonnegative polynomial and a 3-term signomial
   (`Optimization.isSignomialFun_sqSubTwo`) that is not a posynomial
   (`Optimization.not_isPosynomialFun_sqSubTwo`).

## Main declarations

- `Optimization.IsPositiveVec`, `Optimization.isPositiveVec_def`,
  `Optimization.isPositiveVec_iff`, `Optimization.IsPositiveVec.apply`,
  `Optimization.IsPositiveVec.nonneg`, `Optimization.IsPositiveVec.ne_zero`,
  `Optimization.IsPositiveVec.mul`, `Optimization.isPositiveVec_const`,
  `Optimization.StrictPosOrthant`, `Optimization.strictPosOrthant_def`,
  `Optimization.mem_strictPosOrthant_iff`.
- `Optimization.expVec`, `Optimization.expVec_def`, `Optimization.expVec_apply`,
  `Optimization.logVec`, `Optimization.logVec_def`, `Optimization.logVec_apply`,
  `Optimization.isPositiveVec_expVec`, `Optimization.expVec_mem_strictPosOrthant`,
  `Optimization.logVec_expVec`, `Optimization.expVec_logVec`, `Optimization.expVec_injective`,
  `Optimization.expVec_zero`, `Optimization.logVec_one`, `Optimization.expVec_add_apply`,
  `Optimization.logVec_mul`.
- `Optimization.evalMonomial`, `Optimization.evalMonomial_def`,
  `Optimization.evalMonomial_zero_left`, `Optimization.evalMonomial_zero_exp`,
  `Optimization.evalMonomial_pos`, `Optimization.evalMonomial_nonneg`,
  `Optimization.evalMonomial_mul`, `Optimization.evalMonomial_div`,
  `Optimization.evalMonomial_rpow`, `Optimization.evalMonomial_expVec`,
  `Optimization.evalMonomial_expVec_eq_exp`, `Optimization.convexOn_evalMonomial_expVec`.
- `Optimization.IsMonomialFun`, `Optimization.isMonomialFun_def`,
  `Optimization.isMonomialFun_iff`, `Optimization.isMonomialFun_evalMonomial`,
  `Optimization.isMonomialFun_const`, `Optimization.isMonomialFun_coord_rpow`,
  `Optimization.isMonomialFun_coord`, `Optimization.IsMonomialFun.pos`,
  `Optimization.IsMonomialFun.congr`, `Optimization.IsMonomialFun.mul`,
  `Optimization.IsMonomialFun.div`, `Optimization.IsMonomialFun.smul_pos`,
  `Optimization.IsMonomialFun.rpow`.
- `Optimization.IsPosynomialFun`, `Optimization.isPosynomialFun_def`,
  `Optimization.isPosynomialFun_iff`, `Optimization.IsStrictPosynomialFun`,
  `Optimization.isStrictPosynomialFun_def`, `Optimization.isStrictPosynomialFun_iff`,
  `Optimization.IsSignomialFun`, `Optimization.isSignomialFun_def`,
  `Optimization.isSignomialFun_iff`.
- `Optimization.IsMonomialFun.isStrictPosynomialFun`,
  `Optimization.IsStrictPosynomialFun.isPosynomialFun`,
  `Optimization.IsMonomialFun.isPosynomialFun`,
  `Optimization.IsPosynomialFun.isSignomialFun`,
  `Optimization.IsStrictPosynomialFun.isSignomialFun`,
  `Optimization.IsMonomialFun.isSignomialFun`.
- `Optimization.IsPosynomialFun.congr`, `Optimization.IsStrictPosynomialFun.congr`,
  `Optimization.IsSignomialFun.congr`, `Optimization.isPosynomialFun_zero`,
  `Optimization.isPosynomialFun_const`, `Optimization.isStrictPosynomialFun_const`,
  `Optimization.isSignomialFun_const`, `Optimization.isPosynomialFun_coord_rpow`,
  `Optimization.isPosynomialFun_coord`, `Optimization.IsPosynomialFun.nonneg`,
  `Optimization.IsStrictPosynomialFun.pos`.
- `Optimization.IsPosynomialFun.add`, `Optimization.IsPosynomialFun.sum`,
  `Optimization.IsPosynomialFun.smul_nonneg`, `Optimization.IsPosynomialFun.mul`,
  `Optimization.IsPosynomialFun.pow`, `Optimization.IsPosynomialFun.div_monomial`.
- `Optimization.IsSignomialFun.add`, `Optimization.IsSignomialFun.neg`,
  `Optimization.IsSignomialFun.sub`, `Optimization.IsSignomialFun.smul`,
  `Optimization.IsSignomialFun.sum`, `Optimization.IsSignomialFun.mul`,
  `Optimization.IsSignomialFun.pow`, `Optimization.IsSignomialFun.div_monomial`.
- `Optimization.IsPosynomialFun.convexOn_expVec`,
  `Optimization.IsPosynomialFun.eq_zero_or_pos`,
  `Optimization.not_isPosynomialFun_of_eq_zero_of_ne_zero`,
  `Optimization.IsSignomialFun.exists_posynomial_sub`.
- `Optimization.sqSubTwo`, `Optimization.sqSubTwo_def`, `Optimization.sqSubTwo_apply`,
  `Optimization.isSignomialFun_sqSubTwo`, `Optimization.not_isPosynomialFun_sqSubTwo`.

## References

- R. J. Duffin, E. L. Peterson, and C. Zener, *Geometric Programming: Theory and Application*,
  Wiley, 1967.
- M. Chiang, *Geometric Programming for Communication Systems*, Now Publishers, 2005.
  DOI: `10.1561/9781933019574`.
- S. Boyd, S.-J. Kim, L. Vandenberghe, and A. Hassibi, *A tutorial on geometric programming*,
  Optim. Eng. 8 (2007), 67–127. DOI: `10.1007/s11081-007-9001-7`.
* Ali Kariminezhad, Soheil Gherekhloo, Aydin Sezgin, *Contact-less Material Probing with
  Distributed Sensors: Joint Sensing and Communication Optimization*, arXiv:2205.08263 (2022)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset Set

namespace Optimization

/-! ### 1. Strictly Positive Orthant and Coordinatewise Exponential/Logarithmic Bijection -/

/-- A coordinate vector `x : ι → ℝ` is strictly positive if `0 < x i` for every index `i`. -/
@[expose] def IsPositiveVec {ι : Type*} (x : ι → ℝ) : Prop :=
  ∀ i, 0 < x i

/-- Definitional expansion of `IsPositiveVec`. -/
theorem isPositiveVec_def {ι : Type*} (x : ι → ℝ) :
    IsPositiveVec x = ∀ i, 0 < x i := rfl

/-- Characterization of `IsPositiveVec`. -/
@[grind =]
theorem isPositiveVec_iff {ι : Type*} {x : ι → ℝ} :
    IsPositiveVec x ↔ ∀ i, 0 < x i := Iff.rfl

/-- Coordinatewise positivity of a vector satisfying `IsPositiveVec`. -/
theorem IsPositiveVec.apply {ι : Type*} {x : ι → ℝ} (hx : IsPositiveVec x) (i : ι) :
    0 < x i := hx i

/-- Coordinatewise nonnegativity of a strictly positive vector. -/
theorem IsPositiveVec.nonneg {ι : Type*} {x : ι → ℝ} (hx : IsPositiveVec x) (i : ι) :
    0 ≤ x i := (hx i).le

/-- Every coordinate of a strictly positive vector is nonzero. -/
theorem IsPositiveVec.ne_zero {ι : Type*} {x : ι → ℝ} (hx : IsPositiveVec x) (i : ι) :
    x i ≠ 0 := (hx i).ne'

/-- Coordinatewise multiplication preserves `IsPositiveVec`. -/
theorem IsPositiveVec.mul {ι : Type*} {x z : ι → ℝ}
    (hx : IsPositiveVec x) (hz : IsPositiveVec z) :
    IsPositiveVec (fun i ↦ x i * z i) :=
  fun i ↦ mul_pos (hx i) (hz i)

/-- A constant vector with value `c > 0` is strictly positive. -/
theorem isPositiveVec_const {ι : Type*} {c : ℝ} (hc : 0 < c) :
    IsPositiveVec (fun _ : ι ↦ c) := fun _ ↦ hc

/-- The strictly positive orthant `{x : ι → ℝ | IsPositiveVec x}` in `ι → ℝ`. -/
@[expose] def StrictPosOrthant (ι : Type*) : Set (ι → ℝ) :=
  {x | IsPositiveVec x}

/-- Definitional expansion of `StrictPosOrthant`. -/
theorem strictPosOrthant_def (ι : Type*) :
    StrictPosOrthant ι = {x | IsPositiveVec x} := rfl

/-- Membership in `StrictPosOrthant ι` is equivalent to `IsPositiveVec`. -/
@[simp, grind =]
theorem mem_strictPosOrthant_iff {ι : Type*} {x : ι → ℝ} :
    x ∈ StrictPosOrthant ι ↔ IsPositiveVec x := Iff.rfl

/-- Coordinatewise exponential map `y ↦ (i ↦ Real.exp (y i))` from `ι → ℝ` to
`StrictPosOrthant ι`. -/
@[expose] def expVec {ι : Type*} (y : ι → ℝ) : ι → ℝ :=
  fun i ↦ Real.exp (y i)

/-- Definitional expansion of `expVec`. -/
theorem expVec_def {ι : Type*} (y : ι → ℝ) :
    expVec y = fun i ↦ Real.exp (y i) := rfl

/-- Coordinate evaluation of `expVec`. -/
@[simp, grind =]
theorem expVec_apply {ι : Type*} (y : ι → ℝ) (i : ι) :
    expVec y i = Real.exp (y i) := rfl

/-- Coordinatewise natural logarithm map `x ↦ (i ↦ Real.log (x i))`. -/
@[expose] def logVec {ι : Type*} (x : ι → ℝ) : ι → ℝ :=
  fun i ↦ Real.log (x i)

/-- Definitional expansion of `logVec`. -/
theorem logVec_def {ι : Type*} (x : ι → ℝ) :
    logVec x = fun i ↦ Real.log (x i) := rfl

/-- Coordinate evaluation of `logVec`. -/
@[simp, grind =]
theorem logVec_apply {ι : Type*} (x : ι → ℝ) (i : ι) :
    logVec x i = Real.log (x i) := rfl

/-- For every `y : ι → ℝ`, `expVec y` lies in the strictly positive orthant. -/
@[simp]
theorem isPositiveVec_expVec {ι : Type*} (y : ι → ℝ) :
    IsPositiveVec (expVec y) := fun i ↦ Real.exp_pos (y i)

/-- Membership of `expVec y` in `StrictPosOrthant ι`. -/
theorem expVec_mem_strictPosOrthant {ι : Type*} (y : ι → ℝ) :
    expVec y ∈ StrictPosOrthant ι := isPositiveVec_expVec y

/-- `logVec` is a left inverse to `expVec` on `ι → ℝ`. -/
@[simp, grind =]
theorem logVec_expVec {ι : Type*} (y : ι → ℝ) :
    logVec (expVec y) = y := by
  ext i
  exact Real.log_exp (y i)

/-- `expVec` is a right inverse to `logVec` on the strictly positive orthant. -/
@[simp, grind =]
theorem expVec_logVec {ι : Type*} {x : ι → ℝ} (hx : IsPositiveVec x) :
    expVec (logVec x) = x := by
  ext i
  exact Real.exp_log (hx i)

/-- `expVec` is injective on `ι → ℝ`. -/
theorem expVec_injective {ι : Type*} : Function.Injective (expVec (ι := ι)) := by
  intro y₁ y₂ h
  have := congrArg logVec h
  simpa using this

/-- `expVec` maps `0` to the all-ones vector `1`. -/
@[simp, grind =]
theorem expVec_zero {ι : Type*} : expVec (0 : ι → ℝ) = 1 := by
  ext i
  simp [expVec_apply]

/-- `logVec` maps `1` to `0`. -/
@[simp, grind =]
theorem logVec_one {ι : Type*} : logVec (1 : ι → ℝ) = 0 := by
  ext i
  simp [logVec_apply]

/-- Componentwise product identity `expVec (y + d) i = expVec y i * expVec d i`. -/
theorem expVec_add_apply {ι : Type*} (y d : ι → ℝ) (i : ι) :
    expVec (y + d) i = expVec y i * expVec d i :=
  Real.exp_add (y i) (d i)

/-- `logVec` converts coordinatewise multiplication on `IsPositiveVec` into vector addition. -/
theorem logVec_mul {ι : Type*} {x z : ι → ℝ}
    (hx : IsPositiveVec x) (hz : IsPositiveVec z) :
    logVec (fun i ↦ x i * z i) = logVec x + logVec z :=
  funext fun i ↦ Real.log_mul (hx i).ne' (hz i).ne'

/-! ### 2. Generalized Monomials -/

/-- Evaluation of a generalized monomial with coefficient `c : ℝ` and exponent vector `a`
at `x : ι → ℝ`: `M_{c, a}(x) = c * ∏ i, x i ^ a i`. -/
@[expose] def evalMonomial {ι : Type*} [Fintype ι] (c : ℝ) (a : ι → ℝ)
    (x : ι → ℝ) : ℝ :=
  c * ∏ i, x i ^ a i

/-- Definitional expansion of `evalMonomial`. -/
theorem evalMonomial_def {ι : Type*} [Fintype ι] (c : ℝ) (a : ι → ℝ) (x : ι → ℝ) :
    evalMonomial c a x = c * ∏ i, x i ^ a i := rfl

/-- A generalized monomial with zero coefficient vanishes everywhere. -/
@[simp, grind =]
theorem evalMonomial_zero_left {ι : Type*} [Fintype ι] (a : ι → ℝ) (x : ι → ℝ) :
    evalMonomial 0 a x = 0 := by
  simp [evalMonomial]

/-- A generalized monomial with zero exponent vector evaluates to the constant `c`. -/
@[simp, grind =]
theorem evalMonomial_zero_exp {ι : Type*} [Fintype ι] (c : ℝ) (x : ι → ℝ) :
    evalMonomial c 0 x = c := by
  simp [evalMonomial]

/-- On the strictly positive orthant, `evalMonomial c a x > 0` whenever `c > 0`. -/
theorem evalMonomial_pos {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c) (a : ι → ℝ)
    {x : ι → ℝ} (hx : IsPositiveVec x) :
    0 < evalMonomial c a x :=
  mul_pos hc (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hx i) (a i))

/-- On the strictly positive orthant, `evalMonomial c a x ≥ 0` whenever `c ≥ 0`. -/
theorem evalMonomial_nonneg {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 ≤ c) (a : ι → ℝ)
    {x : ι → ℝ} (hx : IsPositiveVec x) :
    0 ≤ evalMonomial c a x :=
  mul_nonneg hc (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hx.nonneg i) (a i))

/-- Product of two generalized monomials on the strictly positive orthant multiplies coefficients
and adds exponent vectors. -/
theorem evalMonomial_mul {ι : Type*} [Fintype ι] (c₁ c₂ : ℝ) (a₁ a₂ : ι → ℝ)
    {x : ι → ℝ} (hx : IsPositiveVec x) :
    evalMonomial c₁ a₁ x * evalMonomial c₂ a₂ x =
      evalMonomial (c₁ * c₂) (a₁ + a₂) x := by
  simp only [evalMonomial, Pi.add_apply]
  rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Real.rpow_add (hx i)]

/-- Quotient of two generalized monomials on the strictly positive orthant divides coefficients
and subtracts exponent vectors. -/
theorem evalMonomial_div {ι : Type*} [Fintype ι] (c₁ c₂ : ℝ) (a₁ a₂ : ι → ℝ)
    {x : ι → ℝ} (hx : IsPositiveVec x) :
    evalMonomial c₁ a₁ x / evalMonomial c₂ a₂ x =
      evalMonomial (c₁ / c₂) (a₁ - a₂) x := by
  simp only [evalMonomial, Pi.sub_apply]
  rw [mul_div_mul_comm, ← Finset.prod_div_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Real.rpow_sub (hx i)]

/-- Raising a nonnegative generalized monomial to a real power `p : ℝ` on the strictly positive
orthant raises the coefficient to `p` and scales the exponent vector by `p`. -/
theorem evalMonomial_rpow {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 ≤ c) (a : ι → ℝ)
    (p : ℝ) {x : ι → ℝ} (hx : IsPositiveVec x) :
    (evalMonomial c a x) ^ p = evalMonomial (c ^ p) (p • a) x := by
  simp only [evalMonomial, Pi.smul_apply, smul_eq_mul]
  have hprod_nonneg : 0 ≤ ∏ i, x i ^ a i :=
    Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hx.nonneg i) (a i)
  rw [Real.mul_rpow hc hprod_nonneg,
    ← Real.finsetProd_rpow Finset.univ _ (fun i _ ↦ Real.rpow_nonneg (hx.nonneg i) (a i)) p]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Real.rpow_mul (hx.nonneg i), mul_comm]

/-- Under the exponential change of variables `x = expVec y`, a generalized monomial becomes
`c * Real.exp (∑ i, a i * y i)`. -/
@[simp, grind =]
theorem evalMonomial_expVec {ι : Type*} [Fintype ι] (c : ℝ) (a : ι → ℝ) (y : ι → ℝ) :
    evalMonomial c a (expVec y) = c * Real.exp (∑ i, a i * y i) := by
  simp only [evalMonomial, expVec_apply]
  rw [Real.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Real.exp_mul, mul_comm]

/-- When `c > 0`, `evalMonomial c a (expVec y)` is the exponential of the affine function
`Real.log c + ∑ i, a i * y i`. -/
theorem evalMonomial_expVec_eq_exp {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c)
    (a : ι → ℝ) (y : ι → ℝ) :
    evalMonomial c a (expVec y) = Real.exp (Real.log c + ∑ i, a i * y i) := by
  rw [evalMonomial_expVec, Real.exp_add, Real.exp_log hc]

/-- For `c ≥ 0`, the exponentially reparameterized generalized monomial
`y ↦ evalMonomial c a (expVec y)` is convex on `ι → ℝ`. -/
theorem convexOn_evalMonomial_expVec {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 ≤ c)
    (a : ι → ℝ) :
    ConvexOn ℝ Set.univ (fun y : ι → ℝ ↦ evalMonomial c a (expVec y)) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ u v hu hv huv ↦ ?_⟩
  simp only [evalMonomial_expVec, smul_eq_mul]
  have hlin :
      (∑ i, a i * (u • y₁ + v • y₂) i) =
        u * (∑ i, a i * y₁ i) + v * (∑ i, a i * y₂ i) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hlin]
  have hexp :
      Real.exp (u * (∑ i, a i * y₁ i) + v * (∑ i, a i * y₂ i)) ≤
        u * Real.exp (∑ i, a i * y₁ i) + v * Real.exp (∑ i, a i * y₂ i) := by
    simpa only [smul_eq_mul] using
      convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hu hv huv
  calc
    c * Real.exp (u * (∑ i, a i * y₁ i) + v * (∑ i, a i * y₂ i))
      ≤ c * (u * Real.exp (∑ i, a i * y₁ i) + v * Real.exp (∑ i, a i * y₂ i)) :=
      mul_le_mul_of_nonneg_left hexp hc
    _ = u * (c * Real.exp (∑ i, a i * y₁ i)) + v * (c * Real.exp (∑ i, a i * y₂ i)) := by
      ring

/-- A function `f : (ι → ℝ) → ℝ` is a generalized monomial on the strictly positive orthant
if there exist `c > 0` and `a : ι → ℝ` such that `f x = evalMonomial c a x` for all
`IsPositiveVec x`. -/
@[expose] def IsMonomialFun {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℝ) : Prop :=
  ∃ c > 0, ∃ a : ι → ℝ, ∀ x, IsPositiveVec x → f x = evalMonomial c a x

/-- Definitional expansion of `IsMonomialFun`. -/
theorem isMonomialFun_def {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℝ) :
    IsMonomialFun f =
      (∃ c > 0, ∃ a : ι → ℝ, ∀ x, IsPositiveVec x → f x = evalMonomial c a x) :=
  rfl

/-- Characterization of `IsMonomialFun`. -/
@[simp, grind =]
theorem isMonomialFun_iff {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} :
    IsMonomialFun f ↔
      ∃ c > 0, ∃ a : ι → ℝ, ∀ x, IsPositiveVec x → f x = evalMonomial c a x :=
  Iff.rfl

/-- For `c > 0`, `evalMonomial c a` is a generalized monomial. -/
theorem isMonomialFun_evalMonomial {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c)
    (a : ι → ℝ) :
    IsMonomialFun (evalMonomial c a) :=
  ⟨c, hc, a, fun _ _ ↦ rfl⟩

/-- Every strictly positive constant function `x ↦ c` (`c > 0`) is a generalized monomial. -/
theorem isMonomialFun_const {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c) :
    IsMonomialFun (fun _ : ι → ℝ ↦ c) := by
  refine ⟨c, hc, 0, fun x _ ↦ ?_⟩
  simp

/-- Any single coordinate power `x ↦ x i ^ p` is a generalized monomial on the positive
orthant. -/
theorem isMonomialFun_coord_rpow {ι : Type*} [Fintype ι] (i : ι) (p : ℝ) :
    IsMonomialFun (fun x : ι → ℝ ↦ x i ^ p) := by
  classical
  refine ⟨1, one_pos, Pi.single i p, fun x _ ↦ ?_⟩
  simp only [evalMonomial_def, one_mul]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Any coordinate projection `x ↦ x i` is a generalized monomial on the positive orthant. -/
theorem isMonomialFun_coord {ι : Type*} [Fintype ι] (i : ι) :
    IsMonomialFun (fun x : ι → ℝ ↦ x i) := by
  simpa using isMonomialFun_coord_rpow i 1

/-- Every generalized monomial is strictly positive on the strictly positive orthant. -/
theorem IsMonomialFun.pos {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hf : IsMonomialFun f) {x : ι → ℝ} (hx : IsPositiveVec x) :
    0 < f x := by
  rcases hf with ⟨c, hc, a, hfa⟩
  rw [hfa x hx]
  exact evalMonomial_pos hc a hx

/-- Congruence of `IsMonomialFun` for functions agreeing on the strictly positive orthant. -/
theorem IsMonomialFun.congr {ι : Type*} [Fintype ι] {f g : (ι → ℝ) → ℝ}
    (hf : IsMonomialFun f) (hfg : ∀ x, IsPositiveVec x → f x = g x) :
    IsMonomialFun g := by
  rcases hf with ⟨c, hc, a, hfa⟩
  exact ⟨c, hc, a, fun x hx ↦ (hfg x hx).symm.trans (hfa x hx)⟩

/-- The pointwise product of two generalized monomials is a generalized monomial. -/
theorem IsMonomialFun.mul {ι : Type*} [Fintype ι] {f g : (ι → ℝ) → ℝ}
    (hf : IsMonomialFun f) (hg : IsMonomialFun g) :
    IsMonomialFun (fun x ↦ f x * g x) := by
  rcases hf with ⟨c₁, hc₁, a₁, hf₁⟩
  rcases hg with ⟨c₂, hc₂, a₂, hg₂⟩
  refine ⟨c₁ * c₂, mul_pos hc₁ hc₂, a₁ + a₂, fun x hx ↦ ?_⟩
  dsimp only
  rw [hf₁ x hx, hg₂ x hx, evalMonomial_mul c₁ c₂ a₁ a₂ hx]

/-- The pointwise quotient of two generalized monomials is a generalized monomial. -/
theorem IsMonomialFun.div {ι : Type*} [Fintype ι] {f g : (ι → ℝ) → ℝ}
    (hf : IsMonomialFun f) (hg : IsMonomialFun g) :
    IsMonomialFun (fun x ↦ f x / g x) := by
  rcases hf with ⟨c₁, hc₁, a₁, hf₁⟩
  rcases hg with ⟨c₂, hc₂, a₂, hg₂⟩
  refine ⟨c₁ / c₂, div_pos hc₁ hc₂, a₁ - a₂, fun x hx ↦ ?_⟩
  dsimp only
  rw [hf₁ x hx, hg₂ x hx, evalMonomial_div c₁ c₂ a₁ a₂ hx]

/-- Scaling a generalized monomial by a positive scalar `α > 0` yields a generalized monomial. -/
theorem IsMonomialFun.smul_pos {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hf : IsMonomialFun f) {α : ℝ} (hα : 0 < α) :
    IsMonomialFun (fun x ↦ α * f x) :=
  (isMonomialFun_const hα).mul hf

/-- Raising a generalized monomial to any real power `p : ℝ` yields a generalized monomial. -/
theorem IsMonomialFun.rpow {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hf : IsMonomialFun f) (p : ℝ) :
    IsMonomialFun (fun x ↦ (f x) ^ p) := by
  rcases hf with ⟨c, hc, a, hfa⟩
  refine ⟨c ^ p, Real.rpow_pos_of_pos hc p, p • a, fun x hx ↦ ?_⟩
  dsimp only
  rw [hfa x hx, evalMonomial_rpow hc.le a p hx]

/-! ### 3. Posynomials, Strict Posynomials, and Signomials -/

/-- A function `f : (ι → ℝ) → ℝ` is a posynomial (extended posynomial) on the strictly
positive orthant if it agrees on `StrictPosOrthant ι` with a finite nonnegative linear
combination of generalized monomials `∑ t : Fin k, evalMonomial (c t) (a t) x` with
`c t ≥ 0`. -/
@[expose] def IsPosynomialFun {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℝ) : Prop :=
  ∃ (k : ℕ) (c : Fin k → ℝ) (a : Fin k → ι → ℝ),
    (∀ t, 0 ≤ c t) ∧ ∀ x, IsPositiveVec x → f x = ∑ t, evalMonomial (c t) (a t) x

/-- Definitional expansion of `IsPosynomialFun`. -/
theorem isPosynomialFun_def {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℝ) :
    IsPosynomialFun f =
      (∃ (k : ℕ) (c : Fin k → ℝ) (a : Fin k → ι → ℝ),
        (∀ t, 0 ≤ c t) ∧
          ∀ x, IsPositiveVec x → f x = ∑ t, evalMonomial (c t) (a t) x) :=
  rfl

/-- Characterization of `IsPosynomialFun`. -/
@[simp, grind =]
theorem isPosynomialFun_iff {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} :
    IsPosynomialFun f ↔
      ∃ (k : ℕ) (c : Fin k → ℝ) (a : Fin k → ι → ℝ),
        (∀ t, 0 ≤ c t) ∧ ∀ x, IsPositiveVec x → f x = ∑ t, evalMonomial (c t) (a t) x :=
  Iff.rfl

/-- A function `f : (ι → ℝ) → ℝ` is a strict posynomial on the strictly positive orthant if
it agrees on `StrictPosOrthant ι` with a nonempty finite sum of strictly positive generalized
monomials (`0 < k` and `∀ t, 0 < c t`). -/
@[expose] def IsStrictPosynomialFun {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℝ) : Prop :=
  ∃ (k : ℕ) (c : Fin k → ℝ) (a : Fin k → ι → ℝ),
    0 < k ∧ (∀ t, 0 < c t) ∧
      ∀ x, IsPositiveVec x → f x = ∑ t, evalMonomial (c t) (a t) x

/-- Definitional expansion of `IsStrictPosynomialFun`. -/
theorem isStrictPosynomialFun_def {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℝ) :
    IsStrictPosynomialFun f =
      (∃ (k : ℕ) (c : Fin k → ℝ) (a : Fin k → ι → ℝ),
        0 < k ∧ (∀ t, 0 < c t) ∧
          ∀ x, IsPositiveVec x → f x = ∑ t, evalMonomial (c t) (a t) x) :=
  rfl

/-- Characterization of `IsStrictPosynomialFun`. -/
@[simp, grind =]
theorem isStrictPosynomialFun_iff {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} :
    IsStrictPosynomialFun f ↔
      ∃ (k : ℕ) (c : Fin k → ℝ) (a : Fin k → ι → ℝ),
        0 < k ∧ (∀ t, 0 < c t) ∧
          ∀ x, IsPositiveVec x → f x = ∑ t, evalMonomial (c t) (a t) x :=
  Iff.rfl

/-- A function `f : (ι → ℝ) → ℝ` is a signomial on the strictly positive orthant if it
agrees on `StrictPosOrthant ι` with a finite real linear combination of generalized monomials. -/
@[expose] def IsSignomialFun {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℝ) : Prop :=
  ∃ (k : ℕ) (c : Fin k → ℝ) (a : Fin k → ι → ℝ),
    ∀ x, IsPositiveVec x → f x = ∑ t, evalMonomial (c t) (a t) x

/-- Definitional expansion of `IsSignomialFun`. -/
theorem isSignomialFun_def {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℝ) :
    IsSignomialFun f =
      (∃ (k : ℕ) (c : Fin k → ℝ) (a : Fin k → ι → ℝ),
        ∀ x, IsPositiveVec x → f x = ∑ t, evalMonomial (c t) (a t) x) :=
  rfl

/-- Characterization of `IsSignomialFun`. -/
@[simp, grind =]
theorem isSignomialFun_iff {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} :
    IsSignomialFun f ↔
      ∃ (k : ℕ) (c : Fin k → ℝ) (a : Fin k → ι → ℝ),
        ∀ x, IsPositiveVec x → f x = ∑ t, evalMonomial (c t) (a t) x :=
  Iff.rfl

/-! ### 4. Hierarchy and Algebraic Closure of Posynomials and Signomials -/

/-- Every generalized monomial is a strict posynomial (`k = 1`). -/
theorem IsMonomialFun.isStrictPosynomialFun {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hf : IsMonomialFun f) :
    IsStrictPosynomialFun f := by
  rcases hf with ⟨c, hc, a, hfa⟩
  refine ⟨1, fun _ ↦ c, fun _ ↦ a, Nat.one_pos, fun _ ↦ hc, fun x hx ↦ ?_⟩
  simp [hfa x hx]

/-- Every strict posynomial is a posynomial. -/
theorem IsStrictPosynomialFun.isPosynomialFun {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hf : IsStrictPosynomialFun f) :
    IsPosynomialFun f := by
  rcases hf with ⟨k, c, a, _, hc, hfa⟩
  exact ⟨k, c, a, fun t ↦ (hc t).le, hfa⟩

/-- Every generalized monomial is a posynomial. -/
theorem IsMonomialFun.isPosynomialFun {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hf : IsMonomialFun f) :
    IsPosynomialFun f :=
  hf.isStrictPosynomialFun.isPosynomialFun

/-- Every posynomial is a signomial. -/
theorem IsPosynomialFun.isSignomialFun {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hf : IsPosynomialFun f) :
    IsSignomialFun f := by
  rcases hf with ⟨k, c, a, _, hfa⟩
  exact ⟨k, c, a, hfa⟩

/-- Every strict posynomial is a signomial. -/
theorem IsStrictPosynomialFun.isSignomialFun {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hf : IsStrictPosynomialFun f) :
    IsSignomialFun f :=
  hf.isPosynomialFun.isSignomialFun

/-- Every generalized monomial is a signomial. -/
theorem IsMonomialFun.isSignomialFun {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hf : IsMonomialFun f) :
    IsSignomialFun f :=
  hf.isPosynomialFun.isSignomialFun

/-- Congruence of `IsPosynomialFun` for functions agreeing on the strictly positive orthant. -/
theorem IsPosynomialFun.congr {ι : Type*} [Fintype ι] {f g : (ι → ℝ) → ℝ}
    (hf : IsPosynomialFun f) (hfg : ∀ x, IsPositiveVec x → f x = g x) :
    IsPosynomialFun g := by
  rcases hf with ⟨k, c, a, hc, hfa⟩
  exact ⟨k, c, a, hc, fun x hx ↦ (hfg x hx).symm.trans (hfa x hx)⟩

/-- Congruence of `IsStrictPosynomialFun` for functions agreeing on the positive orthant. -/
theorem IsStrictPosynomialFun.congr {ι : Type*} [Fintype ι] {f g : (ι → ℝ) → ℝ}
    (hf : IsStrictPosynomialFun f) (hfg : ∀ x, IsPositiveVec x → f x = g x) :
    IsStrictPosynomialFun g := by
  rcases hf with ⟨k, c, a, hk, hc, hfa⟩
  exact ⟨k, c, a, hk, hc, fun x hx ↦ (hfg x hx).symm.trans (hfa x hx)⟩

/-- Congruence of `IsSignomialFun` for functions agreeing on the strictly positive orthant. -/
theorem IsSignomialFun.congr {ι : Type*} [Fintype ι] {f g : (ι → ℝ) → ℝ}
    (hf : IsSignomialFun f) (hfg : ∀ x, IsPositiveVec x → f x = g x) :
    IsSignomialFun g := by
  rcases hf with ⟨k, c, a, hfa⟩
  exact ⟨k, c, a, fun x hx ↦ (hfg x hx).symm.trans (hfa x hx)⟩

/-- The identically zero function is an extended posynomial (`k = 0`). -/
theorem isPosynomialFun_zero {ι : Type*} [Fintype ι] :
    IsPosynomialFun (fun _ : ι → ℝ ↦ (0 : ℝ)) :=
  ⟨0, Fin.elim0, Fin.elim0, fun t ↦ Fin.elim0 t, fun _ _ ↦ by simp⟩

/-- Every nonnegative constant function `x ↦ c` (`c ≥ 0`) is a posynomial. -/
theorem isPosynomialFun_const {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 ≤ c) :
    IsPosynomialFun (fun _ : ι → ℝ ↦ c) := by
  refine ⟨1, fun _ ↦ c, fun _ ↦ 0, fun _ ↦ hc, fun x _ ↦ ?_⟩
  simp

/-- Every strictly positive constant function `x ↦ c` (`c > 0`) is a strict posynomial. -/
theorem isStrictPosynomialFun_const {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c) :
    IsStrictPosynomialFun (fun _ : ι → ℝ ↦ c) :=
  (isMonomialFun_const hc).isStrictPosynomialFun

/-- Every real constant function `x ↦ c` is a signomial. -/
theorem isSignomialFun_const {ι : Type*} [Fintype ι] (c : ℝ) :
    IsSignomialFun (fun _ : ι → ℝ ↦ c) := by
  refine ⟨1, fun _ ↦ c, fun _ ↦ 0, fun x _ ↦ ?_⟩
  simp

/-- Any coordinate power `x ↦ x i ^ p` is a posynomial on the strictly positive orthant. -/
theorem isPosynomialFun_coord_rpow {ι : Type*} [Fintype ι] (i : ι) (p : ℝ) :
    IsPosynomialFun (fun x : ι → ℝ ↦ x i ^ p) :=
  (isMonomialFun_coord_rpow i p).isPosynomialFun

/-- Any coordinate projection `x ↦ x i` is a posynomial on the strictly positive orthant. -/
theorem isPosynomialFun_coord {ι : Type*} [Fintype ι] (i : ι) :
    IsPosynomialFun (fun x : ι → ℝ ↦ x i) :=
  (isMonomialFun_coord i).isPosynomialFun

/-- Every posynomial takes nonnegative values on the strictly positive orthant. -/
theorem IsPosynomialFun.nonneg {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hf : IsPosynomialFun f) {x : ι → ℝ} (hx : IsPositiveVec x) :
    0 ≤ f x := by
  rcases hf with ⟨k, c, a, hc, hfa⟩
  rw [hfa x hx]
  exact Finset.sum_nonneg fun t _ ↦ evalMonomial_nonneg (hc t) (a t) hx

/-- Every strict posynomial takes strictly positive values on the strictly positive orthant. -/
theorem IsStrictPosynomialFun.pos {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hf : IsStrictPosynomialFun f) {x : ι → ℝ} (hx : IsPositiveVec x) :
    0 < f x := by
  rcases hf with ⟨k, c, a, hk, hc, hfa⟩
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  rw [hfa x hx]
  exact Finset.sum_pos (fun t _ ↦ evalMonomial_pos (hc t) (a t) hx) Finset.univ_nonempty

/-- Helper lemma: concatenating two finite sums of generalized monomials via `Fin.addCases`. -/
private lemma sum_evalMonomial_addCases {ι : Type*} [Fintype ι] {k₁ k₂ : ℕ}
    (c₁ : Fin k₁ → ℝ) (c₂ : Fin k₂ → ℝ) (a₁ : Fin k₁ → ι → ℝ)
    (a₂ : Fin k₂ → ι → ℝ) (x : ι → ℝ) :
    (∑ t : Fin (k₁ + k₂),
        evalMonomial (Fin.addCases c₁ c₂ t) (Fin.addCases a₁ a₂ t) x) =
      (∑ t : Fin k₁, evalMonomial (c₁ t) (a₁ t) x) +
        (∑ t : Fin k₂, evalMonomial (c₂ t) (a₂ t) x) := by
  rw [Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun t _ ↦ ?_ <;> simp

/-- The pointwise sum of two posynomials is a posynomial. -/
theorem IsPosynomialFun.add {ι : Type*} [Fintype ι] {f g : (ι → ℝ) → ℝ}
    (hf : IsPosynomialFun f) (hg : IsPosynomialFun g) :
    IsPosynomialFun (fun x ↦ f x + g x) := by
  rcases hf with ⟨k₁, c₁, a₁, hc₁, hf₁⟩
  rcases hg with ⟨k₂, c₂, a₂, hc₂, hg₂⟩
  refine ⟨k₁ + k₂, Fin.addCases c₁ c₂, Fin.addCases a₁ a₂,
    fun t ↦ Fin.addCases (fun i ↦ by simpa using hc₁ i) (fun i ↦ by simpa using hc₂ i) t,
    fun x hx ↦ ?_⟩
  dsimp only
  rw [hf₁ x hx, hg₂ x hx, sum_evalMonomial_addCases]

/-- A finite sum of posynomials is a posynomial. -/
theorem IsPosynomialFun.sum {ι α : Type*} [Fintype ι] (s : Finset α)
    {g : α → (ι → ℝ) → ℝ} (hg : ∀ j ∈ s, IsPosynomialFun (g j)) :
    IsPosynomialFun (fun x ↦ ∑ j ∈ s, g j x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (isPosynomialFun_zero (ι := ι))
  | @insert j s hj ih =>
    have hadd : IsPosynomialFun (fun x ↦ g j x + ∑ l ∈ s, g l x) :=
      (hg j (Finset.mem_insert_self j s)).add
        (ih fun l hl ↦ hg l (Finset.mem_insert_of_mem hl))
    exact hadd.congr fun x _ ↦ (Finset.sum_insert (f := fun l ↦ g l x) hj).symm

/-- Scaling a posynomial by a nonnegative constant `α ≥ 0` yields a posynomial. -/
theorem IsPosynomialFun.smul_nonneg {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hf : IsPosynomialFun f) {α : ℝ} (hα : 0 ≤ α) :
    IsPosynomialFun (fun x ↦ α * f x) := by
  rcases hf with ⟨k, c, a, hc, hfa⟩
  refine ⟨k, fun t ↦ α * c t, a, fun t ↦ mul_nonneg hα (hc t), fun x hx ↦ ?_⟩
  dsimp only
  rw [hfa x hx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp [evalMonomial, mul_assoc]

/-- Multiplying a posynomial by a single nonnegative generalized monomial yields a posynomial. -/
private lemma IsPosynomialFun.mul_evalMonomial_left {ι : Type*} [Fintype ι] {c₀ : ℝ}
    (hc₀ : 0 ≤ c₀) (a₀ : ι → ℝ) {g : (ι → ℝ) → ℝ} (hg : IsPosynomialFun g) :
    IsPosynomialFun (fun x ↦ evalMonomial c₀ a₀ x * g x) := by
  rcases hg with ⟨k, c, a, hc, hga⟩
  refine ⟨k, fun t ↦ c₀ * c t, fun t ↦ a₀ + a t,
    fun t ↦ mul_nonneg hc₀ (hc t), fun x hx ↦ ?_⟩
  dsimp only
  rw [hga x hx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  exact evalMonomial_mul c₀ (c t) a₀ (a t) hx

/-- The pointwise product of two posynomials is a posynomial. -/
theorem IsPosynomialFun.mul {ι : Type*} [Fintype ι] {f g : (ι → ℝ) → ℝ}
    (hf : IsPosynomialFun f) (hg : IsPosynomialFun g) :
    IsPosynomialFun (fun x ↦ f x * g x) := by
  rcases hf with ⟨k₁, c₁, a₁, hc₁, hf₁⟩
  have hsum :
      IsPosynomialFun (fun x ↦ ∑ t : Fin k₁, evalMonomial (c₁ t) (a₁ t) x * g x) :=
    IsPosynomialFun.sum Finset.univ fun t _ ↦
      IsPosynomialFun.mul_evalMonomial_left (hc₁ t) (a₁ t) hg
  refine hsum.congr fun x hx ↦ ?_
  rw [hf₁ x hx, Finset.sum_mul]

/-- Any natural power `f ^ m` (`m : ℕ`) of a posynomial is a posynomial. -/
theorem IsPosynomialFun.pow {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hf : IsPosynomialFun f) (m : ℕ) :
    IsPosynomialFun (fun x ↦ f x ^ m) := by
  induction m with
  | zero =>
    simpa [pow_zero] using (isPosynomialFun_const (ι := ι) zero_le_one)
  | succ m ih =>
    exact (ih.mul hf).congr fun x _ ↦ (pow_succ (f x) m).symm

/-- Dividing a posynomial by a generalized monomial yields a posynomial. -/
theorem IsPosynomialFun.div_monomial {ι : Type*} [Fintype ι] {f h : (ι → ℝ) → ℝ}
    (hf : IsPosynomialFun f) (hh : IsMonomialFun h) :
    IsPosynomialFun (fun x ↦ f x / h x) := by
  have hinv : IsMonomialFun (fun x ↦ (h x)⁻¹) :=
    (hh.rpow (-1)).congr fun x _ ↦ Real.rpow_neg_one (h x)
  exact (hf.mul hinv.isPosynomialFun).congr fun x _ ↦ (div_eq_mul_inv (f x) (h x)).symm

/-- The pointwise sum of two signomials is a signomial. -/
theorem IsSignomialFun.add {ι : Type*} [Fintype ι] {f g : (ι → ℝ) → ℝ}
    (hf : IsSignomialFun f) (hg : IsSignomialFun g) :
    IsSignomialFun (fun x ↦ f x + g x) := by
  rcases hf with ⟨k₁, c₁, a₁, hf₁⟩
  rcases hg with ⟨k₂, c₂, a₂, hg₂⟩
  refine ⟨k₁ + k₂, Fin.addCases c₁ c₂, Fin.addCases a₁ a₂, fun x hx ↦ ?_⟩
  dsimp only
  rw [hf₁ x hx, hg₂ x hx, sum_evalMonomial_addCases]

/-- Scaling a signomial by any real constant `α : ℝ` yields a signomial. -/
theorem IsSignomialFun.smul {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hf : IsSignomialFun f) (α : ℝ) :
    IsSignomialFun (fun x ↦ α * f x) := by
  rcases hf with ⟨k, c, a, hfa⟩
  refine ⟨k, fun t ↦ α * c t, a, fun x hx ↦ ?_⟩
  dsimp only
  rw [hfa x hx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp [evalMonomial, mul_assoc]

/-- The pointwise negation of a signomial is a signomial. -/
theorem IsSignomialFun.neg {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hf : IsSignomialFun f) :
    IsSignomialFun (fun x ↦ -f x) :=
  (hf.smul (-1)).congr fun x _ ↦ by ring

/-- The pointwise difference of two signomials is a signomial. -/
theorem IsSignomialFun.sub {ι : Type*} [Fintype ι] {f g : (ι → ℝ) → ℝ}
    (hf : IsSignomialFun f) (hg : IsSignomialFun g) :
    IsSignomialFun (fun x ↦ f x - g x) :=
  (hf.add hg.neg).congr fun x _ ↦ (sub_eq_add_neg (f x) (g x)).symm

/-- A finite sum of signomials is a signomial. -/
theorem IsSignomialFun.sum {ι α : Type*} [Fintype ι] (s : Finset α)
    {g : α → (ι → ℝ) → ℝ} (hg : ∀ j ∈ s, IsSignomialFun (g j)) :
    IsSignomialFun (fun x ↦ ∑ j ∈ s, g j x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (isPosynomialFun_zero (ι := ι)).isSignomialFun
  | @insert j s hj ih =>
    have hadd : IsSignomialFun (fun x ↦ g j x + ∑ l ∈ s, g l x) :=
      (hg j (Finset.mem_insert_self j s)).add
        (ih fun l hl ↦ hg l (Finset.mem_insert_of_mem hl))
    exact hadd.congr fun x _ ↦ (Finset.sum_insert (f := fun l ↦ g l x) hj).symm

/-- Multiplying a signomial by a single generalized monomial expression yields a signomial. -/
private lemma IsSignomialFun.mul_evalMonomial_left {ι : Type*} [Fintype ι] (c₀ : ℝ)
    (a₀ : ι → ℝ) {g : (ι → ℝ) → ℝ} (hg : IsSignomialFun g) :
    IsSignomialFun (fun x ↦ evalMonomial c₀ a₀ x * g x) := by
  rcases hg with ⟨k, c, a, hga⟩
  refine ⟨k, fun t ↦ c₀ * c t, fun t ↦ a₀ + a t, fun x hx ↦ ?_⟩
  dsimp only
  rw [hga x hx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  exact evalMonomial_mul c₀ (c t) a₀ (a t) hx

/-- The pointwise product of two signomials is a signomial. -/
theorem IsSignomialFun.mul {ι : Type*} [Fintype ι] {f g : (ι → ℝ) → ℝ}
    (hf : IsSignomialFun f) (hg : IsSignomialFun g) :
    IsSignomialFun (fun x ↦ f x * g x) := by
  rcases hf with ⟨k₁, c₁, a₁, hf₁⟩
  have hsum : IsSignomialFun (fun x ↦ ∑ t : Fin k₁, evalMonomial (c₁ t) (a₁ t) x * g x) :=
    IsSignomialFun.sum Finset.univ fun t _ ↦
      IsSignomialFun.mul_evalMonomial_left (c₁ t) (a₁ t) hg
  refine hsum.congr fun x hx ↦ ?_
  rw [hf₁ x hx, Finset.sum_mul]

/-- Any natural power `f ^ m` (`m : ℕ`) of a signomial is a signomial. -/
theorem IsSignomialFun.pow {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hf : IsSignomialFun f) (m : ℕ) :
    IsSignomialFun (fun x ↦ f x ^ m) := by
  induction m with
  | zero =>
    simpa [pow_zero] using (isSignomialFun_const (ι := ι) 1)
  | succ m ih =>
    exact (ih.mul hf).congr fun x _ ↦ (pow_succ (f x) m).symm

/-- Dividing a signomial by a generalized monomial yields a signomial. -/
theorem IsSignomialFun.div_monomial {ι : Type*} [Fintype ι] {f h : (ι → ℝ) → ℝ}
    (hf : IsSignomialFun f) (hh : IsMonomialFun h) :
    IsSignomialFun (fun x ↦ f x / h x) := by
  have hinv : IsMonomialFun (fun x ↦ (h x)⁻¹) :=
    (hh.rpow (-1)).congr fun x _ ↦ Real.rpow_neg_one (h x)
  exact (hf.mul hinv.isSignomialFun).congr fun x _ ↦ (div_eq_mul_inv (f x) (h x)).symm

/-! ### 5. Exponential-Space Convexity, Positivity Dichotomy, and DC Decomposition -/

/-- A finite sum of functions convex on `Set.univ` is convex on `Set.univ`. -/
private lemma convexOn_univ_sum {ι α : Type*} (s : Finset α) {g : α → (ι → ℝ) → ℝ}
    (hg : ∀ j ∈ s, ConvexOn ℝ Set.univ (g j)) :
    ConvexOn ℝ Set.univ (fun y : ι → ℝ ↦ ∑ j ∈ s, g j y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using convexOn_const (0 : ℝ) convex_univ
  | @insert j s hj ih =>
    have hadd : ConvexOn ℝ Set.univ ((g j) + (fun y ↦ ∑ l ∈ s, g l y)) :=
      (hg j (Finset.mem_insert_self j s)).add
        (ih fun l hl ↦ hg l (Finset.mem_insert_of_mem hl))
    have heq :
        (g j + fun y : ι → ℝ ↦ ∑ l ∈ s, g l y) =
          fun y : ι → ℝ ↦ ∑ l ∈ insert j s, g l y := by
      ext y
      exact (Finset.sum_insert (f := fun l ↦ g l y) hj).symm
    rwa [heq] at hadd

/-- Under the exponential change of variables `y ↦ expVec y`, every posynomial becomes a convex
function on `ι → ℝ`. -/
theorem IsPosynomialFun.convexOn_expVec {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hf : IsPosynomialFun f) :
    ConvexOn ℝ Set.univ (fun y : ι → ℝ ↦ f (expVec y)) := by
  rcases hf with ⟨k, c, a, hc, hfa⟩
  have hsum :
      ConvexOn ℝ Set.univ
        (fun y : ι → ℝ ↦ ∑ t : Fin k, evalMonomial (c t) (a t) (expVec y)) :=
    convexOn_univ_sum Finset.univ fun t _ ↦ convexOn_evalMonomial_expVec (hc t) (a t)
  have hfeq :
      (fun y : ι → ℝ ↦ f (expVec y)) =
        fun y : ι → ℝ ↦ ∑ t : Fin k, evalMonomial (c t) (a t) (expVec y) := by
    ext y
    exact hfa (expVec y) (isPositiveVec_expVec y)
  rwa [hfeq]

/-- **Posynomial Positivity Dichotomy**: on the strictly positive orthant `StrictPosOrthant ι`,
every posynomial is either identically zero or strictly positive everywhere. -/
theorem IsPosynomialFun.eq_zero_or_pos {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hf : IsPosynomialFun f) :
    (∀ x, IsPositiveVec x → f x = 0) ∨ (∀ x, IsPositiveVec x → 0 < f x) := by
  rcases hf with ⟨k, c, a, hc, hfa⟩
  by_cases hzero : ∀ t : Fin k, c t = 0
  · refine Or.inl fun x hx ↦ ?_
    rw [hfa x hx]
    exact Finset.sum_eq_zero fun t _ ↦ by simp [hzero t]
  · push Not at hzero
    rcases hzero with ⟨t₀, ht₀⟩
    have hct₀ : 0 < c t₀ := lt_of_le_of_ne (hc t₀) (Ne.symm ht₀)
    refine Or.inr fun x hx ↦ ?_
    rw [hfa x hx]
    have hpos₀ : 0 < evalMonomial (c t₀) (a t₀) x := evalMonomial_pos hct₀ (a t₀) hx
    have hle : evalMonomial (c t₀) (a t₀) x ≤ ∑ t : Fin k, evalMonomial (c t) (a t) x :=
      Finset.single_le_sum (fun t _ ↦ evalMonomial_nonneg (hc t) (a t) hx) (Finset.mem_univ t₀)
    exact lt_of_lt_of_le hpos₀ hle

/-- If a function vanishes at one strictly positive vector `x₀` and is nonzero at another strictly
positive vector `x₁`, then it cannot be a posynomial on `StrictPosOrthant ι`. -/
theorem not_isPosynomialFun_of_eq_zero_of_ne_zero {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → ℝ} {x₀ x₁ : ι → ℝ}
    (hx₀ : IsPositiveVec x₀) (hx₁ : IsPositiveVec x₁)
    (hf₀ : f x₀ = 0) (hf₁ : f x₁ ≠ 0) :
    ¬ IsPosynomialFun f := by
  intro hf
  rcases hf.eq_zero_or_pos with hzero | hpos
  · exact hf₁ (hzero x₁ hx₁)
  · exact (ne_of_gt (hpos x₀ hx₀)) hf₀

/-- **Canonical Difference-of-Posynomials Decomposition**: every signomial on
`StrictPosOrthant ι` can be written as the difference `f₁ x - f₂ x` of two nonnegative
posynomials `f₁` and `f₂`. -/
theorem IsSignomialFun.exists_posynomial_sub {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hf : IsSignomialFun f) :
    ∃ f₁ f₂ : (ι → ℝ) → ℝ,
      IsPosynomialFun f₁ ∧ IsPosynomialFun f₂ ∧
        (∀ x, IsPositiveVec x → 0 ≤ f₁ x) ∧
        (∀ x, IsPositiveVec x → 0 ≤ f₂ x) ∧
        ∀ x, IsPositiveVec x → f x = f₁ x - f₂ x := by
  rcases hf with ⟨k, c, a, hfa⟩
  let f₁ : (ι → ℝ) → ℝ := fun x ↦ ∑ t : Fin k, evalMonomial (max (c t) 0) (a t) x
  let f₂ : (ι → ℝ) → ℝ := fun x ↦ ∑ t : Fin k, evalMonomial (max (-c t) 0) (a t) x
  have hf₁ : IsPosynomialFun f₁ :=
    ⟨k, fun t ↦ max (c t) 0, a, fun t ↦ le_max_right (c t) 0, fun _ _ ↦ rfl⟩
  have hf₂ : IsPosynomialFun f₂ :=
    ⟨k, fun t ↦ max (-c t) 0, a, fun t ↦ le_max_right (-c t) 0, fun _ _ ↦ rfl⟩
  refine ⟨f₁, f₂, hf₁, hf₂,
    fun x hx ↦ hf₁.nonneg hx, fun x hx ↦ hf₂.nonneg hx, fun x hx ↦ ?_⟩
  rw [hfa x hx]
  simp only [f₁, f₂, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hmax : max (c t) 0 - max (-c t) 0 = c t := by
    rcases le_total 0 (c t) with hct | hct
    · rw [max_eq_left hct, max_eq_right (neg_nonpos.mpr hct), sub_zero]
    · rw [max_eq_right hct, max_eq_left (neg_nonneg.mpr hct), zero_sub, neg_neg]
  simp only [evalMonomial, ← sub_mul, hmax]

/-! ### 6. Two-Variable Separation Witness: A Nonnegative Signomial That Is Not a Posynomial -/

/-- The two-variable nonnegative polynomial `sqSubTwo x = (x 0 - x 1) ^ 2` on `Fin 2 → ℝ`. -/
@[expose] def sqSubTwo (x : Fin 2 → ℝ) : ℝ :=
  (x 0 - x 1) ^ 2

/-- Definitional expansion of `sqSubTwo`. -/
theorem sqSubTwo_def (x : Fin 2 → ℝ) :
    sqSubTwo x = (x 0 - x 1) ^ 2 := rfl

/-- Pointwise evaluation of `sqSubTwo`. -/
@[simp, grind =]
theorem sqSubTwo_apply (x : Fin 2 → ℝ) :
    sqSubTwo x = (x 0 - x 1) ^ 2 := rfl

/-- `sqSubTwo x = (x 0 - x 1) ^ 2` is a signomial on `StrictPosOrthant (Fin 2)`. -/
theorem isSignomialFun_sqSubTwo :
    IsSignomialFun sqSubTwo := by
  have h0 : IsSignomialFun (fun x : Fin 2 → ℝ ↦ x 0) :=
    (isMonomialFun_coord (0 : Fin 2)).isSignomialFun
  have h1 : IsSignomialFun (fun x : Fin 2 → ℝ ↦ x 1) :=
    (isMonomialFun_coord (1 : Fin 2)).isSignomialFun
  exact (h0.sub h1).pow 2

/-- `sqSubTwo x = (x 0 - x 1) ^ 2` is not a posynomial on `StrictPosOrthant (Fin 2)`, despite being
globally nonnegative and a signomial. -/
theorem not_isPosynomialFun_sqSubTwo :
    ¬ IsPosynomialFun sqSubTwo := by
  let x₀ : Fin 2 → ℝ := fun _ ↦ 1
  let x₁ : Fin 2 → ℝ := ![2, 1]
  have hx₀ : IsPositiveVec x₀ := isPositiveVec_const one_pos
  have hx₁ : IsPositiveVec x₁ := by
    intro i
    fin_cases i <;> norm_num [x₁]
  have hf₀ : sqSubTwo x₀ = 0 := by
    simp [sqSubTwo, x₀]
  have hf₁ : sqSubTwo x₁ ≠ 0 := by
    norm_num [sqSubTwo, x₁]
  exact not_isPosynomialFun_of_eq_zero_of_ne_zero hx₀ hx₁ hf₀ hf₁

end Optimization

end
