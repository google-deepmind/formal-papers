module

public import PaperLib.RingTheory.PowerSeries.OperatorLift
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.WellKnown

import Mathlib.Data.Nat.Cast.Field
import TauCeti.RingTheory.Derivation.TaylorExp
import TauCeti.RingTheory.PowerSeries.Exp.Basic
import TauCeti.RingTheory.PowerSeries.Rescale

/-!
# Module Formal Derivatives, Linear Initial Value Problems, and Order-Increasing Calculus

This module develops formal differential calculus and operator functional calculus on univariate
formal power series over modules and algebras:

1. **Module-valued formal derivative** (`PowerSeries.moduleDerivative`): degreewise formal
   differentiation $(d/dX F)_n = (n + 1) \cdot F_{n+1}$ on $M\llbracket X \rrbracket$, with
   constant-annihilation, linear-lift commutation, Cauchy-product Leibniz rule
   (`PowerSeries.moduleDerivative_liftBilinear`), and zero-derivative rigidity over
   $\mathbb{Q}$-modules (`PowerSeries.moduleDerivative_eq_zero_iff`,
   `PowerSeries.ext_of_moduleDerivative_eq`).
2. **Formal inhomogeneous linear initial value problems** (`PowerSeries.expEndoSeries`,
   `PowerSeries.phiOneEndoSeries`, `PowerSeries.existsUnique_moduleDerivative_sub_liftLinear_eq`):
   for any linear endomorphism $M \in \mathrm{End}_R(S)$ over a commutative $\mathbb{Q}$-algebra
   $R$, initial datum $s_0 \in S$, and forcing term $a \in S$, the initial value problem
   $s'(X) - M(s(X)) = a$, $s(0) = s_0$ admits a unique solution in $S\llbracket X \rrbracket$, given
   explicitly by $s(X) = \exp(X M)(s_0) + F(X M)(X a)$ where $F(u) = (e^u - 1)/u = \sum_{r \ge 0}
   u^r / (r + 1)!$.
3. **Exponential--trigonometric generating series** (`PowerSeries.phiOneSeries`,
   `PowerSeries.sincSeries`, `PowerSeries.cotDefectSeries`): universal power series identities in
   $R\llbracket X \rrbracket$ over Mathlib's `PowerSeries.sin` and `PowerSeries.cos`
   for $F(u) = (e^u - 1)/u$, $H(u) = \sin(u)/u$, and $G(u) = 1 - \frac{1}{2} u \cot(\frac{1}{2} u)
   = \frac{1}{12} u^2 + \frac{1}{720} u^4 + \cdots$, including Euler factorizations, low-degree
   coefficients, and the exact cotangent-defect cancellation identity.
4. **Order-increasing endomorphisms and derivation exponentials** (`PowerSeries.IsOrderIncreasing`,
   `PowerSeries.evalSeriesEndoAlgHom`, `PowerSeries.expDerivationAlgEquiv`): continuous formal
   functional calculus $R\llbracket X \rrbracket \to_R \mathrm{End}_R(M\llbracket X \rrbracket)$ at
   any order-increasing endomorphism $T$, parameter differentiation, and the
   $R\llbracket X \rrbracket$-algebra automorphism $\exp(D)$ of $A\llbracket X \rrbracket$ for an
   order-increasing derivation $D$.

## Main declarations

* `PowerSeries.moduleDerivative`, `PowerSeries.moduleDerivative_def`,
  `PowerSeries.moduleCoeff_moduleDerivative`, `PowerSeries.moduleDerivative_single_zero`,
  `PowerSeries.moduleDerivative_liftLinear`, `PowerSeries.moduleDerivative_liftBilinear`,
  `PowerSeries.moduleDerivative_eq_zero_iff`, `PowerSeries.ext_of_moduleDerivative_eq`.
* `PowerSeries.expEndoSeries`, `PowerSeries.phiOneEndoSeries`,
  `PowerSeries.moduleDerivative_expEndoSeries`, `PowerSeries.moduleDerivative_phiOneEndoSeries`,
  `PowerSeries.moduleDerivative_sub_liftLinear_expEndoSeries_add_phiOneEndoSeries`,
  `PowerSeries.existsUnique_moduleDerivative_sub_liftLinear_eq`.
* `PowerSeries.phiOneSeries`, `PowerSeries.X_mul_phiOneSeries`,
  `PowerSeries.exp_mul_rescale_neg_phiOneSeries`, `PowerSeries.sincSeries`,
  `PowerSeries.X_mul_sincSeries`, `PowerSeries.cotDefectSeries`,
  `PowerSeries.coeff_zero_cotDefectSeries`, `PowerSeries.coeff_one_cotDefectSeries`,
  `PowerSeries.coeff_two_cotDefectSeries`, `PowerSeries.coeff_three_cotDefectSeries`,
  `PowerSeries.coeff_four_cotDefectSeries`,
  `PowerSeries.rescale_half_exp_mul_rescale_neg_phiOneSeries`,
  `PowerSeries.one_sub_cotDefectSeries_add_mul_sincSeries`,
  `PowerSeries.one_sub_cotDefectSeries_sub_mul_sincSeries`,
  `PowerSeries.cotDefectSeries_cancellation`.
* `PowerSeries.IsOrderIncreasing`, `PowerSeries.evalSeriesEndo`,
  `PowerSeries.evalSeriesEndoAlgHom`, `PowerSeries.expDerivationAlgEquiv`.

## References

* K. -H. Rehren, *On the effect of derivative interactions in quantum field theory*,
  arXiv:2405.09168 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace PowerSeries

open Finset
open scoped Nat

/-! ### 1. Module-valued formal derivative -/

section ModuleDerivative

variable (R : Type*) {M N P : Type*} [CommSemiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

/-- The formal derivative `d/dX` on module-valued formal power series `M⟦X⟧`, sending
`∑ Fₙ Xⁿ` to `∑ (n + 1) • F_{n+1} Xⁿ`. -/
noncomputable def moduleDerivative : M⟦X⟧ →ₗ[R] M⟦X⟧ where
  toFun F := PowerSeries.mk fun n ↦ (n + 1) • moduleCoeff R (n + 1) F
  map_add' F G := ext_moduleCoeff R fun n ↦ by
    rw [map_add, moduleCoeff_mk, moduleCoeff_mk, moduleCoeff_mk, map_add, smul_add]
  map_smul' r F := ext_moduleCoeff R fun n ↦ by
    rw [map_smul, moduleCoeff_mk, moduleCoeff_mk, RingHom.id_apply, map_smul, smul_comm]

/-- Definitional expansion of `PowerSeries.moduleDerivative`. -/
theorem moduleDerivative_def (F : M⟦X⟧) :
    moduleDerivative R F = PowerSeries.mk fun n ↦ (n + 1) • moduleCoeff R (n + 1) F := rfl

@[simp, grind =]
theorem moduleCoeff_moduleDerivative (n : ℕ) (F : M⟦X⟧) :
    moduleCoeff R n (moduleDerivative R F) = (n + 1) • moduleCoeff R (n + 1) F := by
  rw [moduleDerivative_def, moduleCoeff_mk]

/-- Constant module-valued power series have zero formal derivative. -/
@[simp]
theorem moduleDerivative_single_zero (m : M) :
    moduleDerivative R (PowerSeries.mk fun n ↦ if n = 0 then m else 0) = 0 := by
  refine ext_moduleCoeff R fun n ↦ ?_
  rw [moduleCoeff_moduleDerivative, moduleCoeff_mk, map_zero]
  simp

/-- Formal differentiation commutes with coefficientwise lifting of linear maps. -/
theorem moduleDerivative_liftLinear (f : M →ₗ[R] N) (F : M⟦X⟧) :
    moduleDerivative R (liftLinear f F) = liftLinear f (moduleDerivative R F) := by
  refine ext_moduleCoeff R fun n ↦ ?_
  rw [moduleCoeff_moduleDerivative, moduleCoeff_liftLinear, moduleCoeff_liftLinear,
    moduleCoeff_moduleDerivative, map_nsmul]

/-- Product Leibniz rule for `PowerSeries.moduleDerivative` applied to the Cauchy product
`PowerSeries.liftBilinear B F G`. -/
theorem moduleDerivative_liftBilinear (B : M →ₗ[R] N →ₗ[R] P) (F : M⟦X⟧) (G : N⟦X⟧) :
    moduleDerivative R (liftBilinear B F G) =
      liftBilinear B (moduleDerivative R F) G + liftBilinear B F (moduleDerivative R G) := by
  refine ext_moduleCoeff R fun n ↦ ?_
  simp only [moduleCoeff_moduleDerivative, moduleCoeff_liftBilinear, map_add]
  have hsplit :
      (n + 1) • ∑ p ∈ antidiagonal (n + 1), B (moduleCoeff R p.1 F) (moduleCoeff R p.2 G) =
      ∑ p ∈ antidiagonal (n + 1), p.1 • B (moduleCoeff R p.1 F) (moduleCoeff R p.2 G) +
      ∑ p ∈ antidiagonal (n + 1), p.2 • B (moduleCoeff R p.1 F) (moduleCoeff R p.2 G) := by
    rw [← sum_add_distrib, smul_sum]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    rw [← add_smul, hp]
  rw [hsplit]
  congr 1
  · rw [← sum_filter_of_ne (p := fun p : ℕ × ℕ ↦ p.1 ≠ 0)
      (fun p _ hp h0 ↦ hp (by simp [h0]))]
    refine sum_nbij'
      (fun p ↦ (p.1 - 1, p.2))
      (fun q ↦ (q.1 + 1, q.2))
      (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_)
    · simp only [mem_filter, HasAntidiagonal.mem_antidiagonal] at hp ⊢; omega
    · simp only [mem_filter, HasAntidiagonal.mem_antidiagonal] at hq ⊢; omega
    · simp only [mem_filter, HasAntidiagonal.mem_antidiagonal] at hp
      exact Prod.ext (by omega) rfl
    · simp
    · simp only [mem_filter, HasAntidiagonal.mem_antidiagonal] at hp
      have hp1 : (p.1 - 1, p.2).1 + 1 = p.1 := by dsimp; omega
      rw [hp1, map_nsmul]
      rfl
  · rw [← sum_filter_of_ne (p := fun p : ℕ × ℕ ↦ p.2 ≠ 0)
      (fun p _ hp h0 ↦ hp (by simp [h0]))]
    refine sum_nbij'
      (fun p ↦ (p.1, p.2 - 1))
      (fun q ↦ (q.1, q.2 + 1))
      (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_)
    · simp only [mem_filter, HasAntidiagonal.mem_antidiagonal] at hp ⊢; omega
    · simp only [mem_filter, HasAntidiagonal.mem_antidiagonal] at hq ⊢; omega
    · simp only [mem_filter, HasAntidiagonal.mem_antidiagonal] at hp
      exact Prod.ext rfl (by omega)
    · simp
    · simp only [mem_filter, HasAntidiagonal.mem_antidiagonal] at hp
      have hp2 : (p.1, p.2 - 1).2 + 1 = p.2 := by dsimp; omega
      rw [hp2, map_nsmul]

end ModuleDerivative

section ModuleDerivativeRat

variable {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]

include R in
private lemma nsmul_succ_inj {n : ℕ} {x y : M} (h : (n + 1) • x = (n + 1) • y) : x = y := by
  have h1 : algebraMap ℚ R ((n + 1 : ℕ) : ℚ) • x = algebraMap ℚ R ((n + 1 : ℕ) : ℚ) • y := by
    simp only [map_natCast, Nat.cast_smul_eq_nsmul]
    exact h
  have h2 := congrArg (fun z : M ↦ algebraMap ℚ R ((n + 1 : ℕ) : ℚ)⁻¹ • z) h1
  have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hinv : algebraMap ℚ R ((n + 1 : ℕ) : ℚ)⁻¹ * algebraMap ℚ R ((n + 1 : ℕ) : ℚ) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hne, map_one]
  rw [smul_smul, smul_smul, hinv, one_smul, one_smul] at h2
  exact h2

/-- Over a `ℚ`-algebra, a module-valued formal power series has zero derivative iff it is
concentrated in degree `0`. -/
theorem moduleDerivative_eq_zero_iff (F : M⟦X⟧) :
    moduleDerivative R F = 0 ↔
      F = PowerSeries.mk fun n ↦ if n = 0 then moduleCoeff R 0 F else 0 := by
  constructor
  · intro hF
    refine ext_moduleCoeff R fun n ↦ ?_
    induction n with
    | zero => simp
    | succ n _ =>
      have hn : (n + 1) • moduleCoeff R (n + 1) F = 0 := by
        simpa using congrArg (moduleCoeff R n) hF
      rw [← smul_zero (n + 1)] at hn
      simpa using nsmul_succ_inj (R := R) hn
  · intro hF
    rw [hF, moduleDerivative_single_zero]

/-- Two module-valued formal power series over a `ℚ`-algebra with equal derivatives and equal
degree-`0` coefficients are identical. -/
theorem ext_of_moduleDerivative_eq {F G : M⟦X⟧}
    (hd : moduleDerivative R F = moduleDerivative R G)
    (h0 : moduleCoeff R 0 F = moduleCoeff R 0 G) : F = G := by
  refine ext_moduleCoeff R fun n ↦ ?_
  induction n with
  | zero => exact h0
  | succ n _ =>
    have hn : (n + 1) • moduleCoeff R (n + 1) F = (n + 1) • moduleCoeff R (n + 1) G := by
      simpa using congrArg (moduleCoeff R n) hd
    exact nsmul_succ_inj (R := R) hn

end ModuleDerivativeRat

/-! ### 2. Formal inhomogeneous linear initial value problems -/

section LinearIVP

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup S] [Module R S]

/-- Formal exponential evolution series `∑_{n ≥ 0} (1 / n!) M^n(s₀) X^n` for a linear
endomorphism `M : S →ₗ[R] S` and initial vector `s₀ : S`. -/
noncomputable def expEndoSeries (M : S →ₗ[R] S) (s₀ : S) : S⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R (n.factorial : ℚ)⁻¹ • (M ^ n) s₀

/-- Formal inhomogeneous Duhamel series `F(X M)(X a) = ∑_{r ≥ 0} (1 / (r + 1)!) M^r(a) X^{r+1}`
for a linear endomorphism `M : S →ₗ[R] S` and forcing vector `a : S`. -/
noncomputable def phiOneEndoSeries (M : S →ₗ[R] S) (a : S) : S⟦X⟧ :=
  PowerSeries.mk fun n ↦ match n with
    | 0 => 0
    | r + 1 => algebraMap ℚ R ((r + 1).factorial : ℚ)⁻¹ • (M ^ r) a

@[simp, grind =]
theorem moduleCoeff_expEndoSeries (M : S →ₗ[R] S) (s₀ : S) (n : ℕ) :
    moduleCoeff R n (expEndoSeries M s₀) =
      algebraMap ℚ R (n.factorial : ℚ)⁻¹ • (M ^ n) s₀ := by
  rw [expEndoSeries, moduleCoeff_mk]

@[simp, grind =]
theorem moduleCoeff_zero_phiOneEndoSeries (M : S →ₗ[R] S) (a : S) :
    moduleCoeff R 0 (phiOneEndoSeries M a) = 0 := by
  rw [phiOneEndoSeries, moduleCoeff_mk]

@[simp, grind =]
theorem moduleCoeff_succ_phiOneEndoSeries (M : S →ₗ[R] S) (a : S) (r : ℕ) :
    moduleCoeff R (r + 1) (phiOneEndoSeries M a) =
      algebraMap ℚ R ((r + 1).factorial : ℚ)⁻¹ • (M ^ r) a := by
  rw [phiOneEndoSeries, moduleCoeff_mk]

private lemma succ_nsmul_inv_factorial_smul (n : ℕ) (x : S) :
    (n + 1) • (algebraMap ℚ R ((n + 1).factorial : ℚ)⁻¹ • x) =
      algebraMap ℚ R (n.factorial : ℚ)⁻¹ • x := by
  rw [← Nat.cast_smul_eq_nsmul R (n + 1), ← map_natCast (algebraMap ℚ R) (n + 1), smul_smul,
    ← map_mul]
  congr 1
  refine RingHom.congr_arg _ ?_
  have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev, mul_comm ((n.factorial : ℚ)⁻¹),
    ← mul_assoc, mul_inv_cancel₀ hn1, one_mul]

/-- `expEndoSeries M s₀` satisfies the homogeneous formal differential equation
`s'(X) = M(s(X))`. -/
theorem moduleDerivative_expEndoSeries (M : S →ₗ[R] S) (s₀ : S) :
    moduleDerivative R (expEndoSeries M s₀) = liftLinear M (expEndoSeries M s₀) := by
  refine ext_moduleCoeff R fun n ↦ ?_
  rw [moduleCoeff_moduleDerivative, moduleCoeff_expEndoSeries,
    succ_nsmul_inv_factorial_smul (R := R),
    moduleCoeff_liftLinear, moduleCoeff_expEndoSeries, LinearMap.map_smul,
    ← mul_apply_eq_comp, ← pow_succ']

/-- `phiOneEndoSeries M a` satisfies the inhomogeneous formal differential equation
`s'(X) = M(s(X)) + a` with zero constant term. -/
theorem moduleDerivative_phiOneEndoSeries (M : S →ₗ[R] S) (a : S) :
    moduleDerivative R (phiOneEndoSeries M a) =
      liftLinear M (phiOneEndoSeries M a) + PowerSeries.mk fun n ↦ if n = 0 then a else 0 := by
  refine ext_moduleCoeff R fun n ↦ ?_
  cases n with
  | zero =>
    rw [moduleCoeff_moduleDerivative, moduleCoeff_succ_phiOneEndoSeries]
    simp
  | succ r =>
    rw [moduleCoeff_moduleDerivative, moduleCoeff_succ_phiOneEndoSeries,
      succ_nsmul_inv_factorial_smul (R := R) (r + 1), map_add, moduleCoeff_liftLinear,
      moduleCoeff_succ_phiOneEndoSeries, moduleCoeff_mk,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero r)), add_zero,
      LinearMap.map_smul, ← mul_apply_eq_comp, ← pow_succ']

/-- The explicit sum `expEndoSeries M s₀ + phiOneEndoSeries M a` solves the inhomogeneous formal
initial value problem `s'(X) - M(s(X)) = a` with `s(0) = s₀`. -/
theorem moduleDerivative_sub_liftLinear_expEndoSeries_add_phiOneEndoSeries
    (M : S →ₗ[R] S) (s₀ a : S) :
    let s := expEndoSeries M s₀ + phiOneEndoSeries M a
    moduleDerivative R s - liftLinear M s = (PowerSeries.mk fun n ↦ if n = 0 then a else 0) ∧
      moduleCoeff R 0 s = s₀ := by
  intro s
  refine ⟨?_, ?_⟩
  · rw [map_add, map_add, moduleDerivative_expEndoSeries, moduleDerivative_phiOneEndoSeries]
    abel
  · simp [s]

/-- Existence and uniqueness of the solution in `S⟦X⟧` to the inhomogeneous formal linear initial
value problem `s'(X) - M(s(X)) = a`, `s(0) = s₀`. -/
theorem existsUnique_moduleDerivative_sub_liftLinear_eq (M : S →ₗ[R] S) (s₀ a : S) :
    ∃! s : S⟦X⟧,
      moduleDerivative R s - liftLinear M s = (PowerSeries.mk fun n ↦ if n = 0 then a else 0) ∧
        moduleCoeff R 0 s = s₀ := by
  refine ⟨expEndoSeries M s₀ + phiOneEndoSeries M a,
    moduleDerivative_sub_liftLinear_expEndoSeries_add_phiOneEndoSeries M s₀ a, ?_⟩
  rintro s ⟨hode, h0⟩
  refine ext_of_moduleDerivative_eq (R := R) ?_ ?_
  · refine ext_moduleCoeff R fun n ↦ ?_
    induction n with
    | zero =>
      have hs := congrArg (moduleCoeff R 0) hode
      have hsol := congrArg (moduleCoeff R 0)
        (moduleDerivative_sub_liftLinear_expEndoSeries_add_phiOneEndoSeries M s₀ a).1
      simp only [map_sub, moduleCoeff_liftLinear] at hs hsol
      rw [h0] at hs
      rw [(moduleDerivative_sub_liftLinear_expEndoSeries_add_phiOneEndoSeries M s₀ a).2] at hsol
      exact sub_left_inj.mp (hs.trans hsol.symm)
    | succ n ih =>
      have hs := congrArg (moduleCoeff R (n + 1)) hode
      have hsol := congrArg (moduleCoeff R (n + 1))
        (moduleDerivative_sub_liftLinear_expEndoSeries_add_phiOneEndoSeries M s₀ a).1
      simp only [map_sub, moduleCoeff_liftLinear] at hs hsol
      have hsn : moduleCoeff R (n + 1) s =
          moduleCoeff R (n + 1) (expEndoSeries M s₀ + phiOneEndoSeries M a) := by
        have h1 : (n + 1) • moduleCoeff R (n + 1) s =
            (n + 1) • moduleCoeff R (n + 1) (expEndoSeries M s₀ + phiOneEndoSeries M a) := by
          simpa [moduleCoeff_moduleDerivative] using ih
        exact nsmul_succ_inj (R := R) h1
      rw [hsn] at hs
      exact sub_left_inj.mp (hs.trans hsol.symm)
  · rw [h0, (moduleDerivative_sub_liftLinear_expEndoSeries_add_phiOneEndoSeries M s₀ a).2]

end LinearIVP

/-! ### 3. Exponential--trigonometric generating series -/

section GeneratingSeries

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The entire divided exponential series `F(u) = (e^u - 1) / u = ∑_{r ≥ 0} u^r / (r + 1)!` in
`R⟦X⟧`. -/
noncomputable def phiOneSeries : R⟦X⟧ :=
  PowerSeries.mk fun r ↦ algebraMap ℚ R ((r + 1).factorial : ℚ)⁻¹

@[simp, grind =]
theorem coeff_phiOneSeries (r : ℕ) :
    coeff r (phiOneSeries R) = algebraMap ℚ R ((r + 1).factorial : ℚ)⁻¹ := by
  rw [phiOneSeries, coeff_mk]

@[simp]
theorem constantCoeff_phiOneSeries : constantCoeff (phiOneSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_phiOneSeries]
  simp

/-- `phiOneSeries R` is a unit in `R⟦X⟧`. -/
theorem isUnit_phiOneSeries : IsUnit (phiOneSeries R) :=
  isUnit_iff_constantCoeff.mpr (by simp)

/-- Fundamental identity `X * F(X) = exp(X) - 1` for `phiOneSeries R`. -/
theorem X_mul_phiOneSeries : X * phiOneSeries R = exp R - 1 := by
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_X_mul, map_sub, coeff_zero_eq_constantCoeff_apply,
      coeff_zero_eq_constantCoeff_apply, constantCoeff_exp, constantCoeff_one, sub_self]
  | succ r =>
    rw [coeff_succ_X_mul, coeff_phiOneSeries, map_sub, coeff_exp, coeff_one]
    simp

/-- Exponential reflection identity `exp(X) * F(-X) = F(X)`. -/
theorem exp_mul_rescale_neg_phiOneSeries :
    exp R * rescale (-1 : R) (phiOneSeries R) = phiOneSeries R := by
  refine X_mul_cancel ?_
  have h1 : (-X : R⟦X⟧) * rescale (-1 : R) (phiOneSeries R) =
      rescale (-1 : R) (X * phiOneSeries R) := by
    rw [map_mul, rescale_neg_one_X]
  have h2 : rescale (-1 : R) (X * phiOneSeries R) = rescale (-1 : R) (exp R) - 1 := by
    rw [X_mul_phiOneSeries, map_sub, map_one]
  calc
    X * (exp R * rescale (-1 : R) (phiOneSeries R))
      = -(exp R * ((-X : R⟦X⟧) * rescale (-1 : R) (phiOneSeries R))) := by ring
    _ = -(exp R * (rescale (-1 : R) (exp R) - 1)) := by rw [h1, h2]
    _ = exp R - (exp R * rescale (-1 : R) (exp R)) := by ring
    _ = exp R - 1 := by
      have hexp : exp R * rescale (-1 : R) (exp R) = 1 := by
        simpa using rescale_exp_mul_rescale_neg_exp (1 : R)
      rw [hexp]
    _ = X * phiOneSeries R := (X_mul_phiOneSeries R).symm

/-- Formal cardinal sine power series `H(X) = sin(X) / X = ∑_{k ≥ 0} (-1)^k X^{2k} / (2k + 1)!`. -/
noncomputable def sincSeries : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    if Even n then algebraMap ℚ R ((-1 : ℚ) ^ (n / 2) * (((n + 1).factorial : ℚ)⁻¹)) else 0

@[simp, grind =]
theorem coeff_sin (n : ℕ) :
    coeff n (sin R) =
      if Even n then 0 else algebraMap ℚ R ((-1 : ℚ) ^ (n / 2) / (n.factorial : ℚ)) := by
  rw [sin, coeff_mk]

@[simp, grind =]
theorem coeff_cos (n : ℕ) :
    coeff n (cos R) =
      if Even n then algebraMap ℚ R ((-1 : ℚ) ^ (n / 2) / (n.factorial : ℚ)) else 0 := by
  rw [cos, coeff_mk]

@[simp, grind =]
theorem coeff_sincSeries (n : ℕ) :
    coeff n (sincSeries R) =
      if Even n then algebraMap ℚ R ((-1 : ℚ) ^ (n / 2) * (((n + 1).factorial : ℚ)⁻¹)) else 0 := by
  rw [sincSeries, coeff_mk]

@[simp]
theorem constantCoeff_sincSeries : constantCoeff (sincSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_sincSeries]
  simp

@[simp]
theorem constantCoeff_cos : constantCoeff (cos R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_cos]
  simp

@[simp]
theorem constantCoeff_sin : constantCoeff (sin R) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_sin]
  simp

/-- `X * sincSeries R = sin R`. -/
theorem X_mul_sincSeries : X * sincSeries R = sin R := by
  ext n
  cases n with
  | zero => rw [coeff_zero_X_mul, coeff_zero_eq_constantCoeff_apply, constantCoeff_sin]
  | succ m =>
    rw [coeff_succ_X_mul, coeff_sincSeries, coeff_sin]
    by_cases hm : Even m
    · have hm1 : ¬ Even (m + 1) := Nat.not_even_iff_odd.mpr hm.add_one
      have hdiv : (m + 1) / 2 = m / 2 := by
        rcases hm with ⟨k, rfl⟩
        omega
      simp [hm, hm1, hdiv, div_eq_mul_inv]
    · have hm1 : Even (m + 1) := (Nat.not_even_iff_odd.mp hm).add_one
      simp [hm, hm1]

/-- `rescale a (sincSeries R)` is a unit in `R⟦X⟧` for any `a : R`. -/
theorem isUnit_rescale_sincSeries (a : R) : IsUnit (rescale a (sincSeries R)) :=
  isUnit_iff_constantCoeff.mpr (by simp)

/-- Euler's formal power series identity `exp(i X) = cos(X) + i * sin(X)` for any `i : R` with
`i ^ 2 = -1`. -/
theorem rescale_exp_eq_cos_add_smul_sin {i : R} (hi : i ^ 2 = -1) :
    rescale i (exp R) = cos R + i • sin R := by
  ext n
  rw [coeff_rescale, coeff_exp, map_add, coeff_cos, coeff_smul, coeff_sin, smul_eq_mul]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have heven : Even (2 * k) := ⟨k, two_mul k⟩
    have hdiv : (2 * k) / 2 = k := by omega
    simp only [heven, ↓reduceIte, mul_zero, add_zero, hdiv, div_eq_mul_inv, one_mul]
    rw [pow_mul, hi, map_mul, map_pow, map_neg, map_one]
  · have hnoteven : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
    have hdiv : (2 * k + 1) / 2 = k := by omega
    simp only [hnoteven, ↓reduceIte, zero_add, hdiv, div_eq_mul_inv, one_mul]
    rw [pow_add, pow_mul, hi, pow_one, map_mul, map_pow, map_neg, map_one]
    ring

/-- Half-angle exponential--divided-exponential identity
`exp((i / 2) X) * F(-i X) = H(X / 2)` for any `i : R` with `i ^ 2 = -1`. -/
theorem rescale_half_exp_mul_rescale_neg_phiOneSeries {i : R} (hi : i ^ 2 = -1) :
    rescale (i * algebraMap ℚ R (1 / 2)) (exp R) * rescale (-i) (phiOneSeries R) =
      rescale (algebraMap ℚ R (1 / 2)) (sincSeries R) := by
  refine X_mul_cancel ?_
  let half : R := algebraMap ℚ R (1 / 2)
  have htwo : (2 : R) * half = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
    norm_num
  have h1 : (-i • X : R⟦X⟧) * rescale (-i) (phiOneSeries R) =
      rescale (-i) (X * phiOneSeries R) := by
    rw [map_mul, rescale_X, Algebra.smul_def, C_eq_algebraMap]
  have h2 : rescale (-i) (X * phiOneSeries R) = rescale (-i) (exp R) - 1 := by
    rw [X_mul_phiOneSeries, map_sub, map_one]
  have h3 : rescale (i * half) (exp R) * rescale (-i) (exp R) =
      rescale (-(i * half)) (exp R) := by
    rw [exp_mul_exp_eq_exp_add]
    have hhalf2 : i * half + (-i) = -(i * half) := by
      calc
        i * half + (-i) = i * half - i * 1 := by ring
        _ = i * half - i * (2 * half) := by rw [htwo]
        _ = -(i * half) := by ring
    rw [hhalf2]
  have h4 : rescale (-(i * half)) (exp R) - rescale (i * half) (exp R) =
      (-2 * i) • rescale half (sin R) := by
    have hp := rescale_exp_eq_cos_add_smul_sin R hi
    have hm := rescale_exp_eq_cos_add_smul_sin R (i := -i) (by ring_nf; exact hi)
    have hcomp_p : rescale (i * half) (exp R) =
        rescale half (cos R) + i • rescale half (sin R) := by
      have hres : rescale half (rescale i (exp R)) = rescale (i * half) (exp R) :=
        rescale_rescale (exp R) i half
      rw [← hres, hp, map_add, rescale_smul]
    have hcomp_m : rescale (-(i * half)) (exp R) =
        rescale half (cos R) + (-i) • rescale half (sin R) := by
      have hres : rescale half (rescale (-i) (exp R)) = rescale (-(i * half)) (exp R) := by
        rw [rescale_rescale, neg_mul]
      rw [← hres, hm, map_add, rescale_smul]
    rw [hcomp_m, hcomp_p, add_sub_add_left_eq_sub, ← sub_smul]
    congr 1
    ring
  have h5 : (X : R⟦X⟧) * rescale half (sincSeries R) = (2 : R) • rescale half (sin R) := by
    have hs := congrArg (rescale half) (X_mul_sincSeries R)
    rw [map_mul, rescale_X, C_eq_algebraMap, ← Algebra.smul_def, smul_mul_assoc] at hs
    calc
      (X : R⟦X⟧) * rescale half (sincSeries R)
        = ((2 : R) * half) • (X * rescale half (sincSeries R)) := by rw [htwo, one_smul]
      _ = (2 : R) • (half • (X * rescale half (sincSeries R))) := by rw [smul_smul]
      _ = (2 : R) • rescale half (sin R) := by rw [← hs]
  have hmain : (-i) • (X * (rescale (i * half) (exp R) * rescale (-i) (phiOneSeries R))) =
      (-i) • (X * rescale half (sincSeries R)) := by
    calc
      (-i) • (X * (rescale (i * half) (exp R) * rescale (-i) (phiOneSeries R)))
        = rescale (i * half) (exp R) * ((-i • X : R⟦X⟧) * rescale (-i) (phiOneSeries R)) := by
          simp only [Algebra.smul_def]
          ring
      _ = rescale (i * half) (exp R) * (rescale (-i) (exp R) - 1) := by rw [h1, h2]
      _ = rescale (-(i * half)) (exp R) - rescale (i * half) (exp R) := by
          rw [mul_sub, mul_one, h3]
      _ = (-2 * i) • rescale half (sin R) := h4
      _ = (-i) • ((2 : R) • rescale half (sin R)) := by
          rw [smul_smul]; congr 1; ring
      _ = (-i) • (X * rescale half (sincSeries R)) := by rw [← h5]
  have hmul := congrArg (fun z : R⟦X⟧ ↦ i • z) hmain
  rw [smul_smul, smul_smul, show i * (-i) = 1 by linear_combination -hi, one_smul, one_smul] at hmul
  exact hmul

/-- The even formal power series `G(u) = 1 - (u / 2) * cot(u / 2) = 1 - cos(u / 2) / sinc(u / 2)
= (1 / 12) u^2 + (1 / 720) u^4 + ⋯` in `R⟦X⟧`. -/
noncomputable def cotDefectSeries : R⟦X⟧ :=
  1 - rescale (algebraMap ℚ R (1 / 2)) (cos R) *
    ↑(isUnit_rescale_sincSeries R (algebraMap ℚ R (1 / 2))).unit⁻¹

/-- Definitional formula for `PowerSeries.cotDefectSeries`. -/
theorem cotDefectSeries_def :
    cotDefectSeries R =
      1 - rescale (algebraMap ℚ R (1 / 2)) (cos R) *
        ↑(isUnit_rescale_sincSeries R (algebraMap ℚ R (1 / 2))).unit⁻¹ := rfl

/-- Clearing the `sinc(X / 2)` denominator in `1 - G(X)` yields `cos(X / 2)`. -/
theorem one_sub_cotDefectSeries_mul_sincSeries :
    (1 - cotDefectSeries R) * rescale (algebraMap ℚ R (1 / 2)) (sincSeries R) =
      rescale (algebraMap ℚ R (1 / 2)) (cos R) := by
  rw [cotDefectSeries_def, sub_sub_cancel, mul_assoc]
  have hu : (↑(isUnit_rescale_sincSeries R (algebraMap ℚ R (1 / 2))).unit⁻¹ : R⟦X⟧) *
      rescale (algebraMap ℚ R (1 / 2)) (sincSeries R) = 1 :=
    (isUnit_rescale_sincSeries R (algebraMap ℚ R (1 / 2))).unit.inv_mul
  rw [hu, mul_one]

/-- Clearing the `sinc(X / 2)` denominator in `G(X)` yields `sinc(X / 2) - cos(X / 2)`. -/
theorem cotDefectSeries_mul_sincSeries :
    cotDefectSeries R * rescale (algebraMap ℚ R (1 / 2)) (sincSeries R) =
      rescale (algebraMap ℚ R (1 / 2)) (sincSeries R) -
        rescale (algebraMap ℚ R (1 / 2)) (cos R) := by
  have h := one_sub_cotDefectSeries_mul_sincSeries R
  rw [sub_mul, one_mul] at h
  linear_combination -h

/-- `cotDefectSeries R` is an even formal power series (`G(-X) = G(X)`). -/
theorem rescale_neg_cotDefectSeries :
    rescale (-1 : R) (cotDefectSeries R) = cotDefectSeries R := by
  let half : R := algebraMap ℚ R (1 / 2)
  have heven_cos : rescale (-1 : R) (rescale half (cos R)) =
      rescale half (cos R) := by
    ext n
    simp only [coeff_rescale, coeff_cos]
    split_ifs with hn
    · rcases hn with ⟨k, rfl⟩
      rw [← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    · simp
  have heven_sinc : rescale (-1 : R) (rescale half (sincSeries R)) =
      rescale half (sincSeries R) := by
    ext n
    simp only [coeff_rescale, coeff_sincSeries]
    split_ifs with hn
    · rcases hn with ⟨k, rfl⟩
      rw [← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    · simp
  have hmul : (rescale (-1 : R) (cotDefectSeries R)) * rescale half (sincSeries R) =
      cotDefectSeries R * rescale half (sincSeries R) := by
    calc
      (rescale (-1 : R) (cotDefectSeries R)) * rescale half (sincSeries R)
        = (rescale (-1 : R) (cotDefectSeries R)) *
            rescale (-1 : R) (rescale half (sincSeries R)) := by rw [heven_sinc]
      _ = rescale (-1 : R) (cotDefectSeries R * rescale half (sincSeries R)) := by
            rw [← map_mul]
      _ = rescale (-1 : R) (rescale half (sincSeries R) - rescale half (cos R)) := by
            rw [cotDefectSeries_mul_sincSeries]
      _ = rescale half (sincSeries R) - rescale half (cos R) := by
            rw [map_sub, heven_sinc, heven_cos]
      _ = cotDefectSeries R * rescale half (sincSeries R) :=
            (cotDefectSeries_mul_sincSeries R).symm
  exact (isUnit_rescale_sincSeries R half).mul_right_cancel hmul

private lemma coeff_cotDefectSeries_eq_of_eq {n : ℕ}
    (h : ∑ p ∈ antidiagonal n, coeff p.1 (cotDefectSeries R) *
      coeff p.2 (rescale (algebraMap ℚ R (1 / 2)) (sincSeries R)) =
      coeff n (rescale (algebraMap ℚ R (1 / 2)) (sincSeries R) -
        rescale (algebraMap ℚ R (1 / 2)) (cos R))) :
    coeff n (cotDefectSeries R) =
      coeff n (rescale (algebraMap ℚ R (1 / 2)) (sincSeries R) -
        rescale (algebraMap ℚ R (1 / 2)) (cos R)) -
        ∑ p ∈ (antidiagonal n).erase (n, 0),
          coeff p.1 (cotDefectSeries R) *
            coeff p.2 (rescale (algebraMap ℚ R (1 / 2)) (sincSeries R)) := by
  have hmem : (n, 0) ∈ antidiagonal n := HasAntidiagonal.mem_antidiagonal.mpr (add_zero n)
  rw [← add_sum_erase (antidiagonal n) _ hmem] at h
  have h0 : coeff 0 (rescale (algebraMap ℚ R (1 / 2)) (sincSeries R)) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply]
    simp
  rw [h0, mul_one] at h
  exact eq_sub_of_add_eq h

private lemma cotDefect_coeff_step (n : ℕ) :
    coeff n (cotDefectSeries R) =
      coeff n (rescale (algebraMap ℚ R (1 / 2)) (sincSeries R) -
        rescale (algebraMap ℚ R (1 / 2)) (cos R)) -
        ∑ p ∈ (antidiagonal n).erase (n, 0),
          coeff p.1 (cotDefectSeries R) *
            coeff p.2 (rescale (algebraMap ℚ R (1 / 2)) (sincSeries R)) := by
  refine coeff_cotDefectSeries_eq_of_eq R ?_
  have h := congrArg (coeff n) (cotDefectSeries_mul_sincSeries R)
  rwa [coeff_mul] at h

@[simp]
theorem coeff_zero_cotDefectSeries : coeff 0 (cotDefectSeries R) = 0 := by
  rw [cotDefect_coeff_step R 0]
  simp

@[simp]
theorem coeff_one_cotDefectSeries : coeff 1 (cotDefectSeries R) = 0 := by
  rw [cotDefect_coeff_step R 1]
  have ha : (antidiagonal 1).erase (1, 0) = {(0, 1)} := by decide
  rw [ha, sum_singleton]
  simp

@[simp]
theorem coeff_two_cotDefectSeries :
    coeff 2 (cotDefectSeries R) = algebraMap ℚ R (1 / 12) := by
  rw [cotDefect_coeff_step R 2]
  have ha : (antidiagonal 2).erase (2, 0) = {(0, 2), (1, 1)} := by decide
  rw [ha, sum_insert (by decide), sum_singleton, coeff_zero_cotDefectSeries,
    coeff_one_cotDefectSeries]
  have heven2 : Even 2 := ⟨1, rfl⟩
  simp only [zero_mul, add_zero, sub_zero, map_sub, coeff_rescale, coeff_sincSeries,
    coeff_cos, heven2, ↓reduceIte]
  simp only [← map_pow, ← map_mul, ← map_sub]
  refine RingHom.congr_arg _ ?_
  simp [Nat.factorial]
  norm_num

@[simp]
theorem coeff_three_cotDefectSeries : coeff 3 (cotDefectSeries R) = 0 := by
  rw [cotDefect_coeff_step R 3]
  have ha : (antidiagonal 3).erase (3, 0) = {(0, 3), (1, 2), (2, 1)} := by decide
  rw [ha, sum_insert (by decide), sum_insert (by decide), sum_singleton,
    coeff_zero_cotDefectSeries, coeff_one_cotDefectSeries]
  have hodd3 : ¬ Even 3 := by decide
  have hodd1 : ¬ Even 1 := by decide
  simp [hodd3, hodd1]

@[simp]
theorem coeff_four_cotDefectSeries :
    coeff 4 (cotDefectSeries R) = algebraMap ℚ R (1 / 720) := by
  rw [cotDefect_coeff_step R 4]
  have ha : (antidiagonal 4).erase (4, 0) = {(0, 4), (1, 3), (2, 2), (3, 1)} := by decide
  rw [ha, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton,
    coeff_zero_cotDefectSeries, coeff_one_cotDefectSeries, coeff_two_cotDefectSeries,
    coeff_three_cotDefectSeries]
  have heven4 : Even 4 := ⟨2, rfl⟩
  have heven2 : Even 2 := ⟨1, rfl⟩
  simp only [zero_mul, zero_add, add_zero, map_sub, coeff_rescale, coeff_sincSeries,
    coeff_cos, heven4, heven2, ↓reduceIte]
  simp only [← map_pow, ← map_mul, ← map_sub]
  refine RingHom.congr_arg _ ?_
  simp [Nat.factorial]
  norm_num

/-- Positive cotangent-defect factorization `(1 - G(X) + (i / 2) X) * H(X / 2) = exp((i / 2) X)`. -/
theorem one_sub_cotDefectSeries_add_mul_sincSeries {i : R} (hi : i ^ 2 = -1) :
    (1 - cotDefectSeries R + (i * algebraMap ℚ R (1 / 2)) • X) *
        rescale (algebraMap ℚ R (1 / 2)) (sincSeries R) =
      rescale (i * algebraMap ℚ R (1 / 2)) (exp R) := by
  let half : R := algebraMap ℚ R (1 / 2)
  have htwo : (2 : R) * half = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
    norm_num
  have hsin : (X : R⟦X⟧) * rescale half (sincSeries R) =
      (2 : R) • rescale half (sin R) := by
    have hs := congrArg (rescale half) (X_mul_sincSeries R)
    rw [map_mul, rescale_X, C_eq_algebraMap, ← Algebra.smul_def, smul_mul_assoc] at hs
    calc
      (X : R⟦X⟧) * rescale half (sincSeries R)
        = ((2 : R) * half) • (X * rescale half (sincSeries R)) := by rw [htwo, one_smul]
      _ = (2 : R) • (half • (X * rescale half (sincSeries R))) := by rw [smul_smul]
      _ = (2 : R) • rescale half (sin R) := by rw [← hs]
  have hres : rescale half (rescale i (exp R)) = rescale (i * half) (exp R) :=
    rescale_rescale (exp R) i half
  rw [add_mul, one_sub_cotDefectSeries_mul_sincSeries, smul_mul_assoc, hsin, smul_smul,
    mul_assoc, mul_comm half 2, htwo, mul_one, ← hres, rescale_exp_eq_cos_add_smul_sin R hi,
    map_add, rescale_smul]

/-- Negative cotangent-defect factorization
`(1 - G(X) - (i / 2) X) * H(X / 2) = exp((-i / 2) X)`. -/
theorem one_sub_cotDefectSeries_sub_mul_sincSeries {i : R} (hi : i ^ 2 = -1) :
    (1 - cotDefectSeries R - (i * algebraMap ℚ R (1 / 2)) • X) *
        rescale (algebraMap ℚ R (1 / 2)) (sincSeries R) =
      rescale (-(i * algebraMap ℚ R (1 / 2))) (exp R) := by
  have hm := one_sub_cotDefectSeries_add_mul_sincSeries R (i := -i) (by ring_nf; exact hi)
  have hneg1 : (1 - cotDefectSeries R + ((-i) * algebraMap ℚ R (1 / 2)) • (X : R⟦X⟧)) =
      1 - cotDefectSeries R - (i * algebraMap ℚ R (1 / 2)) • X := by
    rw [neg_mul, neg_smul, ← sub_eq_add_neg]
  have hneg2 : (-(i * algebraMap ℚ R (1 / 2))) = (-i) * algebraMap ℚ R (1 / 2) := by ring
  rwa [hneg1, ← hneg2] at hm

/-- Universal algebraic cancellation identity for `cotDefectSeries`: if
`exp((i / 2) X) • L - exp((-i / 2) X) • K = H(X / 2) • D` in an `R⟦X⟧`-module `M`
(for `i : R` with `i ^ 2 = -1`), then
`L - K - D = G(X) • (L - K) - ((i / 2) • X) • (L + K)`. -/
theorem cotDefectSeries_cancellation {M : Type*} [AddCommGroup M] [Module R⟦X⟧ M]
    {i : R} (hi : i ^ 2 = -1) {L K D : M}
    (h : rescale (i * algebraMap ℚ R (1 / 2)) (exp R) • L -
        rescale (-(i * algebraMap ℚ R (1 / 2))) (exp R) • K =
      rescale (algebraMap ℚ R (1 / 2)) (sincSeries R) • D) :
    L - K - D =
      cotDefectSeries R • (L - K) - ((i * algebraMap ℚ R (1 / 2)) • (X : R⟦X⟧)) • (L + K) := by
  let half : R := algebraMap ℚ R (1 / 2)
  let Hhalf : R⟦X⟧ := rescale half (sincSeries R)
  have hHunit : IsUnit Hhalf := isUnit_rescale_sincSeries R half
  have hL : rescale (i * half) (exp R) • L =
      Hhalf • ((1 - cotDefectSeries R + (i * half) • X) • L) := by
    dsimp only [half, Hhalf]
    rw [← one_sub_cotDefectSeries_add_mul_sincSeries R hi, mul_comm _ (rescale _ _), mul_smul]
  have hK : rescale (-(i * half)) (exp R) • K =
      Hhalf • ((1 - cotDefectSeries R - (i * half) • X) • K) := by
    dsimp only [half, Hhalf]
    rw [← one_sub_cotDefectSeries_sub_mul_sincSeries R hi, mul_comm _ (rescale _ _), mul_smul]
  have hscaled : Hhalf •
      ((1 - cotDefectSeries R + (i * half) • X) • L -
        (1 - cotDefectSeries R - (i * half) • X) • K) =
      Hhalf • D := by
    rw [smul_sub, ← hL, ← hK]
    exact h
  have hcancel : (1 - cotDefectSeries R + (i * half) • (X : R⟦X⟧)) • L -
      (1 - cotDefectSeries R - (i * half) • (X : R⟦X⟧)) • K = D := by
    have hu : (↑hHunit.unit⁻¹ : R⟦X⟧) * Hhalf = 1 := hHunit.unit.inv_mul
    have hinv := congrArg (fun z : M ↦ (↑hHunit.unit⁻¹ : R⟦X⟧) • z) hscaled
    rw [smul_smul, smul_smul, hu, one_smul, one_smul] at hinv
    exact hinv
  have hexpand : (1 - cotDefectSeries R + (i * half) • (X : R⟦X⟧)) • L -
      (1 - cotDefectSeries R - (i * half) • (X : R⟦X⟧)) • K =
      (L - K) - cotDefectSeries R • (L - K) + ((i * half) • (X : R⟦X⟧)) • (L + K) := by
    simp only [add_smul, sub_smul, one_smul, smul_sub, smul_add]
    abel
  rw [hexpand] at hcancel
  rw [← hcancel]
  abel

end GeneratingSeries

/-! ### 4. Order-increasing endomorphisms and derivation exponentials -/

section OrderIncreasing

variable (R : Type*) {M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- An `R`-linear endomorphism `T` of `M⟦X⟧` is *order-increasing* if whenever a series `F`
vanishes in all degrees `< n`, `T F` vanishes in degree `n`. -/
def IsOrderIncreasing (T : M⟦X⟧ →ₗ[R] M⟦X⟧) : Prop :=
  ∀ (n : ℕ) (F : M⟦X⟧), (∀ k < n, moduleCoeff R k F = 0) → moduleCoeff R n (T F) = 0

theorem isOrderIncreasing_def (T : M⟦X⟧ →ₗ[R] M⟦X⟧) :
    IsOrderIncreasing R T ↔
      ∀ (n : ℕ) (F : M⟦X⟧), (∀ k < n, moduleCoeff R k F = 0) → moduleCoeff R n (T F) = 0 :=
  Iff.rfl

variable {R}

theorem IsOrderIncreasing.add {T₁ T₂ : M⟦X⟧ →ₗ[R] M⟦X⟧}
    (h₁ : IsOrderIncreasing R T₁) (h₂ : IsOrderIncreasing R T₂) :
    IsOrderIncreasing R (T₁ + T₂) := fun n F hF ↦ by
  simp [h₁ n F hF, h₂ n F hF]

theorem IsOrderIncreasing.smul (c : R) {T : M⟦X⟧ →ₗ[R] M⟦X⟧}
    (hT : IsOrderIncreasing R T) : IsOrderIncreasing R (c • T) := fun n F hF ↦ by
  simp [hT n F hF]

theorem IsOrderIncreasing.neg {R' M' : Type*} [CommRing R'] [AddCommGroup M'] [Module R' M']
    {T : M'⟦X⟧ →ₗ[R'] M'⟦X⟧} (hT : IsOrderIncreasing R' T) :
    IsOrderIncreasing R' (-T) := fun n F hF ↦ by
  simp [hT n F hF]

/-- Iterates `(T ^ r) F` of an order-increasing endomorphism vanish in all degrees `n < r`. -/
theorem IsOrderIncreasing.moduleCoeff_pow_eq_zero_of_lt {T : M⟦X⟧ →ₗ[R] M⟦X⟧}
    (hT : IsOrderIncreasing R T) :
    ∀ (r n : ℕ) (F : M⟦X⟧), n < r → moduleCoeff R n ((T ^ r) F) = 0
  | 0, n, _, hn => absurd hn (Nat.not_lt_zero n)
  | r + 1, n, F, hn => by
    rw [pow_succ', mul_apply_eq_comp]
    exact hT n ((T ^ r) F) fun k hk ↦
      hT.moduleCoeff_pow_eq_zero_of_lt r k F (lt_of_lt_of_le hk (Nat.lt_succ_iff.mp hn))

/-- Formal evaluation `P(T) = ∑_{r ≥ 0} coeff r P • T^r` of a scalar power series `P : R⟦X⟧` at an
endomorphism `T : M⟦X⟧ →ₗ[R] M⟦X⟧`. When `T` is order-increasing, the sum in degree `n` is
naturally truncated at `r ≤ n` and defines an `R`-algebra homomorphism. -/
noncomputable def evalSeriesEndo (P : R⟦X⟧) (T : M⟦X⟧ →ₗ[R] M⟦X⟧) : M⟦X⟧ →ₗ[R] M⟦X⟧ where
  toFun F := PowerSeries.mk fun n ↦
    ∑ r ∈ range (n + 1), coeff r P • moduleCoeff R n ((T ^ r) F)
  map_add' F G := ext_moduleCoeff R fun n ↦ by
    rw [map_add, moduleCoeff_mk, moduleCoeff_mk, moduleCoeff_mk, ← sum_add_distrib]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [map_add, map_add, smul_add]
  map_smul' c F := ext_moduleCoeff R fun n ↦ by
    rw [map_smul, moduleCoeff_mk, moduleCoeff_mk, RingHom.id_apply, smul_sum]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [map_smul, map_smul, smul_comm]

theorem evalSeriesEndo_def (P : R⟦X⟧) (T : M⟦X⟧ →ₗ[R] M⟦X⟧) (F : M⟦X⟧) :
    evalSeriesEndo P T F = PowerSeries.mk fun n ↦
      ∑ r ∈ range (n + 1), coeff r P • moduleCoeff R n ((T ^ r) F) := rfl

@[simp, grind =]
theorem moduleCoeff_evalSeriesEndo (P : R⟦X⟧) (T : M⟦X⟧ →ₗ[R] M⟦X⟧) (n : ℕ) (F : M⟦X⟧) :
    moduleCoeff R n (evalSeriesEndo P T F) =
      ∑ r ∈ range (n + 1), coeff r P • moduleCoeff R n ((T ^ r) F) := by
  rw [evalSeriesEndo_def, moduleCoeff_mk]

theorem IsOrderIncreasing.moduleCoeff_evalSeriesEndo_eq_sum_of_le
    {T : M⟦X⟧ →ₗ[R] M⟦X⟧} (hT : IsOrderIncreasing R T) (P : R⟦X⟧)
    {n N : ℕ} (hnN : n ≤ N) (F : M⟦X⟧) :
    moduleCoeff R n (evalSeriesEndo P T F) =
      ∑ r ∈ range (N + 1), coeff r P • moduleCoeff R n ((T ^ r) F) := by
  rw [moduleCoeff_evalSeriesEndo]
  refine sum_subset (range_mono (Nat.succ_le_succ hnN)) fun r _ hr ↦ ?_
  rw [mem_range, not_lt] at hr
  rw [hT.moduleCoeff_pow_eq_zero_of_lt r n F hr, smul_zero]

@[simp]
theorem evalSeriesEndo_zero (T : M⟦X⟧ →ₗ[R] M⟦X⟧) :
    evalSeriesEndo (0 : R⟦X⟧) T = 0 := by
  ext F
  refine ext_moduleCoeff R fun n ↦ ?_
  simp

@[simp]
theorem evalSeriesEndo_add (P Q : R⟦X⟧) (T : M⟦X⟧ →ₗ[R] M⟦X⟧) :
    evalSeriesEndo (P + Q) T = evalSeriesEndo P T + evalSeriesEndo Q T := by
  ext F
  refine ext_moduleCoeff R fun n ↦ ?_
  rw [LinearMap.add_apply, map_add, moduleCoeff_evalSeriesEndo, moduleCoeff_evalSeriesEndo,
    moduleCoeff_evalSeriesEndo, ← sum_add_distrib]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [map_add, add_smul]

@[simp]
theorem evalSeriesEndo_smul (c : R) (P : R⟦X⟧) (T : M⟦X⟧ →ₗ[R] M⟦X⟧) :
    evalSeriesEndo (c • P) T = c • evalSeriesEndo P T := by
  ext F
  refine ext_moduleCoeff R fun n ↦ ?_
  rw [LinearMap.smul_apply, map_smul, moduleCoeff_evalSeriesEndo, moduleCoeff_evalSeriesEndo,
    smul_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [coeff_smul, smul_eq_mul, mul_smul]

@[simp]
theorem evalSeriesEndo_one (T : M⟦X⟧ →ₗ[R] M⟦X⟧) :
    evalSeriesEndo (1 : R⟦X⟧) T = LinearMap.id := by
  ext F
  refine ext_moduleCoeff R fun n ↦ ?_
  rw [LinearMap.id_apply, moduleCoeff_evalSeriesEndo, sum_eq_single 0]
  · simp
  · intro r _ hr
    simp [coeff_one, hr]
  · simp

@[simp]
theorem evalSeriesEndo_X {T : M⟦X⟧ →ₗ[R] M⟦X⟧} (hT : IsOrderIncreasing R T) :
    evalSeriesEndo (X : R⟦X⟧) T = T := by
  ext F
  refine ext_moduleCoeff R fun n ↦ ?_
  rw [moduleCoeff_evalSeriesEndo]
  cases n with
  | zero =>
    simp [hT 0 F (fun k hk ↦ absurd hk (Nat.not_lt_zero k))]
  | succ m =>
    rw [sum_eq_single 1]
    · simp
    · intro r _ hr
      simp [coeff_X, hr]
    · simp

private lemma IsOrderIncreasing.moduleCoeff_congr_of_forall_lt {T : M⟦X⟧ →ₗ[R] M⟦X⟧}
    (hT : IsOrderIncreasing R T) {m : ℕ} {f g : M⟦X⟧}
    (hfg : ∀ k < m, moduleCoeff R k f = moduleCoeff R k g) :
    ∀ k < m, moduleCoeff R k (T f) = moduleCoeff R k (T g) := by
  let head : M⟦X⟧ := PowerSeries.mk fun k ↦ if k < m then moduleCoeff R k f else 0
  let tailF : M⟦X⟧ := PowerSeries.mk fun k ↦ if k < m then 0 else moduleCoeff R k f
  let tailG : M⟦X⟧ := PowerSeries.mk fun k ↦ if k < m then 0 else moduleCoeff R k g
  have hf : f = head + tailF := ext_moduleCoeff R fun k ↦ by
    simp only [head, tailF, map_add, moduleCoeff_mk]
    split_ifs <;> simp
  have hg : g = head + tailG := ext_moduleCoeff R fun k ↦ by
    simp only [head, tailG, map_add, moduleCoeff_mk]
    split_ifs with hk
    · simp [hfg k hk]
    · simp
  intro k hk
  have htf : moduleCoeff R k (T tailF) = 0 := hT k tailF fun j hj ↦ by
    simp [tailF, lt_trans hj hk]
  have htg : moduleCoeff R k (T tailG) = 0 := hT k tailG fun j hj ↦ by
    simp [tailG, lt_trans hj hk]
  rw [hf, hg, map_add, map_add, map_add, map_add, htf, htg]

private lemma IsOrderIncreasing.moduleCoeff_pow_congr_of_forall_lt {T : M⟦X⟧ →ₗ[R] M⟦X⟧}
    (hT : IsOrderIncreasing R T) :
    ∀ (r m : ℕ) {f g : M⟦X⟧}, (∀ k < m, moduleCoeff R k f = moduleCoeff R k g) →
      ∀ k < m, moduleCoeff R k ((T ^ r) f) = moduleCoeff R k ((T ^ r) g)
  | 0, _, _, _, hfg, k, hk => hfg k hk
  | r + 1, m, f, g, hfg, k, hk => by
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    exact hT.moduleCoeff_congr_of_forall_lt
      (hT.moduleCoeff_pow_congr_of_forall_lt r m hfg) k hk

/-- Multiplicativity `evalSeriesEndo (P * Q) T = (evalSeriesEndo P T).comp (evalSeriesEndo Q T)`
for any order-increasing endomorphism `T`. -/
theorem evalSeriesEndo_mul {T : M⟦X⟧ →ₗ[R] M⟦X⟧} (hT : IsOrderIncreasing R T)
    (P Q : R⟦X⟧) :
    evalSeriesEndo (P * Q) T = (evalSeriesEndo P T).comp (evalSeriesEndo Q T) := by
  ext F
  refine ext_moduleCoeff R fun n ↦ ?_
  rw [LinearMap.comp_apply, moduleCoeff_evalSeriesEndo, moduleCoeff_evalSeriesEndo]
  let Gtrunc : M⟦X⟧ := ∑ s ∈ range (n + 1), coeff s Q • ((T ^ s) F)
  have hdiff : ∀ k < n + 1,
      moduleCoeff R k (evalSeriesEndo Q T F) = moduleCoeff R k Gtrunc := by
    intro k hk
    rw [hT.moduleCoeff_evalSeriesEndo_eq_sum_of_le Q (Nat.lt_succ_iff.mp hk) F]
    simp [Gtrunc]
  have htrunc : ∀ r : ℕ, moduleCoeff R n ((T ^ r) (evalSeriesEndo Q T F)) =
      moduleCoeff R n ((T ^ r) Gtrunc) := fun r ↦
    hT.moduleCoeff_pow_congr_of_forall_lt r (n + 1) hdiff n (Nat.lt_succ_self n)
  calc
    ∑ m ∈ range (n + 1), coeff m (P * Q) • moduleCoeff R n ((T ^ m) F)
      = ∑ m ∈ range (n + 1),
          (∑ rs ∈ antidiagonal m, coeff rs.1 P * coeff rs.2 Q) • moduleCoeff R n ((T ^ m) F) := by
          refine sum_congr rfl fun m _ ↦ ?_
          rw [coeff_mul]
    _ = ∑ m ∈ range (n + 1), ∑ rs ∈ antidiagonal m,
          coeff rs.1 P • (coeff rs.2 Q • moduleCoeff R n ((T ^ (rs.1 + rs.2)) F)) := by
          refine sum_congr rfl fun m _ ↦ ?_
          rw [sum_smul]
          refine sum_congr rfl fun rs hrs ↦ ?_
          rw [HasAntidiagonal.mem_antidiagonal] at hrs
          rw [hrs, mul_smul]
    _ = ∑ x ∈ (range (n + 1)).sigma antidiagonal,
          coeff x.2.1 P • (coeff x.2.2 Q • moduleCoeff R n ((T ^ (x.2.1 + x.2.2)) F)) := by
          exact sum_sigma' (range (n + 1)) antidiagonal
            (fun _ rs ↦ coeff rs.1 P • (coeff rs.2 Q • moduleCoeff R n ((T ^ (rs.1 + rs.2)) F)))
    _ = ∑ x ∈ (range (n + 1) ×ˢ range (n + 1)).filter (fun rs : ℕ × ℕ ↦ rs.1 + rs.2 < n + 1),
          coeff x.1 P • (coeff x.2 Q • moduleCoeff R n ((T ^ (x.1 + x.2)) F)) := by
          refine sum_nbij'
            (fun x ↦ (x.2.1, x.2.2))
            (fun rs ↦ ⟨rs.1 + rs.2, rs⟩)
            (fun x hx ↦ ?_) (fun rs hrs ↦ ?_) (fun x hx ↦ ?_) (fun rs hrs ↦ ?_)
            (fun _ _ ↦ rfl)
          · simp only [mem_sigma, mem_range, HasAntidiagonal.mem_antidiagonal] at hx
            simp only [mem_filter, mem_product, mem_range]
            omega
          · simp only [mem_filter, mem_product, mem_range] at hrs
            simp only [mem_sigma, mem_range, HasAntidiagonal.mem_antidiagonal]
            exact ⟨hrs.2, trivial⟩
          · simp only [mem_sigma, mem_range, HasAntidiagonal.mem_antidiagonal] at hx
            exact Sigma.ext hx.2 (heq_of_eq rfl)
          · simp
    _ = ∑ r ∈ range (n + 1), ∑ s ∈ range (n + 1),
          coeff r P • (coeff s Q • moduleCoeff R n ((T ^ (r + s)) F)) := by
          rw [← sum_product']
          refine sum_filter_of_ne fun rs _ hrs ↦ ?_
          by_contra hlt
          rw [hT.moduleCoeff_pow_eq_zero_of_lt (rs.1 + rs.2) n F (by omega), smul_zero,
            smul_zero] at hrs
          exact hrs rfl
    _ = ∑ r ∈ range (n + 1), coeff r P • moduleCoeff R n ((T ^ r) Gtrunc) := by
          refine sum_congr rfl fun r _ ↦ ?_
          simp only [Gtrunc, map_sum, smul_sum]
          refine sum_congr rfl fun s _ ↦ ?_
          rw [map_smul, map_smul, ← mul_apply_eq_comp, ← pow_add]
    _ = ∑ r ∈ range (n + 1), coeff r P • moduleCoeff R n ((T ^ r) (evalSeriesEndo Q T F)) := by
          refine sum_congr rfl fun r _ ↦ ?_
          rw [htrunc r]

/-- Formal functional calculus `P ↦ P(T)` at an order-increasing endomorphism `T : M⟦X⟧ →ₗ[R] M⟦X⟧`,
bundled as an `R`-algebra homomorphism `R⟦X⟧ →ₐ[R] Module.End R (M⟦X⟧)`. -/
noncomputable def evalSeriesEndoAlgHom (T : M⟦X⟧ →ₗ[R] M⟦X⟧) (hT : IsOrderIncreasing R T) :
    R⟦X⟧ →ₐ[R] Module.End R (M⟦X⟧) where
  toFun P := evalSeriesEndo P T
  map_one' := evalSeriesEndo_one T
  map_mul' := evalSeriesEndo_mul hT
  map_zero' := evalSeriesEndo_zero T
  map_add' P Q := evalSeriesEndo_add P Q T
  commutes' r := by
    rw [← mul_one ((algebraMap R R⟦X⟧) r), ← Algebra.smul_def, evalSeriesEndo_smul,
      evalSeriesEndo_one, Algebra.algebraMap_eq_smul_one]
    rfl

@[simp]
theorem evalSeriesEndoAlgHom_apply (T : M⟦X⟧ →ₗ[R] M⟦X⟧) (hT : IsOrderIncreasing R T)
    (P : R⟦X⟧) :
    evalSeriesEndoAlgHom T hT P = evalSeriesEndo P T := rfl

end OrderIncreasing

section OrderIncreasingRat

variable {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]

/-- For an order-increasing endomorphism `T` of `M⟦X⟧`, the formal exponential series
`expEndoSeries T F ∈ (M⟦X⟧)⟦t⟧` evaluates at any scalar `t : R` in degree `n` to
`evalSeriesEndo (rescale t (exp R)) T F`. -/
theorem moduleCoeff_expEndoSeries_eq_evalSeriesEndo (T : M⟦X⟧ →ₗ[R] M⟦X⟧)
    (_hT : IsOrderIncreasing R T) (F : M⟦X⟧) (t : R) (n : ℕ) :
    moduleCoeff R n (evalSeriesEndo (rescale t (exp R)) T F) =
      ∑ r ∈ range (n + 1), t ^ r • moduleCoeff R n (moduleCoeff R r (expEndoSeries T F)) := by
  rw [moduleCoeff_evalSeriesEndo]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [coeff_rescale, coeff_exp, moduleCoeff_expEndoSeries, one_div, map_smul, smul_smul, mul_comm]

/-- For an order-increasing endomorphism `T` of `M⟦X⟧` and `a : M⟦X⟧`, the inhomogeneous
Duhamel series `phiOneEndoSeries T a ∈ (M⟦X⟧)⟦t⟧` evaluates at `t : R` in degree `n` to
`t • evalSeriesEndo (rescale t (phiOneSeries R)) T a`. -/
theorem moduleCoeff_phiOneEndoSeries_eq_evalSeriesEndo (T : M⟦X⟧ →ₗ[R] M⟦X⟧)
    (_hT : IsOrderIncreasing R T) (a : M⟦X⟧) (t : R) (n : ℕ) :
    moduleCoeff R n (t • evalSeriesEndo (rescale t (phiOneSeries R)) T a) =
      ∑ r ∈ range (n + 1),
        t ^ (r + 1) • moduleCoeff R n (moduleCoeff R (r + 1) (phiOneEndoSeries T a)) := by
  rw [map_smul, moduleCoeff_evalSeriesEndo, smul_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [coeff_rescale, coeff_phiOneSeries, moduleCoeff_succ_phiOneEndoSeries, pow_succ',
    map_smul, smul_smul, smul_smul]
  congr 1
  ring

/-- If `T : M⟦X⟧ →ₗ[R] M⟦X⟧` is order-increasing, then `evalSeriesEndo (exp R) T` and
`evalSeriesEndo (rescale (-1) (exp R)) T` are mutually inverse linear automorphisms of `M⟦X⟧`. -/
theorem evalSeriesEndo_exp_comp_neg {T : M⟦X⟧ →ₗ[R] M⟦X⟧} (hT : IsOrderIncreasing R T) :
    (evalSeriesEndo (exp R) T).comp (evalSeriesEndo (rescale (-1 : R) (exp R)) T) =
      LinearMap.id := by
  have h1 : exp R * rescale (-1 : R) (exp R) = 1 := by
    simpa using rescale_exp_mul_rescale_neg_exp (1 : R)
  rw [← evalSeriesEndo_mul hT, h1, evalSeriesEndo_one]

/-- Exponential reflection identity at an order-increasing endomorphism `T`:
`evalSeriesEndo (exp R) T ∘ evalSeriesEndo (rescale (-1) (phiOneSeries R)) T =
  evalSeriesEndo (phiOneSeries R) T`. -/
theorem evalSeriesEndo_exp_comp_neg_phiOneSeries {T : M⟦X⟧ →ₗ[R] M⟦X⟧}
    (hT : IsOrderIncreasing R T) :
    (evalSeriesEndo (exp R) T).comp (evalSeriesEndo (rescale (-1 : R) (phiOneSeries R)) T) =
      evalSeriesEndo (phiOneSeries R) T := by
  rw [← evalSeriesEndo_mul hT, exp_mul_rescale_neg_phiOneSeries R]

end OrderIncreasingRat

section DerivationExponential

variable {R A : Type*} [CommRing R] [Algebra ℚ R] [CommRing A] [Algebra R A]

omit [Algebra ℚ R] in
private lemma neg_linearMap_pow {M : Type*} [AddCommGroup M] [Module R M]
    (T : M →ₗ[R] M) : ∀ r : ℕ, (-T) ^ r = (-1 : R) ^ r • T ^ r
  | 0 => by simp
  | r + 1 => by
    rw [pow_succ, pow_succ, neg_linearMap_pow T r, ← neg_one_smul R T, smul_mul_smul_comm]
    congr 1

/-- Restrict an `R⟦X⟧`-linear derivation on `A⟦X⟧` to an `R`-linear endomorphism of `A⟦X⟧`. -/
def restrictDerivationLinear (D : Derivation R⟦X⟧ A⟦X⟧ A⟦X⟧) : A⟦X⟧ →ₗ[R] A⟦X⟧ where
  toFun := D
  map_add' := D.map_add
  map_smul' r f := by
    have hcr : (algebraMap R A⟦X⟧ r : A⟦X⟧) = algebraMap R⟦X⟧ A⟦X⟧ (C r) := by
      rw [IsScalarTower.algebraMap_apply R A A⟦X⟧ r, ← C_eq_algebraMap,
        ← map_C (algebraMap R A) r]
      rfl
    rw [RingHom.id_apply, Algebra.smul_def, hcr, ← Algebra.smul_def, D.map_smul,
      Algebra.smul_def, ← hcr, ← Algebra.smul_def]

/-- For an order-increasing `R⟦X⟧`-derivation `D : Derivation R⟦X⟧ A⟦X⟧ A⟦X⟧`, the formal
exponential `evalSeriesEndo (exp R) (restrictDerivationLinear D)` preserves multiplication on
`A⟦X⟧`. -/
theorem evalSeriesEndo_exp_mul (D : Derivation R⟦X⟧ A⟦X⟧ A⟦X⟧)
    (hD : IsOrderIncreasing R (restrictDerivationLinear D)) (F G : A⟦X⟧) :
    evalSeriesEndo (exp R) (restrictDerivationLinear D) (F * G) =
      evalSeriesEndo (exp R) (restrictDerivationLinear D) F *
        evalSeriesEndo (exp R) (restrictDerivationLinear D) G := by
  let T : A⟦X⟧ →ₗ[R] A⟦X⟧ := restrictDerivationLinear D
  have : Algebra ℚ A⟦X⟧ := RestrictScalars.algebra ℚ R A⟦X⟧
  ext n
  rw [← moduleCoeff_eq_coeff (R := R), moduleCoeff_evalSeriesEndo, coeff_mul]
  have hterm (r : ℕ) :
      coeff r (exp R) • (((T ^ r) (F * G)).coeff n) =
        ∑ ij ∈ antidiagonal r,
          (((ij.1 ! : ℚ)⁻¹ • (D^[ij.1] F)) * ((ij.2 ! : ℚ)⁻¹ • (D^[ij.2] G))).coeff n := by
    have hpow : (T ^ r) (F * G) = D^[r] (F * G) := by
      induction r with
      | zero => simp
      | succ r ih => rw [pow_succ', mul_apply_eq_comp, Function.iterate_succ_apply', ← ih]; rfl
    rw [hpow, coeff_exp, one_div, ← coeff_smul, IsScalarTower.algebraMap_smul (R := ℚ) (A := R),
      D.inv_factorial_smul_iterate_apply_mul r F G, map_sum]
  have hsingle (k : ℕ) (H : A⟦X⟧) :
      coeff k (exp R) • ((T ^ k) H) = (k ! : ℚ)⁻¹ • (D^[k] H) := by
    have hpow : (T ^ k) H = D^[k] H := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', mul_apply_eq_comp, Function.iterate_succ_apply', ← ih]; rfl
    rw [hpow, coeff_exp, one_div, IsScalarTower.algebraMap_smul (R := ℚ) (A := R)]
  calc
    ∑ r ∈ range (n + 1), coeff r (exp R) • moduleCoeff R n ((T ^ r) (F * G))
      = ∑ r ∈ range (n + 1), ∑ ij ∈ antidiagonal r,
          (((ij.1 ! : ℚ)⁻¹ • (D^[ij.1] F)) * ((ij.2 ! : ℚ)⁻¹ • (D^[ij.2] G))).coeff n := by
          refine sum_congr rfl fun r _ ↦ hterm r
    _ = ∑ x ∈ (range (n + 1)).sigma antidiagonal,
          (((x.2.1 ! : ℚ)⁻¹ • (D^[x.2.1] F)) * ((x.2.2 ! : ℚ)⁻¹ • (D^[x.2.2] G))).coeff n := by
          exact sum_sigma' (range (n + 1)) antidiagonal
            (fun _ ij ↦ (((ij.1 ! : ℚ)⁻¹ • (D^[ij.1] F)) *
              ((ij.2 ! : ℚ)⁻¹ • (D^[ij.2] G))).coeff n)
    _ = ∑ x ∈ (range (n + 1) ×ˢ range (n + 1)).filter (fun ij : ℕ × ℕ ↦ ij.1 + ij.2 < n + 1),
          (((x.1 ! : ℚ)⁻¹ • (D^[x.1] F)) * ((x.2 ! : ℚ)⁻¹ • (D^[x.2] G))).coeff n := by
          refine sum_nbij'
            (fun x ↦ (x.2.1, x.2.2))
            (fun ij ↦ ⟨ij.1 + ij.2, ij⟩)
            (fun x hx ↦ ?_) (fun rs hrs ↦ ?_) (fun x hx ↦ ?_) (fun rs hrs ↦ ?_)
            (fun _ _ ↦ rfl)
          · simp only [mem_sigma, mem_range, HasAntidiagonal.mem_antidiagonal] at hx
            simp only [mem_filter, mem_product, mem_range]
            omega
          · simp only [mem_filter, mem_product, mem_range] at hrs
            simp only [mem_sigma, mem_range, HasAntidiagonal.mem_antidiagonal]
            exact ⟨hrs.2, trivial⟩
          · simp only [mem_sigma, mem_range, HasAntidiagonal.mem_antidiagonal] at hx
            exact Sigma.ext hx.2 (heq_of_eq rfl)
          · simp
    _ = ∑ r₁ ∈ range (n + 1), ∑ r₂ ∈ range (n + 1),
          (((r₁ ! : ℚ)⁻¹ • (D^[r₁] F)) * ((r₂ ! : ℚ)⁻¹ • (D^[r₂] G))).coeff n := by
          rw [← sum_product']
          refine sum_filter_of_ne fun ij _ hij ↦ ?_
          by_contra hlt
          have hzero : (((ij.1 ! : ℚ)⁻¹ • (D^[ij.1] F)) *
              ((ij.2 ! : ℚ)⁻¹ • (D^[ij.2] G))).coeff n = 0 := by
            rw [coeff_mul]
            refine sum_eq_zero fun ab hab ↦ ?_
            rw [HasAntidiagonal.mem_antidiagonal] at hab
            have hlt' : ab.1 < ij.1 ∨ ab.2 < ij.2 := by omega
            rcases hlt' with h1 | h2
            · have hz := hD.moduleCoeff_pow_eq_zero_of_lt ij.1 ab.1 F h1
              have h0 : (coeff ab.1) ((ij.1 ! : ℚ)⁻¹ • (D^[ij.1] F)) = 0 := by
                rw [← moduleCoeff_eq_coeff (R := R), ← hsingle ij.1 F,
                  (moduleCoeff R ab.1).map_smul _ _, hz, smul_zero]
              rw [h0, zero_mul]
            · have hz := hD.moduleCoeff_pow_eq_zero_of_lt ij.2 ab.2 G h2
              have h0 : (coeff ab.2) ((ij.2 ! : ℚ)⁻¹ • (D^[ij.2] G)) = 0 := by
                rw [← moduleCoeff_eq_coeff (R := R), ← hsingle ij.2 G,
                  (moduleCoeff R ab.2).map_smul _ _, hz, smul_zero]
              rw [h0, mul_zero]
          exact hij hzero
    _ = ∑ ab ∈ antidiagonal n,
          (∑ r₁ ∈ range (n + 1), ((r₁ ! : ℚ)⁻¹ • (D^[r₁] F)).coeff ab.1) *
            (∑ r₂ ∈ range (n + 1), ((r₂ ! : ℚ)⁻¹ • (D^[r₂] G)).coeff ab.2) := by
          simp_rw [coeff_mul]
          have hswap : ∀ r₁ ∈ range (n + 1),
              (∑ r₂ ∈ range (n + 1), ∑ ab ∈ antidiagonal n,
                ((r₁ ! : ℚ)⁻¹ • (D^[r₁] F)).coeff ab.1 *
                  ((r₂ ! : ℚ)⁻¹ • (D^[r₂] G)).coeff ab.2) =
              ∑ ab ∈ antidiagonal n, ∑ r₂ ∈ range (n + 1),
                ((r₁ ! : ℚ)⁻¹ • (D^[r₁] F)).coeff ab.1 *
                  ((r₂ ! : ℚ)⁻¹ • (D^[r₂] G)).coeff ab.2 := fun r₁ _ ↦ sum_comm
          rw [sum_congr rfl hswap, sum_comm]
          refine sum_congr rfl fun ab _ ↦ ?_
          simp only [sum_mul, mul_sum]
          exact sum_comm
    _ = ∑ ab ∈ antidiagonal n,
          (evalSeriesEndo (exp R) T F).coeff ab.1 * (evalSeriesEndo (exp R) T G).coeff ab.2 := by
          refine sum_congr rfl fun ab hab ↦ ?_
          rw [HasAntidiagonal.mem_antidiagonal] at hab
          have hab1 : ab.1 ≤ n := by omega
          have hab2 : ab.2 ≤ n := by omega
          have h1 : (evalSeriesEndo (exp R) T F).coeff ab.1 =
              ∑ r₁ ∈ range (n + 1), ((r₁ ! : ℚ)⁻¹ • (D^[r₁] F)).coeff ab.1 := by
            rw [← moduleCoeff_eq_coeff (R := R),
              hD.moduleCoeff_evalSeriesEndo_eq_sum_of_le (exp R) hab1 F]
            refine sum_congr rfl fun r₁ _ ↦ ?_
            rw [← (moduleCoeff R ab.1).map_smul _ _, hsingle r₁ F, moduleCoeff_eq_coeff]
          have h2 : (evalSeriesEndo (exp R) T G).coeff ab.2 =
              ∑ r₂ ∈ range (n + 1), ((r₂ ! : ℚ)⁻¹ • (D^[r₂] G)).coeff ab.2 := by
            rw [← moduleCoeff_eq_coeff (R := R),
              hD.moduleCoeff_evalSeriesEndo_eq_sum_of_le (exp R) hab2 G]
            refine sum_congr rfl fun r₂ _ ↦ ?_
            rw [← (moduleCoeff R ab.2).map_smul _ _, hsingle r₂ G, moduleCoeff_eq_coeff]
          rw [h1, h2]

/-- For an order-increasing `R⟦X⟧`-derivation `D : Derivation R⟦X⟧ A⟦X⟧ A⟦X⟧`, the formal
exponential `exp(D)` is an `R⟦X⟧`-algebra automorphism of `A⟦X⟧` with inverse `exp(-D)`. -/
noncomputable def expDerivationAlgEquiv (D : Derivation R⟦X⟧ A⟦X⟧ A⟦X⟧)
    (hD : IsOrderIncreasing R (restrictDerivationLinear D)) :
    A⟦X⟧ ≃ₐ[R⟦X⟧] A⟦X⟧ :=
  let T : A⟦X⟧ →ₗ[R] A⟦X⟧ := restrictDerivationLinear D
  have hcomm : ∀ (c : R⟦X⟧) (F : A⟦X⟧),
      evalSeriesEndo (exp R) T (c • F) = c • evalSeriesEndo (exp R) T F := by
    intro c F
    rw [Algebra.smul_def, Algebra.smul_def, evalSeriesEndo_exp_mul D hD (algebraMap R⟦X⟧ A⟦X⟧ c) F]
    congr 1
    rw [Algebra.algebraMap_eq_smul_one c]
    ext m
    rw [← moduleCoeff_eq_coeff (R := R), moduleCoeff_evalSeriesEndo, sum_eq_single 0]
    · simp [Algebra.smul_def, moduleCoeff_eq_coeff]
    · intro r _ hr
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
      have hDc1 : T (c • (1 : A⟦X⟧)) = 0 := by
        change D (c • (1 : A⟦X⟧)) = 0
        rw [D.map_smul, D.map_one_eq_zero, smul_zero]
      rw [pow_succ, mul_apply_eq_comp, hDc1, map_zero, map_zero, smul_zero]
    · simp
  have hneg_eq : evalSeriesEndo (exp R) (-T) = evalSeriesEndo (rescale (-1 : R) (exp R)) T := by
    ext F n
    rw [← moduleCoeff_eq_coeff (R := R), ← moduleCoeff_eq_coeff (R := R),
      moduleCoeff_evalSeriesEndo, moduleCoeff_evalSeriesEndo]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [neg_linearMap_pow, LinearMap.smul_apply, map_smul, smul_smul, coeff_rescale,
      mul_comm (coeff r (exp R)), ← smul_smul]
  have h1 : exp R * rescale (-1 : R) (exp R) = 1 := by
    simpa using rescale_exp_mul_rescale_neg_exp (1 : R)
  { toFun := evalSeriesEndo (exp R) T
    invFun := evalSeriesEndo (exp R) (-T)
    left_inv := fun F ↦ by
      rw [hneg_eq, ← LinearMap.comp_apply, ← evalSeriesEndo_mul hD, mul_comm, h1,
        evalSeriesEndo_one, LinearMap.id_apply]
    right_inv := fun F ↦ by
      rw [hneg_eq, ← LinearMap.comp_apply, ← evalSeriesEndo_mul hD, h1, evalSeriesEndo_one,
        LinearMap.id_apply]
    map_mul' := evalSeriesEndo_exp_mul D hD
    map_add' := fun F G ↦ map_add (evalSeriesEndo (exp R) T) F G
    map_smul' := hcomm }

end DerivationExponential

end PowerSeries
