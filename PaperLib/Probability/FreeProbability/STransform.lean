module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.Probability.FreeProbability.Cumulant.BoxedConvolution.Basic
public import TauCeti.Probability.FreeProbability.Cumulant.S.Free
public import TauCeti.Probability.FreeProbability.FreePoisson.Basic

import PaperLib.Probability.FreeProbability.SingletonDecomposition
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Boxed S-Series and Free Poisson S-Series

This module develops the formal boxed $S$-series $\mathcal{S}_f(X)$ attached to a univariate formal
power series $f \in R\llbracket X \rrbracket$ with invertible linear coefficient, identifies
Voiculescu's formal $S$-series $S_{\varphi, a}(X)$ with the boxed $S$-series of the free cumulant
series $C_{\varphi, a}(X)$, proves multiplicativity of the boxed $S$-series under scalar boxed
convolution, evaluates the boxed $S$-series of $1 + X$, the zeta series $\zeta(X)$, and the
noncrossing Möbius series $\mu_{\mathrm{NC}}(X)$, and derives the rational generating series of free
Poisson elements. (Multiplicativity and scaling of `TauCeti.sSeries` are provided directly by
`TauCeti.Probability.FreeProbability.Cumulant.S.{Basic,Free}`.)

## Main declarations

* `PowerSeries.boxedSSeries`: formal boxed $S$-series $\mathcal{S}_f(X)$ obtained by shifting the
  compositional inverse of $f(X) - f(0)$ for `IsUnit (coeff 1 f)`, with
  `PowerSeries.isUnit_coeff_one_sub_C_constantCoeff`, `PowerSeries.boxedSSeries_def`,
  `PowerSeries.coeff_boxedSSeries`, `PowerSeries.X_mul_boxedSSeries`,
  `PowerSeries.constantCoeff_boxedSSeries`, `PowerSeries.isUnit_boxedSSeries`,
  `PowerSeries.subst_X_mul_boxedSSeries`, `PowerSeries.X_mul_boxedSSeries_subst`,
  `PowerSeries.sub_one_subst_X_mul_boxedSSeries`, `PowerSeries.X_mul_boxedSSeries_subst_sub_one`,
  `PowerSeries.eq_boxedSSeries_of_subst_X_mul_eq`, `PowerSeries.eq_boxedSSeries_iff`, and
  `TauCeti.sSeries_eq_boxedSSeries_freeCumulantSeries`.
* `PowerSeries.boxedSSeries_boxedConvolution`, `PowerSeries.boxedSSeries_one_add_X`,
  `PowerSeries.coeff_invOfUnit_C_add_X`, `PowerSeries.boxedSSeries_mk_one`,
  `PowerSeries.coeff_boxedSSeries_mk_one`, and `PowerSeries.boxedSSeries_mobius`:
  multiplicativity and special evaluations of the boxed $S$-series.
* `TauCeti.IsFreePoisson.one_sub_C_mul_X_mul_rSeries`,
  `TauCeti.IsFreePoisson.one_sub_C_mul_X_mul_freeCumulantSeries`,
  `TauCeti.IsFreePoisson.sSeries_eq`, `TauCeti.IsFreePoisson.C_add_X_mul_sSeries`, and
  `TauCeti.IsFreePoisson.coeff_sSeries`: rational transforms and $S$-series coefficients of free
  Poisson elements.
-/

public section

open Finset PowerSeries TauCeti

namespace PowerSeries

section BoxedSSeries

variable {R : Type*} [CommRing R]

/-- The linear coefficient of `f - C (constantCoeff f)` is a unit whenever `coeff 1 f` is a unit. -/
theorem isUnit_coeff_one_sub_C_constantCoeff {f : R⟦X⟧} (hf : IsUnit (coeff 1 f)) :
    IsUnit (coeff 1 (f - C (constantCoeff f))) := by
  simpa using hf

/-- The *boxed S-series* `𝒮_f(X)` of a formal power series `f ∈ R⟦X⟧` with unit linear coefficient
`hf : IsUnit (coeff 1 f)`, defined by shifting the compositional inverse of
`f - C (constantCoeff f)` down by one degree so that `X * f.boxedSSeries hf` is the compositional
inverse of `f - C (constantCoeff f)`. -/
noncomputable def boxedSSeries (f : R⟦X⟧) (hf : IsUnit (coeff 1 f)) : R⟦X⟧ :=
  mk fun n ↦ coeff (n + 1)
    ((f - C (constantCoeff f)).substInvOfIsUnit (isUnit_coeff_one_sub_C_constantCoeff hf))

/-- Definitional unfolding of `PowerSeries.boxedSSeries`. -/
theorem boxedSSeries_def (f : R⟦X⟧) (hf : IsUnit (coeff 1 f)) :
    f.boxedSSeries hf = mk fun n ↦ coeff (n + 1)
      ((f - C (constantCoeff f)).substInvOfIsUnit (isUnit_coeff_one_sub_C_constantCoeff hf)) :=
  (rfl)

/-- The `n`-th coefficient of `f.boxedSSeries hf` is the `(n + 1)`-st coefficient of the
compositional inverse of `f - C (constantCoeff f)`. -/
@[simp, grind =]
theorem coeff_boxedSSeries (f : R⟦X⟧) (hf : IsUnit (coeff 1 f)) (n : ℕ) :
    coeff n (f.boxedSSeries hf) = coeff (n + 1)
      ((f - C (constantCoeff f)).substInvOfIsUnit (isUnit_coeff_one_sub_C_constantCoeff hf)) := by
  rw [boxedSSeries_def, coeff_mk]

/-- Multiplying `f.boxedSSeries hf` by `X` recovers the compositional inverse of
`f - C (constantCoeff f)`. -/
theorem X_mul_boxedSSeries (f : R⟦X⟧) (hf : IsUnit (coeff 1 f)) :
    X * f.boxedSSeries hf =
      (f - C (constantCoeff f)).substInvOfIsUnit (isUnit_coeff_one_sub_C_constantCoeff hf) := by
  rw [boxedSSeries_def]
  have h := (eq_X_mul_shift_add_const
    ((f - C (constantCoeff f)).substInvOfIsUnit (isUnit_coeff_one_sub_C_constantCoeff hf))).symm
  rwa [constantCoeff_substInvOfIsUnit, map_zero, add_zero] at h

/-- The constant coefficient of `f.boxedSSeries hf` is the inverse of `coeff 1 f`. -/
@[simp, grind =]
theorem constantCoeff_boxedSSeries (f : R⟦X⟧) (hf : IsUnit (coeff 1 f)) :
    constantCoeff (f.boxedSSeries hf) = Ring.inverse (coeff 1 f) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_boxedSSeries, zero_add,
    coeff_one_substInvOfIsUnit]
  simp [← Ring.inverse_of_isUnit]

/-- The boxed S-series of a power series with unit linear coefficient is a unit in `R⟦X⟧`. -/
theorem isUnit_boxedSSeries (f : R⟦X⟧) (hf : IsUnit (coeff 1 f)) :
    IsUnit (f.boxedSSeries hf) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_boxedSSeries]
  exact hf.ringInverse

/-- Right compositional inverse identity `(f - C (constantCoeff f))(X * 𝒮_f(X)) = X`. -/
@[simp]
theorem subst_X_mul_boxedSSeries (f : R⟦X⟧) (hf : IsUnit (coeff 1 f)) :
    (f - C (constantCoeff f)).subst (X * f.boxedSSeries hf) = X := by
  rw [X_mul_boxedSSeries]
  exact (f - C (constantCoeff f)).subst_substInvOfIsUnit_right (by simp) _

/-- Left compositional inverse identity `(X * 𝒮_f(X))(f - C (constantCoeff f)) = X`. -/
@[simp]
theorem X_mul_boxedSSeries_subst (f : R⟦X⟧) (hf : IsUnit (coeff 1 f)) :
    (X * f.boxedSSeries hf).subst (f - C (constantCoeff f)) = X := by
  rw [X_mul_boxedSSeries]
  exact (f - C (constantCoeff f)).subst_substInvOfIsUnit_left (by simp) _

/-- Right compositional inverse identity `(f - 1)(X * 𝒮_f(X)) = X` when `constantCoeff f = 1`. -/
theorem sub_one_subst_X_mul_boxedSSeries {f : R⟦X⟧} (hf0 : constantCoeff f = 1)
    (hf : IsUnit (coeff 1 f)) :
    (f - 1).subst (X * f.boxedSSeries hf) = X := by
  simpa [hf0] using subst_X_mul_boxedSSeries f hf

/-- Left compositional inverse identity `(X * 𝒮_f(X))(f - 1) = X` when `constantCoeff f = 1`. -/
theorem X_mul_boxedSSeries_subst_sub_one {f : R⟦X⟧} (hf0 : constantCoeff f = 1)
    (hf : IsUnit (coeff 1 f)) :
    (X * f.boxedSSeries hf).subst (f - 1) = X := by
  simpa [hf0] using X_mul_boxedSSeries_subst f hf

/-- Uniqueness of the boxed S-series via the right compositional inverse equation for
`f - C (constantCoeff f)`. -/
theorem eq_boxedSSeries_of_subst_X_mul_eq {f S : R⟦X⟧} (hf : IsUnit (coeff 1 f))
    (hS : (f - C (constantCoeff f)).subst (X * S) = X) :
    S = f.boxedSSeries hf := by
  apply X_mul_injective
  exact ((f - C (constantCoeff f)).eq_substInvOfIsUnit_of_subst_eq_X (by simp)
    (isUnit_coeff_one_sub_C_constantCoeff hf) (.of_constantCoeff_zero' (by simp)) hS).trans
      (X_mul_boxedSSeries f hf).symm

/-- When `constantCoeff f = 1`, `S` equals `f.boxedSSeries hf` if and only if
`(f - 1).subst (X * S) = X`. -/
theorem eq_boxedSSeries_iff {f S : R⟦X⟧} (hf0 : constantCoeff f = 1) (hf : IsUnit (coeff 1 f)) :
    S = f.boxedSSeries hf ↔ (f - 1).subst (X * S) = X :=
  ⟨by rintro rfl; exact sub_one_subst_X_mul_boxedSSeries hf0 hf,
    fun hS ↦ eq_boxedSSeries_of_subst_X_mul_eq hf (by simpa [hf0] using hS)⟩

end BoxedSSeries

end PowerSeries

namespace TauCeti

/-- For a normalized map `φ : A → R` (`φ 1 = 1`) on a monoid `A` and an element `a : A` with unit
mean `ha : IsUnit (φ a)`, Voiculescu's formal S-series `sSeries φ a ha` coincides with the boxed
S-series of `freeCumulantSeries φ a`. -/
theorem sSeries_eq_boxedSSeries_freeCumulantSeries {R A : Type*} [CommRing R] [Monoid A]
    {φ : A → R} (a : A) (hφ : φ 1 = 1) (ha : IsUnit (φ a)) :
    sSeries φ a ha =
      (freeCumulantSeries φ a).boxedSSeries
        (by simpa [coeff_one_freeCumulantSeries] using ha) := by
  rw [eq_boxedSSeries_iff (constantCoeff_freeCumulantSeries φ a) _]
  exact freeCumulantSeries_sub_one_subst_X_mul_sSeries a hφ ha

end TauCeti

namespace PowerSeries

section Multiplicativity

variable {R : Type*} [CommRing R]

/-- **Multiplicativity of the boxed S-series**: for formal power series `f, g ∈ R⟦X⟧` with unit
constant coefficients `constantCoeff f = 1`, `constantCoeff g = 1` and invertible linear
coefficients `hf : IsUnit (coeff 1 f)`, `hg : IsUnit (coeff 1 g)`, the boxed S-series of
`f.boxedConvolution g` is the Cauchy product `f.boxedSSeries hf * g.boxedSSeries hg`. -/
theorem boxedSSeries_boxedConvolution {f g : R⟦X⟧} (hf0 : constantCoeff f = 1)
    (hg0 : constantCoeff g = 1) (hf : IsUnit (coeff 1 f)) (hg : IsUnit (coeff 1 g)) :
    (f.boxedConvolution g).boxedSSeries (by simp [hf.mul hg]) =
      f.boxedSSeries hf * g.boxedSSeries hg := by
  let h := f.boxedConvolution g
  have hh0 : constantCoeff h = 1 := by simp [h, hf0, hg0]
  have hh : IsUnit (coeff 1 h) := by simp [h, hf.mul hg]
  have hEh : HasSubst (h - 1) := .of_constantCoeff_zero' (by simp [hh0])
  have hEf : HasSubst (f - 1) := .of_constantCoeff_zero' (by simp [hf0])
  have hEg : HasSubst (g - 1) := .of_constantCoeff_zero' (by simp [hg0])
  have hEfg_sub : HasSubst (boxedSingletonSeries f g) := .of_constantCoeff_zero' (by simp)
  have hEgf_sub : HasSubst (boxedSingletonSeries g f) := .of_constantCoeff_zero' (by simp)
  have hEfg_eq : boxedSingletonSeries f g = (h - 1) * (f.boxedSSeries hf).subst (h - 1) := by
    have hsub : (f - 1).subst (boxedSingletonSeries f g) = h - 1 := by
      rw [subst_sub hEfg_sub, subst_one, subst_boxedSingletonSeries_left hf0 hg0]
    have hcomp := congrArg (PowerSeries.subst (boxedSingletonSeries f g))
      (X_mul_boxedSSeries_subst_sub_one hf0 hf)
    rw [subst_comp_subst_apply hEf hEfg_sub, subst_X hEfg_sub, hsub, subst_mul hEh,
      subst_X hEh] at hcomp
    exact hcomp.symm
  have hEgf_eq : boxedSingletonSeries g f = (h - 1) * (g.boxedSSeries hg).subst (h - 1) := by
    have hsub : (g - 1).subst (boxedSingletonSeries g f) = h - 1 := by
      rw [subst_sub hEgf_sub, subst_one, subst_boxedSingletonSeries_right hf0 hg0]
    have hcomp := congrArg (PowerSeries.subst (boxedSingletonSeries g f))
      (X_mul_boxedSSeries_subst_sub_one hg0 hg)
    rw [subst_comp_subst_apply hEg hEgf_sub, subst_X hEgf_sub, hsub, subst_mul hEh,
      subst_X hEh] at hcomp
    exact hcomp.symm
  have hprod0 : ((h - 1) * (f.boxedSSeries hf).subst (h - 1)) *
      ((h - 1) * (g.boxedSSeries hg).subst (h - 1)) = X * (h - 1) := by
    rw [← hEfg_eq, ← hEgf_eq, boxedSingletonSeries_mul_symm hf0 hg0]
  let W := X * h.boxedSSeries hh
  have hW : HasSubst W := .of_constantCoeff_zero' (by simp [W])
  have hhW : (h - 1).subst W = X := sub_one_subst_X_mul_boxedSSeries hh0 hh
  have hprod := congrArg (PowerSeries.subst W) hprod0
  rw [subst_mul hW, subst_mul hW, subst_mul hW, subst_mul hW, subst_X hW, hhW,
    subst_comp_subst_apply hEh hW, subst_comp_subst_apply hEh hW, hhW,
    X_subst, X_subst] at hprod
  apply X_mul_injective
  apply X_mul_injective
  dsimp only at hprod ⊢
  linear_combination -hprod

/-- The boxed S-series of the boxed-convolution identity `1 + X` is `1`. -/
@[simp]
theorem boxedSSeries_one_add_X :
    (1 + X : R⟦X⟧).boxedSSeries (by simp) = 1 := by
  symm
  rw [eq_boxedSSeries_iff (by simp) (by simp)]
  simp

/-- Explicit coefficient formula for `invOfUnit (C r + X) hr.unit`: its `n`-th coefficient is
`(-1) ^ n * (Ring.inverse r) ^ (n + 1)`. -/
theorem coeff_invOfUnit_C_add_X {r : R} (hr : IsUnit r) (n : ℕ) :
    coeff n (invOfUnit (C r + X) hr.unit) = (-1) ^ n * (Ring.inverse r) ^ (n + 1) := by
  have hprod : (mk fun k ↦ (-1) ^ k * (Ring.inverse r) ^ (k + 1)) * (C r + X) = 1 := by
    ext (_ | k)
    · simp [Ring.inverse_mul_cancel r hr]
    · rw [mul_add, map_add, coeff_mul_C, coeff_succ_mul_X, coeff_mk, coeff_mk, coeff_one,
        ite_eq_right (Nat.succ_ne_zero k), pow_succ (Ring.inverse r) (k + 1), mul_assoc,
        mul_assoc, Ring.inverse_mul_cancel r hr, mul_one]
      ring
  have heq : invOfUnit (C r + X) hr.unit = mk fun k ↦ (-1) ^ k * (Ring.inverse r) ^ (k + 1) := by
    calc invOfUnit (C r + X) hr.unit
        = ((mk fun k ↦ (-1) ^ k * (Ring.inverse r) ^ (k + 1)) * (C r + X)) *
            invOfUnit (C r + X) hr.unit := by rw [hprod, one_mul]
      _ = (mk fun k ↦ (-1) ^ k * (Ring.inverse r) ^ (k + 1)) *
            ((C r + X) * invOfUnit (C r + X) hr.unit) := by ring
      _ = mk fun k ↦ (-1) ^ k * (Ring.inverse r) ^ (k + 1) := by
            rw [mul_comm (C r + X), invOfUnit_mul (C r + X) hr.unit (by simp), mul_one]
  rw [heq, coeff_mk]

/-- The boxed S-series of the formal zeta series `mk 1 = ∑_{n ≥ 0} X ^ n` is `(1 + X)⁻¹`, i.e.
`invOfUnit (1 + X) 1`. -/
theorem boxedSSeries_mk_one :
    (mk 1 : R⟦X⟧).boxedSSeries (by simp) = invOfUnit (1 + X : R⟦X⟧) 1 := by
  symm
  rw [eq_boxedSSeries_iff (by simp) (by simp)]
  set U : R⟦X⟧ := X * invOfUnit (1 + X : R⟦X⟧) 1
  have hU : HasSubst U := .of_constantCoeff_zero' (by simp [U])
  have hzeta : (1 - X) * (mk 1 : R⟦X⟧) = 1 := by
    ext (_ | n) <;> simp [sub_mul, coeff_succ_X_mul]
  have h1U : (1 - U) * (1 + X : R⟦X⟧) = 1 := by
    have hinv : invOfUnit (1 + X : R⟦X⟧) 1 * (1 + X : R⟦X⟧) = 1 :=
      invOfUnit_mul (1 + X : R⟦X⟧) 1 (by simp)
    dsimp only [U]
    linear_combination (hinv : _) * (-X) + 1 * hinv - hinv
  have hsub := congrArg (PowerSeries.subst U) hzeta
  rw [subst_mul hU, subst_sub hU, subst_one, subst_X hU] at hsub
  have hzetaU : (mk 1 : R⟦X⟧).subst U = 1 + X := by
    calc (mk 1 : R⟦X⟧).subst U = (mk 1 : R⟦X⟧).subst U * ((1 - U) * (1 + X)) := by
          rw [h1U, mul_one]
      _ = ((1 - U) * (mk 1 : R⟦X⟧).subst U) * (1 + X) := by ring
      _ = 1 + X := by rw [hsub, one_mul]
  rw [subst_sub hU, subst_one, hzetaU, add_sub_cancel_left]

/-- Each degree-`n` coefficient of `(mk 1).boxedSSeries` equals `(-1) ^ n`. -/
theorem coeff_boxedSSeries_mk_one (n : ℕ) :
    coeff n ((mk 1 : R⟦X⟧).boxedSSeries (by simp)) = (-1) ^ n := by
  rw [boxedSSeries_mk_one]
  simpa using coeff_invOfUnit_C_add_X (isUnit_one (M := R)) n

/-- The boxed S-series of the noncrossing Möbius series
`1 + ∑_{n ≥ 1} (-1) ^ (n - 1) * catalan (n - 1) * X ^ n` is `1 + X`. -/
theorem boxedSSeries_mobius :
    (mk fun n ↦ (-1) ^ (n - 1) * (catalan (n - 1) : R)).boxedSSeries (by simp) = 1 + X := by
  let μ : R⟦X⟧ := mk fun n ↦ (-1) ^ (n - 1) * (catalan (n - 1) : R)
  have hμ0 : constantCoeff μ = 1 := by simp [μ]
  have hμ1 : IsUnit (coeff 1 μ) := by simp [μ]
  have hmul := boxedSSeries_boxedConvolution (f := (mk 1 : R⟦X⟧)) (g := μ)
    (by simp) hμ0 (by simp) hμ1
  have hinv_eq : ((mk 1 : R⟦X⟧).boxedConvolution μ).boxedSSeries (by simp [hμ1]) = 1 := by
    have hconv : (mk 1 : R⟦X⟧).boxedConvolution μ = 1 + X := boxedConvolution_mk_one_mobius
    exact ((eq_boxedSSeries_iff (by simp [hconv]) (by simp [hμ1])).2
      (by simp [hconv])).symm
  rw [hinv_eq, boxedSSeries_mk_one] at hmul
  calc μ.boxedSSeries hμ1
      = (1 + X : R⟦X⟧) * (invOfUnit (1 + X : R⟦X⟧) 1 * μ.boxedSSeries hμ1) := by
        rw [← mul_assoc, mul_comm (1 + X : R⟦X⟧) (invOfUnit _ _),
          invOfUnit_mul (1 + X : R⟦X⟧) 1 (by simp), one_mul]
    _ = 1 + X := by rw [← hmul, mul_one]

end Multiplicativity

end PowerSeries

namespace TauCeti

namespace IsFreePoisson

variable {R A : Type*} [CommRing R] [Semiring A] [Algebra R A] {φ : A →ₗ[R] R} {a : A} {r c : R}

/-- Rational equation `(1 - c X) R_{φ, a}(X) = r c` for the R-series of a free Poisson element of
rate `r` and jump size `c`. -/
theorem one_sub_C_mul_X_mul_rSeries (h : IsFreePoisson φ a r c) :
    (1 - C c * X) * rSeries φ a = C (r * c) := by
  ext (_ | n)
  · simp [h.apply_self]
  · rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_succ_X_mul, coeff_succ_C,
      coeff_rSeries, coeff_rSeries]
    have h1 := (isFreePoisson_iff_freeCumulant_const h.apply_one).1 h (n + 2) (by omega)
    have h2 := (isFreePoisson_iff_freeCumulant_const h.apply_one).1 h (n + 1) (by omega)
    rw [h1, h2]; ring

/-- Rational equation `(1 - c X) C_{φ, a}(X) = 1 + (r - 1) c X` for the free cumulant series of a
free Poisson element of rate `r` and jump size `c`. -/
theorem one_sub_C_mul_X_mul_freeCumulantSeries (h : IsFreePoisson φ a r c) :
    (1 - C c * X) * freeCumulantSeries φ a = 1 + C ((r - 1) * c) * X := by
  calc (1 - C c * X) * freeCumulantSeries φ a
      = (1 - C c * X) * (1 + X * rSeries φ a) := by
        rw [freeCumulantSeries_eq_one_add_X_mul_rSeries]
    _ = 1 - C c * X + X * ((1 - C c * X) * rSeries φ a) := by ring
    _ = 1 - C c * X + X * C (r * c) := by rw [h.one_sub_C_mul_X_mul_rSeries]
    _ = 1 + C ((r - 1) * c) * X := by rw [sub_mul, one_mul, map_sub]; ring

/-- Explicit S-series `S_{φ, a}(X) = c⁻¹ (r + X)⁻¹` of a free Poisson element when both `r` and `c`
are units in `R`. -/
theorem sSeries_eq (h : IsFreePoisson φ a r c) (hr : IsUnit r) (hc : IsUnit c) :
    sSeries φ a (by rw [h.apply_self]; exact hr.mul hc) =
      C (Ring.inverse c) * invOfUnit (C r + X) hr.unit := by
  symm
  rw [eq_sSeries_iff a h.apply_one]
  set W : R⟦X⟧ := X * (C (Ring.inverse c) * invOfUnit (C r + X) hr.unit)
  have hW : HasSubst W := .of_constantCoeff_zero' (by simp [W])
  have hrX : invOfUnit (C r + X) hr.unit * (C r + X) = 1 :=
    invOfUnit_mul (C r + X) hr.unit (by simp)
  have h1cW : (1 - C c * W) * (C r + X) = C r := by
    have hc_inv : C c * C (Ring.inverse c) = (1 : R⟦X⟧) := by
      rw [← map_mul, Ring.mul_inverse_cancel c hc, map_one]
    calc (1 - C c * W) * (C r + X)
        = (C r + X) - X * (C c * C (Ring.inverse c)) *
            (invOfUnit (C r + X) hr.unit * (C r + X)) := by dsimp only [W]; ring
      _ = C r := by rw [hc_inv, hrX]; ring
  have hR_sub := congrArg (PowerSeries.subst W) h.one_sub_C_mul_X_mul_rSeries
  rw [subst_mul hW, subst_sub hW, subst_one, subst_mul hW, subst_C, subst_X hW, subst_C,
    ← C_apply, ← C_apply] at hR_sub
  have hRW : C r * (rSeries φ a).subst W = C (r * c) * (C r + X) := by
    calc C r * (rSeries φ a).subst W
        = ((1 - C c * W) * (C r + X)) * (rSeries φ a).subst W := by rw [h1cW]
      _ = ((1 - C c * W) * (rSeries φ a).subst W) * (C r + X) := by ring
      _ = C (r * c) * (C r + X) := by rw [hR_sub]
  have hRW' : (rSeries φ a).subst W = C c * (C r + X) := by
    have hrinv : C (Ring.inverse r) * C r = (1 : R⟦X⟧) := by
      rw [← map_mul, Ring.inverse_mul_cancel r hr, map_one]
    calc (rSeries φ a).subst W = (C (Ring.inverse r) * C r) * (rSeries φ a).subst W := by
          rw [hrinv, one_mul]
      _ = C (Ring.inverse r) * (C r * (rSeries φ a).subst W) := by ring
      _ = C (Ring.inverse r) * (C (r * c) * (C r + X)) := by rw [hRW]
      _ = C (Ring.inverse r * r * c) * (C r + X) := by
          rw [← mul_assoc, ← map_mul, mul_assoc (Ring.inverse r) r c]
      _ = C c * (C r + X) := by rw [Ring.inverse_mul_cancel r hr, one_mul]
  rw [freeCumulantSeries_eq_one_add_X_mul_rSeries, add_sub_cancel_left,
    subst_mul hW, subst_X hW, hRW']
  have hc_inv : C (Ring.inverse c) * C c = (1 : R⟦X⟧) := by
    rw [← map_mul, Ring.inverse_mul_cancel c hc, map_one]
  calc W * (C c * (C r + X))
      = X * (C (Ring.inverse c) * C c) * (invOfUnit (C r + X) hr.unit * (C r + X)) := by
        dsimp only [W]; ring
    _ = X := by rw [hc_inv, hrX, mul_one, mul_one]

/-- Cleared-denominator S-series identity `(r + X) S_{φ, a}(X) = c⁻¹` for a free Poisson element
with unit rate `r` and unit jump size `c`. -/
theorem C_add_X_mul_sSeries (h : IsFreePoisson φ a r c) (hr : IsUnit r) (hc : IsUnit c) :
    (C r + X) * sSeries φ a (by rw [h.apply_self]; exact hr.mul hc) = C (Ring.inverse c) := by
  rw [h.sSeries_eq hr hc]
  calc (C r + X) * (C (Ring.inverse c) * invOfUnit (C r + X) hr.unit)
      = C (Ring.inverse c) * (invOfUnit (C r + X) hr.unit * (C r + X)) := by ring
    _ = C (Ring.inverse c) := by rw [invOfUnit_mul (C r + X) hr.unit (by simp), mul_one]

/-- Degree-`n` coefficient formula `[X ^ n] S_{φ, a}(X) = (-1) ^ n * c⁻¹ * r ^ -(n + 1)` for a free
Poisson element with unit rate `r` and unit jump size `c`. -/
theorem coeff_sSeries (h : IsFreePoisson φ a r c) (hr : IsUnit r) (hc : IsUnit c) (n : ℕ) :
    coeff n (sSeries φ a (by rw [h.apply_self]; exact hr.mul hc)) =
      (-1) ^ n * Ring.inverse c * (Ring.inverse r) ^ (n + 1) := by
  rw [h.sSeries_eq hr hc, coeff_C_mul, coeff_invOfUnit_C_add_X hr n]
  ring

end IsFreePoisson

end TauCeti
