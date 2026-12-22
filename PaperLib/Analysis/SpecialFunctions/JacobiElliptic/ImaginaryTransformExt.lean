/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.ThetaQuotients
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.LinearCombination
import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.ComplexDeriv
import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.Identities

/-!
# Complex Jacobi Elliptic Functions via Jacobi's Imaginary Transformation
This module connects the canonical theta-product complex Jacobi elliptic functions
`JacobiElliptic.complexJacobiSn`, `JacobiElliptic.complexJacobiCn`, and
`JacobiElliptic.complexJacobiDn` (from
`PaperLib.Analysis.SpecialFunctions.JacobiElliptic.ThetaQuotients`) to Jacobi's imaginary
transformation on $\mathbb{C}$ for real modulus $k$ (principally $0 < k^2 < 1$), defines
`JacobiElliptic.complexSn`, `JacobiElliptic.complexCn`, and `JacobiElliptic.complexDn` factored
onto `complexJacobiSn/Cn/Dn` on $0 < k^2 < 1$, and bridges the pole-lattice representation, double
periodicity, complex Pythagorean identities, and global meromorphic ODE system onto
`complexJacobi*`.

## Main declarations

* `JacobiElliptic.complexDen`:
  $\mathrm{cn}^2(y, k') + k^2 \mathrm{sn}^2(x, k)\,\mathrm{sn}^2(y, k')$ for $z = x + i y$.
* `JacobiElliptic.IsComplexPole`: the pole predicate `complexDen k z = 0`.
* `JacobiElliptic.complexJacobiSn_eq_imagTransform`,
  `JacobiElliptic.complexJacobiCn_eq_imagTransform`,
  `JacobiElliptic.complexJacobiDn_eq_imagTransform`: global identification of `complexJacobi*`
  with Jacobi's imaginary transformation on $\mathbb{C}$ for $0 < k^2 < 1$ (including totalized
  value $0$ at poles).
* `JacobiElliptic.complexSn`, `JacobiElliptic.complexCn`, `JacobiElliptic.complexDn`: the complex
  Jacobi elliptic functions on $\mathbb{C}$, factored onto `complexJacobi*` for $0 < k^2 < 1$.
* Pole lattice characterization $2 m K + (2 n + 1) K' i$ (`JacobiElliptic.isComplexPole_iff`,
  `JacobiElliptic.countable_setOf_isComplexPole`, `JacobiElliptic.isOpen_setOf_not_isComplexPole`).
* Double periodicity ($4K$, $4K'i$), reflection shifts, global complex Pythagorean identities, and
  global off-poles ODE system for both `complex*` and `complexJacobi*`.

## References

* Nina Smeenk, *Geometry of the discrete time Euler top and related 3-dimensional birational
  maps*, arXiv:2206.12003 (2022) (source licensed under CC BY 4.0). -/

public section

namespace JacobiElliptic

open Complex

open scoped Topology

/-! ### Denominator, Pole Locus, and Imaginary-Transformation Formulas -/

/-- The nonnegative real denominator in Jacobi's imaginary transformation at modulus `k` and
complex argument `z = x + i y`: `cn(y, k')² + k² sn(x, k)² sn(y, k')²` (`k' = √(1 - k²)`). -/
@[expose] noncomputable def complexDen (k : ℝ) (z : ℂ) : ℝ :=
  TauCeti.Real.jacobiCn √(1 - k ^ 2) z.im ^ 2 +
    k ^ 2 * TauCeti.Real.jacobiSn k z.re ^ 2 * TauCeti.Real.jacobiSn √(1 - k ^ 2) z.im ^ 2

/-- Pole predicate for the complex Jacobi elliptic functions at modulus `k`: `z` is a pole iff
`complexDen k z = 0`. -/
@[expose] def IsComplexPole (k : ℝ) (z : ℂ) : Prop :=
  complexDen k z = 0

private noncomputable def imagTransformSn (k : ℝ) (z : ℂ) : ℂ :=
  (((TauCeti.Real.jacobiSn k z.re * TauCeti.Real.jacobiDn √(1 - k ^ 2) z.im : ℝ) : ℂ) +
    ((TauCeti.Real.jacobiCn k z.re * TauCeti.Real.jacobiDn k z.re *
      TauCeti.Real.jacobiSn √(1 - k ^ 2) z.im *
      TauCeti.Real.jacobiCn √(1 - k ^ 2) z.im : ℝ) : ℂ) * I) / (complexDen k z : ℂ)

private noncomputable def imagTransformCn (k : ℝ) (z : ℂ) : ℂ :=
  (((TauCeti.Real.jacobiCn k z.re * TauCeti.Real.jacobiCn √(1 - k ^ 2) z.im : ℝ) : ℂ) -
    ((TauCeti.Real.jacobiSn k z.re * TauCeti.Real.jacobiDn k z.re *
      TauCeti.Real.jacobiSn √(1 - k ^ 2) z.im *
      TauCeti.Real.jacobiDn √(1 - k ^ 2) z.im : ℝ) : ℂ) * I) / (complexDen k z : ℂ)

private noncomputable def imagTransformDn (k : ℝ) (z : ℂ) : ℂ :=
  (((TauCeti.Real.jacobiDn k z.re * TauCeti.Real.jacobiCn √(1 - k ^ 2) z.im *
      TauCeti.Real.jacobiDn √(1 - k ^ 2) z.im : ℝ) : ℂ) -
    ((k ^ 2 * TauCeti.Real.jacobiSn k z.re * TauCeti.Real.jacobiCn k z.re *
      TauCeti.Real.jacobiSn √(1 - k ^ 2) z.im : ℝ) : ℂ) * I) / (complexDen k z : ℂ)

/-- Definitional formula for `JacobiElliptic.complexDen`. -/
theorem complexDen_def (k : ℝ) (z : ℂ) :
    complexDen k z =
      TauCeti.Real.jacobiCn √(1 - k ^ 2) z.im ^ 2 +
        k ^ 2 * TauCeti.Real.jacobiSn k z.re ^ 2 * TauCeti.Real.jacobiSn √(1 - k ^ 2) z.im ^ 2 := by
  rfl

/-- Definitional characterization of `JacobiElliptic.IsComplexPole`. -/
theorem isComplexPole_def (k : ℝ) (z : ℂ) : IsComplexPole k z ↔ complexDen k z = 0 := by rfl

/-- `IsComplexPole k z` holds iff `complexDen k z = 0`. -/
theorem isComplexPole_iff_den_eq_zero (k : ℝ) (z : ℂ) : IsComplexPole k z ↔ complexDen k z = 0 := by
  rfl

/-- The denominator `complexDen k z` is everywhere nonnegative. -/
theorem complexDen_nonneg (k : ℝ) (z : ℂ) : 0 ≤ complexDen k z := by
  rw [complexDen_def]; positivity

/-- Away from poles, the denominator `complexDen k z` is strictly positive. -/
theorem complexDen_pos_of_not_isComplexPole {k : ℝ} {z : ℂ} (hz : ¬ IsComplexPole k z) :
    0 < complexDen k z :=
  lt_of_le_of_ne (complexDen_nonneg k z) (Ne.symm ((isComplexPole_iff_den_eq_zero k z).not.mp hz))

/-- Along the real axis, `complexDen k x = 1`. -/
@[simp]
theorem complexDen_ofReal (k x : ℝ) : complexDen k (x : ℂ) = 1 := by
  simp [complexDen_def, TauCeti.Real.jacobiCn_zero, TauCeti.Real.jacobiSn_zero]

/-- Real arguments are never poles of the complex Jacobi elliptic functions. -/
@[simp]
theorem not_isComplexPole_ofReal (k x : ℝ) : ¬ IsComplexPole k (x : ℂ) := by
  simp [isComplexPole_iff_den_eq_zero]

/-- Zero is never a pole of the complex Jacobi elliptic functions. -/
@[simp]
theorem not_isComplexPole_zero (k : ℝ) : ¬ IsComplexPole k 0 := by
  simpa using not_isComplexPole_ofReal k 0

/-- The denominator `complexDen k` is continuous on `ℂ`. -/
theorem continuous_complexDen (k : ℝ) : Continuous (complexDen k) := by
  rw [show complexDen k = fun z : ℂ ↦ TauCeti.Real.jacobiCn √(1 - k ^ 2) z.im ^ 2 +
      k ^ 2 * TauCeti.Real.jacobiSn k z.re ^ 2 * TauCeti.Real.jacobiSn √(1 - k ^ 2) z.im ^ 2 from
    funext (complexDen_def k)]
  have h1 := (TauCeti.Real.continuous_jacobiCn √(1 - k ^ 2)).comp Complex.continuous_im
  have h2 := (TauCeti.Real.continuous_jacobiSn k).comp Complex.continuous_re
  have h3 := (TauCeti.Real.continuous_jacobiSn √(1 - k ^ 2)).comp Complex.continuous_im
  exact (h1.pow 2).add ((continuous_const.mul (h2.pow 2)).mul (h3.pow 2))

/-- The complement of the pole set is open in `ℂ`. -/
theorem isOpen_setOf_not_isComplexPole (k : ℝ) : IsOpen {z : ℂ | ¬ IsComplexPole k z} := by
  rw [show {z : ℂ | ¬ IsComplexPole k z} = (complexDen k) ⁻¹' {0}ᶜ by
    ext z; simp [isComplexPole_iff_den_eq_zero]]
  exact isOpen_compl_singleton.preimage (continuous_complexDen k)

/-- `complexDen k` is an even function of `z`. -/
theorem complexDen_neg (k : ℝ) (z : ℂ) : complexDen k (-z) = complexDen k z := by
  simp [complexDen_def, TauCeti.Real.jacobiCn_neg, TauCeti.Real.jacobiSn_neg]

/-- Negation preserves the pole predicate `IsComplexPole k`. -/
@[simp]
theorem isComplexPole_neg_iff (k : ℝ) (z : ℂ) : IsComplexPole k (-z) ↔ IsComplexPole k z := by
  simp [isComplexPole_iff_den_eq_zero, complexDen_neg]

private lemma sq_comp_lt_one {k : ℝ} (hk0 : 0 < k ^ 2) :
    √(1 - k ^ 2) ^ 2 < 1 := by
  simpa [complementaryModulus_def] using
    complementaryModulus_sq_lt_one (sq_pos_iff.mp hk0)

/-- Complete characterization of the pole lattice: for `0 < k² < 1`, `z` is a pole iff
`z = 2 m K + (2 n + 1) K' i` for integers `m, n`. -/
theorem isComplexPole_iff {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) (z : ℂ) :
    IsComplexPole k z ↔
      ∃ m n : ℤ,
        z = ((2 * (m : ℝ) * TauCeti.Real.legendreK k : ℝ) : ℂ) +
          (((2 * (n : ℝ) + 1) * TauCeti.Real.legendreK √(1 - k ^ 2) : ℝ) : ℂ) * I := by
  have hk' := sq_comp_lt_one hk0
  rw [isComplexPole_iff_den_eq_zero, complexDen_def]
  have hsum :
      TauCeti.Real.jacobiCn √(1 - k ^ 2) z.im ^ 2 +
        k ^ 2 * TauCeti.Real.jacobiSn k z.re ^ 2 *
          TauCeti.Real.jacobiSn √(1 - k ^ 2) z.im ^ 2 = 0 ↔
      TauCeti.Real.jacobiSn k z.re = 0 ∧ TauCeti.Real.jacobiCn √(1 - k ^ 2) z.im = 0 := by
    constructor
    · intro h
      have h1 : 0 ≤ TauCeti.Real.jacobiCn √(1 - k ^ 2) z.im ^ 2 := sq_nonneg _
      have h2 : 0 ≤ k ^ 2 * TauCeti.Real.jacobiSn k z.re ^ 2 *
          TauCeti.Real.jacobiSn √(1 - k ^ 2) z.im ^ 2 := by positivity
      have hc1 : TauCeti.Real.jacobiCn √(1 - k ^ 2) z.im = 0 := by nlinarith
      have hs1sq : TauCeti.Real.jacobiSn √(1 - k ^ 2) z.im ^ 2 = 1 := by
        have hpyth := TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq √(1 - k ^ 2) z.im
        rw [hc1] at hpyth; linarith
      have hs0 : k ^ 2 * TauCeti.Real.jacobiSn k z.re ^ 2 = 0 := by nlinarith
      exact ⟨sq_eq_zero_iff.mp ((mul_eq_zero.mp hs0).resolve_left hk0.ne'), hc1⟩
    · rintro ⟨hs, hc1⟩; simp [hs, hc1]
  rw [hsum, JacobiElliptic.jacobiSn_eq_zero_iff hk1, JacobiElliptic.jacobiCn_eq_zero_iff hk']
  constructor
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩; exact ⟨m, n, Complex.ext (by simp [hm]) (by simp [hn])⟩
  · rintro ⟨m, n, hz⟩
    exact ⟨⟨m, by simpa using congrArg Complex.re hz⟩, ⟨n, by simpa using congrArg Complex.im hz⟩⟩

/-- The pole set `{z : ℂ | IsComplexPole k z}` is countable when `0 < k² < 1`. -/
theorem countable_setOf_isComplexPole {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) :
    {z : ℂ | IsComplexPole k z}.Countable := by
  let f : ℤ × ℤ → ℂ := fun p ↦
    ((2 * (p.1 : ℝ) * TauCeti.Real.legendreK k : ℝ) : ℂ) +
      (((2 * (p.2 : ℝ) + 1) * TauCeti.Real.legendreK √(1 - k ^ 2) : ℝ) : ℂ) * I
  refine (Set.countable_range f).mono fun z hz ↦ ?_
  obtain ⟨m, n, rfl⟩ := (isComplexPole_iff hk0 hk1 z).mp hz
  exact ⟨(m, n), rfl⟩

private lemma imagTransformSn_ofReal (k x : ℝ) :
    imagTransformSn k (x : ℂ) = (TauCeti.Real.jacobiSn k x : ℂ) := by
  simp [imagTransformSn, TauCeti.Real.jacobiSn_zero, TauCeti.Real.jacobiDn_zero]

private lemma imagTransformCn_ofReal (k x : ℝ) :
    imagTransformCn k (x : ℂ) = (TauCeti.Real.jacobiCn k x : ℂ) := by
  simp [imagTransformCn, TauCeti.Real.jacobiSn_zero, TauCeti.Real.jacobiCn_zero]

private lemma imagTransformDn_ofReal (k x : ℝ) :
    imagTransformDn k (x : ℂ) = (TauCeti.Real.jacobiDn k x : ℂ) := by
  simp [imagTransformDn, TauCeti.Real.jacobiSn_zero, TauCeti.Real.jacobiCn_zero,
    TauCeti.Real.jacobiDn_zero]

private lemma hasFDerivAt_comp_re {g : ℝ → ℝ} {g' : ℝ} {z : ℂ} (hg : HasDerivAt g g' z.re) :
    HasFDerivAt (fun w : ℂ ↦ g w.re) (g' • Complex.reCLM) z := by
  refine (hg.hasFDerivAt.comp z Complex.reCLM.hasFDerivAt).congr_fderiv ?_
  ext w; simp; ring

private lemma hasFDerivAt_comp_im {g : ℝ → ℝ} {g' : ℝ} {z : ℂ} (hg : HasDerivAt g g' z.im) :
    HasFDerivAt (fun w : ℂ ↦ g w.im) (g' • Complex.imCLM) z := by
  refine (hg.hasFDerivAt.comp z Complex.imCLM.hasFDerivAt).congr_fderiv ?_
  ext w; simp; ring

private lemma hasDerivAt_of_hasFDerivAt_real {f : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {z w : ℂ}
    (hf : HasFDerivAt f L z) (h1 : L 1 = w) (hI : L I = I * w) : HasDerivAt f w z := by
  rw [hasDerivAt_iff_isLittleO]
  have hL : ∀ h : ℂ, L h = h * w := fun h ↦ by
    conv_lhs => rw [show h = h.re • (1 : ℂ) + h.im • I from Complex.ext (by simp) (by simp)]
    rw [map_add, map_smul, map_smul, h1, hI, Complex.real_smul, Complex.real_smul]
    conv_rhs => rw [← Complex.re_add_im h]
    ring
  simpa [hL, smul_eq_mul] using hasFDerivAt_iff_isLittleO.mp hf

private lemma hasDerivAt_complex_quot {u v D : ℂ → ℝ} {ux uy vx vy Dx Dy : ℝ} {z w : ℂ}
    (hu : HasFDerivAt u (ux • Complex.reCLM + uy • Complex.imCLM) z)
    (hv : HasFDerivAt v (vx • Complex.reCLM + vy • Complex.imCLM) z)
    (hD : HasFDerivAt D (Dx • Complex.reCLM + Dy • Complex.imCLM) z)
    (hD0 : D z ≠ 0)
    (hx : (((ux : ℂ) + (vx : ℂ) * I) * (D z : ℂ) -
          ((u z : ℂ) + (v z : ℂ) * I) * (Dx : ℂ)) / ((D z : ℂ) ^ 2) = w)
    (hy : (((uy : ℂ) + (vy : ℂ) * I) * (D z : ℂ) -
          ((u z : ℂ) + (v z : ℂ) * I) * (Dy : ℂ)) / ((D z : ℂ) ^ 2) = I * w) :
    HasDerivAt (fun t : ℂ ↦ ((u t : ℂ) + (v t : ℂ) * I) / (D t : ℂ)) w z := by
  have huC : HasFDerivAt (fun t : ℂ ↦ (u t : ℂ))
      (Complex.ofRealCLM.comp (ux • Complex.reCLM + uy • Complex.imCLM)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z hu
  have hvC : HasFDerivAt (fun t : ℂ ↦ (v t : ℂ) * I)
      ((Complex.ofRealCLM.comp (vx • Complex.reCLM + vy • Complex.imCLM)).smulRight I) z := by
    refine ((Complex.ofRealCLM.hasFDerivAt.comp z hv).mul_const I).congr_fderiv ?_
    ext t; simp; ring
  have hN := huC.add hvC
  have hDinvR : HasFDerivAt (fun t : ℂ ↦ (D t)⁻¹)
      ((-(D z ^ 2)⁻¹) • (Dx • Complex.reCLM + Dy • Complex.imCLM)) z := by
    refine ((hasDerivAt_inv hD0).hasFDerivAt.comp z hD).congr_fderiv ?_
    ext t; simp; ring
  have hDinvC : HasFDerivAt (fun t : ℂ ↦ (((D t)⁻¹ : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((-(D z ^ 2)⁻¹) • (Dx • Complex.reCLM + Dy • Complex.imCLM))) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z hDinvR
  have hQ := hN.mul hDinvC
  have hfun : (fun t : ℂ ↦ ((u t : ℂ) + (v t : ℂ) * I) / (D t : ℂ)) =
      fun t : ℂ ↦ ((u t : ℂ) + (v t : ℂ) * I) * (((D t)⁻¹ : ℝ) : ℂ) := by
    funext t; simp [div_eq_mul_inv]
  rw [hfun]
  have hD0C : (D z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD0
  refine hasDerivAt_of_hasFDerivAt_real hQ ?_ ?_
  · rw [← hx]; simp [Complex.real_smul]; field_simp [hD0C]; ring
  · rw [← hy]; simp [Complex.real_smul]; field_simp [hD0C]; ring

private lemma hasFDerivAt_complexDen {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) (z : ℂ) :
    HasFDerivAt (complexDen k)
      ((2 * k ^ 2 * TauCeti.Real.jacobiSn k z.re * TauCeti.Real.jacobiCn k z.re *
          TauCeti.Real.jacobiDn k z.re * TauCeti.Real.jacobiSn √(1 - k ^ 2) z.im ^ 2) •
        Complex.reCLM +
       (-2 * TauCeti.Real.jacobiDn k z.re ^ 2 * TauCeti.Real.jacobiSn √(1 - k ^ 2) z.im *
          TauCeti.Real.jacobiCn √(1 - k ^ 2) z.im * TauCeti.Real.jacobiDn √(1 - k ^ 2) z.im) •
        Complex.imCLM) z := by
  have hk' := sq_comp_lt_one hk0
  have hs := hasFDerivAt_comp_re (TauCeti.Real.hasDerivAt_jacobiSn hk1 z.re)
  have hs₁ := hasFDerivAt_comp_im (TauCeti.Real.hasDerivAt_jacobiSn hk' z.im)
  have hc₁ := hasFDerivAt_comp_im (TauCeti.Real.hasDerivAt_jacobiCn hk' z.im)
  have h := (hc₁.pow 2).add (((hs.pow 2).const_mul (k ^ 2)).mul (hs₁.pow 2))
  have hd2 := TauCeti.Real.jacobiDn_sq hk1.le z.re
  rw [show complexDen k = fun w : ℂ ↦ TauCeti.Real.jacobiCn √(1 - k ^ 2) w.im ^ 2 +
      k ^ 2 * TauCeti.Real.jacobiSn k w.re ^ 2 * TauCeti.Real.jacobiSn √(1 - k ^ 2) w.im ^ 2 from
    funext (complexDen_def k)]
  refine h.congr_fderiv ?_
  ext w
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
  linear_combination (2 * TauCeti.Real.jacobiSn √(1 - k ^ 2) z.im *
    TauCeti.Real.jacobiCn √(1 - k ^ 2) z.im * TauCeti.Real.jacobiDn √(1 - k ^ 2) z.im * w.im) * hd2

private lemma cr_sn_alg {k s c d s₁ c₁ d₁ : ℝ}
    (hc2 : c ^ 2 = 1 - s ^ 2) (hd2 : d ^ 2 = 1 - k ^ 2 * s ^ 2)
    (hc12 : c₁ ^ 2 = 1 - s₁ ^ 2) (hd12 : d₁ ^ 2 = 1 - (1 - k ^ 2) * s₁ ^ 2) :
    (((c * d * d₁ : ℝ) : ℂ) + (((-s * d ^ 2 - k ^ 2 * s * c ^ 2) * s₁ * c₁ : ℝ) : ℂ) * I) *
        ((c₁ ^ 2 + k ^ 2 * s ^ 2 * s₁ ^ 2 : ℝ) : ℂ) -
      (((s * d₁ : ℝ) : ℂ) + ((c * d * s₁ * c₁ : ℝ) : ℂ) * I) *
        ((2 * k ^ 2 * s * c * d * s₁ ^ 2 : ℝ) : ℂ) =
      (((c * c₁ : ℝ) : ℂ) - ((s * d * s₁ * d₁ : ℝ) : ℂ) * I) *
        (((d * c₁ * d₁ : ℝ) : ℂ) - ((k ^ 2 * s * c * s₁ : ℝ) : ℂ) * I) ∧
    (((-(1 - k ^ 2) * s * s₁ * c₁ : ℝ) : ℂ) + ((c * d * d₁ * (c₁ ^ 2 - s₁ ^ 2) : ℝ) : ℂ) * I) *
        ((c₁ ^ 2 + k ^ 2 * s ^ 2 * s₁ ^ 2 : ℝ) : ℂ) -
      (((s * d₁ : ℝ) : ℂ) + ((c * d * s₁ * c₁ : ℝ) : ℂ) * I) *
        ((-2 * d ^ 2 * s₁ * c₁ * d₁ : ℝ) : ℂ) =
      I * ((((c * c₁ : ℝ) : ℂ) - ((s * d * s₁ * d₁ : ℝ) : ℂ) * I) *
        (((d * c₁ * d₁ : ℝ) : ℂ) - ((k ^ 2 * s * c * s₁ : ℝ) : ℂ) * I)) := by
  refine ⟨Complex.ext ?_ ?_, Complex.ext ?_ ?_⟩
  · simp only [add_re, sub_re, mul_re, add_im, sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    ring
  · simp only [add_im, sub_im, mul_im, add_re, sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]
    linear_combination
      (k ^ 2 * s * s₁ * c₁ - k ^ 2 * s * s₁ * c₁ ^ 3 - 2 * k ^ 2 * s * d ^ 2 * s₁ ^ 3 * c₁ -
        k ^ 4 * s ^ 3 * s₁ ^ 3 * c₁) * hc2 +
      (s * s₁ * c₁ * d₁ ^ 2 - s * s₁ * c₁ ^ 3 - 2 * k ^ 2 * s * s₁ ^ 3 * c₁ +
        k ^ 2 * s ^ 3 * s₁ ^ 3 * c₁) * hd2 +
      (-s * s₁ * c₁ - k ^ 2 * s * s₁ * c₁ + 2 * k ^ 2 * s ^ 3 * s₁ * c₁) * hc12 +
      (s * s₁ * c₁ - k ^ 2 * s ^ 3 * s₁ * c₁) * hd12
  · simp only [add_re, sub_re, mul_re, add_im, sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    linear_combination
      (-k ^ 2 * s * s₁ * c₁) * hc2 + (s * s₁ * c₁ * d₁ ^ 2) * hd2 +
      (-s * s₁ * c₁ + k ^ 2 * s * s₁ * c₁) * hc12 + (s * s₁ * c₁ - k ^ 2 * s ^ 3 * s₁ * c₁) * hd12
  · simp only [add_im, sub_im, mul_im, add_re, sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]
    linear_combination
      (2 * c * d * s₁ ^ 2 * c₁ ^ 2 * d₁) * hd2 +
      (c * d * c₁ ^ 2 * d₁ - k ^ 2 * s ^ 2 * c * d * s₁ ^ 2 * d₁) * hc12

private lemma cr_cn_alg {k s c d s₁ c₁ d₁ : ℝ}
    (hc2 : c ^ 2 = 1 - s ^ 2) (hd2 : d ^ 2 = 1 - k ^ 2 * s ^ 2)
    (hc12 : c₁ ^ 2 = 1 - s₁ ^ 2) (hd12 : d₁ ^ 2 = 1 - (1 - k ^ 2) * s₁ ^ 2) :
    (((-s * d * c₁ : ℝ) : ℂ) + ((-(c * d ^ 2 - k ^ 2 * s ^ 2 * c) * s₁ * d₁ : ℝ) : ℂ) * I) *
        ((c₁ ^ 2 + k ^ 2 * s ^ 2 * s₁ ^ 2 : ℝ) : ℂ) -
      (((c * c₁ : ℝ) : ℂ) + ((-(s * d * s₁ * d₁) : ℝ) : ℂ) * I) *
        ((2 * k ^ 2 * s * c * d * s₁ ^ 2 : ℝ) : ℂ) =
      -((((s * d₁ : ℝ) : ℂ) + ((c * d * s₁ * c₁ : ℝ) : ℂ) * I) *
        (((d * c₁ * d₁ : ℝ) : ℂ) - ((k ^ 2 * s * c * s₁ : ℝ) : ℂ) * I)) ∧
    (((-c * s₁ * d₁ : ℝ) : ℂ) + ((-s * d * c₁ * (d₁ ^ 2 - (1 - k ^ 2) * s₁ ^ 2) : ℝ) : ℂ) * I) *
        ((c₁ ^ 2 + k ^ 2 * s ^ 2 * s₁ ^ 2 : ℝ) : ℂ) -
      (((c * c₁ : ℝ) : ℂ) + ((-(s * d * s₁ * d₁) : ℝ) : ℂ) * I) *
        ((-2 * d ^ 2 * s₁ * c₁ * d₁ : ℝ) : ℂ) =
      I * -((((s * d₁ : ℝ) : ℂ) + ((c * d * s₁ * c₁ : ℝ) : ℂ) * I) *
        (((d * c₁ * d₁ : ℝ) : ℂ) - ((k ^ 2 * s * c * s₁ : ℝ) : ℂ) * I)) := by
  refine ⟨Complex.ext ?_ ?_, Complex.ext ?_ ?_⟩
  · simp only [add_re, sub_re, mul_re, neg_re, add_im, sub_im, mul_im, ofReal_re, ofReal_im,
      I_re, I_im]
    linear_combination
      (-k ^ 2 * s * d * s₁ ^ 2 * c₁) * hc2 + (-s * d * c₁) * hc12 + (s * d * c₁) * hd12
  · simp only [add_im, sub_im, mul_im, add_re, sub_re, mul_re, neg_im,
      ofReal_re, ofReal_im, I_re, I_im]
    linear_combination
      (k ^ 2 * s ^ 2 * c * s₁ ^ 3 * d₁) * hd2 + (k ^ 2 * s ^ 2 * c * s₁ * d₁) * hc12
  · simp only [add_re, sub_re, mul_re, add_im, sub_im, mul_im, neg_re, neg_im,
      ofReal_re, ofReal_im, I_re, I_im]
    linear_combination (c * s₁ * c₁ ^ 2 * d₁) * hd2 + (-k ^ 2 * s ^ 2 * c * s₁ * d₁) * hc12
  · simp only [add_im, sub_im, mul_im, add_re, sub_re, mul_re, neg_re, neg_im,
      ofReal_re, ofReal_im, I_re, I_im]
    linear_combination
      (k ^ 2 * s * d * s₁ ^ 2 * c₁) * hc2 + (-2 * s * d * s₁ ^ 2 * c₁ * d₁ ^ 2) * hd2 +
      (-s * d * c₁ * d₁ ^ 2 + s * d * s₁ ^ 2 * c₁ - k ^ 2 * s * d * s₁ ^ 2 * c₁) * hc12 +
      (-s * d * s₁ ^ 2 * c₁ + k ^ 2 * s ^ 3 * d * s₁ ^ 2 * c₁) * hd12

private lemma cr_dn_alg {k s c d s₁ c₁ d₁ : ℝ}
    (hc2 : c ^ 2 = 1 - s ^ 2) (hd2 : d ^ 2 = 1 - k ^ 2 * s ^ 2)
    (hc12 : c₁ ^ 2 = 1 - s₁ ^ 2) (hd12 : d₁ ^ 2 = 1 - (1 - k ^ 2) * s₁ ^ 2) :
    (((-k ^ 2 * s * c * c₁ * d₁ : ℝ) : ℂ) + ((-k ^ 2 * d * (c ^ 2 - s ^ 2) * s₁ : ℝ) : ℂ) * I) *
        ((c₁ ^ 2 + k ^ 2 * s ^ 2 * s₁ ^ 2 : ℝ) : ℂ) -
      (((d * c₁ * d₁ : ℝ) : ℂ) + ((-(k ^ 2 * s * c * s₁) : ℝ) : ℂ) * I) *
        ((2 * k ^ 2 * s * c * d * s₁ ^ 2 : ℝ) : ℂ) =
      -(k : ℂ) ^ 2 * (((s * d₁ : ℝ) : ℂ) + ((c * d * s₁ * c₁ : ℝ) : ℂ) * I) *
        (((c * c₁ : ℝ) : ℂ) - ((s * d * s₁ * d₁ : ℝ) : ℂ) * I) ∧
    (((-d * s₁ * (d₁ ^ 2 + (1 - k ^ 2) * c₁ ^ 2) : ℝ) : ℂ) +
        ((-k ^ 2 * s * c * c₁ * d₁ : ℝ) : ℂ) * I) *
        ((c₁ ^ 2 + k ^ 2 * s ^ 2 * s₁ ^ 2 : ℝ) : ℂ) -
      (((d * c₁ * d₁ : ℝ) : ℂ) + ((-(k ^ 2 * s * c * s₁) : ℝ) : ℂ) * I) *
        ((-2 * d ^ 2 * s₁ * c₁ * d₁ : ℝ) : ℂ) =
      I * (-(k : ℂ) ^ 2 * (((s * d₁ : ℝ) : ℂ) + ((c * d * s₁ * c₁ : ℝ) : ℂ) * I) *
        (((c * c₁ : ℝ) : ℂ) - ((s * d * s₁ * d₁ : ℝ) : ℂ) * I)) := by
  refine ⟨Complex.ext ?_ ?_, Complex.ext ?_ ?_⟩
  · simp only [pow_two, add_re, sub_re, mul_re, neg_re, add_im, sub_im, mul_im, neg_im,
      ofReal_re, ofReal_im, I_re, I_im]
    linear_combination
      (-k ^ 2 * s * c * s₁ ^ 2 * c₁ * d₁) * hd2 + (-k ^ 2 * s * c * c₁ * d₁) * hc12
  · simp only [pow_two, add_im, sub_im, mul_im, add_re, sub_re, mul_re, neg_re, neg_im,
      ofReal_re, ofReal_im, I_re, I_im]
    linear_combination
      (k ^ 4 * s ^ 2 * d * s₁ ^ 3) * hc2 + (k ^ 2 * s ^ 2 * d * s₁) * hc12 +
      (-k ^ 2 * s ^ 2 * d * s₁) * hd12
  · simp only [pow_two, add_re, sub_re, mul_re, add_im, sub_im, mul_im, neg_re, neg_im,
      ofReal_re, ofReal_im, I_re, I_im]
    linear_combination
      (-k ^ 2 * d * s₁ * c₁ ^ 2) * hc2 + (2 * d * s₁ * c₁ ^ 2 * d₁ ^ 2) * hd2 +
      (-d * s₁ + d * s₁ * d₁ ^ 2 - d * s₁ * c₁ ^ 2 + d * s₁ ^ 3 + k ^ 2 * d * s₁ * c₁ ^ 2 -
        k ^ 2 * d * s₁ ^ 3 + k ^ 2 * s ^ 2 * d * s₁ - 2 * k ^ 2 * s ^ 2 * d * s₁ * d₁ ^ 2 -
        k ^ 2 * s ^ 2 * d * s₁ ^ 3 + k ^ 4 * s ^ 2 * d * s₁ ^ 3) * hc12 +
      (d * s₁ - d * s₁ ^ 3 - k ^ 2 * s ^ 2 * d * s₁ + k ^ 2 * s ^ 2 * d * s₁ ^ 3) * hd12
  · simp only [pow_two, add_im, sub_im, mul_im, add_re, sub_re, mul_re, neg_re, neg_im,
      ofReal_re, ofReal_im, I_re, I_im]
    linear_combination
      (-k ^ 2 * s * c * s₁ ^ 2 * c₁ * d₁) * hd2 + (-k ^ 2 * s * c * c₁ * d₁) * hc12

private lemma real_jacobi_pyth_quad {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) (z : ℂ) :
    TauCeti.Real.jacobiCn k z.re ^ 2 = 1 - TauCeti.Real.jacobiSn k z.re ^ 2 ∧
    TauCeti.Real.jacobiDn k z.re ^ 2 = 1 - k ^ 2 * TauCeti.Real.jacobiSn k z.re ^ 2 ∧
    TauCeti.Real.jacobiCn √(1 - k ^ 2) z.im ^ 2 =
      1 - TauCeti.Real.jacobiSn √(1 - k ^ 2) z.im ^ 2 ∧
    TauCeti.Real.jacobiDn √(1 - k ^ 2) z.im ^ 2 =
      1 - (1 - k ^ 2) * TauCeti.Real.jacobiSn √(1 - k ^ 2) z.im ^ 2 := by
  have hk' := sq_comp_lt_one hk0
  have hsq : √(1 - k ^ 2) ^ 2 = 1 - k ^ 2 := Real.sq_sqrt (by linarith)
  refine ⟨by linarith [TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq k z.re],
    TauCeti.Real.jacobiDn_sq hk1.le z.re,
    by linarith [TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq √(1 - k ^ 2) z.im], ?_⟩
  have h := TauCeti.Real.jacobiDn_sq hk'.le z.im
  rwa [hsq] at h

private lemma hasDerivAt_imagTransformSn {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) {z : ℂ}
    (hz : ¬ IsComplexPole k z) :
    HasDerivAt (imagTransformSn k) (imagTransformCn k z * imagTransformDn k z) z := by
  have hk' := sq_comp_lt_one hk0
  have hsq : √(1 - k ^ 2) ^ 2 = 1 - k ^ 2 := Real.sq_sqrt (by linarith)
  have hu : HasFDerivAt
      (fun w : ℂ ↦ TauCeti.Real.jacobiSn k w.re * TauCeti.Real.jacobiDn √(1 - k ^ 2) w.im)
      ((TauCeti.Real.jacobiCn k z.re * TauCeti.Real.jacobiDn k z.re *
          TauCeti.Real.jacobiDn √(1 - k ^ 2) z.im) • Complex.reCLM +
        (-(1 - k ^ 2) * TauCeti.Real.jacobiSn k z.re * TauCeti.Real.jacobiSn √(1 - k ^ 2) z.im *
          TauCeti.Real.jacobiCn √(1 - k ^ 2) z.im) • Complex.imCLM) z := by
    refine ((hasFDerivAt_comp_re (TauCeti.Real.hasDerivAt_jacobiSn hk1 z.re)).mul
      (hasFDerivAt_comp_im (TauCeti.Real.hasDerivAt_jacobiDn hk' z.im))).congr_fderiv ?_
    ext w; simp [hsq]; ring
  have hv : HasFDerivAt
      (fun w : ℂ ↦ TauCeti.Real.jacobiCn k w.re * TauCeti.Real.jacobiDn k w.re *
        TauCeti.Real.jacobiSn √(1 - k ^ 2) w.im * TauCeti.Real.jacobiCn √(1 - k ^ 2) w.im)
      (((-TauCeti.Real.jacobiSn k z.re * TauCeti.Real.jacobiDn k z.re ^ 2 -
          k ^ 2 * TauCeti.Real.jacobiSn k z.re * TauCeti.Real.jacobiCn k z.re ^ 2) *
          TauCeti.Real.jacobiSn √(1 - k ^ 2) z.im * TauCeti.Real.jacobiCn √(1 - k ^ 2) z.im) •
        Complex.reCLM +
        (TauCeti.Real.jacobiCn k z.re * TauCeti.Real.jacobiDn k z.re *
          TauCeti.Real.jacobiDn √(1 - k ^ 2) z.im *
          (TauCeti.Real.jacobiCn √(1 - k ^ 2) z.im ^ 2 -
            TauCeti.Real.jacobiSn √(1 - k ^ 2) z.im ^ 2)) • Complex.imCLM) z := by
    refine ((((hasFDerivAt_comp_re (TauCeti.Real.hasDerivAt_jacobiCn hk1 z.re)).mul
      (hasFDerivAt_comp_re (TauCeti.Real.hasDerivAt_jacobiDn hk1 z.re))).mul
      (hasFDerivAt_comp_im (TauCeti.Real.hasDerivAt_jacobiSn hk' z.im))).mul
      (hasFDerivAt_comp_im (TauCeti.Real.hasDerivAt_jacobiCn hk' z.im))).congr_fderiv ?_
    ext w; simp; ring
  have ⟨hc2, hd2, hc12, hd12⟩ := real_jacobi_pyth_quad hk0 hk1 z
  have halg := cr_sn_alg hc2 hd2 hc12 hd12
  refine hasDerivAt_complex_quot hu hv (hasFDerivAt_complexDen hk0 hk1 z) hz ?_ ?_
  · rw [imagTransformCn, imagTransformDn, div_mul_div_comm, ← sq, complexDen_def, halg.1]
  · rw [imagTransformCn, imagTransformDn, div_mul_div_comm, ← sq, mul_div_assoc', complexDen_def,
      halg.2]

private lemma hasDerivAt_imagTransformCn {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) {z : ℂ}
    (hz : ¬ IsComplexPole k z) :
    HasDerivAt (imagTransformCn k) (-imagTransformSn k z * imagTransformDn k z) z := by
  have hk' := sq_comp_lt_one hk0
  have hsq : √(1 - k ^ 2) ^ 2 = 1 - k ^ 2 := Real.sq_sqrt (by linarith)
  have hu : HasFDerivAt
      (fun w : ℂ ↦ TauCeti.Real.jacobiCn k w.re * TauCeti.Real.jacobiCn √(1 - k ^ 2) w.im)
      ((-TauCeti.Real.jacobiSn k z.re * TauCeti.Real.jacobiDn k z.re *
          TauCeti.Real.jacobiCn √(1 - k ^ 2) z.im) • Complex.reCLM +
        (-TauCeti.Real.jacobiCn k z.re * TauCeti.Real.jacobiSn √(1 - k ^ 2) z.im *
          TauCeti.Real.jacobiDn √(1 - k ^ 2) z.im) • Complex.imCLM) z := by
    refine ((hasFDerivAt_comp_re (TauCeti.Real.hasDerivAt_jacobiCn hk1 z.re)).mul
      (hasFDerivAt_comp_im (TauCeti.Real.hasDerivAt_jacobiCn hk' z.im))).congr_fderiv ?_
    ext w; simp; ring
  have hv : HasFDerivAt
      (fun w : ℂ ↦ -(TauCeti.Real.jacobiSn k w.re * TauCeti.Real.jacobiDn k w.re *
        TauCeti.Real.jacobiSn √(1 - k ^ 2) w.im * TauCeti.Real.jacobiDn √(1 - k ^ 2) w.im))
      ((-(TauCeti.Real.jacobiCn k z.re * TauCeti.Real.jacobiDn k z.re ^ 2 -
          k ^ 2 * TauCeti.Real.jacobiSn k z.re ^ 2 * TauCeti.Real.jacobiCn k z.re) *
          TauCeti.Real.jacobiSn √(1 - k ^ 2) z.im * TauCeti.Real.jacobiDn √(1 - k ^ 2) z.im) •
        Complex.reCLM +
        (-TauCeti.Real.jacobiSn k z.re * TauCeti.Real.jacobiDn k z.re *
          TauCeti.Real.jacobiCn √(1 - k ^ 2) z.im *
          (TauCeti.Real.jacobiDn √(1 - k ^ 2) z.im ^ 2 -
            (1 - k ^ 2) * TauCeti.Real.jacobiSn √(1 - k ^ 2) z.im ^ 2)) • Complex.imCLM) z := by
    refine ((((hasFDerivAt_comp_re (TauCeti.Real.hasDerivAt_jacobiSn hk1 z.re)).mul
      (hasFDerivAt_comp_re (TauCeti.Real.hasDerivAt_jacobiDn hk1 z.re))).mul
      (hasFDerivAt_comp_im (TauCeti.Real.hasDerivAt_jacobiSn hk' z.im))).mul
      (hasFDerivAt_comp_im (TauCeti.Real.hasDerivAt_jacobiDn hk' z.im))).neg.congr_fderiv ?_
    ext w; simp [hsq]; ring
  have ⟨hc2, hd2, hc12, hd12⟩ := real_jacobi_pyth_quad hk0 hk1 z
  have halg := cr_cn_alg hc2 hd2 hc12 hd12
  rw [show imagTransformCn k = fun t : ℂ ↦
      (((TauCeti.Real.jacobiCn k t.re * TauCeti.Real.jacobiCn √(1 - k ^ 2) t.im : ℝ) : ℂ) +
       ((-(TauCeti.Real.jacobiSn k t.re * TauCeti.Real.jacobiDn k t.re *
         TauCeti.Real.jacobiSn √(1 - k ^ 2) t.im *
         TauCeti.Real.jacobiDn √(1 - k ^ 2) t.im) : ℝ) : ℂ) * I) / (complexDen k t : ℂ) by
    funext t; rw [imagTransformCn]; push_cast; ring]
  refine hasDerivAt_complex_quot hu hv (hasFDerivAt_complexDen hk0 hk1 z) hz ?_ ?_
  · conv_rhs => rw [imagTransformSn, imagTransformDn, neg_mul, div_mul_div_comm, ← sq, ← neg_div]
    rw [complexDen_def, halg.1]
  · conv_rhs => rw [imagTransformSn, imagTransformDn, neg_mul, div_mul_div_comm, ← sq, ← neg_div,
      mul_div_assoc']
    rw [complexDen_def, halg.2]

private lemma hasDerivAt_imagTransformDn {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) {z : ℂ}
    (hz : ¬ IsComplexPole k z) :
    HasDerivAt (imagTransformDn k)
      (-(k : ℂ) ^ 2 * imagTransformSn k z * imagTransformCn k z) z := by
  have hk' := sq_comp_lt_one hk0
  have hsq : √(1 - k ^ 2) ^ 2 = 1 - k ^ 2 := Real.sq_sqrt (by linarith)
  have hu : HasFDerivAt
      (fun w : ℂ ↦ TauCeti.Real.jacobiDn k w.re * TauCeti.Real.jacobiCn √(1 - k ^ 2) w.im *
        TauCeti.Real.jacobiDn √(1 - k ^ 2) w.im)
      ((-k ^ 2 * TauCeti.Real.jacobiSn k z.re * TauCeti.Real.jacobiCn k z.re *
          TauCeti.Real.jacobiCn √(1 - k ^ 2) z.im * TauCeti.Real.jacobiDn √(1 - k ^ 2) z.im) •
        Complex.reCLM +
        (-TauCeti.Real.jacobiDn k z.re * TauCeti.Real.jacobiSn √(1 - k ^ 2) z.im *
          (TauCeti.Real.jacobiDn √(1 - k ^ 2) z.im ^ 2 +
            (1 - k ^ 2) * TauCeti.Real.jacobiCn √(1 - k ^ 2) z.im ^ 2)) • Complex.imCLM) z := by
    refine (((hasFDerivAt_comp_re (TauCeti.Real.hasDerivAt_jacobiDn hk1 z.re)).mul
      (hasFDerivAt_comp_im (TauCeti.Real.hasDerivAt_jacobiCn hk' z.im))).mul
      (hasFDerivAt_comp_im (TauCeti.Real.hasDerivAt_jacobiDn hk' z.im))).congr_fderiv ?_
    ext w; simp [hsq]; ring
  have hv : HasFDerivAt
      (fun w : ℂ ↦ -(k ^ 2 * TauCeti.Real.jacobiSn k w.re * TauCeti.Real.jacobiCn k w.re *
        TauCeti.Real.jacobiSn √(1 - k ^ 2) w.im))
      ((-k ^ 2 * TauCeti.Real.jacobiDn k z.re *
          (TauCeti.Real.jacobiCn k z.re ^ 2 - TauCeti.Real.jacobiSn k z.re ^ 2) *
          TauCeti.Real.jacobiSn √(1 - k ^ 2) z.im) • Complex.reCLM +
        (-k ^ 2 * TauCeti.Real.jacobiSn k z.re * TauCeti.Real.jacobiCn k z.re *
          TauCeti.Real.jacobiCn √(1 - k ^ 2) z.im * TauCeti.Real.jacobiDn √(1 - k ^ 2) z.im) •
        Complex.imCLM) z := by
    refine ((((hasFDerivAt_comp_re (TauCeti.Real.hasDerivAt_jacobiSn hk1 z.re)).const_mul
      (k ^ 2)).mul (hasFDerivAt_comp_re (TauCeti.Real.hasDerivAt_jacobiCn hk1 z.re))).mul
      (hasFDerivAt_comp_im (TauCeti.Real.hasDerivAt_jacobiSn hk' z.im))).neg.congr_fderiv ?_
    ext w; simp; ring
  have ⟨hc2, hd2, hc12, hd12⟩ := real_jacobi_pyth_quad hk0 hk1 z
  have halg := cr_dn_alg hc2 hd2 hc12 hd12
  rw [show imagTransformDn k = fun t : ℂ ↦
      (((TauCeti.Real.jacobiDn k t.re * TauCeti.Real.jacobiCn √(1 - k ^ 2) t.im *
          TauCeti.Real.jacobiDn √(1 - k ^ 2) t.im : ℝ) : ℂ) +
       ((-(k ^ 2 * TauCeti.Real.jacobiSn k t.re * TauCeti.Real.jacobiCn k t.re *
          TauCeti.Real.jacobiSn √(1 - k ^ 2) t.im) : ℝ) : ℂ) * I) / (complexDen k t : ℂ) by
    funext t; rw [imagTransformDn]; push_cast; ring]
  refine hasDerivAt_complex_quot hu hv (hasFDerivAt_complexDen hk0 hk1 z) hz ?_ ?_
  · conv_rhs => rw [imagTransformSn, imagTransformCn, mul_assoc, div_mul_div_comm, ← sq,
      mul_div_assoc', ← mul_assoc]
    rw [complexDen_def, halg.1]
  · conv_rhs => rw [imagTransformSn, imagTransformCn, mul_assoc, div_mul_div_comm, ← sq,
      mul_div_assoc', mul_div_assoc']
    rw [complexDen_def, halg.2]; ring

/-! ### Global Bridge to `complexJacobiSn`, `complexJacobiCn`, and `complexJacobiDn` -/

private lemma qTheta_zpow_eq_zero {s : ℂ} (hs : ‖s‖ < 1) (hs0 : s ≠ 0) (n : ℤ) :
    TauCeti.qTheta s (s ^ n) = 0 := by
  induction n using Int.induction_on with
  | zero => simp [TauCeti.qTheta_one]
  | succ m hm =>
    rw [zpow_add_one₀ hs0, mul_comm, TauCeti.qTheta_mul_left hs hs0 (zpow_ne_zero m hs0),
      hm, mul_zero]
  | pred m hm =>
    have hmul : TauCeti.qTheta s (s * s ^ (-(m : ℤ) - 1)) =
        -(s ^ (-(m : ℤ) - 1))⁻¹ * TauCeti.qTheta s (s ^ (-(m : ℤ) - 1)) :=
      TauCeti.qTheta_mul_left hs hs0 (zpow_ne_zero _ hs0)
    have hexp : s * s ^ (-(m : ℤ) - 1) = s ^ (-(m : ℤ)) := by
      rw [← zpow_one_add₀ hs0]; congr 1; ring
    rw [hexp, hm] at hmul
    exact (mul_eq_zero.mp hmul.symm).resolve_left
      (neg_ne_zero.mpr (inv_ne_zero (zpow_ne_zero _ hs0)))

private lemma qTheta_nome_exp_eq_zero_iff {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) (z : ℂ) :
    TauCeti.qTheta ((ellipticNome |k| : ℂ) ^ 2)
      ((ellipticNome |k| : ℂ) *
        Complex.exp (Complex.I * (Real.pi : ℂ) * z / (TauCeti.Real.legendreK |k| : ℂ))) = 0 ↔
      IsComplexPole k z := by
  have ha0 : 0 < |k| := abs_pos.mpr (sq_pos_iff.mp hk0)
  have ha1 : |k| < 1 := (sq_lt_one_iff_abs_lt_one k).mp hk1
  set K := TauCeti.Real.legendreK k
  set K' := TauCeti.Real.legendreK √(1 - k ^ 2)
  have hK_eq : TauCeti.Real.legendreK |k| = K := TauCeti.Real.legendreK_abs k
  have hK'_eq : TauCeti.Real.legendreK (complementaryModulus |k|) = K' := by
    rw [complementaryModulus_abs, complementaryModulus_def]
  have hK_ne : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (TauCeti.Real.legendreK_pos hk1).ne'
  have hq_exp : (ellipticNome |k| : ℂ) =
      Complex.exp (-(Real.pi : ℂ) * (K' : ℂ) / (K : ℂ)) := by
    rw [ellipticNome_def, hK_eq, hK'_eq, Complex.ofReal_exp]; push_cast; rfl
  have hs_exp : (ellipticNome |k| : ℂ) ^ 2 =
      Complex.exp (-2 * (Real.pi : ℂ) * (K' : ℂ) / (K : ℂ)) := by
    rw [hq_exp, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  have hq0 : (ellipticNome |k| : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ellipticNome_pos |k|).ne'
  have hs0 : (ellipticNome |k| : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hs_norm : ‖(ellipticNome |k| : ℂ) ^ 2‖ < 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (ellipticNome_pos |k|).le]
    exact pow_lt_one₀ (ellipticNome_pos |k|).le (ellipticNome_lt_one ha0 ha1) two_ne_zero
  have hqw : (ellipticNome |k| : ℂ) *
      Complex.exp (Complex.I * (Real.pi : ℂ) * z / (TauCeti.Real.legendreK |k| : ℂ)) =
      Complex.exp (-(Real.pi : ℂ) * (K' : ℂ) / (K : ℂ) +
        Complex.I * (Real.pi : ℂ) * z / (K : ℂ)) := by
    rw [hq_exp, hK_eq, ← Complex.exp_add]
  constructor
  · intro hq0_eq
    have hex : ∃ n : ℤ, (ellipticNome |k| : ℂ) *
        Complex.exp (Complex.I * (Real.pi : ℂ) * z / (TauCeti.Real.legendreK |k| : ℂ)) =
        ((ellipticNome |k| : ℂ) ^ 2) ^ n := by
      by_contra hno
      push Not at hno
      exact TauCeti.qTheta_ne_zero hs_norm hno hq0_eq
    obtain ⟨n, hn⟩ := hex
    rw [hqw, hs_exp, ← Complex.exp_intCast_mul, Complex.exp_eq_exp_iff_exists_int] at hn
    obtain ⟨m, hm⟩ := hn
    rw [isComplexPole_iff hk0 hk1]
    refine ⟨m, n - 1, ?_⟩
    have hK'cast : ((2 * ((n - 1 : ℤ) : ℝ) + 1) * K' : ℝ) = (2 * (n : ℝ) - 1) * K' := by
      push_cast; ring
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hz' : Complex.I * (Real.pi : ℂ) * z =
        Complex.I * (Real.pi : ℂ) *
          (((2 * (m : ℝ) * K : ℝ) : ℂ) + (((2 * (n : ℝ) - 1) * K' : ℝ) : ℂ) * Complex.I) := by
      have hm' : -(Real.pi : ℂ) * (K' : ℂ) / (K : ℂ) +
          Complex.I * (Real.pi : ℂ) * z / (K : ℂ) =
          (n : ℂ) * (-2 * (Real.pi : ℂ) * (K' : ℂ) / (K : ℂ)) +
            (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        simpa [mul_comm, mul_assoc, mul_left_comm] using hm
      have hmul := congrArg (· * (K : ℂ)) hm'
      field_simp [hK_ne] at hmul
      push_cast
      have hmul2 : -((Real.pi : ℂ) * (K' : ℂ)) + Complex.I * (Real.pi : ℂ) * z =
          (n : ℂ) * (-2 * (Real.pi : ℂ) * (K' : ℂ)) +
            (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (K : ℂ)) := by
        calc -((Real.pi : ℂ) * (K' : ℂ)) + Complex.I * (Real.pi : ℂ) * z
            = (Real.pi : ℂ) * (-K' + Complex.I * z) := by ring
          _ = (Real.pi : ℂ) * (2 * (-(K' * (n : ℂ)) + K * Complex.I * (m : ℂ))) := by rw [hmul]
          _ = (n : ℂ) * (-2 * (Real.pi : ℂ) * (K' : ℂ)) +
                (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (K : ℂ)) := by ring
      linear_combination hmul2 - (Real.pi : ℂ) * ((2 * (n : ℂ) - 1) * (K' : ℂ)) * Complex.I_sq
    rw [hK'cast]
    exact mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero hpi) hz'
  · intro hpole
    obtain ⟨m, n, hz⟩ := (isComplexPole_iff hk0 hk1 z).mp hpole
    have hexp_eq : (ellipticNome |k| : ℂ) *
        Complex.exp (Complex.I * (Real.pi : ℂ) * z / (TauCeti.Real.legendreK |k| : ℂ)) =
        ((ellipticNome |k| : ℂ) ^ 2) ^ (n + 1 : ℤ) := by
      rw [hqw, hs_exp, ← Complex.exp_intCast_mul, hz, Complex.exp_eq_exp_iff_exists_int]
      refine ⟨m, ?_⟩
      push_cast; field_simp [hK_ne]; ring_nf; rw [Complex.I_sq]; ring
    rw [hexp_eq]; exact qTheta_zpow_eq_zero hs_norm hs0 (n + 1)

private lemma complexJacobi_eq_imagTransform_aux {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) :
    (∀ z : ℂ, complexJacobiSn k z = imagTransformSn k z) ∧
    (∀ z : ℂ, complexJacobiCn k z = imagTransformCn k z) ∧
    (∀ z : ℂ, complexJacobiDn k z = imagTransformDn k z) := by
  have hk0' : k ≠ 0 := sq_pos_iff.mp hk0
  have ha0 : 0 < |k| := abs_pos.mpr hk0'
  have ha1 : |k| < 1 := (sq_lt_one_iff_abs_lt_one k).mp hk1
  set s : ℂ := (ellipticNome |k| : ℂ) ^ 2
  have hs_norm : ‖s‖ < 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (ellipticNome_pos |k|).le]
    exact pow_lt_one₀ (ellipticNome_pos |k|).le (ellipticNome_lt_one ha0 ha1) two_ne_zero
  have hK_ne : (TauCeti.Real.legendreK |k| : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (TauCeti.Real.legendreK_abs k ▸ TauCeti.Real.legendreK_pos hk1).ne'
  set U : Set ℂ := {z : ℂ | ¬ IsComplexPole k z}
  have hU_open : IsOpen U := isOpen_setOf_not_isComplexPole k
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num
  have hU_conn : IsConnected U :=
    (countable_setOf_isComplexPole hk0 hk1).isConnected_compl_of_one_lt_rank hrank
  have hden_diff : Differentiable ℂ (fun z : ℂ ↦
      TauCeti.qTheta s ((ellipticNome |k| : ℂ) *
        Complex.exp (Complex.I * (Real.pi : ℂ) * z / (TauCeti.Real.legendreK |k| : ℂ)))) := by
    have hK_eq : TauCeti.Real.legendreK |k| = TauCeti.Real.legendreK k :=
      TauCeti.Real.legendreK_abs k
    set K := TauCeti.Real.legendreK k
    set K' := TauCeti.Real.legendreK √(1 - k ^ 2)
    have hK'_eq : TauCeti.Real.legendreK (complementaryModulus |k|) = K' := by
      rw [complementaryModulus_abs, complementaryModulus_def]
    have hq_exp : (ellipticNome |k| : ℂ) =
        Complex.exp (-(Real.pi : ℂ) * (K' : ℂ) / (K : ℂ)) := by
      rw [ellipticNome_def, hK_eq, hK'_eq, Complex.ofReal_exp]; push_cast; rfl
    have heq : (fun z : ℂ ↦ TauCeti.qTheta s ((ellipticNome |k| : ℂ) *
        Complex.exp (Complex.I * (Real.pi : ℂ) * z / (TauCeti.Real.legendreK |k| : ℂ)))) =
        fun z : ℂ ↦ TauCeti.qTheta s (Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          ((z + Complex.I * (K' : ℂ)) / (2 * (K : ℂ))))) := by
      funext z; congr 1
      rw [hq_exp, hK_eq, ← Complex.exp_add]; congr 1
      have hK_ne' : (K : ℂ) ≠ 0 := by rwa [← hK_eq]
      field_simp [hK_ne']
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [heq]
    exact (TauCeti.differentiable_qTheta_exp hs_norm).comp
      ((differentiable_id.add_const _).div_const _)
  have hden_ne : ∀ z ∈ U, TauCeti.qTheta s ((ellipticNome |k| : ℂ) *
      Complex.exp (Complex.I * (Real.pi : ℂ) * z / (TauCeti.Real.legendreK |k| : ℂ))) ≠ 0 :=
    fun z hz h0 ↦ hz ((qTheta_nome_exp_eq_zero_iff hk0 hk1 z).mp h0)
  have hsn_diffOn : DifferentiableOn ℂ (complexJacobiSn k) U := by
    have hfun : complexJacobiSn k = fun z : ℂ ↦
        (TauCeti.qTheta s (-(ellipticNome |k| : ℂ)) / TauCeti.qTheta s (-1)) *
          (Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * z /
              (2 * (TauCeti.Real.legendreK |k| : ℂ))) *
            TauCeti.qTheta s
              (Complex.exp (Complex.I * (Real.pi : ℂ) * z / (TauCeti.Real.legendreK |k| : ℂ))) /
            TauCeti.qTheta s ((ellipticNome |k| : ℂ) *
              Complex.exp (Complex.I * (Real.pi : ℂ) * z / (TauCeti.Real.legendreK |k| : ℂ)))) :=
      funext (complexJacobiSn_def hk1 hk0')
    rw [hfun]
    have hq_diff : Differentiable ℂ (fun z : ℂ ↦ TauCeti.qTheta s
        (Complex.exp (Complex.I * (Real.pi : ℂ) * z / (TauCeti.Real.legendreK |k| : ℂ)))) := by
      have heq : (fun z : ℂ ↦ TauCeti.qTheta s
          (Complex.exp (Complex.I * (Real.pi : ℂ) * z / (TauCeti.Real.legendreK |k| : ℂ)))) =
          fun z : ℂ ↦ TauCeti.qTheta s (Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            (z / (2 * (TauCeti.Real.legendreK |k| : ℂ))))) := by
        funext z; congr 2; ring
      rw [heq]
      exact (TauCeti.differentiable_qTheta_exp hs_norm).comp (differentiable_id.div_const _)
    have hexp_diff : Differentiable ℂ (fun z : ℂ ↦ Complex.I *
        Complex.exp (-Complex.I * (Real.pi : ℂ) * z / (2 * (TauCeti.Real.legendreK |k| : ℂ)))) := by
      fun_prop
    intro z hz
    exact ((((hexp_diff z).mul (hq_diff z)).div (hden_diff z) (hden_ne z hz)).const_mul
      _).differentiableWithinAt
  have hcn_diffOn : DifferentiableOn ℂ (complexJacobiCn k) U := by
    have hfun : complexJacobiCn k = fun z : ℂ ↦
        (TauCeti.qTheta s (ellipticNome |k| : ℂ) / TauCeti.qTheta s (-1)) *
          (Complex.exp (-Complex.I * (Real.pi : ℂ) * z / (2 * (TauCeti.Real.legendreK |k| : ℂ))) *
            TauCeti.qTheta s
              (-Complex.exp (Complex.I * (Real.pi : ℂ) * z / (TauCeti.Real.legendreK |k| : ℂ))) /
            TauCeti.qTheta s ((ellipticNome |k| : ℂ) *
              Complex.exp (Complex.I * (Real.pi : ℂ) * z / (TauCeti.Real.legendreK |k| : ℂ)))) :=
      funext (complexJacobiCn_def hk1 hk0')
    rw [hfun]
    have hq_diff : Differentiable ℂ (fun z : ℂ ↦ TauCeti.qTheta s
        (-Complex.exp (Complex.I * (Real.pi : ℂ) * z / (TauCeti.Real.legendreK |k| : ℂ)))) := by
      have heq : (fun z : ℂ ↦ TauCeti.qTheta s
          (-Complex.exp (Complex.I * (Real.pi : ℂ) * z / (TauCeti.Real.legendreK |k| : ℂ)))) =
          fun z : ℂ ↦ TauCeti.qTheta s (Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            ((z + (TauCeti.Real.legendreK |k| : ℂ)) /
              (2 * (TauCeti.Real.legendreK |k| : ℂ))))) := by
        funext z; congr 1
        have hsum : 2 * (Real.pi : ℂ) * Complex.I *
            ((z + (TauCeti.Real.legendreK |k| : ℂ)) / (2 * (TauCeti.Real.legendreK |k| : ℂ))) =
            Complex.I * (Real.pi : ℂ) * z / (TauCeti.Real.legendreK |k| : ℂ) +
              (Real.pi : ℂ) * Complex.I := by
          field_simp [hK_ne]
        rw [hsum, Complex.exp_add, Complex.exp_pi_mul_I]; ring
      rw [heq]
      exact (TauCeti.differentiable_qTheta_exp hs_norm).comp
        ((differentiable_id.add_const _).div_const _)
    have hexp_diff : Differentiable ℂ (fun z : ℂ ↦
        Complex.exp (-Complex.I * (Real.pi : ℂ) * z / (2 * (TauCeti.Real.legendreK |k| : ℂ)))) := by
      fun_prop
    intro z hz
    exact ((((hexp_diff z).mul (hq_diff z)).div (hden_diff z) (hden_ne z hz)).const_mul
      _).differentiableWithinAt
  have hdn_diffOn : DifferentiableOn ℂ (complexJacobiDn k) U := by
    have hfun : complexJacobiDn k = fun z : ℂ ↦
        (TauCeti.qTheta s (ellipticNome |k| : ℂ) / TauCeti.qTheta s (-(ellipticNome |k| : ℂ))) *
          (TauCeti.qTheta s (-(ellipticNome |k| : ℂ) *
              Complex.exp (Complex.I * (Real.pi : ℂ) * z / (TauCeti.Real.legendreK |k| : ℂ))) /
            TauCeti.qTheta s ((ellipticNome |k| : ℂ) *
              Complex.exp (Complex.I * (Real.pi : ℂ) * z / (TauCeti.Real.legendreK |k| : ℂ)))) :=
      funext (complexJacobiDn_def hk1 hk0')
    rw [hfun]
    have hq_diff : Differentiable ℂ (fun z : ℂ ↦ TauCeti.qTheta s (-(ellipticNome |k| : ℂ) *
        Complex.exp (Complex.I * (Real.pi : ℂ) * z / (TauCeti.Real.legendreK |k| : ℂ)))) := by
      have hK_eq : TauCeti.Real.legendreK |k| = TauCeti.Real.legendreK k :=
        TauCeti.Real.legendreK_abs k
      set K := TauCeti.Real.legendreK k
      set K' := TauCeti.Real.legendreK √(1 - k ^ 2)
      have hK'_eq : TauCeti.Real.legendreK (complementaryModulus |k|) = K' := by
        rw [complementaryModulus_abs, complementaryModulus_def]
      have hq_exp : (ellipticNome |k| : ℂ) =
          Complex.exp (-(Real.pi : ℂ) * (K' : ℂ) / (K : ℂ)) := by
        rw [ellipticNome_def, hK_eq, hK'_eq, Complex.ofReal_exp]; push_cast; rfl
      have heq : (fun z : ℂ ↦ TauCeti.qTheta s (-(ellipticNome |k| : ℂ) *
          Complex.exp (Complex.I * (Real.pi : ℂ) * z / (TauCeti.Real.legendreK |k| : ℂ)))) =
          fun z : ℂ ↦ TauCeti.qTheta s (Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            ((z + (K : ℂ) + Complex.I * (K' : ℂ)) / (2 * (K : ℂ))))) := by
        funext z; congr 1
        have hK_ne' : (K : ℂ) ≠ 0 := by rwa [← hK_eq]
        have hsum : 2 * (Real.pi : ℂ) * Complex.I *
            ((z + (K : ℂ) + Complex.I * (K' : ℂ)) / (2 * (K : ℂ))) =
            (-(Real.pi : ℂ) * (K' : ℂ) / (K : ℂ) +
              Complex.I * (Real.pi : ℂ) * z / (K : ℂ)) + (Real.pi : ℂ) * Complex.I := by
          field_simp [hK_ne']
          ring_nf
          rw [Complex.I_sq]
          ring
        rw [hsum, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_add, ← hq_exp, hK_eq]; ring
      rw [heq]
      exact (TauCeti.differentiable_qTheta_exp hs_norm).comp
        (((differentiable_id.add_const _).add_const _).div_const _)
    intro z hz
    exact (((hq_diff z).div (hden_diff z) (hden_ne z hz)).const_mul _).differentiableWithinAt
  have hid : ∀ {φ ψ : ℂ → ℂ},
      DifferentiableOn ℂ φ U → DifferentiableOn ℂ ψ U →
      (∀ x : ℝ, φ (x : ℂ) = ψ (x : ℂ)) →
      ∀ z ∈ U, φ z = ψ z := by
    intro φ ψ hφ hψ hreal z hz
    have hdiff : DifferentiableOn ℂ (fun w ↦ φ w - ψ w) U := hφ.sub hψ
    have han := (Complex.analyticOnNhd_iff_differentiableOn hU_open).mpr hdiff
    have h0U : (0 : ℂ) ∈ U := not_isComplexPole_zero k
    have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), φ w - ψ w = 0 := by
      rw [Filter.Frequently, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
      rintro ⟨ε, hε, hball⟩
      have hdist : dist ((ε / 2 : ℝ) : ℂ) (0 : ℂ) < ε := by
        rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
        exact half_lt_self hε
      exact hball hdist (Complex.ofReal_ne_zero.mpr (half_pos hε).ne')
        (sub_eq_zero.mpr (hreal (ε / 2)))
    exact sub_eq_zero.mp
      (han.eqOn_zero_of_preconnected_of_frequently_eq_zero hU_conn.isPreconnected h0U hfreq hz)
  have hsn_U : ∀ z ∈ U, complexJacobiSn k z = imagTransformSn k z :=
    hid hsn_diffOn
      (fun z hz ↦ (hasDerivAt_imagTransformSn hk0 hk1 hz).differentiableAt.differentiableWithinAt)
      (fun x ↦ by rw [complexJacobiSn_ofReal hk1, imagTransformSn_ofReal])
  have hcn_U : ∀ z ∈ U, complexJacobiCn k z = imagTransformCn k z :=
    hid hcn_diffOn
      (fun z hz ↦ (hasDerivAt_imagTransformCn hk0 hk1 hz).differentiableAt.differentiableWithinAt)
      (fun x ↦ by rw [complexJacobiCn_ofReal hk1, imagTransformCn_ofReal])
  have hdn_U : ∀ z ∈ U, complexJacobiDn k z = imagTransformDn k z :=
    hid hdn_diffOn
      (fun z hz ↦ (hasDerivAt_imagTransformDn hk0 hk1 hz).differentiableAt.differentiableWithinAt)
      (fun x ↦ by rw [complexJacobiDn_ofReal hk1, imagTransformDn_ofReal])
  refine ⟨fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩
  · by_cases hz : IsComplexPole k z
    · have hq := (qTheta_nome_exp_eq_zero_iff hk0 hk1 z).mpr hz
      have hd : complexDen k z = 0 := hz
      rw [complexJacobiSn_def hk1 hk0', imagTransformSn, hd]; dsimp only; rw [hq]; simp
    · exact hsn_U z hz
  · by_cases hz : IsComplexPole k z
    · have hq := (qTheta_nome_exp_eq_zero_iff hk0 hk1 z).mpr hz
      have hd : complexDen k z = 0 := hz
      rw [complexJacobiCn_def hk1 hk0', imagTransformCn, hd]; dsimp only; rw [hq]; simp
    · exact hcn_U z hz
  · by_cases hz : IsComplexPole k z
    · have hq := (qTheta_nome_exp_eq_zero_iff hk0 hk1 z).mpr hz
      have hd : complexDen k z = 0 := hz
      rw [complexJacobiDn_def hk1 hk0', imagTransformDn, hd]; dsimp only; rw [hq]; simp
    · exact hdn_U z hz

/-- Global identification of `JacobiElliptic.complexJacobiSn` with Jacobi's imaginary
transformation on `ℂ` for `0 < k ^ 2 < 1` (including totalized value `0` at poles). -/
theorem complexJacobiSn_eq_imagTransform {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) (z : ℂ) :
    complexJacobiSn k z =
      (((TauCeti.Real.jacobiSn k z.re * TauCeti.Real.jacobiDn √(1 - k ^ 2) z.im : ℝ) : ℂ) +
        ((TauCeti.Real.jacobiCn k z.re * TauCeti.Real.jacobiDn k z.re *
          TauCeti.Real.jacobiSn √(1 - k ^ 2) z.im *
          TauCeti.Real.jacobiCn √(1 - k ^ 2) z.im : ℝ) : ℂ) * I) / (complexDen k z : ℂ) :=
  (complexJacobi_eq_imagTransform_aux hk0 hk1).1 z

/-- Global identification of `JacobiElliptic.complexJacobiCn` with Jacobi's imaginary
transformation on `ℂ` for `0 < k ^ 2 < 1` (including totalized value `0` at poles). -/
theorem complexJacobiCn_eq_imagTransform {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) (z : ℂ) :
    complexJacobiCn k z =
      (((TauCeti.Real.jacobiCn k z.re * TauCeti.Real.jacobiCn √(1 - k ^ 2) z.im : ℝ) : ℂ) -
        ((TauCeti.Real.jacobiSn k z.re * TauCeti.Real.jacobiDn k z.re *
          TauCeti.Real.jacobiSn √(1 - k ^ 2) z.im *
          TauCeti.Real.jacobiDn √(1 - k ^ 2) z.im : ℝ) : ℂ) * I) / (complexDen k z : ℂ) :=
  (complexJacobi_eq_imagTransform_aux hk0 hk1).2.1 z

/-- Global identification of `JacobiElliptic.complexJacobiDn` with Jacobi's imaginary
transformation on `ℂ` for `0 < k ^ 2 < 1` (including totalized value `0` at poles). -/
theorem complexJacobiDn_eq_imagTransform {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) (z : ℂ) :
    complexJacobiDn k z =
      (((TauCeti.Real.jacobiDn k z.re * TauCeti.Real.jacobiCn √(1 - k ^ 2) z.im *
          TauCeti.Real.jacobiDn √(1 - k ^ 2) z.im : ℝ) : ℂ) -
        ((k ^ 2 * TauCeti.Real.jacobiSn k z.re * TauCeti.Real.jacobiCn k z.re *
          TauCeti.Real.jacobiSn √(1 - k ^ 2) z.im : ℝ) : ℂ) * I) / (complexDen k z : ℂ) :=
  (complexJacobi_eq_imagTransform_aux hk0 hk1).2.2 z

/-! ### Complex Jacobi Functions Factored onto `complexJacobi*` -/

/-- The complex Jacobi elliptic sine `sn(z, k)`, factored onto
`JacobiElliptic.complexJacobiSn` on `0 < k ^ 2 < 1` and extended by Jacobi's imaginary
transformation formula elsewhere. -/
noncomputable def complexSn (k : ℝ) (z : ℂ) : ℂ :=
  if 0 < k ^ 2 ∧ k ^ 2 < 1 then complexJacobiSn k z else imagTransformSn k z

/-- The complex Jacobi elliptic cosine `cn(z, k)`, factored onto
`JacobiElliptic.complexJacobiCn` on `0 < k ^ 2 < 1` and extended by Jacobi's imaginary
transformation formula elsewhere. -/
noncomputable def complexCn (k : ℝ) (z : ℂ) : ℂ :=
  if 0 < k ^ 2 ∧ k ^ 2 < 1 then complexJacobiCn k z else imagTransformCn k z

/-- The complex Jacobi delta amplitude `dn(z, k)`, factored onto
`JacobiElliptic.complexJacobiDn` on `0 < k ^ 2 < 1` and extended by Jacobi's imaginary
transformation formula elsewhere. -/
noncomputable def complexDn (k : ℝ) (z : ℂ) : ℂ :=
  if 0 < k ^ 2 ∧ k ^ 2 < 1 then complexJacobiDn k z else imagTransformDn k z

/-- Agreement of `JacobiElliptic.complexJacobiSn` and `JacobiElliptic.complexSn` for
`0 < k ^ 2 < 1`. -/
theorem complexJacobiSn_eq_complexSn {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) (z : ℂ) :
    complexJacobiSn k z = complexSn k z := by
  simp [complexSn, hk0, hk1]

/-- Agreement of `JacobiElliptic.complexJacobiCn` and `JacobiElliptic.complexCn` for
`0 < k ^ 2 < 1`. -/
theorem complexJacobiCn_eq_complexCn {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) (z : ℂ) :
    complexJacobiCn k z = complexCn k z := by
  simp [complexCn, hk0, hk1]

/-- Agreement of `JacobiElliptic.complexJacobiDn` and `JacobiElliptic.complexDn` for
`0 < k ^ 2 < 1`. -/
theorem complexJacobiDn_eq_complexDn {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) (z : ℂ) :
    complexJacobiDn k z = complexDn k z := by
  simp [complexDn, hk0, hk1]

/-- Definitional formula for `JacobiElliptic.complexSn`. -/
theorem complexSn_def (k : ℝ) (z : ℂ) :
    complexSn k z =
      (((TauCeti.Real.jacobiSn k z.re * TauCeti.Real.jacobiDn √(1 - k ^ 2) z.im : ℝ) : ℂ) +
        ((TauCeti.Real.jacobiCn k z.re * TauCeti.Real.jacobiDn k z.re *
          TauCeti.Real.jacobiSn √(1 - k ^ 2) z.im *
          TauCeti.Real.jacobiCn √(1 - k ^ 2) z.im : ℝ) : ℂ) * I) / (complexDen k z : ℂ) := by
  rw [complexSn]; split_ifs with hk
  · exact complexJacobiSn_eq_imagTransform hk.1 hk.2 z
  · rfl

/-- Definitional formula for `JacobiElliptic.complexCn`. -/
theorem complexCn_def (k : ℝ) (z : ℂ) :
    complexCn k z =
      (((TauCeti.Real.jacobiCn k z.re * TauCeti.Real.jacobiCn √(1 - k ^ 2) z.im : ℝ) : ℂ) -
        ((TauCeti.Real.jacobiSn k z.re * TauCeti.Real.jacobiDn k z.re *
          TauCeti.Real.jacobiSn √(1 - k ^ 2) z.im *
          TauCeti.Real.jacobiDn √(1 - k ^ 2) z.im : ℝ) : ℂ) * I) / (complexDen k z : ℂ) := by
  rw [complexCn]; split_ifs with hk
  · exact complexJacobiCn_eq_imagTransform hk.1 hk.2 z
  · rfl

/-- Definitional formula for `JacobiElliptic.complexDn`. -/
theorem complexDn_def (k : ℝ) (z : ℂ) :
    complexDn k z =
      (((TauCeti.Real.jacobiDn k z.re * TauCeti.Real.jacobiCn √(1 - k ^ 2) z.im *
          TauCeti.Real.jacobiDn √(1 - k ^ 2) z.im : ℝ) : ℂ) -
        ((k ^ 2 * TauCeti.Real.jacobiSn k z.re * TauCeti.Real.jacobiCn k z.re *
          TauCeti.Real.jacobiSn √(1 - k ^ 2) z.im : ℝ) : ℂ) * I) / (complexDen k z : ℂ) := by
  rw [complexDn]; split_ifs with hk
  · exact complexJacobiDn_eq_imagTransform hk.1 hk.2 z
  · rfl

/-- On the real axis, `JacobiElliptic.complexSn` restricts to `TauCeti.Real.jacobiSn`. -/
@[simp]
theorem complexSn_ofReal (k x : ℝ) : complexSn k (x : ℂ) = (TauCeti.Real.jacobiSn k x : ℂ) := by
  simp [complexSn_def, TauCeti.Real.jacobiSn_zero, TauCeti.Real.jacobiDn_zero]

/-- On the real axis, `JacobiElliptic.complexCn` restricts to `TauCeti.Real.jacobiCn`. -/
@[simp]
theorem complexCn_ofReal (k x : ℝ) : complexCn k (x : ℂ) = (TauCeti.Real.jacobiCn k x : ℂ) := by
  simp [complexCn_def, TauCeti.Real.jacobiSn_zero, TauCeti.Real.jacobiCn_zero]

/-- On the real axis, `JacobiElliptic.complexDn` restricts to `TauCeti.Real.jacobiDn`. -/
@[simp]
theorem complexDn_ofReal (k x : ℝ) : complexDn k (x : ℂ) = (TauCeti.Real.jacobiDn k x : ℂ) := by
  simp [complexDn_def, TauCeti.Real.jacobiSn_zero, TauCeti.Real.jacobiCn_zero,
    TauCeti.Real.jacobiDn_zero]

/-- Value of `JacobiElliptic.complexSn` at zero: `sn(0, k) = 0`. -/
@[simp]
theorem complexSn_zero (k : ℝ) : complexSn k 0 = 0 := by
  simpa [TauCeti.Real.jacobiSn_zero] using complexSn_ofReal k 0

/-- Value of `JacobiElliptic.complexCn` at zero: `cn(0, k) = 1`. -/
@[simp]
theorem complexCn_zero (k : ℝ) : complexCn k 0 = 1 := by
  simpa [TauCeti.Real.jacobiCn_zero] using complexCn_ofReal k 0

/-- Value of `JacobiElliptic.complexDn` at zero: `dn(0, k) = 1`. -/
@[simp]
theorem complexDn_zero (k : ℝ) : complexDn k 0 = 1 := by
  simpa [TauCeti.Real.jacobiDn_zero] using complexDn_ofReal k 0

/-- `JacobiElliptic.complexSn` is odd in `z`. -/
theorem complexSn_neg (k : ℝ) (z : ℂ) : complexSn k (-z) = -complexSn k z := by
  simp only [complexSn_def, neg_re, neg_im, complexDen_neg,
    TauCeti.Real.jacobiSn_neg, TauCeti.Real.jacobiCn_neg, TauCeti.Real.jacobiDn_neg]
  push_cast; ring

/-- `JacobiElliptic.complexCn` is even in `z`. -/
theorem complexCn_neg (k : ℝ) (z : ℂ) : complexCn k (-z) = complexCn k z := by
  simp only [complexCn_def, neg_re, neg_im, complexDen_neg,
    TauCeti.Real.jacobiSn_neg, TauCeti.Real.jacobiCn_neg, TauCeti.Real.jacobiDn_neg]
  push_cast; ring

/-- `JacobiElliptic.complexDn` is even in `z`. -/
theorem complexDn_neg (k : ℝ) (z : ℂ) : complexDn k (-z) = complexDn k z := by
  simp only [complexDn_def, neg_re, neg_im, complexDen_neg,
    TauCeti.Real.jacobiSn_neg, TauCeti.Real.jacobiCn_neg, TauCeti.Real.jacobiDn_neg]
  push_cast; ring

/-! ### Double Periodicity and Half-Period Shifts -/

/-- Shifting by `2K` leaves `complexDen k` invariant. -/
theorem complexDen_add_two_mul_K {k : ℝ} (hk1 : k ^ 2 < 1) (z : ℂ) :
    complexDen k (z + 2 * (TauCeti.Real.legendreK k : ℂ)) = complexDen k z := by
  have hre : (z + 2 * (TauCeti.Real.legendreK k : ℂ)).re = z.re + 2 * TauCeti.Real.legendreK k := by
    simp
  have him : (z + 2 * (TauCeti.Real.legendreK k : ℂ)).im = z.im := by simp
  rw [complexDen_def, complexDen_def, hre, him, TauCeti.Real.jacobiSn_antiperiodic hk1]; ring

/-- Shifting `z` by `2K` negates `complexSn k z`. -/
theorem complexSn_add_two_mul_K {k : ℝ} (hk1 : k ^ 2 < 1) (z : ℂ) :
    complexSn k (z + 2 * (TauCeti.Real.legendreK k : ℂ)) = -complexSn k z := by
  have hre : (z + 2 * (TauCeti.Real.legendreK k : ℂ)).re = z.re + 2 * TauCeti.Real.legendreK k := by
    simp
  have him : (z + 2 * (TauCeti.Real.legendreK k : ℂ)).im = z.im := by simp
  rw [complexSn_def, complexSn_def, complexDen_add_two_mul_K hk1, hre, him,
    TauCeti.Real.jacobiSn_antiperiodic hk1, TauCeti.Real.jacobiCn_antiperiodic hk1,
    TauCeti.Real.jacobiDn_periodic hk1]
  push_cast; ring

/-- Shifting `z` by `2K` negates `complexCn k z`. -/
theorem complexCn_add_two_mul_K {k : ℝ} (hk1 : k ^ 2 < 1) (z : ℂ) :
    complexCn k (z + 2 * (TauCeti.Real.legendreK k : ℂ)) = -complexCn k z := by
  have hre : (z + 2 * (TauCeti.Real.legendreK k : ℂ)).re = z.re + 2 * TauCeti.Real.legendreK k := by
    simp
  have him : (z + 2 * (TauCeti.Real.legendreK k : ℂ)).im = z.im := by simp
  rw [complexCn_def, complexCn_def, complexDen_add_two_mul_K hk1, hre, him,
    TauCeti.Real.jacobiSn_antiperiodic hk1, TauCeti.Real.jacobiCn_antiperiodic hk1,
    TauCeti.Real.jacobiDn_periodic hk1]
  push_cast; ring

/-- Shifting `z` by `2K` leaves `complexDn k z` invariant. -/
theorem complexDn_add_two_mul_K {k : ℝ} (hk1 : k ^ 2 < 1) (z : ℂ) :
    complexDn k (z + 2 * (TauCeti.Real.legendreK k : ℂ)) = complexDn k z := by
  have hre : (z + 2 * (TauCeti.Real.legendreK k : ℂ)).re = z.re + 2 * TauCeti.Real.legendreK k := by
    simp
  have him : (z + 2 * (TauCeti.Real.legendreK k : ℂ)).im = z.im := by simp
  rw [complexDn_def, complexDn_def, complexDen_add_two_mul_K hk1, hre, him,
    TauCeti.Real.jacobiSn_antiperiodic hk1, TauCeti.Real.jacobiCn_antiperiodic hk1,
    TauCeti.Real.jacobiDn_periodic hk1]
  push_cast; ring

/-- `JacobiElliptic.complexSn` has real period `4K`. -/
theorem complexSn_add_four_mul_K {k : ℝ} (hk1 : k ^ 2 < 1) (z : ℂ) :
    complexSn k (z + 4 * (TauCeti.Real.legendreK k : ℂ)) = complexSn k z := by
  rw [show z + 4 * (TauCeti.Real.legendreK k : ℂ) =
      (z + 2 * (TauCeti.Real.legendreK k : ℂ)) + 2 * (TauCeti.Real.legendreK k : ℂ) by ring,
    complexSn_add_two_mul_K hk1, complexSn_add_two_mul_K hk1, neg_neg]

/-- `JacobiElliptic.complexCn` has real period `4K`. -/
theorem complexCn_add_four_mul_K {k : ℝ} (hk1 : k ^ 2 < 1) (z : ℂ) :
    complexCn k (z + 4 * (TauCeti.Real.legendreK k : ℂ)) = complexCn k z := by
  rw [show z + 4 * (TauCeti.Real.legendreK k : ℂ) =
      (z + 2 * (TauCeti.Real.legendreK k : ℂ)) + 2 * (TauCeti.Real.legendreK k : ℂ) by ring,
    complexCn_add_two_mul_K hk1, complexCn_add_two_mul_K hk1, neg_neg]

/-- `JacobiElliptic.complexDn` has real period `4K`. -/
theorem complexDn_add_four_mul_K {k : ℝ} (hk1 : k ^ 2 < 1) (z : ℂ) :
    complexDn k (z + 4 * (TauCeti.Real.legendreK k : ℂ)) = complexDn k z := by
  rw [show z + 4 * (TauCeti.Real.legendreK k : ℂ) =
      (z + 2 * (TauCeti.Real.legendreK k : ℂ)) + 2 * (TauCeti.Real.legendreK k : ℂ) by ring,
    complexDn_add_two_mul_K hk1, complexDn_add_two_mul_K hk1]

/-- Shifting by `2 K' i` leaves `complexDen k` invariant. -/
theorem complexDen_add_two_mul_K'_mul_I {k : ℝ} (hk0 : 0 < k ^ 2) (_hk1 : k ^ 2 < 1) (z : ℂ) :
    complexDen k (z + 2 * (TauCeti.Real.legendreK √(1 - k ^ 2) : ℂ) * I) = complexDen k z := by
  have hk' := sq_comp_lt_one hk0
  have hre : (z + 2 * (TauCeti.Real.legendreK √(1 - k ^ 2) : ℂ) * I).re = z.re := by simp
  have him : (z + 2 * (TauCeti.Real.legendreK √(1 - k ^ 2) : ℂ) * I).im =
      z.im + 2 * TauCeti.Real.legendreK √(1 - k ^ 2) := by simp
  rw [complexDen_def, complexDen_def, hre, him,
    TauCeti.Real.jacobiSn_antiperiodic hk', TauCeti.Real.jacobiCn_antiperiodic hk']; ring

/-- Shifting `z` by `2 K' i` leaves `complexSn k z` invariant. -/
theorem complexSn_add_two_mul_K'_mul_I {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) (z : ℂ) :
    complexSn k (z + 2 * (TauCeti.Real.legendreK √(1 - k ^ 2) : ℂ) * I) = complexSn k z := by
  have hk' := sq_comp_lt_one hk0
  have hre : (z + 2 * (TauCeti.Real.legendreK √(1 - k ^ 2) : ℂ) * I).re = z.re := by simp
  have him : (z + 2 * (TauCeti.Real.legendreK √(1 - k ^ 2) : ℂ) * I).im =
      z.im + 2 * TauCeti.Real.legendreK √(1 - k ^ 2) := by simp
  rw [complexSn_def, complexSn_def, complexDen_add_two_mul_K'_mul_I hk0 hk1, hre, him,
    TauCeti.Real.jacobiSn_antiperiodic hk', TauCeti.Real.jacobiCn_antiperiodic hk',
    TauCeti.Real.jacobiDn_periodic hk']
  push_cast; ring

/-- Shifting `z` by `2 K' i` negates `complexCn k z`. -/
theorem complexCn_add_two_mul_K'_mul_I {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) (z : ℂ) :
    complexCn k (z + 2 * (TauCeti.Real.legendreK √(1 - k ^ 2) : ℂ) * I) = -complexCn k z := by
  have hk' := sq_comp_lt_one hk0
  have hre : (z + 2 * (TauCeti.Real.legendreK √(1 - k ^ 2) : ℂ) * I).re = z.re := by simp
  have him : (z + 2 * (TauCeti.Real.legendreK √(1 - k ^ 2) : ℂ) * I).im =
      z.im + 2 * TauCeti.Real.legendreK √(1 - k ^ 2) := by simp
  rw [complexCn_def, complexCn_def, complexDen_add_two_mul_K'_mul_I hk0 hk1, hre, him,
    TauCeti.Real.jacobiSn_antiperiodic hk', TauCeti.Real.jacobiCn_antiperiodic hk',
    TauCeti.Real.jacobiDn_periodic hk']
  push_cast; ring

/-- Shifting `z` by `2 K' i` negates `complexDn k z`. -/
theorem complexDn_add_two_mul_K'_mul_I {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) (z : ℂ) :
    complexDn k (z + 2 * (TauCeti.Real.legendreK √(1 - k ^ 2) : ℂ) * I) = -complexDn k z := by
  have hk' := sq_comp_lt_one hk0
  have hre : (z + 2 * (TauCeti.Real.legendreK √(1 - k ^ 2) : ℂ) * I).re = z.re := by simp
  have him : (z + 2 * (TauCeti.Real.legendreK √(1 - k ^ 2) : ℂ) * I).im =
      z.im + 2 * TauCeti.Real.legendreK √(1 - k ^ 2) := by simp
  rw [complexDn_def, complexDn_def, complexDen_add_two_mul_K'_mul_I hk0 hk1, hre, him,
    TauCeti.Real.jacobiSn_antiperiodic hk', TauCeti.Real.jacobiCn_antiperiodic hk',
    TauCeti.Real.jacobiDn_periodic hk']
  push_cast; ring

/-- `JacobiElliptic.complexSn` has imaginary period `4 K' i`. -/
theorem complexSn_add_four_mul_K'_mul_I {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) (z : ℂ) :
    complexSn k (z + 4 * (TauCeti.Real.legendreK √(1 - k ^ 2) : ℂ) * I) = complexSn k z := by
  rw [show z + 4 * (TauCeti.Real.legendreK √(1 - k ^ 2) : ℂ) * I =
      (z + 2 * (TauCeti.Real.legendreK √(1 - k ^ 2) : ℂ) * I) +
        2 * (TauCeti.Real.legendreK √(1 - k ^ 2) : ℂ) * I by ring,
    complexSn_add_two_mul_K'_mul_I hk0 hk1, complexSn_add_two_mul_K'_mul_I hk0 hk1]

/-- `JacobiElliptic.complexCn` has imaginary period `4 K' i`. -/
theorem complexCn_add_four_mul_K'_mul_I {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) (z : ℂ) :
    complexCn k (z + 4 * (TauCeti.Real.legendreK √(1 - k ^ 2) : ℂ) * I) = complexCn k z := by
  rw [show z + 4 * (TauCeti.Real.legendreK √(1 - k ^ 2) : ℂ) * I =
      (z + 2 * (TauCeti.Real.legendreK √(1 - k ^ 2) : ℂ) * I) +
        2 * (TauCeti.Real.legendreK √(1 - k ^ 2) : ℂ) * I by ring,
    complexCn_add_two_mul_K'_mul_I hk0 hk1, complexCn_add_two_mul_K'_mul_I hk0 hk1, neg_neg]

/-- `JacobiElliptic.complexDn` has imaginary period `4 K' i`. -/
theorem complexDn_add_four_mul_K'_mul_I {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) (z : ℂ) :
    complexDn k (z + 4 * (TauCeti.Real.legendreK √(1 - k ^ 2) : ℂ) * I) = complexDn k z := by
  rw [show z + 4 * (TauCeti.Real.legendreK √(1 - k ^ 2) : ℂ) * I =
      (z + 2 * (TauCeti.Real.legendreK √(1 - k ^ 2) : ℂ) * I) +
        2 * (TauCeti.Real.legendreK √(1 - k ^ 2) : ℂ) * I by ring,
    complexDn_add_two_mul_K'_mul_I hk0 hk1, complexDn_add_two_mul_K'_mul_I hk0 hk1, neg_neg]

/-- Reflection-shift identity for `complexSn`: `sn(2 i K' - (z + 2 K), k) = sn(z, k)`. -/
theorem complexSn_two_mul_K'_mul_I_sub_add_two_mul_K {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    (z : ℂ) :
    complexSn k (2 * I * (TauCeti.Real.legendreK √(1 - k ^ 2) : ℂ) -
      (z + 2 * (TauCeti.Real.legendreK k : ℂ))) = complexSn k z := by
  rw [show 2 * I * (TauCeti.Real.legendreK √(1 - k ^ 2) : ℂ) -
      (z + 2 * (TauCeti.Real.legendreK k : ℂ)) = -(z + 2 * (TauCeti.Real.legendreK k : ℂ)) +
        2 * (TauCeti.Real.legendreK √(1 - k ^ 2) : ℂ) * I by ring,
    complexSn_add_two_mul_K'_mul_I hk0 hk1, complexSn_neg, complexSn_add_two_mul_K hk1, neg_neg]

/-- Reflection-shift identity for `complexCn`: `cn(2 i K' - (z + 2 K), k) = cn(z, k)`. -/
theorem complexCn_two_mul_K'_mul_I_sub_add_two_mul_K {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    (z : ℂ) :
    complexCn k (2 * I * (TauCeti.Real.legendreK √(1 - k ^ 2) : ℂ) -
      (z + 2 * (TauCeti.Real.legendreK k : ℂ))) = complexCn k z := by
  rw [show 2 * I * (TauCeti.Real.legendreK √(1 - k ^ 2) : ℂ) -
      (z + 2 * (TauCeti.Real.legendreK k : ℂ)) = -(z + 2 * (TauCeti.Real.legendreK k : ℂ)) +
        2 * (TauCeti.Real.legendreK √(1 - k ^ 2) : ℂ) * I by ring,
    complexCn_add_two_mul_K'_mul_I hk0 hk1, complexCn_neg, complexCn_add_two_mul_K hk1, neg_neg]

/-- Reflection-shift identity for `complexDn`: `dn(2 i K' - (z + 2 K), k) = -dn(z, k)`. -/
theorem complexDn_two_mul_K'_mul_I_sub_add_two_mul_K {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    (z : ℂ) :
    complexDn k (2 * I * (TauCeti.Real.legendreK √(1 - k ^ 2) : ℂ) -
      (z + 2 * (TauCeti.Real.legendreK k : ℂ))) = -complexDn k z := by
  rw [show 2 * I * (TauCeti.Real.legendreK √(1 - k ^ 2) : ℂ) -
      (z + 2 * (TauCeti.Real.legendreK k : ℂ)) = -(z + 2 * (TauCeti.Real.legendreK k : ℂ)) +
        2 * (TauCeti.Real.legendreK √(1 - k ^ 2) : ℂ) * I by ring,
    complexDn_add_two_mul_K'_mul_I hk0 hk1, complexDn_neg, complexDn_add_two_mul_K hk1]

/-- Reflection across `i K'` preserves the pole predicate `IsComplexPole k`. -/
theorem isComplexPole_two_mul_K'_mul_I_sub_iff {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    (z : ℂ) :
    IsComplexPole k (2 * I * (TauCeti.Real.legendreK √(1 - k ^ 2) : ℂ) - z) ↔
      IsComplexPole k z := by
  rw [show 2 * I * (TauCeti.Real.legendreK √(1 - k ^ 2) : ℂ) - z =
      -z + 2 * (TauCeti.Real.legendreK √(1 - k ^ 2) : ℂ) * I by ring,
    isComplexPole_iff_den_eq_zero, isComplexPole_iff_den_eq_zero,
    complexDen_add_two_mul_K'_mul_I hk0 hk1, complexDen_neg]

/-- Reflection-shift `z ↦ 2 i K' - (z + 2 K)` preserves the pole predicate `IsComplexPole k`. -/
theorem isComplexPole_two_mul_K'_mul_I_sub_add_two_mul_K_iff {k : ℝ} (hk0 : 0 < k ^ 2)
    (hk1 : k ^ 2 < 1) (z : ℂ) :
    IsComplexPole k (2 * I * (TauCeti.Real.legendreK √(1 - k ^ 2) : ℂ) -
      (z + 2 * (TauCeti.Real.legendreK k : ℂ))) ↔ IsComplexPole k z := by
  rw [isComplexPole_two_mul_K'_mul_I_sub_iff hk0 hk1,
    isComplexPole_iff_den_eq_zero, isComplexPole_iff_den_eq_zero, complexDen_add_two_mul_K hk1]

private lemma jacobi_real_add_four_mul_int {k : ℝ} (hk1 : k ^ 2 < 1) (x : ℝ) (m : ℤ) :
    TauCeti.Real.jacobiSn k (x + 4 * (m : ℝ) * TauCeti.Real.legendreK k) =
      TauCeti.Real.jacobiSn k x ∧
    TauCeti.Real.jacobiCn k (x + 4 * (m : ℝ) * TauCeti.Real.legendreK k) =
      TauCeti.Real.jacobiCn k x ∧
    TauCeti.Real.jacobiDn k (x + 4 * (m : ℝ) * TauCeti.Real.legendreK k) =
      TauCeti.Real.jacobiDn k x := by
  have ham : TauCeti.Real.jacobiAm k (x + 4 * (m : ℝ) * TauCeti.Real.legendreK k) =
      TauCeti.Real.jacobiAm k x + (m : ℝ) * (2 * Real.pi) := by
    rw [show x + 4 * (m : ℝ) * TauCeti.Real.legendreK k =
        x + 2 * ((2 * m : ℤ) : ℝ) * TauCeti.Real.legendreK k by push_cast; ring,
      TauCeti.Real.jacobiAm_add_two_mul_int_mul_legendreK hk1 x (2 * m)]
    push_cast; ring
  have hsn : TauCeti.Real.jacobiSn k (x + 4 * (m : ℝ) * TauCeti.Real.legendreK k) =
      TauCeti.Real.jacobiSn k x := by
    rw [TauCeti.Real.jacobiSn_def, TauCeti.Real.jacobiSn_def, ham, Real.sin_add_int_mul_two_pi]
  have hcn : TauCeti.Real.jacobiCn k (x + 4 * (m : ℝ) * TauCeti.Real.legendreK k) =
      TauCeti.Real.jacobiCn k x := by
    rw [TauCeti.Real.jacobiCn_def, TauCeti.Real.jacobiCn_def, ham, Real.cos_add_int_mul_two_pi]
  exact ⟨hsn, hcn, by rw [TauCeti.Real.jacobiDn_def, TauCeti.Real.jacobiDn_def, hsn]⟩

/-- `complexDen k` is invariant under arbitrary period-lattice shifts `4 m K + 4 n K' i`. -/
theorem complexDen_add_four_mul_int {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) (z : ℂ)
    (m n : ℤ) :
    complexDen k (z + ((4 * (m : ℝ) * TauCeti.Real.legendreK k : ℝ) : ℂ) +
      ((4 * (n : ℝ) * TauCeti.Real.legendreK √(1 - k ^ 2) : ℝ) : ℂ) * I) = complexDen k z := by
  have h1 := jacobi_real_add_four_mul_int hk1 z.re m
  have h2 := jacobi_real_add_four_mul_int (sq_comp_lt_one hk0) z.im n
  rw [complexDen_def, complexDen_def]
  simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero,
    mul_one, sub_zero, add_zero, h1.1, h2.1, h2.2.1]

/-- The pole predicate `IsComplexPole k` is invariant under shifts by `4 m K + 4 n K' i`. -/
theorem isComplexPole_add_four_mul_int_iff {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) (z : ℂ)
    (m n : ℤ) :
    IsComplexPole k (z + ((4 * (m : ℝ) * TauCeti.Real.legendreK k : ℝ) : ℂ) +
      ((4 * (n : ℝ) * TauCeti.Real.legendreK √(1 - k ^ 2) : ℝ) : ℂ) * I) ↔
      IsComplexPole k z := by
  rw [isComplexPole_iff_den_eq_zero, isComplexPole_iff_den_eq_zero,
    complexDen_add_four_mul_int hk0 hk1]

/-- `JacobiElliptic.complexSn` is doubly periodic with periods `4K` and `4 K' i`. -/
theorem complexSn_add_four_mul_int {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) (z : ℂ)
    (m n : ℤ) :
    complexSn k (z + ((4 * (m : ℝ) * TauCeti.Real.legendreK k : ℝ) : ℂ) +
      ((4 * (n : ℝ) * TauCeti.Real.legendreK √(1 - k ^ 2) : ℝ) : ℂ) * I) = complexSn k z := by
  have h1 := jacobi_real_add_four_mul_int hk1 z.re m
  have h2 := jacobi_real_add_four_mul_int (sq_comp_lt_one hk0) z.im n
  rw [complexSn_def, complexSn_def, complexDen_add_four_mul_int hk0 hk1]
  simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero,
    mul_one, sub_zero, add_zero, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2]

/-- `JacobiElliptic.complexCn` is doubly periodic with periods `4K` and `4 K' i`. -/
theorem complexCn_add_four_mul_int {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) (z : ℂ)
    (m n : ℤ) :
    complexCn k (z + ((4 * (m : ℝ) * TauCeti.Real.legendreK k : ℝ) : ℂ) +
      ((4 * (n : ℝ) * TauCeti.Real.legendreK √(1 - k ^ 2) : ℝ) : ℂ) * I) = complexCn k z := by
  have h1 := jacobi_real_add_four_mul_int hk1 z.re m
  have h2 := jacobi_real_add_four_mul_int (sq_comp_lt_one hk0) z.im n
  rw [complexCn_def, complexCn_def, complexDen_add_four_mul_int hk0 hk1]
  simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero,
    mul_one, sub_zero, add_zero, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2]

/-- `JacobiElliptic.complexDn` is doubly periodic with periods `4K` and `4 K' i`. -/
theorem complexDn_add_four_mul_int {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) (z : ℂ)
    (m n : ℤ) :
    complexDn k (z + ((4 * (m : ℝ) * TauCeti.Real.legendreK k : ℝ) : ℂ) +
      ((4 * (n : ℝ) * TauCeti.Real.legendreK √(1 - k ^ 2) : ℝ) : ℂ) * I) = complexDn k z := by
  have h1 := jacobi_real_add_four_mul_int hk1 z.re m
  have h2 := jacobi_real_add_four_mul_int (sq_comp_lt_one hk0) z.im n
  rw [complexDn_def, complexDn_def, complexDen_add_four_mul_int hk0 hk1]
  simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero,
    mul_one, sub_zero, add_zero, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2]

/-! ### Algebraic Identities and Complex Quadratic Relations -/

private lemma pyth_alg_one {k s c d s₁ c₁ d₁ : ℝ}
    (hc2 : c ^ 2 = 1 - s ^ 2) (hd2 : d ^ 2 = 1 - k ^ 2 * s ^ 2)
    (hc12 : c₁ ^ 2 = 1 - s₁ ^ 2) (hd12 : d₁ ^ 2 = 1 - (1 - k ^ 2) * s₁ ^ 2) :
    (((s * d₁ : ℝ) : ℂ) + ((c * d * s₁ * c₁ : ℝ) : ℂ) * I) ^ 2 +
      (((c * c₁ : ℝ) : ℂ) - ((s * d * s₁ * d₁ : ℝ) : ℂ) * I) ^ 2 =
      ((c₁ ^ 2 + k ^ 2 * s ^ 2 * s₁ ^ 2 : ℝ) : ℂ) ^ 2 := by
  apply Complex.ext
  · simp only [pow_two, add_re, sub_re, mul_re, add_im, sub_im, mul_im, ofReal_re, ofReal_im,
      I_re, I_im]
    linear_combination
      (c₁ ^ 2 - d ^ 2 * s₁ ^ 2 * c₁ ^ 2) * hc2 +
      (-s₁ ^ 2 * c₁ ^ 2 - s ^ 2 * s₁ ^ 2 * d₁ ^ 2 + s ^ 2 * s₁ ^ 2 * c₁ ^ 2) * hd2 +
      (-c₁ ^ 2 - s ^ 2 + s ^ 2 * s₁ ^ 2 - k ^ 2 * s ^ 2 * s₁ ^ 2 - k ^ 2 * s ^ 4 * s₁ ^ 2) * hc12 +
      (s ^ 2 - s ^ 2 * s₁ ^ 2 + k ^ 2 * s ^ 4 * s₁ ^ 2) * hd12
  · simp only [pow_two, add_im, sub_im, mul_im, add_re, sub_re, mul_re, ofReal_re, ofReal_im,
      I_re, I_im]; ring

private lemma pyth_alg_two {k s c d s₁ c₁ d₁ : ℝ}
    (hc2 : c ^ 2 = 1 - s ^ 2) (hd2 : d ^ 2 = 1 - k ^ 2 * s ^ 2)
    (hc12 : c₁ ^ 2 = 1 - s₁ ^ 2) (hd12 : d₁ ^ 2 = 1 - (1 - k ^ 2) * s₁ ^ 2) :
    (((d * c₁ * d₁ : ℝ) : ℂ) - ((k ^ 2 * s * c * s₁ : ℝ) : ℂ) * I) ^ 2 +
      (k : ℂ) ^ 2 * (((s * d₁ : ℝ) : ℂ) + ((c * d * s₁ * c₁ : ℝ) : ℂ) * I) ^ 2 =
      ((c₁ ^ 2 + k ^ 2 * s ^ 2 * s₁ ^ 2 : ℝ) : ℂ) ^ 2 := by
  apply Complex.ext
  · simp only [pow_two, add_re, sub_re, mul_re, add_im, sub_im, mul_im, ofReal_re, ofReal_im,
      I_re, I_im]
    linear_combination
      (-k ^ 2 * d ^ 2 * s₁ ^ 2 * c₁ ^ 2 - k ^ 4 * s ^ 2 * s₁ ^ 2) * hc2 +
      (c₁ ^ 2 * d₁ ^ 2 - k ^ 2 * s₁ ^ 2 * c₁ ^ 2 + k ^ 2 * s ^ 2 * s₁ ^ 2 * c₁ ^ 2) * hd2 +
      (-1 + d₁ ^ 2 - c₁ ^ 2 + s₁ ^ 2 - k ^ 2 * s₁ ^ 2 - k ^ 2 * s ^ 2 * d₁ ^ 2 -
        k ^ 2 * s ^ 2 * s₁ ^ 2 + k ^ 4 * s ^ 2 * s₁ ^ 2 - k ^ 4 * s ^ 4 * s₁ ^ 2) * hc12 +
      (1 - s₁ ^ 2 + k ^ 2 * s ^ 2 * s₁ ^ 2) * hd12
  · simp only [pow_two, add_im, sub_im, mul_im, add_re, sub_re, mul_re, ofReal_re, ofReal_im,
      I_re, I_im]; ring

/-- First complex Pythagorean identity off poles: `sn(z, k)² + cn(z, k)² = 1`. -/
theorem complexSn_sq_add_complexCn_sq {k : ℝ} (hk1 : k ^ 2 < 1) {z : ℂ} (hz : ¬ IsComplexPole k z) :
    complexSn k z ^ 2 + complexCn k z ^ 2 = 1 := by
  have hk'le : √(1 - k ^ 2) ^ 2 ≤ 1 := by rw [Real.sq_sqrt (by linarith)]; nlinarith
  rw [complexSn_def, complexCn_def, div_pow, div_pow, ← add_div,
    div_eq_one_iff_eq (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hz)), complexDen_def]
  exact pyth_alg_one (by linarith [TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq k z.re])
    (TauCeti.Real.jacobiDn_sq hk1.le z.re)
    (by linarith [TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq √(1 - k ^ 2) z.im])
    (by have h := TauCeti.Real.jacobiDn_sq hk'le z.im; rwa [Real.sq_sqrt (by linarith)] at h)

/-- Second complex Pythagorean identity off poles: `dn(z, k)² + k² sn(z, k)² = 1`. -/
theorem complexDn_sq_add_sq_mul_complexSn_sq {k : ℝ} (hk1 : k ^ 2 < 1) {z : ℂ}
    (hz : ¬ IsComplexPole k z) :
    complexDn k z ^ 2 + (k : ℂ) ^ 2 * complexSn k z ^ 2 = 1 := by
  have hk'le : √(1 - k ^ 2) ^ 2 ≤ 1 := by rw [Real.sq_sqrt (by linarith)]; nlinarith
  rw [complexDn_def, complexSn_def, div_pow, div_pow, mul_div_assoc', ← add_div,
    div_eq_one_iff_eq (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hz)), complexDen_def]
  exact pyth_alg_two (by linarith [TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq k z.re])
    (TauCeti.Real.jacobiDn_sq hk1.le z.re)
    (by linarith [TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq √(1 - k ^ 2) z.im])
    (by have h := TauCeti.Real.jacobiDn_sq hk'le z.im; rwa [Real.sq_sqrt (by linarith)] at h)

/-! ### Holomorphy and the Complex Autonomous ODE System -/

/-- Complex derivative of `JacobiElliptic.complexSn` off the pole lattice:
`(d/dz) sn(z, k) = cn(z, k) dn(z, k)`. -/
theorem hasDerivAt_complexSn {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) {z : ℂ}
    (hz : ¬ IsComplexPole k z) :
    HasDerivAt (complexSn k) (complexCn k z * complexDn k z) z := by
  rw [show complexSn k = imagTransformSn k from funext (complexSn_def k),
    complexCn_def, complexDn_def]
  exact hasDerivAt_imagTransformSn hk0 hk1 hz

/-- Complex derivative of `JacobiElliptic.complexCn` off the pole lattice:
`(d/dz) cn(z, k) = -sn(z, k) dn(z, k)`. -/
theorem hasDerivAt_complexCn {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) {z : ℂ}
    (hz : ¬ IsComplexPole k z) :
    HasDerivAt (complexCn k) (-complexSn k z * complexDn k z) z := by
  rw [show complexCn k = imagTransformCn k from funext (complexCn_def k),
    complexSn_def, complexDn_def]
  exact hasDerivAt_imagTransformCn hk0 hk1 hz

/-- Complex derivative of `JacobiElliptic.complexDn` off the pole lattice:
`(d/dz) dn(z, k) = -k² sn(z, k) cn(z, k)`. -/
theorem hasDerivAt_complexDn {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) {z : ℂ}
    (hz : ¬ IsComplexPole k z) :
    HasDerivAt (complexDn k) (-(k : ℂ) ^ 2 * complexSn k z * complexCn k z) z := by
  rw [show complexDn k = imagTransformDn k from funext (complexDn_def k),
    complexSn_def, complexCn_def]
  exact hasDerivAt_imagTransformDn hk0 hk1 hz

/-! ### Bridged Global Identities for `complexJacobiSn`, `complexJacobiCn`, and `complexJacobiDn` -/

/-- `JacobiElliptic.complexJacobiSn` has real period `4K` for `k ^ 2 < 1`. -/
theorem complexJacobiSn_add_four_mul_K {k : ℝ} (_hk1 : k ^ 2 < 1) (z : ℂ) :
    complexJacobiSn k (z + 4 * (TauCeti.Real.legendreK k : ℂ)) = complexJacobiSn k z := by
  rw [show z + 4 * (TauCeti.Real.legendreK k : ℂ) =
      (z + 2 * (TauCeti.Real.legendreK k : ℂ)) + 2 * (TauCeti.Real.legendreK k : ℂ) by ring,
    complexJacobiSn_add_two_mul_legendreK, complexJacobiSn_add_two_mul_legendreK, neg_neg]

/-- `JacobiElliptic.complexJacobiCn` has real period `4K` for `k ^ 2 < 1`. -/
theorem complexJacobiCn_add_four_mul_K {k : ℝ} (hk1 : k ^ 2 < 1) (z : ℂ) :
    complexJacobiCn k (z + 4 * (TauCeti.Real.legendreK k : ℂ)) = complexJacobiCn k z := by
  rw [show z + 4 * (TauCeti.Real.legendreK k : ℂ) =
      (z + 2 * (TauCeti.Real.legendreK k : ℂ)) + 2 * (TauCeti.Real.legendreK k : ℂ) by ring,
    complexJacobiCn_add_two_mul_legendreK hk1, complexJacobiCn_add_two_mul_legendreK hk1, neg_neg]

/-- `JacobiElliptic.complexJacobiDn` has real period `4K` for `k ^ 2 < 1`. -/
theorem complexJacobiDn_add_four_mul_K {k : ℝ} (_hk1 : k ^ 2 < 1) (z : ℂ) :
    complexJacobiDn k (z + 4 * (TauCeti.Real.legendreK k : ℂ)) = complexJacobiDn k z := by
  rw [show z + 4 * (TauCeti.Real.legendreK k : ℂ) =
      (z + 2 * (TauCeti.Real.legendreK k : ℂ)) + 2 * (TauCeti.Real.legendreK k : ℂ) by ring,
    complexJacobiDn_add_two_mul_legendreK, complexJacobiDn_add_two_mul_legendreK]

/-- `JacobiElliptic.complexJacobiSn` has imaginary period `4 K' i` for `0 < k ^ 2 < 1`. -/
theorem complexJacobiSn_add_four_mul_K'_mul_I {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    (z : ℂ) :
    complexJacobiSn k (z + 4 * (TauCeti.Real.legendreK √(1 - k ^ 2) : ℂ) * I) =
      complexJacobiSn k z := by
  simpa only [complexJacobiSn_eq_complexSn hk0 hk1] using complexSn_add_four_mul_K'_mul_I hk0 hk1 z

/-- `JacobiElliptic.complexJacobiCn` has imaginary period `4 K' i` for `0 < k ^ 2 < 1`. -/
theorem complexJacobiCn_add_four_mul_K'_mul_I {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    (z : ℂ) :
    complexJacobiCn k (z + 4 * (TauCeti.Real.legendreK √(1 - k ^ 2) : ℂ) * I) =
      complexJacobiCn k z := by
  simpa only [complexJacobiCn_eq_complexCn hk0 hk1] using complexCn_add_four_mul_K'_mul_I hk0 hk1 z

/-- `JacobiElliptic.complexJacobiDn` has imaginary period `4 K' i` for `0 < k ^ 2 < 1`. -/
theorem complexJacobiDn_add_four_mul_K'_mul_I {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    (z : ℂ) :
    complexJacobiDn k (z + 4 * (TauCeti.Real.legendreK √(1 - k ^ 2) : ℂ) * I) =
      complexJacobiDn k z := by
  simpa only [complexJacobiDn_eq_complexDn hk0 hk1] using complexDn_add_four_mul_K'_mul_I hk0 hk1 z

/-- Reflection-shift identity for `complexJacobiSn`: `sn(2 i K' - (z + 2 K), k) = sn(z, k)`. -/
theorem complexJacobiSn_two_mul_K'_mul_I_sub_add_two_mul_K {k : ℝ} (hk0 : 0 < k ^ 2)
    (hk1 : k ^ 2 < 1) (z : ℂ) :
    complexJacobiSn k (2 * I * (TauCeti.Real.legendreK √(1 - k ^ 2) : ℂ) -
      (z + 2 * (TauCeti.Real.legendreK k : ℂ))) = complexJacobiSn k z := by
  simpa only [complexJacobiSn_eq_complexSn hk0 hk1] using
    complexSn_two_mul_K'_mul_I_sub_add_two_mul_K hk0 hk1 z

/-- Reflection-shift identity for `complexJacobiCn`: `cn(2 i K' - (z + 2 K), k) = cn(z, k)`. -/
theorem complexJacobiCn_two_mul_K'_mul_I_sub_add_two_mul_K {k : ℝ} (hk0 : 0 < k ^ 2)
    (hk1 : k ^ 2 < 1) (z : ℂ) :
    complexJacobiCn k (2 * I * (TauCeti.Real.legendreK √(1 - k ^ 2) : ℂ) -
      (z + 2 * (TauCeti.Real.legendreK k : ℂ))) = complexJacobiCn k z := by
  simpa only [complexJacobiCn_eq_complexCn hk0 hk1] using
    complexCn_two_mul_K'_mul_I_sub_add_two_mul_K hk0 hk1 z

/-- Reflection-shift identity for `complexJacobiDn`: `dn(2 i K' - (z + 2 K), k) = -dn(z, k)`. -/
theorem complexJacobiDn_two_mul_K'_mul_I_sub_add_two_mul_K {k : ℝ} (hk0 : 0 < k ^ 2)
    (hk1 : k ^ 2 < 1) (z : ℂ) :
    complexJacobiDn k (2 * I * (TauCeti.Real.legendreK √(1 - k ^ 2) : ℂ) -
      (z + 2 * (TauCeti.Real.legendreK k : ℂ))) = -complexJacobiDn k z := by
  simpa only [complexJacobiDn_eq_complexDn hk0 hk1] using
    complexDn_two_mul_K'_mul_I_sub_add_two_mul_K hk0 hk1 z

/-- `JacobiElliptic.complexJacobiSn` is doubly periodic with periods `4K` and `4 K' i`. -/
theorem complexJacobiSn_add_four_mul_int {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) (z : ℂ)
    (m n : ℤ) :
    complexJacobiSn k (z + ((4 * (m : ℝ) * TauCeti.Real.legendreK k : ℝ) : ℂ) +
      ((4 * (n : ℝ) * TauCeti.Real.legendreK √(1 - k ^ 2) : ℝ) : ℂ) * I) =
      complexJacobiSn k z := by
  simpa only [complexJacobiSn_eq_complexSn hk0 hk1] using complexSn_add_four_mul_int hk0 hk1 z m n

/-- `JacobiElliptic.complexJacobiCn` is doubly periodic with periods `4K` and `4 K' i`. -/
theorem complexJacobiCn_add_four_mul_int {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) (z : ℂ)
    (m n : ℤ) :
    complexJacobiCn k (z + ((4 * (m : ℝ) * TauCeti.Real.legendreK k : ℝ) : ℂ) +
      ((4 * (n : ℝ) * TauCeti.Real.legendreK √(1 - k ^ 2) : ℝ) : ℂ) * I) =
      complexJacobiCn k z := by
  simpa only [complexJacobiCn_eq_complexCn hk0 hk1] using complexCn_add_four_mul_int hk0 hk1 z m n

/-- `JacobiElliptic.complexJacobiDn` is doubly periodic with periods `4K` and `4 K' i`. -/
theorem complexJacobiDn_add_four_mul_int {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) (z : ℂ)
    (m n : ℤ) :
    complexJacobiDn k (z + ((4 * (m : ℝ) * TauCeti.Real.legendreK k : ℝ) : ℂ) +
      ((4 * (n : ℝ) * TauCeti.Real.legendreK √(1 - k ^ 2) : ℝ) : ℂ) * I) =
      complexJacobiDn k z := by
  simpa only [complexJacobiDn_eq_complexDn hk0 hk1] using complexDn_add_four_mul_int hk0 hk1 z m n

/-- Global first complex Pythagorean identity for `complexJacobiSn` and `complexJacobiCn` off
poles: `sn(z, k)² + cn(z, k)² = 1` for `k ^ 2 < 1`. -/
theorem complexJacobiSn_sq_add_complexJacobiCn_sq_of_not_isComplexPole {k : ℝ} (hk1 : k ^ 2 < 1)
    {z : ℂ} (hz : ¬ IsComplexPole k z) :
    complexJacobiSn k z ^ 2 + complexJacobiCn k z ^ 2 = 1 := by
  by_cases hk0 : k = 0
  · subst hk0; simp [Complex.sin_sq_add_cos_sq]
  · have hk0' : 0 < k ^ 2 := sq_pos_iff.mpr hk0
    rw [complexJacobiSn_eq_complexSn hk0' hk1, complexJacobiCn_eq_complexCn hk0' hk1]
    exact complexSn_sq_add_complexCn_sq hk1 hz

/-- Global second complex Pythagorean identity for `complexJacobiDn` and `complexJacobiSn` off
poles: `dn(z, k)² + k² sn(z, k)² = 1` for `k ^ 2 < 1`. -/
theorem complexJacobiDn_sq_add_sq_mul_complexJacobiSn_sq_of_not_isComplexPole {k : ℝ}
    (hk1 : k ^ 2 < 1) {z : ℂ} (hz : ¬ IsComplexPole k z) :
    complexJacobiDn k z ^ 2 + (k : ℂ) ^ 2 * complexJacobiSn k z ^ 2 = 1 := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hk0' : 0 < k ^ 2 := sq_pos_iff.mpr hk0
    rw [complexJacobiDn_eq_complexDn hk0' hk1, complexJacobiSn_eq_complexSn hk0' hk1]
    exact complexDn_sq_add_sq_mul_complexSn_sq hk1 hz

/-- Global complex derivative of `JacobiElliptic.complexJacobiSn` off the pole lattice:
`(d/dz) sn(z, k) = cn(z, k) dn(z, k)` for `k ^ 2 < 1`. -/
theorem hasDerivAt_complexJacobiSn_of_not_isComplexPole {k : ℝ} (hk1 : k ^ 2 < 1) {z : ℂ}
    (hz : ¬ IsComplexPole k z) :
    HasDerivAt (complexJacobiSn k) (complexJacobiCn k z * complexJacobiDn k z) z := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [show complexJacobiSn 0 = Complex.sin from funext complexJacobiSn_zero_modulus,
      complexJacobiCn_zero_modulus, complexJacobiDn_zero_modulus, mul_one]
    exact Complex.hasDerivAt_sin z
  · have hk0' : 0 < k ^ 2 := sq_pos_iff.mpr hk0
    rw [show complexJacobiSn k = complexSn k from funext (complexJacobiSn_eq_complexSn hk0' hk1),
      complexJacobiCn_eq_complexCn hk0' hk1, complexJacobiDn_eq_complexDn hk0' hk1]
    exact hasDerivAt_complexSn hk0' hk1 hz

/-- Global complex derivative of `JacobiElliptic.complexJacobiCn` off the pole lattice:
`(d/dz) cn(z, k) = -sn(z, k) dn(z, k)` for `k ^ 2 < 1`. -/
theorem hasDerivAt_complexJacobiCn_of_not_isComplexPole {k : ℝ} (hk1 : k ^ 2 < 1) {z : ℂ}
    (hz : ¬ IsComplexPole k z) :
    HasDerivAt (complexJacobiCn k) (-complexJacobiSn k z * complexJacobiDn k z) z := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [show complexJacobiCn 0 = Complex.cos from funext complexJacobiCn_zero_modulus,
      complexJacobiSn_zero_modulus, complexJacobiDn_zero_modulus, mul_one]
    exact Complex.hasDerivAt_cos z
  · have hk0' : 0 < k ^ 2 := sq_pos_iff.mpr hk0
    rw [show complexJacobiCn k = complexCn k from funext (complexJacobiCn_eq_complexCn hk0' hk1),
      complexJacobiSn_eq_complexSn hk0' hk1, complexJacobiDn_eq_complexDn hk0' hk1]
    exact hasDerivAt_complexCn hk0' hk1 hz

/-- Global complex derivative of `JacobiElliptic.complexJacobiDn` off the pole lattice:
`(d/dz) dn(z, k) = -k² sn(z, k) cn(z, k)` for `k ^ 2 < 1`. -/
theorem hasDerivAt_complexJacobiDn_of_not_isComplexPole {k : ℝ} (hk1 : k ^ 2 < 1) {z : ℂ}
    (hz : ¬ IsComplexPole k z) :
    HasDerivAt (complexJacobiDn k)
      (-(k : ℂ) ^ 2 * complexJacobiSn k z * complexJacobiCn k z) z := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [show complexJacobiDn 0 = fun _ ↦ (1 : ℂ) from funext complexJacobiDn_zero_modulus]
    simpa using hasDerivAt_const z (1 : ℂ)
  · have hk0' : 0 < k ^ 2 := sq_pos_iff.mpr hk0
    rw [show complexJacobiDn k = complexDn k from funext (complexJacobiDn_eq_complexDn hk0' hk1),
      complexJacobiSn_eq_complexSn hk0' hk1, complexJacobiCn_eq_complexCn hk0' hk1]
    exact hasDerivAt_complexDn hk0' hk1 hz

end JacobiElliptic
