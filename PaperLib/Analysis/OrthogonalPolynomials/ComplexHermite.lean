module

public import PaperLib.Analysis.CoronaCauchyBeltrami.WirtingerCalculus

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Complex.Wirtinger.Radial

/-!
# Iterated Planar Wirtinger Calculus and Two-Dimensional Complex Hermite Polynomials

This module develops the higher-order calculus of the scalar planar Wirtinger differential
operators `∂_z` (`Complex.planarWirtingerDeriv`) and `∂_{\bar z}`
(`Complex.planarWirtingerDerivBar`) on `ℂ → ℂ`, defines Itô's two-dimensional complex Hermite
polynomials `Complex.complexHermitePoly`, and proves their symmetries, origin evaluation,
Wirtinger lowering relations, and Gaussian Rodrigues formulas.

## Main declarations

- `ContDiffAt.planarWirtingerDeriv`, `ContDiffAt.planarWirtingerDerivBar`,
  `ContDiffOn.planarWirtingerDeriv_of_isOpen`, `ContDiffOn.planarWirtingerDerivBar_of_isOpen`,
  `ContDiff.planarWirtingerDeriv`, `ContDiff.planarWirtingerDerivBar`,
  `ContDiff.iterate_planarWirtingerDeriv`, `ContDiff.iterate_planarWirtingerDerivBar`: smoothness
  preservation under planar Wirtinger differentiation and iteration.
- `Complex.planarWirtingerDeriv_planarWirtingerDerivBar_apply_comm`,
  `Complex.planarWirtingerDeriv_planarWirtingerDerivBar_comm`,
  `Complex.iterate_planarWirtingerDeriv_iterate_planarWirtingerDerivBar_comm`: commutation of
  `∂_z` and `∂_{\bar z}` and of their iterates `∂_z^m` and `∂_{\bar z}^n`.
- `Complex.iterate_planarWirtingerDeriv_pow`, `Complex.iterate_planarWirtingerDerivBar_conj_pow`,
  `Complex.iterate_planarWirtingerDeriv_mul_of_eq_zero`,
  `Complex.iterate_planarWirtingerDerivBar_mul_of_differentiable`,
  `Complex.iterate_planarWirtingerDeriv_fun_mul`,
  `Complex.iterate_planarWirtingerDerivBar_fun_mul`: action of iterated planar Wirtinger
  derivatives on holomorphic/antiholomorphic powers, products with killed factors, and general
  smooth products (Leibniz rule).
- `Complex.complexHermitePoly`: Itô's 2D complex Hermite polynomial `H_{m,n}(z)` for `m, n ∈ ℕ`
  and `z ∈ ℂ`.
- `Complex.complexHermitePoly_zero_zero`, `Complex.complexHermitePoly_zero_right`,
  `Complex.complexHermitePoly_zero_left`, `Complex.complexHermitePoly_one_one`,
  `Complex.complexHermitePoly_apply_zero`, `Complex.conj_complexHermitePoly`,
  `Complex.complexHermitePoly_conj`, `Complex.complexHermitePoly_unit_mul`,
  `Complex.complexHermitePoly_mul_exp_I`, `Complex.complexHermitePoly_exp_I_mul`: edge cases,
  origin Kronecker delta evaluation `H_{m,n}(0) = (-1)^m m! δ_{m,n}`, conjugation symmetries, and
  unit-phase equivariance.
- `Complex.complexHermitePoly_eq_rodrigues`, `Complex.complexHermitePoly_eq_rodrigues_comm`,
  `Complex.planarWirtingerDeriv_complexHermitePoly`,
  `Complex.planarWirtingerDerivBar_complexHermitePoly`: Gaussian Wirtinger Rodrigues formulas
  `H_{m,n}(z) = (-1)^{m+n} e^{‖z‖^2} ∂_z^m ∂_{\bar z}^n (e^{-‖z‖^2})` in both operator orders, and
  Wirtinger lowering identities `∂_z H_{m,n} = n H_{m,n-1}` and `∂_{\bar z} H_{m,n} = m H_{m-1,n}`.

## References

* A. El Hamyani, A. Ghanmi, A. Intissar, *Generalized Zernike polynomials: Integral
  representation and Cauchy transform*, arXiv:1605.00281 (2016) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace Complex

open Finset Function
open scoped ComplexConjugate ContDiff Nat Topology

/-! ### Section 1: Iterated Planar Wirtinger Calculus -/

section IteratedWirtinger

/-- Subtraction rule for `planarWirtingerDeriv` on `ℝ`-differentiable planar maps. -/
theorem planarWirtingerDeriv_sub {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (h₁ : DifferentiableAt ℝ f₁ z) (h₂ : DifferentiableAt ℝ f₂ z) :
    planarWirtingerDeriv (fun w ↦ f₁ w - f₂ w) z =
      planarWirtingerDeriv f₁ z - planarWirtingerDeriv f₂ z := by
  rw [planarWirtingerDeriv_apply, planarWirtingerDeriv_apply, planarWirtingerDeriv_apply]
  change TauCeti.wirtingerDeriv (f₁ - f₂) z 1 = _
  rw [TauCeti.wirtingerDeriv_sub h₁ h₂, sub_apply]

/-- Subtraction rule for `planarWirtingerDerivBar` on `ℝ`-differentiable planar maps. -/
theorem planarWirtingerDerivBar_sub {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (h₁ : DifferentiableAt ℝ f₁ z) (h₂ : DifferentiableAt ℝ f₂ z) :
    planarWirtingerDerivBar (fun w ↦ f₁ w - f₂ w) z =
      planarWirtingerDerivBar f₁ z - planarWirtingerDerivBar f₂ z := by
  rw [planarWirtingerDerivBar_apply, planarWirtingerDerivBar_apply, planarWirtingerDerivBar_apply]
  change TauCeti.conjWirtingerDeriv (f₁ - f₂) z 1 = _
  rw [TauCeti.conjWirtingerDeriv_sub h₁ h₂, sub_apply]

/-- Negation commutes with `planarWirtingerDeriv` everywhere. -/
@[simp]
theorem planarWirtingerDeriv_neg (f : ℂ → ℂ) (z : ℂ) :
    planarWirtingerDeriv (fun w ↦ -f w) z = -planarWirtingerDeriv f z := by
  rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDeriv_eq_fderiv]
  change (2 : ℂ)⁻¹ * (fderiv ℝ (-f) z 1 - I * fderiv ℝ (-f) z I) = _
  rw [fderiv_neg]; simp only [neg_apply]; ring

/-- Negation commutes with `planarWirtingerDerivBar` everywhere. -/
@[simp]
theorem planarWirtingerDerivBar_neg (f : ℂ → ℂ) (z : ℂ) :
    planarWirtingerDerivBar (fun w ↦ -f w) z = -planarWirtingerDerivBar f z := by
  rw [planarWirtingerDerivBar_eq_fderiv, planarWirtingerDerivBar_eq_fderiv]
  change (2 : ℂ)⁻¹ * (fderiv ℝ (-f) z 1 + I * fderiv ℝ (-f) z I) = _
  rw [fderiv_neg]; simp only [neg_apply]; ring

/-- Complex scalar multiplication commutes with `planarWirtingerDeriv` everywhere. -/
@[simp]
theorem planarWirtingerDeriv_const_mul (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    planarWirtingerDeriv (fun w ↦ c * f w) z = c * planarWirtingerDeriv f z := by
  rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDeriv_eq_fderiv]
  change (2 : ℂ)⁻¹ * (fderiv ℝ (c • f) z 1 - I * fderiv ℝ (c • f) z I) = _
  rw [fderiv_const_smul_field c]; simp only [Pi.smul_apply, smul_apply, smul_eq_mul]; ring

/-- Complex scalar multiplication commutes with `planarWirtingerDerivBar` everywhere. -/
@[simp]
theorem planarWirtingerDerivBar_const_mul (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    planarWirtingerDerivBar (fun w ↦ c * f w) z = c * planarWirtingerDerivBar f z := by
  rw [planarWirtingerDerivBar_apply, planarWirtingerDerivBar_apply]
  simpa [Pi.smul_def, smul_eq_mul] using
    congrArg (fun L : ℂ →L⋆[ℂ] ℂ ↦ L 1)
      (TauCeti.conjWirtingerDeriv_const_smul (g := f) (x := z) c)

/-- Finite-sum linearity of `planarWirtingerDeriv` on `ℝ`-differentiable functions. -/
theorem planarWirtingerDeriv_fun_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) :
    planarWirtingerDeriv (fun w ↦ ∑ i ∈ s, f i w) z =
      ∑ i ∈ s, planarWirtingerDeriv (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : DifferentiableAt ℝ (f a) z := hf a (mem_insert_self a s)
    have hfs : ∀ i ∈ s, DifferentiableAt ℝ (f i) z :=
      fun i hi ↦ hf i (mem_insert_of_mem hi)
    have hsum_diff : DifferentiableAt ℝ (fun w ↦ ∑ i ∈ s, f i w) z :=
      DifferentiableAt.fun_sum hfs
    simp only [sum_insert ha]
    rw [planarWirtingerDeriv_add hfa hsum_diff, ih hfs]

/-- Finite-sum linearity of `planarWirtingerDerivBar` on `ℝ`-differentiable functions. -/
theorem planarWirtingerDerivBar_fun_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) :
    planarWirtingerDerivBar (fun w ↦ ∑ i ∈ s, f i w) z =
      ∑ i ∈ s, planarWirtingerDerivBar (f i) z := by
  rw [planarWirtingerDerivBar_apply, TauCeti.conjWirtingerDeriv_fun_sum hf]
  simp [planarWirtingerDerivBar_apply]

/-- Conjugation intertwines `planarWirtingerDeriv` and `planarWirtingerDerivBar`:
`∂_z (conj ∘ f)(z) = conj (∂_{\bar z} f(z))`. -/
theorem planarWirtingerDeriv_conj_comp (f : ℂ → ℂ) (z : ℂ) :
    planarWirtingerDeriv (fun w ↦ conj (f w)) z = conj (planarWirtingerDerivBar f z) := by
  have hcomp : fderiv ℝ (fun w ↦ conj (f w)) z =
      conjCLE.toContinuousLinearMap.comp (fderiv ℝ f z) :=
    conjCLE.comp_fderiv
  rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDerivBar_eq_fderiv, hcomp]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply, map_mul,
    map_inv₀, map_ofNat, map_add, conj_I, neg_mul]
  ring

/-- Conjugation intertwines `planarWirtingerDerivBar` and `planarWirtingerDeriv`:
`∂_{\bar z} (conj ∘ f)(z) = conj (∂_z f(z))`. -/
theorem planarWirtingerDerivBar_conj_comp (f : ℂ → ℂ) (z : ℂ) :
    planarWirtingerDerivBar (fun w ↦ conj (f w)) z = conj (planarWirtingerDeriv f z) := by
  have h := congrArg conj (planarWirtingerDeriv_conj_comp (fun w ↦ conj (f w)) z)
  simpa [conj_conj] using h.symm

/-- Leibniz product rule for `planarWirtingerDeriv` on `ℝ`-differentiable functions. -/
theorem planarWirtingerDeriv_fun_mul {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    planarWirtingerDeriv (fun w ↦ f w * g w) z =
      planarWirtingerDeriv f z * g z + f z * planarWirtingerDeriv g z := by
  rw [planarWirtingerDeriv_apply, planarWirtingerDeriv_apply, planarWirtingerDeriv_apply]
  simpa [smul_eq_mul, add_comm, mul_comm] using
    TauCeti.wirtingerDeriv_smul_apply hf hg (1 : ℂ)

/-- Leibniz product rule for `planarWirtingerDerivBar` on `ℝ`-differentiable functions. -/
theorem planarWirtingerDerivBar_fun_mul {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    planarWirtingerDerivBar (fun w ↦ f w * g w) z =
      planarWirtingerDerivBar f z * g z + f z * planarWirtingerDerivBar g z := by
  rw [planarWirtingerDerivBar_apply, TauCeti.conjWirtingerDeriv_fun_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul, planarWirtingerDerivBar_apply]
  ring

/-- Power rule for `planarWirtingerDeriv` on an `ℝ`-differentiable map `f : ℂ → ℂ`. -/
theorem planarWirtingerDeriv_fun_pow {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (k : ℕ) :
    planarWirtingerDeriv (fun w ↦ f w ^ k) z =
      (k : ℂ) * f z ^ (k - 1) * planarWirtingerDeriv f z := by
  have hc : DifferentiableAt ℝ (fun w ↦ conj (f w)) z :=
    conjCLE.differentiableAt.comp z hf
  have h := congrArg conj (planarWirtingerDerivBar_conj_comp (fun w ↦ f w ^ k) z)
  rw [conj_conj] at h
  rw [← h]
  simp only [map_pow]
  rw [planarWirtingerDerivBar_apply, TauCeti.conjWirtingerDeriv_fun_pow hc k]
  simp only [smul_apply, smul_eq_mul, ← planarWirtingerDerivBar_apply,
    planarWirtingerDerivBar_conj_comp, map_mul, map_natCast, map_pow, conj_conj]

/-- Power rule for `planarWirtingerDerivBar` on an `ℝ`-differentiable map `f : ℂ → ℂ`. -/
theorem planarWirtingerDerivBar_fun_pow {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (k : ℕ) :
    planarWirtingerDerivBar (fun w ↦ f w ^ k) z =
      (k : ℂ) * f z ^ (k - 1) * planarWirtingerDerivBar f z := by
  rw [planarWirtingerDerivBar_apply, TauCeti.conjWirtingerDeriv_fun_pow hf k]
  simp [planarWirtingerDerivBar_apply, smul_eq_mul]

/-- Antiholomorphic monomials `w ↦ conj w ^ k` have vanishing holomorphic Wirtinger derivative. -/
@[simp]
theorem planarWirtingerDeriv_conj_pow (k : ℕ) (z : ℂ) :
    planarWirtingerDeriv (fun w : ℂ ↦ conj w ^ k) z = 0 := by
  rw [planarWirtingerDeriv_fun_pow (f := conj) conjCLE.differentiableAt k,
    planarWirtingerDeriv_conj, mul_zero]

/-- Antiholomorphic Wirtinger derivative of `w ↦ conj w ^ k`. -/
@[simp]
theorem planarWirtingerDerivBar_conj_pow (k : ℕ) (z : ℂ) :
    planarWirtingerDerivBar (fun w : ℂ ↦ conj w ^ k) z = (k : ℂ) * conj z ^ (k - 1) := by
  rw [planarWirtingerDerivBar_fun_pow (f := conj) conjCLE.differentiableAt k,
    planarWirtingerDerivBar_conj, mul_one]

/-- Antiholomorphic Wirtinger derivative of a radial profile `w ↦ C(‖w‖^2)`:
`∂_{\bar z} (C(‖z‖^2)) = C'(‖z‖^2) * z`. -/
theorem planarWirtingerDerivBar_ofReal_comp_norm_sq {C : ℝ → ℝ} {c : ℝ} {z : ℂ}
    (h : HasDerivAt C c (‖z‖ ^ 2)) :
    planarWirtingerDerivBar (fun w : ℂ ↦ ((C (‖w‖ ^ 2) : ℝ) : ℂ)) z = (c : ℂ) * z := by
  rw [planarWirtingerDerivBar_apply]
  exact TauCeti.conjWirtingerDeriv_ofReal_comp_norm_sq_apply_one h

/-- Holomorphic Wirtinger derivative of a radial profile `w ↦ C(‖w‖^2)`:
`∂_z (C(‖z‖^2)) = C'(‖z‖^2) * conj z`. -/
theorem planarWirtingerDeriv_ofReal_comp_norm_sq {C : ℝ → ℝ} {c : ℝ} {z : ℂ}
    (h : HasDerivAt C c (‖z‖ ^ 2)) :
    planarWirtingerDeriv (fun w : ℂ ↦ ((C (‖w‖ ^ 2) : ℝ) : ℂ)) z = (c : ℂ) * conj z := by
  have hreal := TauCeti.conjWirtingerDeriv_ofReal_comp_apply (fun w : ℂ ↦ C (‖w‖ ^ 2)) z 1
  rw [← planarWirtingerDerivBar_apply, ← planarWirtingerDeriv_apply,
    planarWirtingerDerivBar_ofReal_comp_norm_sq h] at hreal
  have hconj := congrArg conj hreal
  simpa [conj_conj] using hconj.symm

/-- Pointwise `C^m` regularity of `planarWirtingerDeriv f` for `C^n` maps with `m + 1 ≤ n`. -/
theorem _root_.ContDiffAt.planarWirtingerDeriv {m n : WithTop ℕ∞} {f : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ n f z) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (Complex.planarWirtingerDeriv f) z := by
  have h1 : ContDiffAt ℝ m (fun w ↦ fderiv ℝ f w 1) z :=
    (hf.fderiv_right hmn).clm_apply contDiffAt_const
  have hI : ContDiffAt ℝ m (fun w ↦ fderiv ℝ f w I) z :=
    (hf.fderiv_right hmn).clm_apply contDiffAt_const
  have heq : Complex.planarWirtingerDeriv f =
      fun w ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f w 1 - I * fderiv ℝ f w I) :=
    funext (Complex.planarWirtingerDeriv_eq_fderiv f)
  rw [heq]
  exact contDiffAt_const.mul (h1.sub (contDiffAt_const.mul hI))

/-- Pointwise `C^m` regularity of `planarWirtingerDerivBar f` for `C^n` maps with `m + 1 ≤ n`. -/
theorem _root_.ContDiffAt.planarWirtingerDerivBar {m n : WithTop ℕ∞} {f : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ n f z) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (Complex.planarWirtingerDerivBar f) z := by
  rw [Complex.planarWirtingerDerivBar_def]
  exact hf.conjWirtingerDeriv_apply hmn 1

/-- Open-set `C^m` regularity of `planarWirtingerDeriv f` for `C^n` maps with `m + 1 ≤ n`. -/
theorem _root_.ContDiffOn.planarWirtingerDeriv_of_isOpen {m n : WithTop ℕ∞} {f : ℂ → ℂ}
    {s : Set ℂ} (hf : ContDiffOn ℝ n f s) (hs : IsOpen s) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (Complex.planarWirtingerDeriv f) s :=
  fun _ hz ↦ ((hf.contDiffAt (hs.mem_nhds hz)).planarWirtingerDeriv hmn).contDiffWithinAt

/-- Open-set `C^m` regularity of `planarWirtingerDerivBar f` for `C^n` maps with `m + 1 ≤ n`. -/
theorem _root_.ContDiffOn.planarWirtingerDerivBar_of_isOpen {m n : WithTop ℕ∞} {f : ℂ → ℂ}
    {s : Set ℂ} (hf : ContDiffOn ℝ n f s) (hs : IsOpen s) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (Complex.planarWirtingerDerivBar f) s :=
  fun _ hz ↦ ((hf.contDiffAt (hs.mem_nhds hz)).planarWirtingerDerivBar hmn).contDiffWithinAt

/-- Global `C^m` regularity of `planarWirtingerDeriv f` for `C^n` maps with `m + 1 ≤ n`. -/
theorem _root_.ContDiff.planarWirtingerDeriv_of_le {m n : WithTop ℕ∞} {f : ℂ → ℂ}
    (hf : ContDiff ℝ n f) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (Complex.planarWirtingerDeriv f) :=
  contDiff_iff_contDiffAt.mpr fun z ↦ (hf.contDiffAt (x := z)).planarWirtingerDeriv hmn

/-- Global `C^m` regularity of `planarWirtingerDerivBar f` for `C^n` maps with `m + 1 ≤ n`. -/
theorem _root_.ContDiff.planarWirtingerDerivBar_of_le {m n : WithTop ℕ∞} {f : ℂ → ℂ}
    (hf : ContDiff ℝ n f) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (Complex.planarWirtingerDerivBar f) :=
  contDiff_iff_contDiffAt.mpr fun z ↦ (hf.contDiffAt (x := z)).planarWirtingerDerivBar hmn

/-- Smoothness (`ContDiff ℝ ∞`) is preserved by `planarWirtingerDeriv`. -/
theorem _root_.ContDiff.planarWirtingerDeriv {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (Complex.planarWirtingerDeriv f) :=
  hf.planarWirtingerDeriv_of_le (by simp)

/-- Smoothness (`ContDiff ℝ ∞`) is preserved by `planarWirtingerDerivBar`. -/
theorem _root_.ContDiff.planarWirtingerDerivBar {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (Complex.planarWirtingerDerivBar f) :=
  hf.planarWirtingerDerivBar_of_le (by simp)

/-- Smoothness (`ContDiff ℝ ∞`) is preserved by any iterate `planarWirtingerDeriv^[m]`. -/
theorem _root_.ContDiff.iterate_planarWirtingerDeriv {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (m : ℕ) :
    ContDiff ℝ ∞ (Complex.planarWirtingerDeriv^[m] f) := by
  induction m with
  | zero => exact hf
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ih.planarWirtingerDeriv

/-- Smoothness (`ContDiff ℝ ∞`) is preserved by any iterate `planarWirtingerDerivBar^[n]`. -/
theorem _root_.ContDiff.iterate_planarWirtingerDerivBar {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f)
    (n : ℕ) :
    ContDiff ℝ ∞ (Complex.planarWirtingerDerivBar^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.planarWirtingerDerivBar

/-- Pointwise commutation `∂_z (∂_{\bar z} f)(z) = ∂_{\bar z} (∂_z f)(z)` for `C^2` maps, proved
from symmetry of the second real Fréchet derivative. -/
theorem planarWirtingerDeriv_planarWirtingerDerivBar_apply_comm {f : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) :
    planarWirtingerDeriv (planarWirtingerDerivBar f) z =
      planarWirtingerDerivBar (planarWirtingerDeriv f) z := by
  have hD : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : HasFDerivAt (fun y ↦ fderiv ℝ f y 1) ((fderiv ℝ (fderiv ℝ f) z).flip 1) z := by
    simpa using hD.hasFDerivAt.clm_apply (hasFDerivAt_const (1 : ℂ) z)
  have hI : HasFDerivAt (fun y ↦ fderiv ℝ f y I) ((fderiv ℝ (fderiv ℝ f) z).flip I) z := by
    simpa using hD.hasFDerivAt.clm_apply (hasFDerivAt_const I z)
  have hsymm : fderiv ℝ (fderiv ℝ f) z I 1 = fderiv ℝ (fderiv ℝ f) z 1 I :=
    hf.isSymmSndFDerivAt (by simp) I 1
  have hdu : planarWirtingerDeriv f =
      fun y ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f y 1 - I * fderiv ℝ f y I) :=
    funext (planarWirtingerDeriv_eq_fderiv f)
  have hdubar : planarWirtingerDerivBar f =
      fun y ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f y 1 + I * fderiv ℝ f y I) :=
    funext (planarWirtingerDerivBar_eq_fderiv f)
  rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDerivBar_eq_fderiv, hdu, hdubar,
    ((h1.fun_add (hI.const_mul I)).const_mul (2 : ℂ)⁻¹).fderiv,
    ((h1.fun_sub (hI.const_mul I)).const_mul (2 : ℂ)⁻¹).fderiv]
  simp only [smul_apply, add_apply, sub_apply, ContinuousLinearMap.flip_apply, smul_eq_mul, hsymm]
  ring

/-- Commutation `∂_z (∂_{\bar z} f) = ∂_{\bar z} (∂_z f)` on smooth (`ContDiff ℝ ∞`) functions. -/
theorem planarWirtingerDeriv_planarWirtingerDerivBar_comm {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) :
    planarWirtingerDeriv (planarWirtingerDerivBar f) =
      planarWirtingerDerivBar (planarWirtingerDeriv f) :=
  funext fun z ↦ planarWirtingerDeriv_planarWirtingerDerivBar_apply_comm
    ((hf.of_le (by simp)).contDiffAt (x := z))

private lemma planarWirtingerDeriv_iterate_planarWirtingerDerivBar_comm (n : ℕ) {f : ℂ → ℂ}
    (hf : ContDiff ℝ ∞ f) :
    planarWirtingerDeriv (planarWirtingerDerivBar^[n] f) =
      planarWirtingerDerivBar^[n] (planarWirtingerDeriv f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    rw [planarWirtingerDeriv_planarWirtingerDerivBar_comm (hf.iterate_planarWirtingerDerivBar n),
      ih]

/-- Iterated commutation `∂_z^m (∂_{\bar z}^n f) = ∂_{\bar z}^n (∂_z^m f)` on smooth
(`ContDiff ℝ ∞`) planar functions. -/
theorem iterate_planarWirtingerDeriv_iterate_planarWirtingerDerivBar_comm (m n : ℕ) {f : ℂ → ℂ}
    (hf : ContDiff ℝ ∞ f) :
    planarWirtingerDeriv^[m] (planarWirtingerDerivBar^[n] f) =
      planarWirtingerDerivBar^[n] (planarWirtingerDeriv^[m] f) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih, planarWirtingerDeriv_iterate_planarWirtingerDerivBar_comm n
      (hf.iterate_planarWirtingerDeriv m)]

/-- Complex scalar multiplication commutes with any iterate `planarWirtingerDeriv^[m]`. -/
theorem iterate_planarWirtingerDeriv_const_mul (m : ℕ) (c : ℂ) (f : ℂ → ℂ) :
    planarWirtingerDeriv^[m] (fun w ↦ c * f w) =
      fun w ↦ c * (planarWirtingerDeriv^[m] f) w := by
  induction m with
  | zero => rfl
  | succ m ih =>
    ext z; simp only [Function.iterate_succ_apply']; rw [ih, planarWirtingerDeriv_const_mul]

/-- Complex scalar multiplication commutes with any iterate `planarWirtingerDerivBar^[n]`. -/
theorem iterate_planarWirtingerDerivBar_const_mul (n : ℕ) (c : ℂ) (f : ℂ → ℂ) :
    planarWirtingerDerivBar^[n] (fun w ↦ c * f w) =
      fun w ↦ c * (planarWirtingerDerivBar^[n] f) w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext z; simp only [Function.iterate_succ_apply']; rw [ih, planarWirtingerDerivBar_const_mul]

/-- Additivity of `planarWirtingerDeriv^[m]` on smooth (`ContDiff ℝ ∞`) planar functions. -/
theorem iterate_planarWirtingerDeriv_add (m : ℕ) {f g : ℂ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    planarWirtingerDeriv^[m] (fun w ↦ f w + g w) =
      fun w ↦ (planarWirtingerDeriv^[m] f) w + (planarWirtingerDeriv^[m] g) w := by
  induction m with
  | zero => rfl
  | succ m ih =>
    ext z; simp only [Function.iterate_succ_apply']
    rw [ih, planarWirtingerDeriv_add
      ((hf.iterate_planarWirtingerDeriv m).differentiable (by simp) z)
      ((hg.iterate_planarWirtingerDeriv m).differentiable (by simp) z)]

/-- Additivity of `planarWirtingerDerivBar^[n]` on smooth (`ContDiff ℝ ∞`) planar functions. -/
theorem iterate_planarWirtingerDerivBar_add (n : ℕ) {f g : ℂ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    planarWirtingerDerivBar^[n] (fun w ↦ f w + g w) =
      fun w ↦ (planarWirtingerDerivBar^[n] f) w + (planarWirtingerDerivBar^[n] g) w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext z; simp only [Function.iterate_succ_apply']
    rw [ih, planarWirtingerDerivBar_add
      ((hf.iterate_planarWirtingerDerivBar n).differentiable (by simp) z)
      ((hg.iterate_planarWirtingerDerivBar n).differentiable (by simp) z)]

/-- Iterated conjugation intertwining: `∂_z^m (conj ∘ f)(z) = conj (∂_{\bar z}^m f(z))`. -/
theorem iterate_planarWirtingerDeriv_conj_comp (m : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    (planarWirtingerDeriv^[m] (fun w ↦ conj (f w))) z =
      conj ((planarWirtingerDerivBar^[m] f) z) := by
  induction m generalizing z with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      show planarWirtingerDeriv^[m] (fun w ↦ conj (f w)) =
        fun w ↦ conj ((planarWirtingerDerivBar^[m] f) w) from funext ih,
      planarWirtingerDeriv_conj_comp]

/-- Iterated conjugation intertwining: `∂_{\bar z}^n (conj ∘ f)(z) = conj (∂_z^n f(z))`. -/
theorem iterate_planarWirtingerDerivBar_conj_comp (n : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    (planarWirtingerDerivBar^[n] (fun w ↦ conj (f w))) z =
      conj ((planarWirtingerDeriv^[n] f) z) := by
  have h := congrArg conj (iterate_planarWirtingerDeriv_conj_comp n (fun w ↦ conj (f w)) z)
  simpa [conj_conj] using h.symm

/-- Action of `∂_z^m` on holomorphic monomials `z ↦ z ^ k`:
`(∂_z^m (w ↦ w ^ k))(z) = k.descFactorial m * z ^ (k - m)`. -/
theorem iterate_planarWirtingerDeriv_pow (m k : ℕ) (z : ℂ) :
    (planarWirtingerDeriv^[m] (fun z : ℂ ↦ z ^ k)) z =
      (k.descFactorial m : ℂ) * z ^ (k - m) := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply',
      show planarWirtingerDeriv^[m] (fun w : ℂ ↦ w ^ k) =
        fun w ↦ (k.descFactorial m : ℂ) * w ^ (k - m) from funext ih,
      planarWirtingerDeriv_const_mul, planarWirtingerDeriv_pow, Nat.sub_sub,
      Nat.descFactorial_succ, Nat.cast_mul]
    ring

/-- Action of `∂_{\bar z}^n` on antiholomorphic monomials `z ↦ conj z ^ k`:
`(∂_{\bar z}^n (w ↦ conj w ^ k))(z) = k.descFactorial n * conj z ^ (k - n)`. -/
theorem iterate_planarWirtingerDerivBar_conj_pow (n k : ℕ) (z : ℂ) :
    (planarWirtingerDerivBar^[n] (fun z : ℂ ↦ conj z ^ k)) z =
      (k.descFactorial n : ℂ) * conj z ^ (k - n) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',
      show planarWirtingerDerivBar^[n] (fun w : ℂ ↦ conj w ^ k) =
        fun w ↦ (k.descFactorial n : ℂ) * conj w ^ (k - n) from funext ih,
      planarWirtingerDerivBar_const_mul, planarWirtingerDerivBar_conj_pow, Nat.sub_sub,
      Nat.descFactorial_succ, Nat.cast_mul]
    ring

/-- Antiholomorphic factor rule for `∂_z`: if `g` is `ℝ`-differentiable with `∂_z g = 0`, then
`∂_z (g * h) = g * ∂_z h` for every `ℝ`-differentiable `h`. -/
theorem planarWirtingerDeriv_mul_of_eq_zero {g h : ℂ → ℂ}
    (hg : Differentiable ℝ g) (hg0 : planarWirtingerDeriv g = 0) (hh : Differentiable ℝ h) :
    planarWirtingerDeriv (fun z ↦ g z * h z) = fun z ↦ g z * planarWirtingerDeriv h z := by
  ext z
  rw [planarWirtingerDeriv_fun_mul (hg z) (hh z), congrFun hg0 z, Pi.zero_apply, zero_mul,
    zero_add]

/-- Iterated antiholomorphic factor rule for `∂_z^m`: if `g` is `ℝ`-differentiable with
`∂_z g = 0` and `h` is smooth (`ContDiff ℝ ∞`), then `∂_z^m (g * h) = g * ∂_z^m h`. -/
theorem iterate_planarWirtingerDeriv_mul_of_eq_zero (m : ℕ) {g h : ℂ → ℂ}
    (hg : Differentiable ℝ g) (hg0 : planarWirtingerDeriv g = 0) (hh : ContDiff ℝ ∞ h) :
    planarWirtingerDeriv^[m] (fun z ↦ g z * h z) =
      fun z ↦ g z * (planarWirtingerDeriv^[m] h) z := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih, planarWirtingerDeriv_mul_of_eq_zero hg hg0
      ((hh.iterate_planarWirtingerDeriv m).differentiable (by simp))]

/-- Specialization of `iterate_planarWirtingerDeriv_mul_of_eq_zero` to `g(z) = conj z ^ k`. -/
theorem iterate_planarWirtingerDeriv_conj_pow_mul (m k : ℕ) {h : ℂ → ℂ} (hh : ContDiff ℝ ∞ h) :
    planarWirtingerDeriv^[m] (fun z ↦ conj z ^ k * h z) =
      fun z ↦ conj z ^ k * (planarWirtingerDeriv^[m] h) z :=
  iterate_planarWirtingerDeriv_mul_of_eq_zero m (by fun_prop)
    (funext (planarWirtingerDeriv_conj_pow k)) hh

/-- Holomorphic factor rule for `∂_{\bar z}`: if `g` is `ℝ`-differentiable with `∂_{\bar z} g = 0`,
then `∂_{\bar z} (g * h) = g * ∂_{\bar z} h` for every `ℝ`-differentiable `h`. -/
theorem planarWirtingerDerivBar_mul_of_eq_zero {g h : ℂ → ℂ}
    (hg : Differentiable ℝ g) (hg0 : planarWirtingerDerivBar g = 0) (hh : Differentiable ℝ h) :
    planarWirtingerDerivBar (fun z ↦ g z * h z) = fun z ↦ g z * planarWirtingerDerivBar h z := by
  ext z
  rw [planarWirtingerDerivBar_fun_mul (hg z) (hh z), congrFun hg0 z, Pi.zero_apply, zero_mul,
    zero_add]

/-- Holomorphic factor rule for `∂_{\bar z}` when `g` is `ℂ`-differentiable:
`∂_{\bar z} (g * h) = g * ∂_{\bar z} h`. -/
theorem planarWirtingerDerivBar_mul_of_differentiable {g h : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hh : Differentiable ℝ h) :
    planarWirtingerDerivBar (fun z ↦ g z * h z) = fun z ↦ g z * planarWirtingerDerivBar h z :=
  planarWirtingerDerivBar_mul_of_eq_zero (hg.restrictScalars ℝ)
    (funext fun z ↦ planarWirtingerDerivBar_of_differentiableAt (hg z)) hh

/-- Iterated factor rule for `∂_{\bar z}^n`: if `g` is `ℝ`-differentiable with `∂_{\bar z} g = 0`
and `h` is smooth (`ContDiff ℝ ∞`), then `∂_{\bar z}^n (g * h) = g * ∂_{\bar z}^n h`. -/
theorem iterate_planarWirtingerDerivBar_mul_of_eq_zero (n : ℕ) {g h : ℂ → ℂ}
    (hg : Differentiable ℝ g) (hg0 : planarWirtingerDerivBar g = 0) (hh : ContDiff ℝ ∞ h) :
    planarWirtingerDerivBar^[n] (fun z ↦ g z * h z) =
      fun z ↦ g z * (planarWirtingerDerivBar^[n] h) z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih, planarWirtingerDerivBar_mul_of_eq_zero hg hg0
      ((hh.iterate_planarWirtingerDerivBar n).differentiable (by simp))]

/-- Iterated holomorphic factor rule for `∂_{\bar z}^n`: if `g` is `ℂ`-differentiable and `h` is
smooth (`ContDiff ℝ ∞`), then `∂_{\bar z}^n (g * h) = g * ∂_{\bar z}^n h`. -/
theorem iterate_planarWirtingerDerivBar_mul_of_differentiable (n : ℕ) {g h : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hh : ContDiff ℝ ∞ h) :
    planarWirtingerDerivBar^[n] (fun z ↦ g z * h z) =
      fun z ↦ g z * (planarWirtingerDerivBar^[n] h) z :=
  iterate_planarWirtingerDerivBar_mul_of_eq_zero n (hg.restrictScalars ℝ)
    (funext fun z ↦ planarWirtingerDerivBar_of_differentiableAt (hg z)) hh

/-- Specialization of `iterate_planarWirtingerDerivBar_mul_of_differentiable` to `g(z) = z ^ k`. -/
theorem iterate_planarWirtingerDerivBar_pow_mul (n k : ℕ) {h : ℂ → ℂ} (hh : ContDiff ℝ ∞ h) :
    planarWirtingerDerivBar^[n] (fun z ↦ z ^ k * h z) =
      fun z ↦ z ^ k * (planarWirtingerDerivBar^[n] h) z :=
  iterate_planarWirtingerDerivBar_mul_of_differentiable n (by fun_prop) hh

/-- Iterated Leibniz product rule for `∂_z^m (u * v)` on smooth (`ContDiff ℝ ∞`) planar maps. -/
theorem iterate_planarWirtingerDeriv_fun_mul (m : ℕ) {u v : ℂ → ℂ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (z : ℂ) :
    (planarWirtingerDeriv^[m] (fun w ↦ u w * v w)) z =
      ∑ j ∈ range (m + 1),
        (m.choose j : ℂ) * (planarWirtingerDeriv^[j] u) z *
          (planarWirtingerDeriv^[m - j] v) z := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', show planarWirtingerDeriv^[m] (fun w ↦ u w * v w) =
      fun w ↦ ∑ j ∈ range (m + 1), (m.choose j : ℂ) * (planarWirtingerDeriv^[j] u) w *
        (planarWirtingerDeriv^[m - j] v) w from funext ih]
    have hdiff : ∀ j ∈ range (m + 1), DifferentiableAt ℝ
        (fun w ↦ (m.choose j : ℂ) * (planarWirtingerDeriv^[j] u) w *
          (planarWirtingerDeriv^[m - j] v) w) z := fun j _ ↦
      ((differentiableAt_const _).mul
        (((hu.iterate_planarWirtingerDeriv j).differentiable (by simp)) z)).mul
        (((hv.iterate_planarWirtingerDeriv (m - j)).differentiable (by simp)) z)
    rw [planarWirtingerDeriv_fun_sum (range (m + 1)) hdiff]
    have hstep : ∀ j ∈ range (m + 1),
        planarWirtingerDeriv (fun w ↦ (m.choose j : ℂ) * (planarWirtingerDeriv^[j] u) w *
          (planarWirtingerDeriv^[m - j] v) w) z =
        (m.choose j : ℂ) * (planarWirtingerDeriv^[j + 1] u) z *
          (planarWirtingerDeriv^[m - j] v) z +
        (m.choose j : ℂ) * (planarWirtingerDeriv^[j] u) z *
          (planarWirtingerDeriv^[m - j + 1] v) z := by
      intro j _
      have hu_j := ((hu.iterate_planarWirtingerDeriv j).differentiable (by simp)) z
      have hv_j := ((hv.iterate_planarWirtingerDeriv (m - j)).differentiable (by simp)) z
      rw [show (fun w ↦ (m.choose j : ℂ) * (planarWirtingerDeriv^[j] u) w *
          (planarWirtingerDeriv^[m - j] v) w) = fun w ↦ (m.choose j : ℂ) *
            ((planarWirtingerDeriv^[j] u) w * (planarWirtingerDeriv^[m - j] v) w) from
            funext fun _ ↦ by ring,
        planarWirtingerDeriv_const_mul, planarWirtingerDeriv_fun_mul hu_j hv_j]
      simp only [Function.iterate_succ_apply']; ring
    rw [sum_congr rfl hstep, sum_add_distrib, sum_range_succ, sum_range_succ',
      sum_range_succ (n := m + 1), sum_range_succ' _ m]
    have hmid : ∑ j ∈ range m, (m.choose (j + 1) : ℂ) * (planarWirtingerDeriv^[j + 1] u) z *
        (planarWirtingerDeriv^[m - (j + 1) + 1] v) z =
        ∑ j ∈ range m, (m.choose (j + 1) : ℂ) * (planarWirtingerDeriv^[j + 1] u) z *
          (planarWirtingerDeriv^[m - j] v) z :=
      sum_congr rfl fun j hj ↦ by
        rw [show m - (j + 1) + 1 = m - j by have := mem_range.mp hj; omega]
    have hrhs : ∑ j ∈ range m, ((m + 1).choose (j + 1) : ℂ) *
        (planarWirtingerDeriv^[j + 1] u) z * (planarWirtingerDeriv^[m + 1 - (j + 1)] v) z =
        ∑ j ∈ range m, ((m.choose j : ℂ) * (planarWirtingerDeriv^[j + 1] u) z *
          (planarWirtingerDeriv^[m - j] v) z +
         (m.choose (j + 1) : ℂ) * (planarWirtingerDeriv^[j + 1] u) z *
          (planarWirtingerDeriv^[m - j] v) z) :=
      sum_congr rfl fun j _ ↦ by
        rw [Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ, Nat.cast_add]; ring
    rw [hmid, hrhs, sum_add_distrib]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Function.iterate_zero_apply,
      Nat.sub_zero, Nat.choose_self, tsub_self]
    abel

/-- Iterated Leibniz product rule for `∂_{\bar z}^n (u * v)` on smooth (`ContDiff ℝ ∞`) planar
maps. -/
theorem iterate_planarWirtingerDerivBar_fun_mul (n : ℕ) {u v : ℂ → ℂ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (z : ℂ) :
    (planarWirtingerDerivBar^[n] (fun w ↦ u w * v w)) z =
      ∑ j ∈ range (n + 1),
        (n.choose j : ℂ) * (planarWirtingerDerivBar^[j] u) z *
          (planarWirtingerDerivBar^[n - j] v) z := by
  have hu' : ContDiff ℝ ∞ (fun w ↦ conj (u w)) := conjCLE.contDiff.comp hu
  have hv' : ContDiff ℝ ∞ (fun w ↦ conj (v w)) := conjCLE.contDiff.comp hv
  have h := congrArg conj (iterate_planarWirtingerDeriv_fun_mul n hu' hv' z)
  rw [← iterate_planarWirtingerDerivBar_conj_comp,
    show (fun w ↦ conj (conj (u w) * conj (v w))) = fun w ↦ u w * v w from
      funext fun _ ↦ by simp] at h
  rw [h, map_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [iterate_planarWirtingerDeriv_conj_comp, iterate_planarWirtingerDeriv_conj_comp]; simp

end IteratedWirtinger

/-! ### Section 2: Itô's Two-Dimensional Complex Hermite Polynomials -/

section ComplexHermitePoly

/-- Itô's two-dimensional complex Hermite polynomial `H_{m,n}(z)` for `m, n ∈ ℕ` and `z ∈ ℂ`,
defined by the explicit finite sum
`m! n! ∑_{j=0}^{min m n} (-1)^j / (j! (m - j)! (n - j)!) * conj z ^ (m - j) * z ^ (n - j)`. -/
noncomputable def complexHermitePoly (m n : ℕ) (z : ℂ) : ℂ :=
  (m ! : ℂ) * (n ! : ℂ) * ∑ j ∈ Finset.range (min m n + 1),
    ((-1 : ℂ) ^ j / ((j ! : ℂ) * ((m - j)! : ℂ) * ((n - j)! : ℂ))) *
      conj z ^ (m - j) * z ^ (n - j)

/-- Pointwise evaluation of `Complex.complexHermitePoly`. -/
@[grind =]
lemma complexHermitePoly_apply (m n : ℕ) (z : ℂ) :
    complexHermitePoly m n z =
      (m ! : ℂ) * (n ! : ℂ) * ∑ j ∈ Finset.range (min m n + 1),
        ((-1 : ℂ) ^ j / ((j ! : ℂ) * ((m - j)! : ℂ) * ((n - j)! : ℂ))) *
          conj z ^ (m - j) * z ^ (n - j) :=
  rfl

/-- Function-level unfolding of `Complex.complexHermitePoly`. -/
lemma complexHermitePoly_def (m n : ℕ) :
    complexHermitePoly m n = fun z ↦
      (m ! : ℂ) * (n ! : ℂ) * ∑ j ∈ Finset.range (min m n + 1),
        ((-1 : ℂ) ^ j / ((j ! : ℂ) * ((m - j)! : ℂ) * ((n - j)! : ℂ))) *
          conj z ^ (m - j) * z ^ (n - j) :=
  rfl

private lemma descFactorial_mul_sub_factorial {n j : ℕ} (hj : j ≤ n) :
    n.descFactorial j * (n - j)! = n ! := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hjn : j < n := Nat.lt_of_succ_le hj
    calc n.descFactorial (j + 1) * (n - (j + 1))!
        = n.descFactorial j * ((n - j) * (n - j - 1)!) := by
            rw [Nat.descFactorial_succ, Nat.sub_add_eq]; ring
      _ = n.descFactorial j * (n - j)! := by
            rw [Nat.mul_factorial_pred (Nat.sub_ne_zero_of_lt hjn)]
      _ = n ! := ih hjn.le

/-- Binomial-descending-factorial expansion of `complexHermitePoly`:
`H_{m,n}(z) = ∑_{j=0}^{min m n} (-1)^j * m.choose j * n.descFactorial j * conj z^(m-j) * z^(n-j)`.
-/
theorem complexHermitePoly_eq_sum_choose (m n : ℕ) (z : ℂ) :
    complexHermitePoly m n z =
      ∑ j ∈ range (min m n + 1),
        (-1 : ℂ) ^ j * (m.choose j : ℂ) * (n.descFactorial j : ℂ) *
          conj z ^ (m - j) * z ^ (n - j) := by
  rw [complexHermitePoly_apply, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hle : j ≤ min m n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hm_eq : (m.choose j : ℂ) * (j ! : ℂ) * ((m - j)! : ℂ) = (m ! : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (hle.trans (min_le_left m n))
  have hn_eq : (n.descFactorial j : ℂ) * ((n - j)! : ℂ) = (n ! : ℂ) := by
    exact_mod_cast descFactorial_mul_sub_factorial (hle.trans (min_le_right m n))
  have hden : (j ! : ℂ) * ((m - j)! : ℂ) * ((n - j)! : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr j.factorial_ne_zero)
      (Nat.cast_ne_zero.mpr (m - j).factorial_ne_zero))
      (Nat.cast_ne_zero.mpr (n - j).factorial_ne_zero)
  have hcoef : (m ! : ℂ) * (n ! : ℂ) *
      ((-1 : ℂ) ^ j / ((j ! : ℂ) * ((m - j)! : ℂ) * ((n - j)! : ℂ))) =
      (-1 : ℂ) ^ j * (m.choose j : ℂ) * (n.descFactorial j : ℂ) := by
    rw [← mul_div_assoc, div_eq_iff hden, ← hm_eq, ← hn_eq]; ring
  linear_combination conj z ^ (m - j) * z ^ (n - j) * hcoef

/-- At `(0, 0)`, `H_{0,0}(z) = 1`. -/
@[grind =]
theorem complexHermitePoly_zero_zero (z : ℂ) : complexHermitePoly 0 0 z = 1 := by
  simp [complexHermitePoly_apply]

/-- Antiholomorphic edge index: `H_{m,0}(z) = conj z ^ m`. -/
@[simp, grind =]
theorem complexHermitePoly_zero_right (m : ℕ) (z : ℂ) :
    complexHermitePoly m 0 z = conj z ^ m := by
  simp [complexHermitePoly_eq_sum_choose]

/-- Holomorphic edge index: `H_{0,n}(z) = z ^ n`. -/
@[simp, grind =]
theorem complexHermitePoly_zero_left (n : ℕ) (z : ℂ) :
    complexHermitePoly 0 n z = z ^ n := by
  simp [complexHermitePoly_eq_sum_choose]

/-- Explicit evaluation of `H_{1,1}(z) = ‖z‖^2 - 1`. -/
theorem complexHermitePoly_one_one (z : ℂ) :
    complexHermitePoly 1 1 z = ((‖z‖ ^ 2 - 1 : ℝ) : ℂ) := by
  rw [complexHermitePoly_eq_sum_choose]
  simp only [min_self, sum_range_succ, range_one, sum_singleton]; norm_num
  rw [mul_comm (conj z) z, mul_conj, normSq_eq_norm_sq]; push_cast; ring

/-- Evaluation at the origin: `H_{m,n}(0) = (-1)^m m! δ_{m,n}`. -/
theorem complexHermitePoly_apply_zero (m n : ℕ) :
    complexHermitePoly m n 0 = if m = n then (-1 : ℂ) ^ m * (m ! : ℂ) else 0 := by
  rw [complexHermitePoly_eq_sum_choose]
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte, min_self, sum_range_succ]
    have hzero : ∑ j ∈ range m,
        (-1 : ℂ) ^ j * (m.choose j : ℂ) * (m.descFactorial j : ℂ) *
          conj (0 : ℂ) ^ (m - j) * (0 : ℂ) ^ (m - j) = 0 :=
      sum_eq_zero fun j hj ↦ by simp [zero_pow (Nat.sub_ne_zero_of_lt (mem_range.mp hj))]
    rw [hzero, zero_add]; simp [Nat.descFactorial_self]
  · simp only [hmn, ↓reduceIte]
    refine sum_eq_zero fun j hj ↦ ?_
    have hle : j ≤ min m n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hjm : j ≤ m := hle.trans (min_le_left m n)
    have hjn : j ≤ n := hle.trans (min_le_right m n)
    by_cases hmj : m - j = 0
    · simp [zero_pow (show n - j ≠ 0 by omega)]
    · simp [zero_pow hmj]

/-- Diagonal origin value `H_{m,m}(0) = (-1)^m m!`. -/
@[simp]
theorem complexHermitePoly_diag_zero (m : ℕ) :
    complexHermitePoly m m 0 = (-1 : ℂ) ^ m * (m ! : ℂ) := by
  simp [complexHermitePoly_apply_zero]

/-- Off-diagonal vanishing at the origin: `H_{m,n}(0) = 0` when `m ≠ n`. -/
theorem complexHermitePoly_apply_zero_of_ne {m n : ℕ} (hmn : m ≠ n) :
    complexHermitePoly m n 0 = 0 := by
  simp [complexHermitePoly_apply_zero, hmn]

/-- Complex conjugation swaps indices: `conj (H_{m,n}(z)) = H_{n,m}(z)`. -/
@[simp]
theorem conj_complexHermitePoly (m n : ℕ) (z : ℂ) :
    conj (complexHermitePoly m n z) = complexHermitePoly n m z := by
  rw [complexHermitePoly_apply, complexHermitePoly_apply, map_mul, map_mul, map_sum]
  simp only [map_natCast, mul_comm (m ! : ℂ) (n ! : ℂ), min_comm m n]
  congr 1; refine sum_congr rfl fun j _ ↦ ?_
  simp only [map_mul, map_div₀, map_pow, map_neg, map_one, map_natCast, conj_conj]; ring

/-- Evaluating `H_{m,n}` at `conj z` swaps indices: `H_{m,n}(conj z) = H_{n,m}(z)`. -/
@[simp]
theorem complexHermitePoly_conj (m n : ℕ) (z : ℂ) :
    complexHermitePoly m n (conj z) = complexHermitePoly n m z := by
  rw [complexHermitePoly_apply, complexHermitePoly_apply, mul_comm (m ! : ℂ) (n ! : ℂ),
    min_comm m n]
  congr 1; refine sum_congr rfl fun j _ ↦ ?_
  rw [conj_conj]; ring

/-- Diagonal complex Hermite polynomials `H_{m,m}(z)` take real values (`Im (H_{m,m}(z)) = 0`). -/
@[simp]
theorem complexHermitePoly_diag_im (m : ℕ) (z : ℂ) :
    (complexHermitePoly m m z).im = 0 :=
  conj_eq_iff_im.mp (conj_complexHermitePoly m m z)

/-- Equivariance under multiplication by a unit complex number `u` (`‖u‖ = 1`):
`H_{m,n}(u * z) = u ^ ((n : ℤ) - (m : ℤ)) * H_{m,n}(z)`. -/
theorem complexHermitePoly_unit_mul {u : ℂ} (hu : ‖u‖ = 1) (m n : ℕ) (z : ℂ) :
    complexHermitePoly m n (u * z) =
      u ^ ((n : ℤ) - (m : ℤ)) * complexHermitePoly m n z := by
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  have hconj : conj u = u⁻¹ := mul_left_cancel₀ hu0 (by
    rw [mul_inv_cancel₀ hu0, mul_conj, normSq_eq_norm_sq, hu, one_pow, ofReal_one])
  rw [complexHermitePoly_eq_sum_choose, complexHermitePoly_eq_sum_choose, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hle : j ≤ min m n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hjm : j ≤ m := hle.trans (min_le_left m n)
  have hjn : j ≤ n := hle.trans (min_le_right m n)
  have hpow : conj u ^ (m - j) * u ^ (n - j) = u ^ ((n : ℤ) - (m : ℤ)) := by
    rw [hconj, inv_pow, ← zpow_natCast u (m - j), ← zpow_neg, ← zpow_natCast u (n - j),
      ← zpow_add₀ hu0]
    congr 1; omega
  simp only [map_mul, mul_pow]
  linear_combination (-1 : ℂ) ^ j * (m.choose j : ℂ) * (n.descFactorial j : ℂ) *
    conj z ^ (m - j) * z ^ (n - j) * hpow

/-- Left phase equivariance of `complexHermitePoly`:
`H_{m,n}(e^{i θ} z) = e^{i (n - m) θ} H_{m,n}(z)`. -/
theorem complexHermitePoly_exp_I_mul (m n : ℕ) (θ : ℝ) (z : ℂ) :
    complexHermitePoly m n (exp (I * (θ : ℂ)) * z) =
      exp (I * ((n : ℂ) - (m : ℂ)) * (θ : ℂ)) * complexHermitePoly m n z := by
  have hu : ‖exp (I * (θ : ℂ))‖ = 1 := by rw [mul_comm I (θ : ℂ)]; exact norm_exp_ofReal_mul_I θ
  rw [complexHermitePoly_unit_mul hu, ← exp_intCast_mul]; congr 2; push_cast; ring

/-- Right phase equivariance of `complexHermitePoly`:
`H_{m,n}(z e^{θ i}) = e^{(n - m) θ i} H_{m,n}(z)`. -/
theorem complexHermitePoly_mul_exp_I (m n : ℕ) (z : ℂ) (θ : ℝ) :
    complexHermitePoly m n (z * exp ((θ : ℂ) * I)) =
      exp (((n : ℂ) - (m : ℂ)) * (θ : ℂ) * I) * complexHermitePoly m n z := by
  rw [mul_comm z (exp ((θ : ℂ) * I)), mul_comm (θ : ℂ) I, complexHermitePoly_exp_I_mul]
  congr 2; ring

/-- Every two-dimensional complex Hermite polynomial `H_{m,n}` is smooth (`ContDiff ℝ ∞`) on `ℂ`. -/
theorem contDiff_complexHermitePoly (m n : ℕ) : ContDiff ℝ ∞ (complexHermitePoly m n) := by
  rw [complexHermitePoly_def]
  exact contDiff_const.mul (ContDiff.sum fun j _ ↦
    (contDiff_const.mul (conjCLE.contDiff.pow (m - j))).mul (contDiff_id.pow (n - j)))

/-- Every two-dimensional complex Hermite polynomial `H_{m,n}` is `ℝ`-differentiable on `ℂ`. -/
theorem differentiable_complexHermitePoly (m n : ℕ) :
    Differentiable ℝ (complexHermitePoly m n) :=
  (contDiff_complexHermitePoly m n).differentiable (by simp)

/-- Every two-dimensional complex Hermite polynomial `H_{m,n}` is continuous on `ℂ`. -/
theorem continuous_complexHermitePoly (m n : ℕ) : Continuous (complexHermitePoly m n) :=
  (contDiff_complexHermitePoly m n).continuous

end ComplexHermitePoly

/-! ### Section 3: Gaussian Wirtinger Rodrigues Formulas and Ladder Identities -/

section GaussianRodrigues

/-- Smoothness (`ContDiff ℝ ∞`) of the planar Gaussian `w ↦ e^{-‖w‖^2}` on `ℂ`. -/
theorem contDiff_planarGaussian :
    ContDiff ℝ ∞ (fun w : ℂ ↦ ((Real.exp (-‖w‖ ^ 2) : ℝ) : ℂ)) :=
  ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_id.norm_sq ℝ).neg)

/-- First antiholomorphic Wirtinger derivative of the planar Gaussian:
`∂_{\bar z} (e^{-‖z‖^2}) = -z e^{-‖z‖^2}`. -/
theorem planarWirtingerDerivBar_planarGaussian (z : ℂ) :
    planarWirtingerDerivBar (fun w : ℂ ↦ ((Real.exp (-‖w‖ ^ 2) : ℝ) : ℂ)) z =
      -z * ((Real.exp (-‖z‖ ^ 2) : ℝ) : ℂ) := by
  have hderiv : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-‖z‖ ^ 2)) (‖z‖ ^ 2) := by
    simpa using (hasDerivAt_id (‖z‖ ^ 2)).neg.exp
  rw [planarWirtingerDerivBar_ofReal_comp_norm_sq hderiv, ofReal_neg]
  ring

/-- First holomorphic Wirtinger derivative of the planar Gaussian:
`∂_z (e^{-‖z‖^2}) = -conj z e^{-‖z‖^2}`. -/
theorem planarWirtingerDeriv_planarGaussian (z : ℂ) :
    planarWirtingerDeriv (fun w : ℂ ↦ ((Real.exp (-‖w‖ ^ 2) : ℝ) : ℂ)) z =
      -conj z * ((Real.exp (-‖z‖ ^ 2) : ℝ) : ℂ) := by
  have hderiv : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-‖z‖ ^ 2)) (‖z‖ ^ 2) := by
    simpa using (hasDerivAt_id (‖z‖ ^ 2)).neg.exp
  rw [planarWirtingerDeriv_ofReal_comp_norm_sq hderiv, ofReal_neg]
  ring

/-- Iterated antiholomorphic Wirtinger derivative of the planar Gaussian:
`∂_{\bar z}^n (e^{-‖z‖^2}) = (-1)^n z^n e^{-‖z‖^2}`. -/
theorem iterate_planarWirtingerDerivBar_planarGaussian (n : ℕ) (z : ℂ) :
    (planarWirtingerDerivBar^[n] (fun w : ℂ ↦ ((Real.exp (-‖w‖ ^ 2) : ℝ) : ℂ))) z =
      (-1 : ℂ) ^ n * z ^ n * ((Real.exp (-‖z‖ ^ 2) : ℝ) : ℂ) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    have hpow : Differentiable ℂ (fun w : ℂ ↦ w ^ n) := by fun_prop
    rw [Function.iterate_succ_apply',
      show planarWirtingerDerivBar^[n] (fun w : ℂ ↦ ((Real.exp (-‖w‖ ^ 2) : ℝ) : ℂ)) =
        fun w ↦ (-1 : ℂ) ^ n * (w ^ n * ((Real.exp (-‖w‖ ^ 2) : ℝ) : ℂ)) from
        funext fun w ↦ by rw [ih w]; ring,
      planarWirtingerDerivBar_const_mul,
      congrFun (planarWirtingerDerivBar_mul_of_differentiable hpow
        (contDiff_planarGaussian.differentiable (by simp))) z,
      planarWirtingerDerivBar_planarGaussian, pow_succ, pow_succ]
    ring

/-- Iterated holomorphic Wirtinger derivative of the planar Gaussian:
`∂_z^m (e^{-‖z‖^2}) = (-1)^m conj z ^ m e^{-‖z‖^2}`. -/
theorem iterate_planarWirtingerDeriv_planarGaussian (m : ℕ) (z : ℂ) :
    (planarWirtingerDeriv^[m] (fun w : ℂ ↦ ((Real.exp (-‖w‖ ^ 2) : ℝ) : ℂ))) z =
      (-1 : ℂ) ^ m * conj z ^ m * ((Real.exp (-‖z‖ ^ 2) : ℝ) : ℂ) := by
  have h := congrArg conj (iterate_planarWirtingerDerivBar_planarGaussian m z)
  rw [← iterate_planarWirtingerDeriv_conj_comp] at h
  have hfun : (fun w : ℂ ↦ conj ((Real.exp (-‖w‖ ^ 2) : ℝ) : ℂ)) =
      fun w : ℂ ↦ ((Real.exp (-‖w‖ ^ 2) : ℝ) : ℂ) := by
    ext w
    exact conj_ofReal _
  rw [hfun] at h
  simpa only [map_mul, map_pow, map_neg, map_one, conj_ofReal] using h

/-- Gaussian Wirtinger Rodrigues formula for Itô's two-dimensional complex Hermite polynomials:
`H_{m,n}(z) = (-1)^{m+n} e^{‖z‖^2} ∂_z^m ∂_{\bar z}^n (e^{-‖z‖^2})`. -/
theorem complexHermitePoly_eq_rodrigues (m n : ℕ) (z : ℂ) :
    complexHermitePoly m n z =
      (-1 : ℂ) ^ (m + n) * ((Real.exp (‖z‖ ^ 2) : ℝ) : ℂ) *
        (planarWirtingerDeriv^[m]
          (planarWirtingerDerivBar^[n]
            (fun w : ℂ ↦ ((Real.exp (-‖w‖ ^ 2) : ℝ) : ℂ)))) z := by
  have hbar : planarWirtingerDerivBar^[n] (fun w : ℂ ↦ ((Real.exp (-‖w‖ ^ 2) : ℝ) : ℂ)) =
      fun w ↦ (-1 : ℂ) ^ n * (w ^ n * ((Real.exp (-‖w‖ ^ 2) : ℝ) : ℂ)) :=
    funext fun w ↦ by rw [iterate_planarWirtingerDerivBar_planarGaussian]; ring
  have hpow : ContDiff ℝ ∞ (fun w : ℂ ↦ w ^ n) := by fun_prop
  rw [hbar, congrFun (iterate_planarWirtingerDeriv_const_mul m ((-1 : ℂ) ^ n) _) z,
    iterate_planarWirtingerDeriv_fun_mul m hpow contDiff_planarGaussian z]
  have htrunc : ∑ j ∈ range (m + 1),
      (m.choose j : ℂ) * (planarWirtingerDeriv^[j] (fun w : ℂ ↦ w ^ n)) z *
        (planarWirtingerDeriv^[m - j] (fun w : ℂ ↦ ((Real.exp (-‖w‖ ^ 2) : ℝ) : ℂ))) z =
      ∑ j ∈ range (min m n + 1),
      (m.choose j : ℂ) * (planarWirtingerDeriv^[j] (fun w : ℂ ↦ w ^ n)) z *
        (planarWirtingerDeriv^[m - j] (fun w : ℂ ↦ ((Real.exp (-‖w‖ ^ 2) : ℝ) : ℂ))) z := by
    symm
    refine sum_subset (range_mono (Nat.succ_le_succ (min_le_left m n))) fun j hj hnot ↦ ?_
    have hgt : n < j := by
      have := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have : ¬ j ≤ min m n := fun h ↦ hnot (mem_range.mpr (Nat.lt_succ_of_le h))
      omega
    rw [iterate_planarWirtingerDeriv_pow, Nat.descFactorial_eq_zero_iff_lt.mpr hgt]; simp
  rw [htrunc, complexHermitePoly_eq_sum_choose, mul_sum, mul_sum]
  have hexp_cancel : ((Real.exp (‖z‖ ^ 2) : ℝ) : ℂ) * ((Real.exp (-‖z‖ ^ 2) : ℝ) : ℂ) = 1 := by
    rw [← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := (Nat.lt_succ_iff.mp (mem_range.mp hj)).trans (min_le_left m n)
  have hsign : (-1 : ℂ) ^ (m + n) * (-1 : ℂ) ^ n * (-1 : ℂ) ^ (m - j) = (-1 : ℂ) ^ j := by
    rw [← pow_add, ← pow_add, show m + n + n + (m - j) = j + 2 * (m + n - j) by omega,
      pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  rw [iterate_planarWirtingerDeriv_pow, iterate_planarWirtingerDeriv_planarGaussian]
  linear_combination -((-1 : ℂ) ^ (m + n) * (-1 : ℂ) ^ n * (-1 : ℂ) ^ (m - j) *
      (m.choose j : ℂ) * (n.descFactorial j : ℂ) * conj z ^ (m - j) * z ^ (n - j)) * hexp_cancel -
    (m.choose j : ℂ) * (n.descFactorial j : ℂ) * conj z ^ (m - j) * z ^ (n - j) * hsign

/-- Commuted Gaussian Wirtinger Rodrigues formula:
`H_{m,n}(z) = (-1)^{m+n} e^{‖z‖^2} ∂_{\bar z}^n ∂_z^m (e^{-‖z‖^2})`. -/
theorem complexHermitePoly_eq_rodrigues_comm (m n : ℕ) (z : ℂ) :
    complexHermitePoly m n z =
      (-1 : ℂ) ^ (m + n) * ((Real.exp (‖z‖ ^ 2) : ℝ) : ℂ) *
        (planarWirtingerDerivBar^[n]
          (planarWirtingerDeriv^[m]
            (fun w : ℂ ↦ ((Real.exp (-‖w‖ ^ 2) : ℝ) : ℂ)))) z := by
  rw [complexHermitePoly_eq_rodrigues,
    iterate_planarWirtingerDeriv_iterate_planarWirtingerDerivBar_comm m n contDiff_planarGaussian]

/-- Holomorphic Wirtinger lowering relation `∂_z H_{m,n}(z) = n H_{m, n-1}(z)` for all `m, n ∈ ℕ`.
-/
theorem planarWirtingerDeriv_complexHermitePoly (m n : ℕ) (z : ℂ) :
    planarWirtingerDeriv (complexHermitePoly m n) z =
      (n : ℂ) * complexHermitePoly m (n - 1) z := by
  cases n with
  | zero =>
    rw [show complexHermitePoly m 0 = fun w : ℂ ↦ conj w ^ m from
      funext (complexHermitePoly_zero_right m), planarWirtingerDeriv_conj_pow]
    simp
  | succ n =>
    have hexp : complexHermitePoly m (n + 1) = fun w ↦
        ∑ j ∈ range (min m (n + 1) + 1),
          ((-1 : ℂ) ^ j * (m.choose j : ℂ) * ((n + 1).descFactorial j : ℂ) *
            conj w ^ (m - j)) * w ^ (n + 1 - j) :=
      funext fun _ ↦ by simp only [complexHermitePoly_eq_sum_choose, mul_assoc]
    rw [hexp, planarWirtingerDeriv_fun_sum _ (fun j _ ↦ by fun_prop)]
    have hterm : ∀ j ∈ range (min m (n + 1) + 1),
        planarWirtingerDeriv (fun w : ℂ ↦
          ((-1 : ℂ) ^ j * (m.choose j : ℂ) * ((n + 1).descFactorial j : ℂ) *
            conj w ^ (m - j)) * w ^ (n + 1 - j)) z =
        ((n + 1 : ℕ) : ℂ) * ((-1 : ℂ) ^ j * (m.choose j : ℂ) * (n.descFactorial j : ℂ) *
          conj z ^ (m - j) * z ^ (n - j)) := by
      intro j _
      have hanti0 : planarWirtingerDeriv (fun w : ℂ ↦
          (-1 : ℂ) ^ j * (m.choose j : ℂ) * ((n + 1).descFactorial j : ℂ) *
            conj w ^ (m - j)) = 0 :=
        funext fun _ ↦ by
          rw [planarWirtingerDeriv_const_mul, planarWirtingerDeriv_conj_pow, mul_zero,
            Pi.zero_apply]
      rw [congrFun (planarWirtingerDeriv_mul_of_eq_zero (by fun_prop) hanti0
        (by fun_prop : Differentiable ℝ (fun w : ℂ ↦ w ^ (n + 1 - j)))) z,
        planarWirtingerDeriv_pow, show n + 1 - j - 1 = n - j by omega]
      have hdesc : ((n + 1).descFactorial j : ℂ) * ((n + 1 - j : ℕ) : ℂ) =
          ((n + 1 : ℕ) : ℂ) * (n.descFactorial j : ℂ) := by
        exact_mod_cast (show (n + 1).descFactorial j * (n + 1 - j) = (n + 1) * n.descFactorial j by
          rw [mul_comm ((n + 1).descFactorial j), ← Nat.descFactorial_succ,
            Nat.succ_descFactorial_succ])
      linear_combination ((-1 : ℂ) ^ j * (m.choose j : ℂ) * conj z ^ (m - j) * z ^ (n - j)) * hdesc
    rw [sum_congr rfl hterm, ← mul_sum, Nat.add_sub_cancel, complexHermitePoly_eq_sum_choose]
    congr 1; symm
    refine sum_subset (range_mono (Nat.succ_le_succ (min_le_min_left m (Nat.le_succ n)))) ?_
    intro j hj hnot
    have hgt : n < j := by
      have := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have : ¬ j ≤ min m n := fun h ↦ hnot (mem_range.mpr (Nat.lt_succ_of_le h))
      omega
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hgt]; simp

/-- Antiholomorphic Wirtinger lowering relation `∂_{\bar z} H_{m,n}(z) = m H_{m-1, n}(z)` for all
`m, n ∈ ℕ`. -/
theorem planarWirtingerDerivBar_complexHermitePoly (m n : ℕ) (z : ℂ) :
    planarWirtingerDerivBar (complexHermitePoly m n) z =
      (m : ℂ) * complexHermitePoly (m - 1) n z := by
  have h := congrArg conj (planarWirtingerDeriv_complexHermitePoly n m z)
  rw [← planarWirtingerDerivBar_conj_comp,
    show (fun w ↦ conj (complexHermitePoly n m w)) = complexHermitePoly m n from
      funext (conj_complexHermitePoly n m)] at h
  simpa [conj_complexHermitePoly] using h

end GaussianRodrigues

end Complex
