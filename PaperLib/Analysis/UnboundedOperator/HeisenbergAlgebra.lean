/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LinearCanonicalTransform.OneDim
public import PaperLib.Analysis.LinearCanonicalTransform.SL2Factorization
public import PaperLib.Analysis.UnboundedOperator.Multiplication
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz.Basic
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz.Complex
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz.Seminorm

import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Parseval

/-!
# Canonical Heisenberg Algebra, LCT Symplectic Covariance, and Schrödinger Irreducibility

Canonical position and momentum operators on Schwartz space $\mathscr{S}(\mathbb{R}; \mathbb{C})$
and $L^2(\mathbb{R}; \mathbb{C})$, exact symplectic covariance under the one-dimensional linear
canonical transform (LCT) for every $A \in \mathrm{SL}(2, \mathbb{R})$, complex Hermite creation
and annihilation ladder relations, Schur's lemma (irreducibility of the Schrödinger
representation), and uniqueness up to a unimodular phase.

On $\mathscr{S}(\mathbb{R}; \mathbb{C})$, the canonical position operator $(q f)(x) = x f(x)$ and
momentum operator $(p f)(x) = -\mathrm{i} f'(x)$ are continuous linear endomorphisms satisfying the
canonical commutation relation $[q, p] = \mathrm{i}\,\mathrm{Id}$. Under the unitary angular Fourier
transform $\mathscr{F}_{\mathrm{ang}}$, one has
$\mathscr{F}_{\mathrm{ang}}^{-1} q \mathscr{F}_{\mathrm{ang}} = p$ and
$\mathscr{F}_{\mathrm{ang}}^{-1} p \mathscr{F}_{\mathrm{ang}} = -q$. Combining this with quadratic
chirp and $L^2$-dilation covariance yields exact symplectic covariance for every
$A \in \mathrm{SL}(2, \mathbb{R})$:
$$\mathscr{L}_A^{-1} q \mathscr{L}_A = A_{00} q + A_{01} p, \qquad
  \mathscr{L}_A^{-1} p \mathscr{L}_A = A_{10} q + A_{11} p.$$

On $L^2(\mathbb{R}; \mathbb{C})$, the maximal position operator $Q = M_x$ and momentum operator
$P = \mathscr{F}_{\mathrm{ang}}^{-1} Q \mathscr{F}_{\mathrm{ang}}$ are densely defined, closed,
and self-adjoint, contain the Schwartz space in their domains, and inherit both the canonical
commutation relation and $\mathrm{SL}(2, \mathbb{R})$ Heisenberg covariance. Using the Hermite
Hilbert basis $\{\psi_n\}_{n \ge 0}$ and the ladder relations $(Q + \mathrm{i} P)\psi_n =
\sqrt{2n}\,\psi_{n-1}$ and $(Q - \mathrm{i} P)\psi_n = \sqrt{2(n+1)}\,\psi_{n+1}$, any bounded
operator commuting with $Q$ and $P$ on all $\psi_n$ is a scalar multiple of the identity, and any
two unitaries inducing the same Heisenberg action (on the Schwartz core when one maps onto
$\mathscr{S}(\mathbb{R}; \mathbb{C})$, or via equality of unitary-conjugated self-adjoint
operators) differ by a global phase $\mathrm{e}^{\mathrm{i}\varphi}$.

## Main declarations

* `MeasureTheory.positionSchwartzCLM`, `MeasureTheory.momentumSchwartzCLM`,
  `MeasureTheory.positionSchwartzCLM_comm_momentumSchwartzCLM`: canonical position and momentum
  operators on `𝓢(ℝ, ℂ)` and their canonical commutation relation `[q, p] = i • id`.
* `MeasureTheory.angularFourierCLE_symm_positionSchwartzCLM_angularFourierCLE`,
  `MeasureTheory.angularFourierCLE_symm_momentumSchwartzCLM_angularFourierCLE`,
  `MeasureTheory.chirpMulCLE_symm_positionSchwartzCLM`,
  `MeasureTheory.chirpMulCLE_symm_momentumSchwartzCLM`,
  `MeasureTheory.scaleCLE_symm_positionSchwartzCLM`,
  `MeasureTheory.scaleCLE_symm_momentumSchwartzCLM`,
  `MeasureTheory.lct1DSchwartzEquiv_symm_positionSchwartzCLM`,
  `MeasureTheory.lct1DSchwartzEquiv_symm_momentumSchwartzCLM`: Fourier, chirp, dilation, and
  general `SL(2, ℝ)` symplectic covariance on `𝓢(ℝ, ℂ)`.
* `MeasureTheory.positionSchwartzCLM_complexHermiteSchwartzMap`,
  `MeasureTheory.momentumSchwartzCLM_complexHermiteSchwartzMap`,
  `MeasureTheory.position_add_I_smul_momentum_complexHermiteSchwartzMap`,
  `MeasureTheory.position_add_I_smul_momentum_complexHermiteSchwartzMap_zero`,
  `MeasureTheory.position_sub_I_smul_momentum_complexHermiteSchwartzMap`: position, momentum, and
  annihilation/creation ladder relations on `TauCeti.complexHermiteSchwartzMap`.
* `MeasureTheory.positionOp`, `MeasureTheory.isSelfAdjoint_positionOp`,
  `MeasureTheory.momentumOp`, `MeasureTheory.isSelfAdjoint_momentumOp`,
  `MeasureTheory.positionOp_toLp`, `MeasureTheory.momentumOp_toLp`,
  `MeasureTheory.positionOp_momentumOp_comm_toLp`: maximal self-adjoint canonical operators on
  `Lp ℂ 2 (volume : Measure ℝ)` and their Schwartz-core bridges.
* `MeasureTheory.lct1DLIE_toLp_mem_positionOp_domain`,
  `MeasureTheory.lct1DLIE_toLp_mem_momentumOp_domain`,
  `MeasureTheory.lct1DLIE_symm_positionOp_lct1DLIE_toLp`,
  `MeasureTheory.lct1DLIE_symm_momentumOp_lct1DLIE_toLp`: `L²` LCT Heisenberg covariance.
* `MeasureTheory.exists_eq_smul_id_of_comm_positionOp_momentumOp`,
  `MeasureTheory.exists_eq_exp_I_mul_of_heisenberg_eq`,
  `MeasureTheory.exists_eq_exp_I_mul_of_unitaryConj_eq`,
  `MeasureTheory.exists_eq_exp_I_mul_lct1DLIE_of_heisenberg_eq`: Schur's lemma for the
  Schrödinger representation and uniqueness up to a unimodular phase.
* `MeasureTheory.lct1DLIE_fourierMatrix_eq_exp_smul_angularFourierLIE`,
  `MeasureTheory.lct1DLIE_neg_one_symm_positionOp_ne`,
  `MeasureTheory.not_exists_exp_I_mul_id_lct1DLIE_neg_one`: concrete positive and negative
  witnesses comparing `lct1DLIE fourierMatrix` with `angularFourierLIE` and `lct1DLIE (-1)` with
  `1`.

## References

* G. B. Folland, *Harmonic Analysis in Phase Space*, Annals of Mathematics Studies 122,
  Princeton University Press (1989), Chapters 1 and 4.
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Academic Press (1980), Section VIII.5.
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Springer (2012), Section 1.5.
* Bogdan Mielnik, Jesús Fuentes, *Conceptual Problems in Quantum Squeezing*, arXiv:2406.06529
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory SchwartzMap
open scoped ComplexConjugate ENNReal FourierTransform InnerProductSpace LinearPMap MatrixGroups
open scoped Real Topology

namespace MeasureTheory

/-! ### 1. Canonical Position and Momentum Operators on `𝓢(ℝ, ℂ)` -/

section SchwartzHeisenberg

private theorem hasTemperateGrowth_ofReal :
    Function.HasTemperateGrowth (fun x : ℝ ↦ (x : ℂ)) :=
  Complex.ofRealCLM.hasTemperateGrowth

private lemma sl2_det_eq_one (A : SL(2, ℝ)) : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
  rw [← Matrix.det_fin_two, Matrix.SpecialLinearGroup.det_coe]

private lemma sl2_diag_mul_eq_one {A : SL(2, ℝ)} (hb : A 0 1 = 0) : A 0 0 * A 1 1 = 1 := by
  simpa [hb] using sl2_det_eq_one A

/-- Canonical position multiplication operator `(q f)(x) = x f(x)` on `𝓢(ℝ, ℂ)`. -/
def positionSchwartzCLM : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ))

theorem positionSchwartzCLM_def :
    positionSchwartzCLM = SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ)) := by
  rfl

@[simp, grind =]
theorem positionSchwartzCLM_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    positionSchwartzCLM f x = (x : ℂ) * f x := by
  rw [positionSchwartzCLM_def, SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_ofReal,
    smul_eq_mul]

/-- Canonical momentum differential operator `(p f)(x) = -i f'(x)` on `𝓢(ℝ, ℂ)`. -/
def momentumSchwartzCLM : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  (-Complex.I) • SchwartzMap.derivCLM ℂ ℂ

theorem momentumSchwartzCLM_def :
    momentumSchwartzCLM = (-Complex.I) • SchwartzMap.derivCLM ℂ ℂ := by
  rfl

@[simp, grind =]
theorem momentumSchwartzCLM_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    momentumSchwartzCLM f x = -Complex.I * deriv f x := by
  rw [momentumSchwartzCLM_def, smul_apply, smul_apply, SchwartzMap.derivCLM_apply, smul_eq_mul]

private lemma deriv_positionSchwartzCLM (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    deriv (positionSchwartzCLM f) x = f x + (x : ℂ) * deriv f x := by
  have hfun : (⇑(positionSchwartzCLM f) : ℝ → ℂ) = fun y : ℝ ↦ (y : ℂ) * f y := by
    funext y
    exact positionSchwartzCLM_apply f y
  have hderiv : HasDerivAt (fun y : ℝ ↦ (y : ℂ) * f y)
      ((1 : ℂ) * f x + (x : ℂ) * deriv f x) x :=
    Complex.ofRealCLM.hasDerivAt.mul (f.hasDerivAt x)
  rw [hfun, hderiv.deriv, one_mul]

/-- Canonical commutation relation `[q, p] = i • id` on `𝓢(ℝ, ℂ)`. -/
theorem positionSchwartzCLM_comm_momentumSchwartzCLM :
    positionSchwartzCLM ∘L momentumSchwartzCLM - momentumSchwartzCLM ∘L positionSchwartzCLM =
      Complex.I • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := by
  ext f x
  simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, positionSchwartzCLM_apply,
    momentumSchwartzCLM_apply, deriv_positionSchwartzCLM]
  ring

private lemma derivCLM_eq_lineDerivOp_one (f : 𝓢(ℝ, ℂ)) :
    SchwartzMap.derivCLM ℂ ℂ f = LineDeriv.lineDerivOp (1 : ℝ) f := by
  ext x
  rw [SchwartzMap.derivCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    ← fderiv_apply_one_eq_deriv]

private lemma smulLeftCLM_inner_one_eq_position (f : 𝓢(ℝ, ℂ)) :
    SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ inner ℝ y (1 : ℝ)) f = positionSchwartzCLM f := by
  ext x
  have htg : (fun y : ℝ ↦ inner ℝ y (1 : ℝ)).HasTemperateGrowth := by
    simpa [RCLike.inner_apply, conj_trivial, mul_one] using Function.HasTemperateGrowth.id'
  rw [SchwartzMap.smulLeftCLM_apply_apply htg, positionSchwartzCLM_apply, RCLike.inner_apply,
    conj_trivial, one_mul, Complex.real_smul]

private lemma angularFourierCLE_eq_fourier (f : 𝓢(ℝ, ℂ)) (ω : ℝ) :
    angularFourierCLE f ω =
      ((Real.sqrt (2 * π) : ℝ) : ℂ)⁻¹ * (𝓕 f) ((2 * π)⁻¹ * ω) := by
  have h : angularFourierCLE f ω = angularFourierCLM f ω :=
    DFunLike.congr_fun (DFunLike.congr_fun angularFourierCLE_toContinuousLinearMap f) ω
  rw [h, angularFourierCLM_apply_eq_fourier, Module.finrank_self, pow_one, smul_eq_mul]

/-- Fourier intertwining of position:
`𝓕_ang⁻¹ ∘ q ∘ 𝓕_ang = p` on `𝓢(ℝ, ℂ)`. -/
theorem angularFourierCLE_symm_positionSchwartzCLM_angularFourierCLE (f : 𝓢(ℝ, ℂ)) :
    angularFourierCLE.symm (positionSchwartzCLM (angularFourierCLE f)) =
      momentumSchwartzCLM f := by
  rw [ContinuousLinearEquiv.symm_apply_eq]
  ext ω
  rw [momentumSchwartzCLM_def, smul_apply, map_smul, smul_apply, smul_eq_mul,
    angularFourierCLE_eq_fourier, derivCLM_eq_lineDerivOp_one,
    SchwartzMap.fourier_lineDerivOp_eq f (1 : ℝ), smul_apply, smul_eq_mul]
  have htg : (fun y : ℝ ↦ inner ℝ y (1 : ℝ)).HasTemperateGrowth := by
    simpa [RCLike.inner_apply, conj_trivial, mul_one] using Function.HasTemperateGrowth.id'
  rw [SchwartzMap.smulLeftCLM_apply_apply htg, RCLike.inner_apply, conj_trivial, one_mul,
    Complex.real_smul, positionSchwartzCLM_apply, angularFourierCLE_eq_fourier]
  push_cast
  have hpi : (2 * (π : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  calc
    (ω : ℂ) * (((Real.sqrt (2 * π) : ℝ) : ℂ)⁻¹ * (𝓕 f) ((2 * π)⁻¹ * ω))
      = (-Complex.I * Complex.I) * ((2 * (π : ℂ)) * (2 * (π : ℂ))⁻¹) *
          ((ω : ℂ) * (((Real.sqrt (2 * π) : ℝ) : ℂ)⁻¹ * (𝓕 f) ((2 * π)⁻¹ * ω))) := by
          rw [neg_mul, Complex.I_mul_I, neg_neg, one_mul, mul_inv_cancel₀ hpi, one_mul]
    _ = -Complex.I * (((Real.sqrt (2 * π) : ℝ) : ℂ)⁻¹ *
          ((2 * (π : ℂ) * Complex.I) *
            (((2 : ℂ) * (π : ℂ))⁻¹ * (ω : ℂ) * (𝓕 f) ((2 * π)⁻¹ * ω)))) := by ring

/-- Fourier intertwining of momentum:
`𝓕_ang⁻¹ ∘ p ∘ 𝓕_ang = -q` on `𝓢(ℝ, ℂ)`. -/
theorem angularFourierCLE_symm_momentumSchwartzCLM_angularFourierCLE (f : 𝓢(ℝ, ℂ)) :
    angularFourierCLE.symm (momentumSchwartzCLM (angularFourierCLE f)) =
      -positionSchwartzCLM f := by
  rw [ContinuousLinearEquiv.symm_apply_eq, map_neg]
  ext ω
  let F : 𝓢(ℝ, ℂ) := 𝓕 f
  have hfun : (⇑(angularFourierCLE f) : ℝ → ℂ) =
      fun y : ℝ ↦ ((Real.sqrt (2 * π) : ℝ) : ℂ)⁻¹ * F ((2 * π)⁻¹ * y) := by
    funext y
    exact angularFourierCLE_eq_fourier f y
  have h1 : HasDerivAt (fun y : ℝ ↦ F ((2 * π)⁻¹ * y))
      (((2 * π)⁻¹ : ℂ) * deriv F ((2 * π)⁻¹ * ω)) ω := by
    simpa only [Function.comp_def, id_eq, mul_one, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_mul, Complex.ofReal_ofNat] using
      (F.hasDerivAt ((2 * π)⁻¹ * ω)).scomp ω ((hasDerivAt_id ω).const_mul (2 * π)⁻¹)
  have hderiv : HasDerivAt
      (fun y : ℝ ↦ ((Real.sqrt (2 * π) : ℝ) : ℂ)⁻¹ * F ((2 * π)⁻¹ * y))
      (((Real.sqrt (2 * π) : ℝ) : ℂ)⁻¹ *
        (((2 * π)⁻¹ : ℂ) * deriv F ((2 * π)⁻¹ * ω))) ω :=
    h1.const_mul (((Real.sqrt (2 * π) : ℝ) : ℂ)⁻¹)
  have hderivF : deriv F ((2 * π)⁻¹ * ω) =
      (LineDeriv.lineDerivOp (1 : ℝ) (𝓕 f)) ((2 * π)⁻¹ * ω) := by
    dsimp only [F]
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]
  have hfour :
      (𝓕 (-(2 * π * Complex.I) • positionSchwartzCLM f) : 𝓢(ℝ, ℂ)) =
        -(2 * π * Complex.I) • (𝓕 (positionSchwartzCLM f) : 𝓢(ℝ, ℂ)) :=
    (SchwartzMap.fourierTransformCLM ℂ).map_smul _ _
  rw [momentumSchwartzCLM_apply, neg_apply, angularFourierCLE_eq_fourier, hfun, hderiv.deriv,
    hderivF, SchwartzMap.lineDerivOp_fourier_eq f (1 : ℝ), smulLeftCLM_inner_one_eq_position,
    hfour, smul_apply, smul_eq_mul]
  have hpi : (2 * (π : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  calc
    -Complex.I * (((Real.sqrt (2 * π) : ℝ) : ℂ)⁻¹ *
        (((2 * π : ℂ)⁻¹) *
          (-(2 * (π : ℂ) * Complex.I) * (𝓕 (positionSchwartzCLM f)) ((2 * π)⁻¹ * ω))))
      = (Complex.I * Complex.I) * ((2 * (π : ℂ)) * (2 * (π : ℂ))⁻¹) *
          (((Real.sqrt (2 * π) : ℝ) : ℂ)⁻¹ *
            (𝓕 (positionSchwartzCLM f)) ((2 * π)⁻¹ * ω)) := by
          ring
    _ = -(((Real.sqrt (2 * π) : ℝ) : ℂ)⁻¹ *
          (𝓕 (positionSchwartzCLM f)) ((2 * π)⁻¹ * ω)) := by
          rw [Complex.I_mul_I, mul_inv_cancel₀ hpi, mul_one, neg_one_mul]

/-- Quadratic chirp conjugation preserves position on `𝓢(ℝ, ℂ)`. -/
theorem chirpMulCLE_symm_positionSchwartzCLM (r : ℝ) (f : 𝓢(ℝ, ℂ)) :
    (chirpMulCLE r).symm (positionSchwartzCLM (chirpMulCLE r f)) = positionSchwartzCLM f := by
  ext x
  simp only [chirpMulCLE_symm, chirpMulCLE_apply, positionSchwartzCLM_apply]
  have hexp : Complex.exp (((-r * x ^ 2 / 2 : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((r * x ^ 2 / 2 : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
      show -r * x ^ 2 / 2 + r * x ^ 2 / 2 = 0 by ring, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero]
  linear_combination ((x : ℂ) * f x) * hexp

/-- Quadratic chirp conjugation shears momentum by `r • q` on `𝓢(ℝ, ℂ)`. -/
theorem chirpMulCLE_symm_momentumSchwartzCLM (r : ℝ) (f : 𝓢(ℝ, ℂ)) :
    (chirpMulCLE r).symm (momentumSchwartzCLM (chirpMulCLE r f)) =
      momentumSchwartzCLM f + (r : ℂ) • positionSchwartzCLM f := by
  ext x
  have hfun : (⇑(chirpMulCLE r f) : ℝ → ℂ) =
      fun y : ℝ ↦ Complex.exp (((r * y ^ 2 / 2 : ℝ) : ℂ) * Complex.I) * f y := by
    funext y
    exact chirpMulCLE_apply r f y
  have harg : HasDerivAt (fun y : ℝ ↦ ((r * y ^ 2 / 2 : ℝ) : ℂ) * Complex.I)
      (((r * x : ℝ) : ℂ) * Complex.I) x := by
    have hreal : HasDerivAt (fun y : ℝ ↦ r * y ^ 2 / 2) (r * x) x := by
      simpa [show r * (2 * x) / 2 = r * x by ring] using
        (((hasDerivAt_pow 2 x).const_mul r).div_const 2)
    exact hreal.ofReal_comp.mul_const Complex.I
  have hderiv : HasDerivAt (fun y : ℝ ↦
      Complex.exp (((r * y ^ 2 / 2 : ℝ) : ℂ) * Complex.I) * f y)
      (Complex.exp (((r * x ^ 2 / 2 : ℝ) : ℂ) * Complex.I) * (((r * x : ℝ) : ℂ) * Complex.I) * f x +
        Complex.exp (((r * x ^ 2 / 2 : ℝ) : ℂ) * Complex.I) * deriv f x) x :=
    harg.cexp.mul (f.hasDerivAt x)
  rw [chirpMulCLE_symm, chirpMulCLE_apply, momentumSchwartzCLM_apply, hfun, hderiv.deriv,
    add_apply, smul_apply, smul_eq_mul, momentumSchwartzCLM_apply, positionSchwartzCLM_apply]
  have hexp : Complex.exp (((-r * x ^ 2 / 2 : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((r * x ^ 2 / 2 : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
      show -r * x ^ 2 / 2 + r * x ^ 2 / 2 = 0 by ring, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero]
  have hII : -Complex.I * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
  calc
    Complex.exp (((-r * x ^ 2 / 2 : ℝ) : ℂ) * Complex.I) *
        (-Complex.I * (Complex.exp (((r * x ^ 2 / 2 : ℝ) : ℂ) * Complex.I) *
            (((r * x : ℝ) : ℂ) * Complex.I) * f x +
          Complex.exp (((r * x ^ 2 / 2 : ℝ) : ℂ) * Complex.I) * deriv f x))
      = (Complex.exp (((-r * x ^ 2 / 2 : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((r * x ^ 2 / 2 : ℝ) : ℂ) * Complex.I)) *
          ((-Complex.I * Complex.I) * ((r : ℂ) * ((x : ℂ) * f x)) +
            (-Complex.I * deriv f x)) := by push_cast; ring
    _ = -Complex.I * deriv f x + (r : ℂ) * ((x : ℂ) * f x) := by
          rw [hexp, hII, one_mul, one_mul, add_comm]

private lemma inv_half_rpow_mul_self (b : ℝ) (hb : b ≠ 0) :
    ((|b⁻¹| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((|b| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = 1 := by
  have hpos : 0 < |b| := abs_pos.mpr hb
  exact_mod_cast (show |b⁻¹| ^ (-(1 / 2 : ℝ)) * |b| ^ (-(1 / 2 : ℝ)) = 1 by
    rw [abs_inv, Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le, neg_neg,
      ← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero])

/-- `L²`-dilation conjugation scales position by `b` on `𝓢(ℝ, ℂ)`. -/
theorem scaleCLE_symm_positionSchwartzCLM (b : ℝ) (hb : b ≠ 0) (f : 𝓢(ℝ, ℂ)) :
    (scaleCLE b hb).symm (positionSchwartzCLM (scaleCLE b hb f)) =
      (b : ℂ) • positionSchwartzCLM f := by
  ext x
  rw [scaleCLE_symm, scaleCLE_apply, positionSchwartzCLM_apply, scaleCLE_apply,
    smul_apply, positionSchwartzCLM_apply, smul_eq_mul, div_inv_eq_mul,
    mul_div_cancel_right₀ x hb]
  push_cast
  calc
    ((|b⁻¹| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (((x : ℂ) * (b : ℂ)) * (((|b| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * f x))
      = (((|b⁻¹| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((|b| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
          ((b : ℂ) * ((x : ℂ) * f x)) := by ring
    _ = (b : ℂ) * ((x : ℂ) * f x) := by rw [inv_half_rpow_mul_self b hb, one_mul]

/-- `L²`-dilation conjugation scales momentum by `b⁻¹` on `𝓢(ℝ, ℂ)`. -/
theorem scaleCLE_symm_momentumSchwartzCLM (b : ℝ) (hb : b ≠ 0) (f : 𝓢(ℝ, ℂ)) :
    (scaleCLE b hb).symm (momentumSchwartzCLM (scaleCLE b hb f)) =
      (b⁻¹ : ℂ) • momentumSchwartzCLM f := by
  ext x
  have hfun : (⇑(scaleCLE b hb f) : ℝ → ℂ) =
      fun v : ℝ ↦ ((|b| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * f (v / b) := by
    funext v
    exact scaleCLE_apply b hb f v
  have h1 : HasDerivAt (fun v : ℝ ↦ f (v / b))
      ((b⁻¹ : ℂ) * deriv f ((x / b⁻¹) / b)) (x / b⁻¹) := by
    simpa only [Function.comp_def, id_eq, one_div, Complex.real_smul, Complex.ofReal_inv] using
      (f.hasDerivAt ((x / b⁻¹) / b)).scomp (x / b⁻¹)
        ((hasDerivAt_id (x / b⁻¹)).div_const b)
  have hderiv : HasDerivAt (fun v : ℝ ↦ ((|b| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * f (v / b))
      (((|b| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((b⁻¹ : ℂ) * deriv f ((x / b⁻¹) / b))) (x / b⁻¹) :=
    h1.const_mul (((|b| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))
  rw [scaleCLE_symm, scaleCLE_apply, momentumSchwartzCLM_apply, hfun, hderiv.deriv,
    div_inv_eq_mul, mul_div_cancel_right₀ x hb, smul_apply, momentumSchwartzCLM_apply,
    smul_eq_mul]
  calc
    ((|b⁻¹| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (-Complex.I * (((|b| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((b : ℂ)⁻¹ * deriv f x)))
      = (((|b⁻¹| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((|b| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
          ((b : ℂ)⁻¹ * (-Complex.I * deriv f x)) := by ring
    _ = (b : ℂ)⁻¹ * (-Complex.I * deriv f x) := by
          rw [inv_half_rpow_mul_self b hb, one_mul]

private def lctCoreCLE {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) :
    𝓢(ℝ, ℂ) ≃L[ℂ] 𝓢(ℝ, ℂ) :=
  (((chirpMulCLE (A 0 0 / A 0 1)).trans angularFourierCLE).trans
    (scaleCLE (A 0 1) hb)).trans (chirpMulCLE (A 1 1 / A 0 1))

private lemma lct1DSchwartzEquiv_eq_smul_core {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0)
    (f : 𝓢(ℝ, ℂ)) :
    lct1DSchwartzEquiv A f = lctPhaseFactor (A 0 1) • lctCoreCLE hb f := by
  rw [lct1DSchwartzEquiv_apply, lct1DSchwartz_eq_comp_of_ne_zero hb]
  rfl

private lemma lct1DSchwartzEquiv_symm_eq_smul_core_symm {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0)
    (f : 𝓢(ℝ, ℂ)) :
    (lct1DSchwartzEquiv A).symm f = (lctPhaseFactor (A 0 1))⁻¹ • (lctCoreCLE hb).symm f := by
  rw [ContinuousLinearEquiv.symm_apply_eq, lct1DSchwartzEquiv_eq_smul_core hb, map_smul,
    ContinuousLinearEquiv.apply_symm_apply, smul_smul,
    mul_inv_cancel₀ (lctPhaseFactor_ne_zero hb), one_smul]

private lemma lctCoreCLE_symm_apply {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (f : 𝓢(ℝ, ℂ)) :
    (lctCoreCLE hb).symm f =
      (chirpMulCLE (A 0 0 / A 0 1)).symm
        (angularFourierCLE.symm
          ((scaleCLE (A 0 1) hb).symm ((chirpMulCLE (A 1 1 / A 0 1)).symm f))) :=
  rfl

private lemma lctCoreCLE_apply {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (f : 𝓢(ℝ, ℂ)) :
    lctCoreCLE hb f =
      chirpMulCLE (A 1 1 / A 0 1)
        (scaleCLE (A 0 1) hb (angularFourierCLE (chirpMulCLE (A 0 0 / A 0 1) f))) :=
  rfl

/-- **LCT Symplectic Covariance of Position on `𝓢(ℝ, ℂ)`**:
`(lct1DSchwartzEquiv A).symm ∘ q ∘ lct1DSchwartzEquiv A = (A 0 0) • q + (A 0 1) • p`. -/
theorem lct1DSchwartzEquiv_symm_positionSchwartzCLM (A : SL(2, ℝ)) (f : 𝓢(ℝ, ℂ)) :
    (lct1DSchwartzEquiv A).symm (positionSchwartzCLM (lct1DSchwartzEquiv A f)) =
      (A 0 0 : ℂ) • positionSchwartzCLM f + (A 0 1 : ℂ) • momentumSchwartzCLM f := by
  by_cases hb : A 0 1 = 0
  · rw [ContinuousLinearEquiv.symm_apply_eq]
    ext u
    have hdet := sl2_diag_mul_eq_one hb
    rw [lct1DSchwartzEquiv_apply, lct1DSchwartzEquiv_apply, positionSchwartzCLM_apply,
      lct1DSchwartz_apply_of_eq_zero hb, lct1DSchwartz_apply_of_eq_zero hb,
      add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, positionSchwartzCLM_apply,
      hb, Complex.ofReal_zero, zero_mul, add_zero]
    have ha : (A 0 0 : ℂ) * ((A 1 1 * u : ℝ) : ℂ) = (u : ℂ) := by
      exact_mod_cast (show A 0 0 * (A 1 1 * u) = u by rw [← mul_assoc, hdet, one_mul])
    linear_combination
      ((((A 1 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
        Complex.exp (((A 1 0 * A 1 1 * u ^ 2 / 2 : ℝ) : ℂ) * Complex.I) *
        f (A 1 1 * u)) * ha.symm
  · rw [lct1DSchwartzEquiv_eq_smul_core hb, map_smul,
      lct1DSchwartzEquiv_symm_eq_smul_core_symm hb, map_smul, smul_smul,
      inv_mul_cancel₀ (lctPhaseFactor_ne_zero hb), one_smul, lctCoreCLE_apply hb,
      lctCoreCLE_symm_apply hb, chirpMulCLE_symm_positionSchwartzCLM,
      scaleCLE_symm_positionSchwartzCLM, map_smul,
      angularFourierCLE_symm_positionSchwartzCLM_angularFourierCLE, map_smul,
      chirpMulCLE_symm_momentumSchwartzCLM, smul_add, smul_smul, ← Complex.ofReal_mul,
      mul_div_cancel₀ _ hb, add_comm]

/-- **LCT Symplectic Covariance of Momentum on `𝓢(ℝ, ℂ)`**:
`(lct1DSchwartzEquiv A).symm ∘ p ∘ lct1DSchwartzEquiv A = (A 1 0) • q + (A 1 1) • p`. -/
theorem lct1DSchwartzEquiv_symm_momentumSchwartzCLM (A : SL(2, ℝ)) (f : 𝓢(ℝ, ℂ)) :
    (lct1DSchwartzEquiv A).symm (momentumSchwartzCLM (lct1DSchwartzEquiv A f)) =
      (A 1 0 : ℂ) • positionSchwartzCLM f + (A 1 1 : ℂ) • momentumSchwartzCLM f := by
  by_cases hb : A 0 1 = 0
  · rw [ContinuousLinearEquiv.symm_apply_eq]
    ext u
    rw [lct1DSchwartzEquiv_apply, lct1DSchwartzEquiv_apply, momentumSchwartzCLM_apply,
      lct1DSchwartz_apply_of_eq_zero hb]
    set C : ℂ := ((A 1 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ)
    set c : ℝ := A 1 0
    set d : ℝ := A 1 1
    have hfun : (⇑(lct1DSchwartz A f) : ℝ → ℂ) =
        fun v : ℝ ↦ C * Complex.exp (((c * d * v ^ 2 / 2 : ℝ) : ℂ) * Complex.I) * f (d * v) := by
      funext v
      exact lct1DSchwartz_apply_of_eq_zero hb f v
    have harg : HasDerivAt (fun v : ℝ ↦ ((c * d * v ^ 2 / 2 : ℝ) : ℂ) * Complex.I)
        (((c * d * u : ℝ) : ℂ) * Complex.I) u := by
      have hreal : HasDerivAt (fun v : ℝ ↦ c * d * v ^ 2 / 2) (c * d * u) u := by
        simpa [show c * d * (2 * u) / 2 = c * d * u by ring] using
          (((hasDerivAt_pow 2 u).const_mul (c * d)).div_const 2)
      exact hreal.ofReal_comp.mul_const Complex.I
    have hmul : HasDerivAt
        (fun v : ℝ ↦ C * Complex.exp (((c * d * v ^ 2 / 2 : ℝ) : ℂ) * Complex.I))
        (C * (Complex.exp (((c * d * u ^ 2 / 2 : ℝ) : ℂ) * Complex.I) *
          (((c * d * u : ℝ) : ℂ) * Complex.I))) u :=
      harg.cexp.const_mul C
    have hfcomp : HasDerivAt (fun v : ℝ ↦ f (d * v))
        ((d : ℂ) * deriv f (d * u)) u := by
      simpa only [Function.comp_def, id_eq, mul_one, Complex.real_smul] using
        (f.hasDerivAt (d * u)).scomp u ((hasDerivAt_id u).const_mul d)
    have hderiv : HasDerivAt (fun v : ℝ ↦
        C * Complex.exp (((c * d * v ^ 2 / 2 : ℝ) : ℂ) * Complex.I) * f (d * v))
        (C * (Complex.exp (((c * d * u ^ 2 / 2 : ℝ) : ℂ) * Complex.I) *
            (((c * d * u : ℝ) : ℂ) * Complex.I)) * f (d * u) +
          C * Complex.exp (((c * d * u ^ 2 / 2 : ℝ) : ℂ) * Complex.I) *
            ((d : ℂ) * deriv f (d * u))) u :=
      hmul.mul hfcomp
    rw [hfun, hderiv.deriv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      positionSchwartzCLM_apply, momentumSchwartzCLM_apply]
    have hII : -Complex.I * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
    have hdu : ((d * u : ℝ) : ℂ) = (d : ℂ) * (u : ℂ) := Complex.ofReal_mul d u
    have hcdu : ((c * d * u : ℝ) : ℂ) = (c : ℂ) * (d : ℂ) * (u : ℂ) := by push_cast; ring
    rw [hdu, hcdu]
    calc
      -Complex.I * (C * (Complex.exp (((c * d * u ^ 2 / 2 : ℝ) : ℂ) * Complex.I) *
            ((c : ℂ) * (d : ℂ) * (u : ℂ) * Complex.I)) * f (d * u) +
          C * Complex.exp (((c * d * u ^ 2 / 2 : ℝ) : ℂ) * Complex.I) *
            ((d : ℂ) * deriv f (d * u)))
        = C * Complex.exp (((c * d * u ^ 2 / 2 : ℝ) : ℂ) * Complex.I) *
            ((-Complex.I * Complex.I) * ((c : ℂ) * ((d : ℂ) * (u : ℂ) * f (d * u))) +
              (d : ℂ) * (-Complex.I * deriv f (d * u))) := by ring
      _ = C * Complex.exp (((c * d * u ^ 2 / 2 : ℝ) : ℂ) * Complex.I) *
            ((c : ℂ) * ((d : ℂ) * (u : ℂ) * f (d * u)) +
              (d : ℂ) * (-Complex.I * deriv f (d * u))) := by rw [hII, one_mul]
  · rw [lct1DSchwartzEquiv_eq_smul_core hb, map_smul,
      lct1DSchwartzEquiv_symm_eq_smul_core_symm hb, map_smul, smul_smul,
      inv_mul_cancel₀ (lctPhaseFactor_ne_zero hb), one_smul, lctCoreCLE_apply hb,
      lctCoreCLE_symm_apply hb, chirpMulCLE_symm_momentumSchwartzCLM, map_add, map_smul,
      scaleCLE_symm_momentumSchwartzCLM, scaleCLE_symm_positionSchwartzCLM, smul_smul,
      ← Complex.ofReal_mul, div_mul_cancel₀ _ hb, map_add, map_smul, map_smul,
      angularFourierCLE_symm_momentumSchwartzCLM_angularFourierCLE,
      angularFourierCLE_symm_positionSchwartzCLM_angularFourierCLE, map_add, map_smul,
      map_smul, map_neg, chirpMulCLE_symm_positionSchwartzCLM,
      chirpMulCLE_symm_momentumSchwartzCLM, smul_neg, smul_add, smul_smul]
    have hcoeff :
        (A 1 1 : ℂ) * ((A 0 0 : ℂ) / (A 0 1 : ℂ)) - (A 0 1 : ℂ)⁻¹ = (A 1 0 : ℂ) := by
      have hdet := sl2_det_eq_one A
      exact_mod_cast (show A 1 1 * (A 0 0 / A 0 1) - (A 0 1)⁻¹ = A 1 0 by
        field_simp [hb]
        linarith)
    rw [Complex.ofReal_div, ← hcoeff]
    module

end SchwartzHeisenberg

/-! ### 2. Complex Hermite Schwartz Functions and Ladder Operators -/

section HermiteLadder

private lemma deriv_complexHermiteSchwartzMap (n : ℕ) (x : ℝ) :
    deriv (TauCeti.complexHermiteSchwartzMap n) x =
      ((deriv (TauCeti.hermiteFunction n) x : ℝ) : ℂ) := by
  rw [TauCeti.coe_complexHermiteSchwartzMap,
    (TauCeti.hasDerivAt_hermiteFunction n x).ofReal_comp.deriv,
    TauCeti.deriv_hermiteFunction]

/-- Position action on the `n`-th complex Hermite Schwartz function. -/
theorem positionSchwartzCLM_complexHermiteSchwartzMap (n : ℕ) :
    positionSchwartzCLM (TauCeti.complexHermiteSchwartzMap n) =
      ((Real.sqrt (((n : ℝ) + 1) / 2) : ℝ) : ℂ) • TauCeti.complexHermiteSchwartzMap (n + 1) +
        ((Real.sqrt ((n : ℝ) / 2) : ℝ) : ℂ) • TauCeti.complexHermiteSchwartzMap (n - 1) := by
  ext x
  simp only [positionSchwartzCLM_apply, TauCeti.complexHermiteSchwartzMap_apply, add_apply,
    smul_apply, smul_eq_mul]
  exact_mod_cast TauCeti.mul_hermiteFunction n x

/-- Momentum action on the `n`-th complex Hermite Schwartz function. -/
theorem momentumSchwartzCLM_complexHermiteSchwartzMap (n : ℕ) :
    momentumSchwartzCLM (TauCeti.complexHermiteSchwartzMap n) =
      (Complex.I * ((Real.sqrt (((n : ℝ) + 1) / 2) : ℝ) : ℂ)) •
          TauCeti.complexHermiteSchwartzMap (n + 1) -
        (Complex.I * ((Real.sqrt ((n : ℝ) / 2) : ℝ) : ℂ)) •
          TauCeti.complexHermiteSchwartzMap (n - 1) := by
  ext x
  rw [momentumSchwartzCLM_apply, deriv_complexHermiteSchwartzMap, TauCeti.deriv_hermiteFunction,
    sub_apply, smul_apply, smul_apply, TauCeti.complexHermiteSchwartzMap_apply,
    TauCeti.complexHermiteSchwartzMap_apply, smul_eq_mul, smul_eq_mul]
  push_cast
  ring

/-- Complex annihilation ladder relation `(q + i p) ψₙ = √(2n) ψ_{n-1}` on `𝓢(ℝ, ℂ)`. -/
theorem position_add_I_smul_momentum_complexHermiteSchwartzMap (n : ℕ) :
    positionSchwartzCLM (TauCeti.complexHermiteSchwartzMap n) +
        Complex.I • momentumSchwartzCLM (TauCeti.complexHermiteSchwartzMap n) =
      ((Real.sqrt (2 * (n : ℝ)) : ℝ) : ℂ) • TauCeti.complexHermiteSchwartzMap (n - 1) := by
  ext x
  simp only [add_apply, smul_apply, smul_eq_mul, positionSchwartzCLM_apply,
    momentumSchwartzCLM_apply, deriv_complexHermiteSchwartzMap,
    TauCeti.complexHermiteSchwartzMap_apply]
  have hII : Complex.I * (-Complex.I * ((deriv (TauCeti.hermiteFunction n) x : ℝ) : ℂ)) =
      ((deriv (TauCeti.hermiteFunction n) x : ℝ) : ℂ) := by
    calc
      Complex.I * (-Complex.I * ((deriv (TauCeti.hermiteFunction n) x : ℝ) : ℂ))
        = -(Complex.I * Complex.I) * ((deriv (TauCeti.hermiteFunction n) x : ℝ) : ℂ) := by ring
      _ = ((deriv (TauCeti.hermiteFunction n) x : ℝ) : ℂ) := by
          rw [Complex.I_mul_I, neg_neg, one_mul]
  rw [hII]
  exact_mod_cast TauCeti.mul_add_deriv_hermiteFunction n x

/-- Ground-state annihilation `(q + i p) ψ₀ = 0` on `𝓢(ℝ, ℂ)`. -/
theorem position_add_I_smul_momentum_complexHermiteSchwartzMap_zero :
    positionSchwartzCLM (TauCeti.complexHermiteSchwartzMap 0) +
        Complex.I • momentumSchwartzCLM (TauCeti.complexHermiteSchwartzMap 0) = 0 := by
  rw [position_add_I_smul_momentum_complexHermiteSchwartzMap 0]
  simp

/-- Complex creation ladder relation `(q - i p) ψₙ = √(2(n+1)) ψ_{n+1}` on `𝓢(ℝ, ℂ)`. -/
theorem position_sub_I_smul_momentum_complexHermiteSchwartzMap (n : ℕ) :
    positionSchwartzCLM (TauCeti.complexHermiteSchwartzMap n) -
        Complex.I • momentumSchwartzCLM (TauCeti.complexHermiteSchwartzMap n) =
      ((Real.sqrt (2 * ((n : ℝ) + 1)) : ℝ) : ℂ) • TauCeti.complexHermiteSchwartzMap (n + 1) := by
  ext x
  simp only [sub_apply, smul_apply, smul_eq_mul, positionSchwartzCLM_apply,
    momentumSchwartzCLM_apply, deriv_complexHermiteSchwartzMap,
    TauCeti.complexHermiteSchwartzMap_apply]
  have hII : Complex.I * (-Complex.I * ((deriv (TauCeti.hermiteFunction n) x : ℝ) : ℂ)) =
      ((deriv (TauCeti.hermiteFunction n) x : ℝ) : ℂ) := by
    calc
      Complex.I * (-Complex.I * ((deriv (TauCeti.hermiteFunction n) x : ℝ) : ℂ))
        = -(Complex.I * Complex.I) * ((deriv (TauCeti.hermiteFunction n) x : ℝ) : ℂ) := by ring
      _ = ((deriv (TauCeti.hermiteFunction n) x : ℝ) : ℂ) := by
          rw [Complex.I_mul_I, neg_neg, one_mul]
  rw [hII]
  exact_mod_cast TauCeti.mul_sub_deriv_hermiteFunction n x

end HermiteLadder

/-! ### 3. Maximal Self-Adjoint Canonical Operators on `L²(ℝ; ℂ)` -/

section UnboundedHeisenberg

/-- Maximal unbounded position multiplication operator `(Q f)(x) = x f(x)` on
`Lp ℂ 2 (volume : Measure ℝ)`. -/
def positionOp : Lp ℂ 2 (volume : Measure ℝ) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  l2MultOp (volume : Measure ℝ) (fun x : ℝ ↦ (x : ℂ))

theorem positionOp_def :
    positionOp = l2MultOp (volume : Measure ℝ) (fun x : ℝ ↦ (x : ℂ)) := by
  rfl

@[simp]
theorem mem_positionOp_domain_iff (f : Lp ℂ 2 (volume : Measure ℝ)) :
    f ∈ positionOp.domain ↔ MemLp (fun x : ℝ ↦ (x : ℂ) * f x) 2 volume := by
  rw [positionOp_def, l2MultOp_domain, mem_l2MultOpDomain_iff]

/-- Pointwise almost-everywhere action of `positionOp`. -/
theorem positionOp_apply_ae (f : positionOp.domain) :
    (positionOp f : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun x : ℝ ↦ (x : ℂ) * (f : Lp ℂ 2 (volume : Measure ℝ)) x :=
  l2MultOp_apply_ae volume (fun x : ℝ ↦ (x : ℂ)) f

/-- The maximal position operator `positionOp` is self-adjoint on `Lp ℂ 2 (volume : Measure ℝ)`. -/
theorem isSelfAdjoint_positionOp : IsSelfAdjoint positionOp :=
  isSelfAdjoint_l2MultOp_position_real

/-- Maximal unbounded momentum operator `P = 𝓕_ang⁻¹ Q 𝓕_ang` on
`Lp ℂ 2 (volume : Measure ℝ)`. -/
def momentumOp : Lp ℂ 2 (volume : Measure ℝ) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  positionOp.conj angularFourierLIE.symm.toContinuousLinearEquiv.toLinearEquiv

theorem momentumOp_def :
    momentumOp = positionOp.conj angularFourierLIE.symm.toContinuousLinearEquiv.toLinearEquiv := by
  rfl

@[simp]
theorem mem_momentumOp_domain_iff (f : Lp ℂ 2 (volume : Measure ℝ)) :
    f ∈ momentumOp.domain ↔ angularFourierLIE f ∈ positionOp.domain := by
  rw [momentumOp_def, LinearPMap.mem_conj_domain_iff]
  rfl

/-- Evaluation of `momentumOp` via unitary Fourier conjugation of `positionOp`. -/
theorem momentumOp_apply (f : momentumOp.domain) :
    momentumOp f =
      angularFourierLIE.symm
        (positionOp ⟨angularFourierLIE (f : Lp ℂ 2 (volume : Measure ℝ)),
          (mem_momentumOp_domain_iff (f : Lp ℂ 2 (volume : Measure ℝ))).mp f.property⟩) := by
  unfold momentumOp at f ⊢
  rw [LinearPMap.conj_apply]
  rfl

private lemma positionOp_congr {x y : Lp ℂ 2 (volume : Measure ℝ)}
    (hx : x ∈ positionOp.domain) (hy : y ∈ positionOp.domain) (h : x = y) :
    positionOp ⟨x, hx⟩ = positionOp ⟨y, hy⟩ := by
  subst h
  rfl

private lemma momentumOp_congr {x y : Lp ℂ 2 (volume : Measure ℝ)}
    (hx : x ∈ momentumOp.domain) (hy : y ∈ momentumOp.domain) (h : x = y) :
    momentumOp ⟨x, hx⟩ = momentumOp ⟨y, hy⟩ := by
  subst h
  rfl

/-- The maximal momentum operator `momentumOp` is self-adjoint on `Lp ℂ 2 (volume : Measure ℝ)`. -/
theorem isSelfAdjoint_momentumOp : IsSelfAdjoint momentumOp :=
  isSelfAdjoint_positionOp.conj angularFourierLIE.symm

/-- Every Schwartz function `f.toLp 2` lies in `positionOp.domain`. -/
theorem toLp_mem_positionOp_domain (f : 𝓢(ℝ, ℂ)) :
    (f.toLp 2 : Lp ℂ 2 (volume : Measure ℝ)) ∈ positionOp.domain := by
  rw [mem_positionOp_domain_iff]
  refine ((positionSchwartzCLM f).memLp 2 (by norm_num) volume).ae_eq ?_
  have h2 := f.coeFn_toLp (p := 2) (by norm_num) (volume : Measure ℝ)
  filter_upwards [h2] with x hx2
  rw [hx2, positionSchwartzCLM_apply]

/-- Action of `positionOp` on Schwartz functions: `Q (f.toLp 2) = (q f).toLp 2`. -/
theorem positionOp_toLp (f : 𝓢(ℝ, ℂ)) :
    positionOp ⟨f.toLp 2, toLp_mem_positionOp_domain f⟩ = (positionSchwartzCLM f).toLp 2 := by
  apply Lp.ext
  have h1 := positionOp_apply_ae ⟨f.toLp 2, toLp_mem_positionOp_domain f⟩
  have h2 := (positionSchwartzCLM f).coeFn_toLp (p := 2) (by norm_num) (volume : Measure ℝ)
  have h3 := f.coeFn_toLp (p := 2) (by norm_num) (volume : Measure ℝ)
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3, positionSchwartzCLM_apply]

/-- Every Schwartz function `f.toLp 2` lies in `momentumOp.domain`. -/
theorem toLp_mem_momentumOp_domain (f : 𝓢(ℝ, ℂ)) :
    (f.toLp 2 : Lp ℂ 2 (volume : Measure ℝ)) ∈ momentumOp.domain := by
  rw [mem_momentumOp_domain_iff, angularFourierLIE_toLp]
  exact toLp_mem_positionOp_domain (angularFourierCLE f)

/-- Action of `momentumOp` on Schwartz functions: `P (f.toLp 2) = (p f).toLp 2`. -/
theorem momentumOp_toLp (f : 𝓢(ℝ, ℂ)) :
    momentumOp ⟨f.toLp 2, toLp_mem_momentumOp_domain f⟩ = (momentumSchwartzCLM f).toLp 2 := by
  rw [momentumOp_apply,
    positionOp_congr _ (toLp_mem_positionOp_domain (angularFourierCLE f))
      (angularFourierLIE_toLp f),
    positionOp_toLp, angularFourierLIE_symm_toLp,
    angularFourierCLE_symm_positionSchwartzCLM_angularFourierCLE]

/-- Every Hermite basis vector `TauCeti.hermiteFunctionLp ℂ n` lies in `positionOp.domain`. -/
theorem hermiteFunctionLp_mem_positionOp_domain (n : ℕ) :
    TauCeti.hermiteFunctionLp ℂ n ∈ positionOp.domain := by
  rw [← TauCeti.toLp_complexHermiteSchwartzMap n]
  exact toLp_mem_positionOp_domain (TauCeti.complexHermiteSchwartzMap n)

/-- Every Hermite basis vector `TauCeti.hermiteFunctionLp ℂ n` lies in `momentumOp.domain`. -/
theorem hermiteFunctionLp_mem_momentumOp_domain (n : ℕ) :
    TauCeti.hermiteFunctionLp ℂ n ∈ momentumOp.domain := by
  rw [← TauCeti.toLp_complexHermiteSchwartzMap n]
  exact toLp_mem_momentumOp_domain (TauCeti.complexHermiteSchwartzMap n)

private lemma positionOp_hermiteFunctionLp_eq_toLp (n : ℕ) :
    positionOp ⟨TauCeti.hermiteFunctionLp ℂ n, hermiteFunctionLp_mem_positionOp_domain n⟩ =
      (positionSchwartzCLM (TauCeti.complexHermiteSchwartzMap n)).toLp 2 :=
  (positionOp_congr _ _ (TauCeti.toLp_complexHermiteSchwartzMap n).symm).trans
    (positionOp_toLp (TauCeti.complexHermiteSchwartzMap n))

private lemma momentumOp_hermiteFunctionLp_eq_toLp (n : ℕ) :
    momentumOp ⟨TauCeti.hermiteFunctionLp ℂ n, hermiteFunctionLp_mem_momentumOp_domain n⟩ =
      (momentumSchwartzCLM (TauCeti.complexHermiteSchwartzMap n)).toLp 2 :=
  (momentumOp_congr _ _ (TauCeti.toLp_complexHermiteSchwartzMap n).symm).trans
    (momentumOp_toLp (TauCeti.complexHermiteSchwartzMap n))

/-- Action of `positionOp` on the `n`-th Hermite basis vector. -/
theorem positionOp_hermiteFunctionLp (n : ℕ) :
    positionOp ⟨TauCeti.hermiteFunctionLp ℂ n, hermiteFunctionLp_mem_positionOp_domain n⟩ =
      ((Real.sqrt (((n : ℝ) + 1) / 2) : ℝ) : ℂ) • TauCeti.hermiteFunctionLp ℂ (n + 1) +
        ((Real.sqrt ((n : ℝ) / 2) : ℝ) : ℂ) • TauCeti.hermiteFunctionLp ℂ (n - 1) := by
  rw [positionOp_hermiteFunctionLp_eq_toLp, positionSchwartzCLM_complexHermiteSchwartzMap]
  change (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume) _ = _
  rw [map_add, map_smul, map_smul, SchwartzMap.toLpCLM_apply, SchwartzMap.toLpCLM_apply,
    TauCeti.toLp_complexHermiteSchwartzMap, TauCeti.toLp_complexHermiteSchwartzMap]

/-- Action of `momentumOp` on the `n`-th Hermite basis vector. -/
theorem momentumOp_hermiteFunctionLp (n : ℕ) :
    momentumOp ⟨TauCeti.hermiteFunctionLp ℂ n, hermiteFunctionLp_mem_momentumOp_domain n⟩ =
      (Complex.I * ((Real.sqrt (((n : ℝ) + 1) / 2) : ℝ) : ℂ)) •
          TauCeti.hermiteFunctionLp ℂ (n + 1) -
        (Complex.I * ((Real.sqrt ((n : ℝ) / 2) : ℝ) : ℂ)) •
          TauCeti.hermiteFunctionLp ℂ (n - 1) := by
  rw [momentumOp_hermiteFunctionLp_eq_toLp, momentumSchwartzCLM_complexHermiteSchwartzMap]
  change (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume) _ = _
  rw [map_sub, map_smul, map_smul, SchwartzMap.toLpCLM_apply, SchwartzMap.toLpCLM_apply,
    TauCeti.toLp_complexHermiteSchwartzMap, TauCeti.toLp_complexHermiteSchwartzMap]

/-- `L²` annihilation ladder relation `(Q + i P) ψₙ = √(2n) ψ_{n-1}`. -/
theorem positionOp_add_I_smul_momentumOp_hermiteFunctionLp (n : ℕ) :
    positionOp ⟨TauCeti.hermiteFunctionLp ℂ n, hermiteFunctionLp_mem_positionOp_domain n⟩ +
        Complex.I •
          momentumOp ⟨TauCeti.hermiteFunctionLp ℂ n, hermiteFunctionLp_mem_momentumOp_domain n⟩ =
      ((Real.sqrt (2 * (n : ℝ)) : ℝ) : ℂ) • TauCeti.hermiteFunctionLp ℂ (n - 1) := by
  rw [positionOp_hermiteFunctionLp_eq_toLp, momentumOp_hermiteFunctionLp_eq_toLp]
  change (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume)
      (positionSchwartzCLM (TauCeti.complexHermiteSchwartzMap n)) +
    Complex.I • (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume)
      (momentumSchwartzCLM (TauCeti.complexHermiteSchwartzMap n)) = _
  rw [← map_smul, ← map_add, position_add_I_smul_momentum_complexHermiteSchwartzMap, map_smul,
    SchwartzMap.toLpCLM_apply, TauCeti.toLp_complexHermiteSchwartzMap]

/-- `L²` ground-state annihilation `(Q + i P) ψ₀ = 0`. -/
theorem positionOp_add_I_smul_momentumOp_hermiteFunctionLp_zero :
    positionOp ⟨TauCeti.hermiteFunctionLp ℂ 0, hermiteFunctionLp_mem_positionOp_domain 0⟩ +
        Complex.I •
          momentumOp ⟨TauCeti.hermiteFunctionLp ℂ 0, hermiteFunctionLp_mem_momentumOp_domain 0⟩ =
      0 := by
  rw [positionOp_add_I_smul_momentumOp_hermiteFunctionLp 0]
  simp

/-- `L²` creation ladder relation `(Q - i P) ψₙ = √(2(n+1)) ψ_{n+1}`. -/
theorem positionOp_sub_I_smul_momentumOp_hermiteFunctionLp (n : ℕ) :
    positionOp ⟨TauCeti.hermiteFunctionLp ℂ n, hermiteFunctionLp_mem_positionOp_domain n⟩ -
        Complex.I •
          momentumOp ⟨TauCeti.hermiteFunctionLp ℂ n, hermiteFunctionLp_mem_momentumOp_domain n⟩ =
      ((Real.sqrt (2 * ((n : ℝ) + 1)) : ℝ) : ℂ) • TauCeti.hermiteFunctionLp ℂ (n + 1) := by
  rw [positionOp_hermiteFunctionLp_eq_toLp, momentumOp_hermiteFunctionLp_eq_toLp]
  change (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume)
      (positionSchwartzCLM (TauCeti.complexHermiteSchwartzMap n)) -
    Complex.I • (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume)
      (momentumSchwartzCLM (TauCeti.complexHermiteSchwartzMap n)) = _
  rw [← map_smul, ← map_sub, position_sub_I_smul_momentum_complexHermiteSchwartzMap, map_smul,
    SchwartzMap.toLpCLM_apply, TauCeti.toLp_complexHermiteSchwartzMap]

/-- For `f : 𝓢(ℝ, ℂ)`, `P (f.toLp 2)` lies in `positionOp.domain`. -/
theorem momentumOp_toLp_mem_positionOp_domain (f : 𝓢(ℝ, ℂ)) :
    momentumOp ⟨f.toLp 2, toLp_mem_momentumOp_domain f⟩ ∈ positionOp.domain := by
  rw [momentumOp_toLp]
  exact toLp_mem_positionOp_domain (momentumSchwartzCLM f)

/-- For `f : 𝓢(ℝ, ℂ)`, `Q (f.toLp 2)` lies in `momentumOp.domain`. -/
theorem positionOp_toLp_mem_momentumOp_domain (f : 𝓢(ℝ, ℂ)) :
    positionOp ⟨f.toLp 2, toLp_mem_positionOp_domain f⟩ ∈ momentumOp.domain := by
  rw [positionOp_toLp]
  exact toLp_mem_momentumOp_domain (positionSchwartzCLM f)

/-- Canonical commutation relation `[Q, P] (f.toLp 2) = i • f.toLp 2` on the Schwartz core. -/
theorem positionOp_momentumOp_comm_toLp (f : 𝓢(ℝ, ℂ)) :
    positionOp ⟨momentumOp ⟨f.toLp 2, toLp_mem_momentumOp_domain f⟩,
        momentumOp_toLp_mem_positionOp_domain f⟩ -
      momentumOp ⟨positionOp ⟨f.toLp 2, toLp_mem_positionOp_domain f⟩,
        positionOp_toLp_mem_momentumOp_domain f⟩ =
    Complex.I • f.toLp 2 := by
  have hq := positionOp_congr (momentumOp_toLp_mem_positionOp_domain f)
    (toLp_mem_positionOp_domain (momentumSchwartzCLM f)) (momentumOp_toLp f)
  have hp := momentumOp_congr (positionOp_toLp_mem_momentumOp_domain f)
    (toLp_mem_momentumOp_domain (positionSchwartzCLM f)) (positionOp_toLp f)
  rw [hq, hp, positionOp_toLp, momentumOp_toLp]
  have hcomm :
      positionSchwartzCLM (momentumSchwartzCLM f) - momentumSchwartzCLM (positionSchwartzCLM f) =
        Complex.I • f := by
    simpa only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply] using
      DFunLike.congr_fun positionSchwartzCLM_comm_momentumSchwartzCLM f
  change (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume)
      (positionSchwartzCLM (momentumSchwartzCLM f)) -
    (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume)
      (momentumSchwartzCLM (positionSchwartzCLM f)) = _
  rw [← map_sub, hcomm, map_smul, SchwartzMap.toLpCLM_apply]

/-- For every `A : SL(2, ℝ)` and `f : 𝓢(ℝ, ℂ)`, `lct1DLIE A (f.toLp 2)` lies in
`positionOp.domain`. -/
theorem lct1DLIE_toLp_mem_positionOp_domain (A : SL(2, ℝ)) (f : 𝓢(ℝ, ℂ)) :
    lct1DLIE A (f.toLp 2) ∈ positionOp.domain := by
  rw [lct1DLIE_toLp]
  exact toLp_mem_positionOp_domain (lct1DSchwartz A f)

/-- For every `A : SL(2, ℝ)` and `f : 𝓢(ℝ, ℂ)`, `lct1DLIE A (f.toLp 2)` lies in
`momentumOp.domain`. -/
theorem lct1DLIE_toLp_mem_momentumOp_domain (A : SL(2, ℝ)) (f : 𝓢(ℝ, ℂ)) :
    lct1DLIE A (f.toLp 2) ∈ momentumOp.domain := by
  rw [lct1DLIE_toLp]
  exact toLp_mem_momentumOp_domain (lct1DSchwartz A f)

/-- **`L²` LCT Heisenberg Covariance of Position**:
`U_A⁻¹ Q U_A (f.toLp 2) = (A 0 0) • Q (f.toLp 2) + (A 0 1) • P (f.toLp 2)`. -/
theorem lct1DLIE_symm_positionOp_lct1DLIE_toLp (A : SL(2, ℝ)) (f : 𝓢(ℝ, ℂ)) :
    (lct1DLIE A).symm
        (positionOp ⟨lct1DLIE A (f.toLp 2), lct1DLIE_toLp_mem_positionOp_domain A f⟩) =
      (A 0 0 : ℂ) • positionOp ⟨f.toLp 2, toLp_mem_positionOp_domain f⟩ +
        (A 0 1 : ℂ) • momentumOp ⟨f.toLp 2, toLp_mem_momentumOp_domain f⟩ := by
  have heq : lct1DLIE A (f.toLp 2) = (lct1DSchwartzEquiv A f).toLp 2 := by
    rw [lct1DLIE_toLp, lct1DSchwartzEquiv_apply]
  rw [positionOp_congr _ (toLp_mem_positionOp_domain (lct1DSchwartzEquiv A f)) heq,
    positionOp_toLp, lct1DLIE_symm_toLp, lct1DSchwartzEquiv_symm_positionSchwartzCLM,
    positionOp_toLp, momentumOp_toLp]
  change (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume) _ = _
  rw [map_add, map_smul, map_smul, SchwartzMap.toLpCLM_apply, SchwartzMap.toLpCLM_apply]

/-- **`L²` LCT Heisenberg Covariance of Momentum**:
`U_A⁻¹ P U_A (f.toLp 2) = (A 1 0) • Q (f.toLp 2) + (A 1 1) • P (f.toLp 2)`. -/
theorem lct1DLIE_symm_momentumOp_lct1DLIE_toLp (A : SL(2, ℝ)) (f : 𝓢(ℝ, ℂ)) :
    (lct1DLIE A).symm
        (momentumOp ⟨lct1DLIE A (f.toLp 2), lct1DLIE_toLp_mem_momentumOp_domain A f⟩) =
      (A 1 0 : ℂ) • positionOp ⟨f.toLp 2, toLp_mem_positionOp_domain f⟩ +
        (A 1 1 : ℂ) • momentumOp ⟨f.toLp 2, toLp_mem_momentumOp_domain f⟩ := by
  have heq : lct1DLIE A (f.toLp 2) = (lct1DSchwartzEquiv A f).toLp 2 := by
    rw [lct1DLIE_toLp, lct1DSchwartzEquiv_apply]
  rw [momentumOp_congr _ (toLp_mem_momentumOp_domain (lct1DSchwartzEquiv A f)) heq,
    momentumOp_toLp, lct1DLIE_symm_toLp, lct1DSchwartzEquiv_symm_momentumSchwartzCLM,
    positionOp_toLp, momentumOp_toLp]
  change (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume) _ = _
  rw [map_add, map_smul, map_smul, SchwartzMap.toLpCLM_apply, SchwartzMap.toLpCLM_apply]

end UnboundedHeisenberg

/-! ### 4. Irreducibility of the Schrödinger Representation and Uniqueness up to a Phase -/

section Irreducibility

private lemma eq_inner_zero_smul_of_annihilate {v : Lp ℂ 2 (volume : Measure ℝ)}
    (hvq : v ∈ positionOp.domain) (hvp : v ∈ momentumOp.domain)
    (hann : positionOp ⟨v, hvq⟩ + Complex.I • momentumOp ⟨v, hvp⟩ = 0) :
    v = ⟪TauCeti.hermiteFunctionLp ℂ 0, v⟫_ℂ • TauCeti.hermiteFunctionLp ℂ 0 := by
  have hzero : ∀ k : ℕ, ⟪TauCeti.hermiteFunctionLp ℂ (k + 1), v⟫_ℂ = 0 := by
    intro k
    have hq_sym := isSelfAdjoint_positionOp.isFormalAdjoint
      ⟨TauCeti.hermiteFunctionLp ℂ k, hermiteFunctionLp_mem_positionOp_domain k⟩ ⟨v, hvq⟩
    have hp_sym := isSelfAdjoint_momentumOp.isFormalAdjoint
      ⟨TauCeti.hermiteFunctionLp ℂ k, hermiteFunctionLp_mem_momentumOp_domain k⟩ ⟨v, hvp⟩
    have hinner :
        ⟪TauCeti.hermiteFunctionLp ℂ k,
            positionOp ⟨v, hvq⟩ + Complex.I • momentumOp ⟨v, hvp⟩⟫_ℂ =
          ((Real.sqrt (2 * ((k : ℝ) + 1)) : ℝ) : ℂ) *
            ⟪TauCeti.hermiteFunctionLp ℂ (k + 1), v⟫_ℂ := by
      rw [inner_add_right, inner_smul_right, ← hq_sym, ← hp_sym]
      have hcreate := positionOp_sub_I_smul_momentumOp_hermiteFunctionLp k
      calc
        ⟪positionOp ⟨TauCeti.hermiteFunctionLp ℂ k,
            hermiteFunctionLp_mem_positionOp_domain k⟩, v⟫_ℂ +
          Complex.I * ⟪momentumOp ⟨TauCeti.hermiteFunctionLp ℂ k,
            hermiteFunctionLp_mem_momentumOp_domain k⟩, v⟫_ℂ
          = ⟪positionOp ⟨TauCeti.hermiteFunctionLp ℂ k,
                hermiteFunctionLp_mem_positionOp_domain k⟩ -
              Complex.I • momentumOp ⟨TauCeti.hermiteFunctionLp ℂ k,
                hermiteFunctionLp_mem_momentumOp_domain k⟩, v⟫_ℂ := by
              rw [inner_sub_left, inner_smul_left, Complex.conj_I]
              ring
        _ = ⟪((Real.sqrt (2 * ((k : ℝ) + 1)) : ℝ) : ℂ) •
              TauCeti.hermiteFunctionLp ℂ (k + 1), v⟫_ℂ := by rw [hcreate]
        _ = ((Real.sqrt (2 * ((k : ℝ) + 1)) : ℝ) : ℂ) *
              ⟪TauCeti.hermiteFunctionLp ℂ (k + 1), v⟫_ℂ := by
              rw [inner_smul_left, Complex.conj_ofReal]
    rw [hann, inner_zero_right] at hinner
    have hsqrt_ne : ((Real.sqrt (2 * ((k : ℝ) + 1)) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by positivity)).ne'
    exact (mul_eq_zero.mp hinner.symm).resolve_left hsqrt_ne
  have hexp := TauCeti.hasSum_hermiteFunctionLp_expansion (𝕜 := ℂ) v
  have hsingle : HasSum
      (fun n : ℕ ↦ ⟪TauCeti.hermiteFunctionLp ℂ n, v⟫_ℂ • TauCeti.hermiteFunctionLp ℂ n)
      (⟪TauCeti.hermiteFunctionLp ℂ 0, v⟫_ℂ • TauCeti.hermiteFunctionLp ℂ 0) :=
    hasSum_single 0 fun n hn ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [hzero k, zero_smul]
  exact hexp.unique hsingle

/-- **Irreducibility of the Schrödinger Representation (Schur's Lemma)**:
any bounded operator `W : L²(ℝ) →L[ℂ] L²(ℝ)` preserving the domains of `Q` and `P` on the Hermite
basis vectors and commuting with `Q` and `P` on the Hermite basis vectors is a scalar multiple
`c • id` of the identity operator. -/
theorem exists_eq_smul_id_of_comm_positionOp_momentumOp
    (W : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))
    (hq_mem : ∀ n : ℕ, W (TauCeti.hermiteFunctionLp ℂ n) ∈ positionOp.domain)
    (hp_mem : ∀ n : ℕ, W (TauCeti.hermiteFunctionLp ℂ n) ∈ momentumOp.domain)
    (hq_comm : ∀ n : ℕ,
      positionOp ⟨W (TauCeti.hermiteFunctionLp ℂ n), hq_mem n⟩ =
        W (positionOp ⟨TauCeti.hermiteFunctionLp ℂ n, hermiteFunctionLp_mem_positionOp_domain n⟩))
    (hp_comm : ∀ n : ℕ,
      momentumOp ⟨W (TauCeti.hermiteFunctionLp ℂ n), hp_mem n⟩ =
        W (momentumOp ⟨TauCeti.hermiteFunctionLp ℂ n, hermiteFunctionLp_mem_momentumOp_domain n⟩)) :
    ∃ c : ℂ,
      W = c • ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure ℝ)) := by
  let ψ : ℕ → Lp ℂ 2 (volume : Measure ℝ) := TauCeti.hermiteFunctionLp ℂ
  let c : ℂ := ⟪ψ 0, W (ψ 0)⟫_ℂ
  have hW0 : W (ψ 0) = c • ψ 0 := by
    refine eq_inner_zero_smul_of_annihilate (hq_mem 0) (hp_mem 0) ?_
    rw [hq_comm 0, hp_comm 0, ← map_smul, ← map_add,
      positionOp_add_I_smul_momentumOp_hermiteFunctionLp_zero, map_zero]
  have hWn : ∀ n : ℕ, W (ψ n) = c • ψ n := by
    intro n
    induction n with
    | zero => exact hW0
    | succ n ih =>
        have hsqrt_ne : ((Real.sqrt (2 * ((n : ℝ) + 1)) : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.mpr (by positivity)).ne'
        have hcreate := positionOp_sub_I_smul_momentumOp_hermiteFunctionLp n
        have hq_smul :
            positionOp ⟨W (ψ n), hq_mem n⟩ =
              c • positionOp ⟨ψ n, hermiteFunctionLp_mem_positionOp_domain n⟩ := by
          have hsub :
              (⟨W (ψ n), hq_mem n⟩ : positionOp.domain) =
                c • ⟨ψ n, hermiteFunctionLp_mem_positionOp_domain n⟩ :=
            Subtype.ext ih
          rw [hsub, positionOp.map_smul]
        have hp_smul :
            momentumOp ⟨W (ψ n), hp_mem n⟩ =
              c • momentumOp ⟨ψ n, hermiteFunctionLp_mem_momentumOp_domain n⟩ := by
          have hsub :
              (⟨W (ψ n), hp_mem n⟩ : momentumOp.domain) =
                c • ⟨ψ n, hermiteFunctionLp_mem_momentumOp_domain n⟩ :=
            Subtype.ext ih
          rw [hsub, momentumOp.map_smul]
        have hstep :
            ((Real.sqrt (2 * ((n : ℝ) + 1)) : ℝ) : ℂ) • W (ψ (n + 1)) =
              ((Real.sqrt (2 * ((n : ℝ) + 1)) : ℝ) : ℂ) • (c • ψ (n + 1)) := by
          calc
            ((Real.sqrt (2 * ((n : ℝ) + 1)) : ℝ) : ℂ) • W (ψ (n + 1))
              = W (((Real.sqrt (2 * ((n : ℝ) + 1)) : ℝ) : ℂ) • ψ (n + 1)) :=
                  (W.map_smul _ _).symm
            _ = W (positionOp ⟨ψ n, hermiteFunctionLp_mem_positionOp_domain n⟩ -
                  Complex.I • momentumOp ⟨ψ n, hermiteFunctionLp_mem_momentumOp_domain n⟩) := by
                  rw [hcreate]
            _ = positionOp ⟨W (ψ n), hq_mem n⟩ -
                  Complex.I • momentumOp ⟨W (ψ n), hp_mem n⟩ := by
                  rw [map_sub, map_smul, hq_comm n, hp_comm n]
            _ = c • (positionOp ⟨ψ n, hermiteFunctionLp_mem_positionOp_domain n⟩ -
                  Complex.I • momentumOp ⟨ψ n, hermiteFunctionLp_mem_momentumOp_domain n⟩) := by
                  rw [hq_smul, hp_smul, smul_sub, smul_comm Complex.I c]
            _ = c • (((Real.sqrt (2 * ((n : ℝ) + 1)) : ℝ) : ℂ) • ψ (n + 1)) := by
                  rw [hcreate]
            _ = ((Real.sqrt (2 * ((n : ℝ) + 1)) : ℝ) : ℂ) • (c • ψ (n + 1)) :=
                  smul_comm _ _ _
        exact smul_right_inj hsqrt_ne |>.mp hstep
  refine ⟨c, ContinuousLinearMap.ext fun f ↦ ?_⟩
  have hexp := TauCeti.hasSum_hermiteFunctionLp_expansion (𝕜 := ℂ) f
  have h1 : HasSum (fun n : ℕ ↦ ⟪ψ n, f⟫_ℂ • (c • ψ n)) (W f) := by
    have hmap := hexp.mapL W
    refine hmap.congr_fun fun n ↦ ?_
    dsimp only [ψ]
    rw [W.map_smul, hWn n]
  have h2 : HasSum (fun n : ℕ ↦ ⟪ψ n, f⟫_ℂ • (c • ψ n))
      ((c • ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure ℝ))) f) := by
    have hmap := hexp.mapL (c • ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure ℝ)))
    refine hmap.congr_fun fun n ↦ ?_
    simp only [ψ, smul_apply, ContinuousLinearMap.id_apply, smul_comm c]
  exact h1.unique h2

private lemma exists_exp_I_mul_of_unitary_eq_smul_id
    (Φ : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ)) {c : ℂ}
    (hΦ : (Φ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
      c • ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure ℝ))) :
    ∃ φ : ℝ,
      (Φ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
        Complex.exp (Complex.I * (φ : ℂ)) •
          ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure ℝ)) := by
  have h0 : Φ (TauCeti.hermiteFunctionLp ℂ 0) = c • TauCeti.hermiteFunctionLp ℂ 0 := by
    simpa only [LinearIsometryEquiv.coe_coe'', smul_apply, ContinuousLinearMap.id_apply] using
      DFunLike.congr_fun hΦ (TauCeti.hermiteFunctionLp ℂ 0)
  have hnorm : ‖c‖ = 1 := by
    have hn := congrArg norm h0
    rw [Φ.norm_map, norm_smul, TauCeti.norm_hermiteFunctionLp, mul_one] at hn
    exact hn.symm
  refine ⟨c.arg, ?_⟩
  have hexp : Complex.exp (Complex.I * (c.arg : ℂ)) = c := by
    simpa [hnorm, mul_comm] using Complex.norm_mul_exp_arg_mul_I c
  rw [hexp, hΦ]

private lemma hermite_preimage_eq
    {U₂ : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ)}
    (hsch : ∀ g : 𝓢(ℝ, ℂ), ∃ f : 𝓢(ℝ, ℂ), U₂ (f.toLp 2) = g.toLp 2) (n : ℕ) :
    ∃ f : 𝓢(ℝ, ℂ),
      U₂.symm (TauCeti.hermiteFunctionLp ℂ n) = f.toLp 2 ∧
        TauCeti.hermiteFunctionLp ℂ n = U₂ (f.toLp 2) := by
  obtain ⟨f, hf⟩ := hsch (TauCeti.complexHermiteSchwartzMap n)
  have h2 : TauCeti.hermiteFunctionLp ℂ n = U₂ (f.toLp 2) := by
    rw [← TauCeti.toLp_complexHermiteSchwartzMap n, hf]
  exact ⟨f, U₂.symm_apply_eq.mpr h2, h2⟩

/-- **Phase Uniqueness of Unitary Heisenberg Representations on the Schwartz Core**:
if `U₁, U₂ : L²(ℝ) ≃ₗᵢ[ℂ] L²(ℝ)` map `𝓢(ℝ, ℂ)` into `positionOp.domain ∩ momentumOp.domain`,
`U₂` maps `𝓢(ℝ, ℂ)` onto `𝓢(ℝ, ℂ)`, and `U₁⁻¹ Q U₁ = U₂⁻¹ Q U₂` and `U₁⁻¹ P U₁ = U₂⁻¹ P U₂` on
`𝓢(ℝ, ℂ)`, then `U₁ = exp(i φ) • U₂` for some `φ : ℝ`. -/
theorem exists_eq_exp_I_mul_of_heisenberg_eq
    (U₁ U₂ : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ))
    (hdom : ∀ f : 𝓢(ℝ, ℂ),
      U₁ (f.toLp 2) ∈ positionOp.domain ∧ U₂ (f.toLp 2) ∈ positionOp.domain ∧
      U₁ (f.toLp 2) ∈ momentumOp.domain ∧ U₂ (f.toLp 2) ∈ momentumOp.domain)
    (hsch : ∀ g : 𝓢(ℝ, ℂ), ∃ f : 𝓢(ℝ, ℂ), U₂ (f.toLp 2) = g.toLp 2)
    (hq : ∀ f : 𝓢(ℝ, ℂ),
      U₁.symm (positionOp ⟨U₁ (f.toLp 2), (hdom f).1⟩) =
        U₂.symm (positionOp ⟨U₂ (f.toLp 2), (hdom f).2.1⟩))
    (hp : ∀ f : 𝓢(ℝ, ℂ),
      U₁.symm (momentumOp ⟨U₁ (f.toLp 2), (hdom f).2.2.1⟩) =
        U₂.symm (momentumOp ⟨U₂ (f.toLp 2), (hdom f).2.2.2⟩)) :
    ∃ φ : ℝ,
      (U₁ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
        Complex.exp (Complex.I * (φ : ℂ)) •
          (U₂ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) := by
  let W : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    (U₁ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) ∘L
      (U₂.symm : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))
  have hW_apply : ∀ x : Lp ℂ 2 (volume : Measure ℝ), W x = U₁ (U₂.symm x) := fun _ ↦ rfl
  have hq_mem : ∀ n : ℕ, W (TauCeti.hermiteFunctionLp ℂ n) ∈ positionOp.domain := by
    intro n
    obtain ⟨f, hsymm, _⟩ := hermite_preimage_eq hsch n
    rw [hW_apply, hsymm]
    exact (hdom f).1
  have hp_mem : ∀ n : ℕ, W (TauCeti.hermiteFunctionLp ℂ n) ∈ momentumOp.domain := by
    intro n
    obtain ⟨f, hsymm, _⟩ := hermite_preimage_eq hsch n
    rw [hW_apply, hsymm]
    exact (hdom f).2.2.1
  have hq_comm : ∀ n : ℕ,
      positionOp ⟨W (TauCeti.hermiteFunctionLp ℂ n), hq_mem n⟩ =
        W (positionOp ⟨TauCeti.hermiteFunctionLp ℂ n,
          hermiteFunctionLp_mem_positionOp_domain n⟩) := by
    intro n
    obtain ⟨f, hsymm, hEqR⟩ := hermite_preimage_eq hsch n
    have hEqL : W (TauCeti.hermiteFunctionLp ℂ n) = U₁ (f.toLp 2) := by
      rw [hW_apply, hsymm]
    have hL := positionOp_congr (hq_mem n) (hdom f).1 hEqL
    have hR := positionOp_congr (hermiteFunctionLp_mem_positionOp_domain n) (hdom f).2.1 hEqR
    have h1 := congrArg U₁ (hq f)
    rw [U₁.apply_symm_apply] at h1
    exact hL.trans (h1.trans (congrArg W hR.symm))
  have hp_comm : ∀ n : ℕ,
      momentumOp ⟨W (TauCeti.hermiteFunctionLp ℂ n), hp_mem n⟩ =
        W (momentumOp ⟨TauCeti.hermiteFunctionLp ℂ n,
          hermiteFunctionLp_mem_momentumOp_domain n⟩) := by
    intro n
    obtain ⟨f, hsymm, hEqR⟩ := hermite_preimage_eq hsch n
    have hEqL : W (TauCeti.hermiteFunctionLp ℂ n) = U₁ (f.toLp 2) := by
      rw [hW_apply, hsymm]
    have hL := momentumOp_congr (hp_mem n) (hdom f).2.2.1 hEqL
    have hR := momentumOp_congr (hermiteFunctionLp_mem_momentumOp_domain n) (hdom f).2.2.2 hEqR
    have h1 := congrArg U₁ (hp f)
    rw [U₁.apply_symm_apply] at h1
    exact hL.trans (h1.trans (congrArg W hR.symm))
  obtain ⟨c, hc⟩ := exists_eq_smul_id_of_comm_positionOp_momentumOp
    W hq_mem hp_mem hq_comm hp_comm
  have h0 : W (TauCeti.hermiteFunctionLp ℂ 0) = c • TauCeti.hermiteFunctionLp ℂ 0 := by
    simpa only [smul_apply, ContinuousLinearMap.id_apply] using
      DFunLike.congr_fun hc (TauCeti.hermiteFunctionLp ℂ 0)
  have hnorm : ‖c‖ = 1 := by
    have hn := congrArg norm h0
    rw [hW_apply, U₁.norm_map, U₂.symm.norm_map, norm_smul,
      TauCeti.norm_hermiteFunctionLp, mul_one] at hn
    exact hn.symm
  have hexp : Complex.exp (Complex.I * (c.arg : ℂ)) = c := by
    simpa [hnorm, mul_comm] using Complex.norm_mul_exp_arg_mul_I c
  refine ⟨c.arg, ContinuousLinearMap.ext fun g ↦ ?_⟩
  have hg := DFunLike.congr_fun hc (U₂ g)
  rw [hW_apply, U₂.symm_apply_apply, smul_apply, ContinuousLinearMap.id_apply, ← hexp] at hg
  exact hg

private lemma linearPMap_congr_op {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A B : H →ₗ.[ℂ] H} (hAB : A = B) (x : H) (hxA : x ∈ A.domain) (hxB : x ∈ B.domain) :
    A ⟨x, hxA⟩ = B ⟨x, hxB⟩ := by
  subst hAB
  rfl

/-- **Phase Uniqueness via Equality of Unitary-Conjugated Self-Adjoint Operators**:
if `positionOp.conj U₁.symm.toContinuousLinearEquiv.toLinearEquiv =
positionOp.conj U₂.symm.toContinuousLinearEquiv.toLinearEquiv` and similarly for `momentumOp`,
then `U₁ = exp(i φ) • U₂` for some `φ : ℝ`. -/
theorem exists_eq_exp_I_mul_of_unitaryConj_eq
    (U₁ U₂ : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ))
    (hQ : positionOp.conj U₁.symm.toContinuousLinearEquiv.toLinearEquiv =
      positionOp.conj U₂.symm.toContinuousLinearEquiv.toLinearEquiv)
    (hP : momentumOp.conj U₁.symm.toContinuousLinearEquiv.toLinearEquiv =
      momentumOp.conj U₂.symm.toContinuousLinearEquiv.toLinearEquiv) :
    ∃ φ : ℝ,
      (U₁ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
        Complex.exp (Complex.I * (φ : ℂ)) •
          (U₂ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) := by
  let W : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    U₁.symm.trans U₂
  let eW : Lp ℂ 2 (volume : Measure ℝ) ≃ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    W.toContinuousLinearEquiv.toLinearEquiv
  have heW : eW =
      U₁.symm.toContinuousLinearEquiv.toLinearEquiv.trans
        U₂.toContinuousLinearEquiv.toLinearEquiv :=
    LinearEquiv.ext fun _ ↦ rfl
  have hU2_symm :
      U₂.symm.toContinuousLinearEquiv.toLinearEquiv.trans
        U₂.toContinuousLinearEquiv.toLinearEquiv =
          LinearEquiv.refl ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
    LinearEquiv.ext fun x ↦ U₂.apply_symm_apply x
  have hWQ : positionOp.conj eW = positionOp := by
    rw [heW, LinearPMap.conj_trans, hQ, ← LinearPMap.conj_trans, hU2_symm, LinearPMap.conj_refl]
  have hWP : momentumOp.conj eW = momentumOp := by
    rw [heW, LinearPMap.conj_trans, hP, ← LinearPMap.conj_trans, hU2_symm, LinearPMap.conj_refl]
  have hq_mem : ∀ n : ℕ, W (TauCeti.hermiteFunctionLp ℂ n) ∈ positionOp.domain := by
    intro n
    rw [← hWQ]
    exact LinearPMap.map_mem_conj_domain (e := eW)
      ⟨TauCeti.hermiteFunctionLp ℂ n, hermiteFunctionLp_mem_positionOp_domain n⟩
  have hp_mem : ∀ n : ℕ, W (TauCeti.hermiteFunctionLp ℂ n) ∈ momentumOp.domain := by
    intro n
    rw [← hWP]
    exact LinearPMap.map_mem_conj_domain (e := eW)
      ⟨TauCeti.hermiteFunctionLp ℂ n, hermiteFunctionLp_mem_momentumOp_domain n⟩
  have hq_comm : ∀ n : ℕ,
      positionOp ⟨W (TauCeti.hermiteFunctionLp ℂ n), hq_mem n⟩ =
        W (positionOp ⟨TauCeti.hermiteFunctionLp ℂ n,
          hermiteFunctionLp_mem_positionOp_domain n⟩) := by
    intro n
    have hinter := LinearPMap.conj_apply_map (e := eW)
      ⟨TauCeti.hermiteFunctionLp ℂ n, hermiteFunctionLp_mem_positionOp_domain n⟩
      (h := LinearPMap.map_mem_conj_domain (e := eW)
        ⟨TauCeti.hermiteFunctionLp ℂ n, hermiteFunctionLp_mem_positionOp_domain n⟩)
    have hcongr := linearPMap_congr_op hWQ.symm (W (TauCeti.hermiteFunctionLp ℂ n))
      (hq_mem n) (LinearPMap.map_mem_conj_domain (e := eW)
        ⟨TauCeti.hermiteFunctionLp ℂ n, hermiteFunctionLp_mem_positionOp_domain n⟩)
    exact hcongr.trans hinter
  have hp_comm : ∀ n : ℕ,
      momentumOp ⟨W (TauCeti.hermiteFunctionLp ℂ n), hp_mem n⟩ =
        W (momentumOp ⟨TauCeti.hermiteFunctionLp ℂ n,
          hermiteFunctionLp_mem_momentumOp_domain n⟩) := by
    intro n
    have hinter := LinearPMap.conj_apply_map (e := eW)
      ⟨TauCeti.hermiteFunctionLp ℂ n, hermiteFunctionLp_mem_momentumOp_domain n⟩
      (h := LinearPMap.map_mem_conj_domain (e := eW)
        ⟨TauCeti.hermiteFunctionLp ℂ n, hermiteFunctionLp_mem_momentumOp_domain n⟩)
    have hcongr := linearPMap_congr_op hWP.symm (W (TauCeti.hermiteFunctionLp ℂ n))
      (hp_mem n) (LinearPMap.map_mem_conj_domain (e := eW)
        ⟨TauCeti.hermiteFunctionLp ℂ n, hermiteFunctionLp_mem_momentumOp_domain n⟩)
    exact hcongr.trans hinter
  obtain ⟨c, hc⟩ := exists_eq_smul_id_of_comm_positionOp_momentumOp
    (W : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))
    hq_mem hp_mem hq_comm hp_comm
  obtain ⟨φ, hφ⟩ := exists_exp_I_mul_of_unitary_eq_smul_id W hc
  refine ⟨-φ, ContinuousLinearMap.ext fun g ↦ ?_⟩
  have hg := DFunLike.congr_fun hφ (U₁ g)
  have hU2 : U₂ g = Complex.exp (Complex.I * (φ : ℂ)) • U₁ g := by
    simpa only [W, LinearIsometryEquiv.coe_coe'', LinearIsometryEquiv.trans_apply,
      U₁.symm_apply_apply, smul_apply, ContinuousLinearMap.id_apply] using hg
  simp only [LinearIsometryEquiv.coe_coe'', smul_apply, hU2, smul_smul, ← Complex.exp_add]
  have hexp : Complex.I * ((-φ : ℝ) : ℂ) + Complex.I * (φ : ℂ) = 0 := by push_cast; ring
  rw [hexp, Complex.exp_zero, one_smul]

/-- **Phase Uniqueness of the LCT Unitary Representation**:
for any canonical matrix `A : SL(2, ℝ)`, any unitary equivalence `U : L²(ℝ) ≃ₗᵢ[ℂ] L²(ℝ)`
preserving `positionOp.domain ∩ momentumOp.domain` on `𝓢(ℝ, ℂ)` and inducing
`(A 0 0) q + (A 0 1) p` and `(A 1 0) q + (A 1 1) p` on `𝓢(ℝ, ℂ)` equals
`exp(i φ) • lct1DLIE A` for some `φ : ℝ`. -/
theorem exists_eq_exp_I_mul_lct1DLIE_of_heisenberg_eq (A : SL(2, ℝ))
    (U : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ))
    (hdom : ∀ f : 𝓢(ℝ, ℂ),
      U (f.toLp 2) ∈ positionOp.domain ∧ U (f.toLp 2) ∈ momentumOp.domain)
    (hq : ∀ f : 𝓢(ℝ, ℂ),
      U.symm (positionOp ⟨U (f.toLp 2), (hdom f).1⟩) =
        (A 0 0 : ℂ) • positionOp ⟨f.toLp 2, toLp_mem_positionOp_domain f⟩ +
          (A 0 1 : ℂ) • momentumOp ⟨f.toLp 2, toLp_mem_momentumOp_domain f⟩)
    (hp : ∀ f : 𝓢(ℝ, ℂ),
      U.symm (momentumOp ⟨U (f.toLp 2), (hdom f).2⟩) =
        (A 1 0 : ℂ) • positionOp ⟨f.toLp 2, toLp_mem_positionOp_domain f⟩ +
          (A 1 1 : ℂ) • momentumOp ⟨f.toLp 2, toLp_mem_momentumOp_domain f⟩) :
    ∃ φ : ℝ,
      (U : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
        Complex.exp (Complex.I * (φ : ℂ)) •
          (lct1DLIE A : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ]
            Lp ℂ 2 (volume : Measure ℝ)) := by
  refine exists_eq_exp_I_mul_of_heisenberg_eq U (lct1DLIE A)
    (fun f ↦ ⟨(hdom f).1, lct1DLIE_toLp_mem_positionOp_domain A f,
      (hdom f).2, lct1DLIE_toLp_mem_momentumOp_domain A f⟩)
    (fun g ↦ ⟨(lct1DSchwartzEquiv A).symm g, by
      rw [lct1DLIE_toLp, ← lct1DSchwartzEquiv_apply,
        ContinuousLinearEquiv.apply_symm_apply]⟩)
    (fun f ↦ (hq f).trans (lct1DLIE_symm_positionOp_lct1DLIE_toLp A f).symm)
    (fun f ↦ (hp f).trans (lct1DLIE_symm_momentumOp_lct1DLIE_toLp A f).symm)

end Irreducibility

/-! ### 5. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- **Positive witness (Fourier quarter-turn phase)**: `lct1DLIE fourierMatrix` and
`angularFourierLIE` differ by the explicit unimodular phase `exp(-i π / 4)`. -/
theorem lct1DLIE_fourierMatrix_eq_exp_smul_angularFourierLIE :
    (lct1DLIE Matrix.SpecialLinearGroup.fourierMatrix :
        Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
      Complex.exp (Complex.I * (-(Real.pi / 4) : ℝ)) •
        (angularFourierLIE (E := ℝ) :
          Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  simp only [LinearIsometryEquiv.coe_coe'', smul_apply]
  rw [lct1DLIE_fourier
    Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_zero
    Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_one
    Matrix.SpecialLinearGroup.fourierMatrix_apply_one_one f]
  have hexp :
      Complex.exp (-(((π / 4 : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (Complex.I * (-(Real.pi / 4) : ℝ)) := by
    congr 1
    push_cast
    ring
  rw [hexp]

/-- Action of `lct1DLIE (-1)` on the `n`-th Hermite basis vector:
`lct1DLIE (-1) ψₙ = (i (-1)ⁿ) • ψₙ`. -/
theorem lct1DLIE_neg_one_hermiteFunctionLp (n : ℕ) :
    lct1DLIE (-1 : SL(2, ℝ)) (TauCeti.hermiteFunctionLp ℂ n) =
      (Complex.I * (-1 : ℂ) ^ n) • TauCeti.hermiteFunctionLp ℂ n := by
  rw [← TauCeti.toLp_complexHermiteSchwartzMap n, lct1DLIE_toLp]
  have hsch :
      lct1DSchwartz (-1 : SL(2, ℝ)) (TauCeti.complexHermiteSchwartzMap n) =
        (Complex.I * (-1 : ℂ) ^ n) • TauCeti.complexHermiteSchwartzMap n := by
    ext u
    have hb : ((-1 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by simp
    rw [lct1DSchwartz_apply_of_eq_zero hb]
    have h11 : ((-1 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = -1 := by simp
    have h10 : ((-1 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by simp
    have hhalf : ((-1 : ℂ) ^ (1 / 2 : ℂ)) = Complex.I := by
      rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.log, norm_neg, norm_one,
        Real.log_one, Complex.ofReal_zero, zero_add, Complex.arg_neg_one]
      have h : (π : ℂ) * Complex.I * (1 / 2 : ℂ) = (π / 2 : ℂ) * Complex.I := by ring
      rw [h, Complex.exp_pi_div_two_mul_I]
    rw [h11, h10]
    simp only [Complex.ofReal_neg, Complex.ofReal_one, zero_mul, zero_div, Complex.ofReal_zero,
      Complex.exp_zero, mul_one, neg_mul, one_mul, hhalf, smul_apply, smul_eq_mul,
      TauCeti.complexHermiteSchwartzMap_apply, TauCeti.hermiteFunction_neg]
    push_cast
    ring
  rw [hsch]
  change (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume) _ = _
  rw [map_smul, SchwartzMap.toLpCLM_apply]

/-- **Negative witness (Heisenberg sign reflection)**: `lct1DLIE (-1)` negates `positionOp` on
the ground-state Hermite Schwartz function and hence differs from the identity under Heisenberg
conjugation. -/
theorem lct1DLIE_neg_one_symm_positionOp_ne :
    (lct1DLIE (-1 : SL(2, ℝ))).symm
        (positionOp ⟨lct1DLIE (-1 : SL(2, ℝ)) ((TauCeti.complexHermiteSchwartzMap 0).toLp 2),
          lct1DLIE_toLp_mem_positionOp_domain (-1 : SL(2, ℝ))
            (TauCeti.complexHermiteSchwartzMap 0)⟩) ≠
      positionOp ⟨(TauCeti.complexHermiteSchwartzMap 0).toLp 2,
        toLp_mem_positionOp_domain (TauCeti.complexHermiteSchwartzMap 0)⟩ := by
  rw [lct1DLIE_symm_positionOp_lct1DLIE_toLp]
  have h00 : ((-1 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = -1 := by simp
  have h01 : ((-1 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by simp
  rw [h00, h01, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero, zero_smul, add_zero,
    neg_one_smul]
  have hpos :
      positionOp ⟨(TauCeti.complexHermiteSchwartzMap 0).toLp 2,
          toLp_mem_positionOp_domain (TauCeti.complexHermiteSchwartzMap 0)⟩ =
        ((Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ) • TauCeti.hermiteFunctionLp ℂ 1 := by
    rw [positionOp_congr _ (hermiteFunctionLp_mem_positionOp_domain 0)
        (TauCeti.toLp_complexHermiteSchwartzMap 0),
      positionOp_hermiteFunctionLp 0]
    simp
  rw [hpos]
  intro heq
  have hsum : (2 : ℂ) •
      (((Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ) • TauCeti.hermiteFunctionLp ℂ 1) = 0 := by
    calc
      (2 : ℂ) • (((Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ) • TauCeti.hermiteFunctionLp ℂ 1)
        = (((Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ) • TauCeti.hermiteFunctionLp ℂ 1) -
            (-(((Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ) • TauCeti.hermiteFunctionLp ℂ 1)) := by module
      _ = 0 := sub_eq_zero.mpr heq.symm
  have hn := congrArg norm hsum
  rw [norm_smul, norm_smul, TauCeti.norm_hermiteFunctionLp, mul_one, norm_zero,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hn
  have hpos_sqrt : 0 < Real.sqrt (1 / 2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- **Negative witness (non-scalar metaplectic operator)**: `lct1DLIE (-1)` is not a scalar
phase multiple `exp(i φ) • id` of the identity operator on `Lp ℂ 2 (volume : Measure ℝ)`. -/
theorem not_exists_exp_I_mul_id_lct1DLIE_neg_one :
    ¬ ∃ φ : ℝ,
      (lct1DLIE (-1 : SL(2, ℝ)) :
          Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
        Complex.exp (Complex.I * (φ : ℂ)) •
          ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure ℝ)) := by
  rintro ⟨φ, hφ⟩
  have h0 := DFunLike.congr_fun hφ (TauCeti.hermiteFunctionLp ℂ 0)
  have h1 := DFunLike.congr_fun hφ (TauCeti.hermiteFunctionLp ℂ 1)
  simp only [LinearIsometryEquiv.coe_coe'', smul_apply, ContinuousLinearMap.id_apply,
    lct1DLIE_neg_one_hermiteFunctionLp, pow_zero, mul_one, pow_one, mul_neg_one] at h0 h1
  have hc0 : Complex.exp (Complex.I * (φ : ℂ)) = Complex.I := by
    have hdiff : (Complex.I - Complex.exp (Complex.I * (φ : ℂ))) •
        TauCeti.hermiteFunctionLp ℂ 0 = 0 := by
      rw [sub_smul, h0, sub_self]
    have hn := congrArg norm hdiff
    rw [norm_smul, TauCeti.norm_hermiteFunctionLp, mul_one, norm_zero, norm_sub_eq_zero_iff] at hn
    exact hn.symm
  have hc1 : Complex.exp (Complex.I * (φ : ℂ)) = -Complex.I := by
    have hdiff : (-Complex.I - Complex.exp (Complex.I * (φ : ℂ))) •
        TauCeti.hermiteFunctionLp ℂ 1 = 0 := by
      rw [sub_smul, h1, sub_self]
    have hn := congrArg norm hdiff
    rw [norm_smul, TauCeti.norm_hermiteFunctionLp, mul_one, norm_zero, norm_sub_eq_zero_iff] at hn
    exact hn.symm
  have hI : Complex.I = -Complex.I := hc0.symm.trans hc1
  have him := congrArg Complex.im hI
  norm_num at him

end Witnesses

end MeasureTheory

end
