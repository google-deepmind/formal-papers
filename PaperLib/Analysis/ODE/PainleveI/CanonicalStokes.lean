module

public import PaperLib.Analysis.ODE.PainleveI.RayVolterra

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Canonical Stokes Solutions for the Painlevé I Lax Pair

This module constructs the canonical subdominant solutions $\psi_k(\lambda; x, y, y')$
($k \in \mathbb{Z}$) of the Painlevé I spectral Lax equation
$\partial_\lambda \psi = A(\lambda; x, y, y')\psi$ along the five canonical Stokes rays
$\arg \lambda = 2\pi k / 5$, and establishes their exact periodicity and symmetry properties:

1. **Canonical rays and fourth-root branches (`stokesDir`, `stokesU`)**:
   $\theta_k = 2\pi k / 5$,
   $\tilde u_k(\lambda; y) = e^{3\pi i k / 5} (e^{-i\theta_k}(\lambda+2y))^{1/4}$,
   satisfying $\tilde u_k^4 = \lambda + 2y$, $\tilde u_{k+5} = -\tilde u_k$, and
   $\tilde u_{k+1} = i \tilde u_k$ on the midline ray $\arg \lambda = \theta_k + \pi/5$.
2. **Global canonical solutions (`stokesSolution`) and asymptotic uniqueness
   (`stokesSolution_eq_of_asymp`)**: constructed via the weighted 1-step ray Volterra contraction
   `rayVolterraOp` with weight $w(r) = (R_0 + r)^{5/4}$ and extended globally via `laxFlow`,
   together with periodicity $\psi_{k+5} = -\psi_k$ and five-fold rotational symmetry
   $\psi_k(\zeta; x, \omega^2 y, \omega^3 y') =
   -D_\alpha \psi_{k-2}(\omega^{-2}\zeta; \omega x, y, y')$.

## References

* A. A. Kapaev, *Asymptotic behavior of the solutions of the Painlevé equation of the first
  kind*, *Differential Equations* **24** (1988), no. 10, 1107–1115.
* A. A. Kapaev, *Quasi-linear Stokes phenomenon for the Painlevé first equation*,
  *J. Phys. A: Math. Gen.* **37** (2004), no. 46, 11149–11167,
  DOI: 10.1088/0305-4470/37/46/005 (MR2101869).
* A. S. Fokas, A. R. Its, A. A. Kapaev, and V. Yu. Novokshenov, *Painlevé Transcendents:
  The Riemann–Hilbert Approach*, Mathematical Surveys and Monographs **128**, AMS,
  Providence, RI, 2006, ISBN 978-0-8218-3651-4 (MR2264522).
-/

public section

namespace PaperLib.Analysis.PainleveI

open Complex Filter MeasureTheory Set
open scoped Topology Interval BoundedContinuousFunction

/-! ### 1. Canonical Stokes Directions, Fourth-Root Branches, and Elementary Ray Integrals -/

section StokesGeometry

/-- Canonical Stokes ray angle $\theta_k = 2\pi k / 5$. -/
noncomputable def stokesAngle (k : ℤ) : ℝ := 2 * Real.pi * (k : ℝ) / 5

lemma stokesAngle_def (k : ℤ) : stokesAngle k = 2 * Real.pi * (k : ℝ) / 5 := by rfl

/-- Unit direction $e_k = e^{2\pi i k / 5}$ of the $k$-th canonical Stokes ray. -/
noncomputable def stokesDir (k : ℤ) : ℂ :=
  Complex.exp ((stokesAngle k : ℂ) * Complex.I)

lemma stokesDir_def (k : ℤ) :
    stokesDir k = Complex.exp ((stokesAngle k : ℂ) * Complex.I) := by rfl

lemma norm_stokesDir (k : ℤ) : ‖stokesDir k‖ = 1 := by
  dsimp [stokesDir]
  exact Complex.norm_exp_ofReal_mul_I _

lemma stokesDir_ne_zero (k : ℤ) : stokesDir k ≠ 0 := Complex.exp_ne_zero _

@[simp] lemma stokesDir_zero : stokesDir 0 = 1 := by
  simp [stokesDir, stokesAngle]

lemma stokesDir_add (j k : ℤ) : stokesDir (j + k) = stokesDir j * stokesDir k := by
  dsimp [stokesDir, stokesAngle]
  rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma stokesDir_add_five (k : ℤ) : stokesDir (k + 5) = stokesDir k := by
  rw [stokesDir_add]
  have h5 : stokesDir 5 = 1 := by
    dsimp [stokesDir, stokesAngle]
    have : ((2 * Real.pi * (5 : ℤ) / 5 : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_two_pi_mul_I]
  rw [h5, mul_one]

lemma stokesDir_sub_five (k : ℤ) : stokesDir (k - 5) = stokesDir k := by
  have := stokesDir_add_five (k - 5)
  simpa using this.symm

lemma stokesDir_one : stokesDir 1 = rotOmega := by
  dsimp [stokesDir, stokesAngle]
  rw [rotOmega_def]; congr 1; push_cast; ring

lemma stokesDir_two : stokesDir 2 = rotOmega ^ 2 := by
  have h : (2 : ℤ) = 1 + 1 := rfl
  rw [h, stokesDir_add, stokesDir_one, sq]

/-- Prefactor $e^{3\pi i k / 5}$ of the $k$-th canonical fourth-root branch. -/
noncomputable def stokesUPref (k : ℤ) : ℂ :=
  Complex.exp (((3 * Real.pi * (k : ℝ) / 5 : ℝ) : ℂ) * Complex.I)

lemma stokesUPref_def (k : ℤ) :
    stokesUPref k = Complex.exp (((3 * Real.pi * (k : ℝ) / 5 : ℝ) : ℂ) * Complex.I) := by rfl

lemma norm_stokesUPref (k : ℤ) : ‖stokesUPref k‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma stokesUPref_ne_zero (k : ℤ) : stokesUPref k ≠ 0 := Complex.exp_ne_zero _

lemma stokesUPref_pow_four (k : ℤ) : (stokesUPref k) ^ 4 = stokesDir k := by
  dsimp [stokesUPref, stokesDir, stokesAngle]
  rw [← exp_natCast_mul]
  have h : (4 : ℕ) * (((3 * Real.pi * (k : ℝ) / 5 : ℝ) : ℂ) * Complex.I) =
      (((2 * Real.pi * (k : ℝ) / 5 : ℝ) : ℂ) * Complex.I) +
        (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [h, Complex.exp_add, exp_intCast_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]

lemma stokesUPref_sq_mul_stokesDir_sq (k : ℤ) :
    (stokesUPref k) ^ 2 * (stokesDir k) ^ 2 = 1 := by
  dsimp [stokesUPref, stokesDir, stokesAngle]
  rw [← exp_natCast_mul, ← exp_natCast_mul, ← Complex.exp_add]
  have h : (2 : ℕ) * (((3 * Real.pi * (k : ℝ) / 5 : ℝ) : ℂ) * Complex.I) +
      (2 : ℕ) * (((2 * Real.pi * (k : ℝ) / 5 : ℝ) : ℂ) * Complex.I) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [h, exp_intCast_mul, Complex.exp_two_pi_mul_I, one_zpow]

lemma stokesUPref_add_five (k : ℤ) : stokesUPref (k + 5) = -stokesUPref k := by
  dsimp [stokesUPref]
  have h : (((3 * Real.pi * ((k + 5 : ℤ) : ℝ) / 5 : ℝ) : ℂ) * Complex.I) =
      (((3 * Real.pi * (k : ℝ) / 5 : ℝ) : ℂ) * Complex.I) +
        (Real.pi * Complex.I) + (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_two_pi_mul_I]
  ring

lemma stokesUPref_sub_two (k : ℤ) : stokesUPref (k - 2) = -rotAlpha⁻¹ * stokesUPref k := by
  dsimp [stokesUPref]
  rw [rotAlpha_def, ← Complex.exp_neg]
  have h : (((3 * Real.pi * ((k - 2 : ℤ) : ℝ) / 5 : ℝ) : ℂ) * Complex.I) =
      Real.pi * Complex.I + (-(((Real.pi / 5 : ℝ) : ℂ) * Complex.I)) +
        (((3 * Real.pi * (k : ℝ) / 5 : ℝ) : ℂ) * Complex.I) -
        2 * Real.pi * Complex.I := by push_cast; ring
  rw [h, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one, Complex.exp_add, Complex.exp_add,
    Complex.exp_pi_mul_I]
  ring

/-- Canonical fourth-root branch $\tilde u_k(\lambda; y) =
e^{3\pi i k / 5} \bigl(e_k^{-1}(\lambda + 2y)\bigr)^{1/4}$ for the $k$-th Stokes ray. -/
noncomputable def stokesU (k : ℤ) (y ζ : ℂ) : ℂ :=
  stokesUPref k * ((stokesDir k)⁻¹ * (ζ + 2 * y)) ^ (1 / 4 : ℂ)

lemma stokesU_def (k : ℤ) (y ζ : ℂ) :
    stokesU k y ζ = stokesUPref k * ((stokesDir k)⁻¹ * (ζ + 2 * y)) ^ (1 / 4 : ℂ) := by rfl

lemma stokesU_pow_four (k : ℤ) {y ζ : ℂ} (h : ζ + 2 * y ≠ 0) :
    (stokesU k y ζ) ^ 4 = ζ + 2 * y := by
  dsimp [stokesU]
  rw [mul_pow, stokesUPref_pow_four]
  have hw : (stokesDir k)⁻¹ * (ζ + 2 * y) ≠ 0 :=
    mul_ne_zero (inv_ne_zero (stokesDir_ne_zero k)) h
  have hpow : (((stokesDir k)⁻¹ * (ζ + 2 * y)) ^ (1 / 4 : ℂ)) ^ (4 : ℕ) =
      (stokesDir k)⁻¹ * (ζ + 2 * y) := by
    rw [Complex.cpow_def_of_ne_zero hw, ← exp_natCast_mul]
    have h4 : (4 : ℕ) * (Complex.log ((stokesDir k)⁻¹ * (ζ + 2 * y)) * (1 / 4 : ℂ)) =
        Complex.log ((stokesDir k)⁻¹ * (ζ + 2 * y)) := by push_cast; ring
    rw [h4, Complex.exp_log hw]
  rw [hpow, ← mul_assoc, mul_inv_cancel₀ (stokesDir_ne_zero k), one_mul]

lemma stokesU_ne_zero (k : ℤ) {y ζ : ℂ} (h : ζ + 2 * y ≠ 0) :
    stokesU k y ζ ≠ 0 := by
  intro h0
  have h4 := stokesU_pow_four k h
  rw [h0, zero_pow (by norm_num)] at h4
  exact h h4.symm

lemma norm_stokesU (k : ℤ) (y ζ : ℂ) :
    ‖stokesU k y ζ‖ = ‖ζ + 2 * y‖ ^ (1 / 4 : ℝ) := by
  dsimp [stokesU]
  rw [norm_mul, norm_stokesUPref, one_mul]
  by_cases h0 : ζ + 2 * y = 0
  · rw [h0, mul_zero, Complex.zero_cpow (by norm_num), norm_zero, Real.zero_rpow (by norm_num)]
  · have hw : (stokesDir k)⁻¹ * (ζ + 2 * y) ≠ 0 :=
      mul_ne_zero (inv_ne_zero (stokesDir_ne_zero k)) h0
    rw [Complex.norm_cpow_of_ne_zero hw]
    simp [norm_stokesDir]

lemma stokesU_add_five (k : ℤ) (y ζ : ℂ) :
    stokesU (k + 5) y ζ = -stokesU k y ζ := by
  dsimp [stokesU]
  rw [stokesUPref_add_five, stokesDir_add_five, neg_mul]

lemma stokesU_rot (k : ℤ) (y ζ : ℂ) :
    stokesU (k - 2) y ((rotOmega ^ 2)⁻¹ * ζ) = -rotAlpha⁻¹ * stokesU k (rotOmega ^ 2 * y) ζ := by
  dsimp [stokesU]
  rw [stokesUPref_sub_two]
  have hdir : (stokesDir (k - 2))⁻¹ * ((rotOmega ^ 2)⁻¹ * ζ + 2 * y) =
      (stokesDir k)⁻¹ * (ζ + 2 * (rotOmega ^ 2 * y)) := by
    have hk : stokesDir k = stokesDir (k - 2) * rotOmega ^ 2 := by
      rw [← stokesDir_two, ← stokesDir_add]; congr 1; omega
    rw [hk]; field_simp [rotOmega_ne_zero, stokesDir_ne_zero]
  rw [hdir]; ring

/-- Derivative of `stokesU k y` along a curve $\gamma$ whenever $e_k^{-1}(\gamma(t_0) + 2y)$ lies
in `Complex.slitPlane`. -/
lemma hasDerivAt_stokesU_comp {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    (k : ℤ) (y : ℂ) {γ : 𝕜 → ℂ} {t₀ : 𝕜} {γ' : ℂ}
    (hγ : HasDerivAt γ γ' t₀)
    (hslit : (stokesDir k)⁻¹ * (γ t₀ + 2 * y) ∈ Complex.slitPlane) :
    HasDerivAt (fun t ↦ stokesU k y (γ t))
      (γ' * stokesU k y (γ t₀) / (4 * (γ t₀ + 2 * y))) t₀ := by
  have hw_ne : (stokesDir k)⁻¹ * (γ t₀ + 2 * y) ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hadd_ne : γ t₀ + 2 * y ≠ 0 := fun h0 ↦ hw_ne (by simp [h0])
  have hlin : HasDerivAt (fun t ↦ (stokesDir k)⁻¹ * (γ t + 2 * y)) ((stokesDir k)⁻¹ * γ') t₀ :=
    (hγ.add_const (2 * y)).const_mul (stokesDir k)⁻¹
  have hcpow : HasDerivAt (fun t ↦ ((stokesDir k)⁻¹ * (γ t + 2 * y)) ^ (1 / 4 : ℂ))
      (((1 / 4 : ℂ) * ((stokesDir k)⁻¹ * (γ t₀ + 2 * y)) ^ ((1 / 4 : ℂ) - 1)) *
        ((stokesDir k)⁻¹ * γ')) t₀ := by
    have h1 := ((Complex.hasStrictDerivAt_cpow_const (c := (1 / 4 : ℂ))
      hslit).hasDerivAt.hasFDerivAt.restrictScalars 𝕜).comp_hasDerivAt t₀ hlin
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using h1
  refine (hcpow.const_mul (stokesUPref k)).congr_deriv ?_
  have hsub : ((stokesDir k)⁻¹ * (γ t₀ + 2 * y)) ^ ((1 / 4 : ℂ) - 1) =
      ((stokesDir k)⁻¹ * (γ t₀ + 2 * y)) ^ (1 / 4 : ℂ) / ((stokesDir k)⁻¹ * (γ t₀ + 2 * y)) := by
    rw [Complex.cpow_sub _ _ hw_ne, Complex.cpow_one]
  dsimp [stokesU]
  rw [hsub]
  have hd_ne := stokesDir_ne_zero k
  field_simp

/-- Reverse gauge identity: if $\psi$ solves $\psi' = \gamma' A \psi$, then
$m(t) = e^{\varphi(t)} T(u(t))^{-1} \psi(t)$ solves $m_1' = 2\varphi' m_1 + \gamma' q_+ m_2$
and $m_2' = \gamma' q_- m_1$. -/
lemma hasDerivAt_lax_gauge_ode_inv {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    {x y yp ypp : ℂ} (hpi : ypp = 6 * y ^ 2 - x)
    {γ u φ : 𝕜 → ℂ} {ψ : 𝕜 → ℂ × ℂ} {t₀ : 𝕜} {γ' : ℂ}
    (hu_ne : u t₀ ≠ 0) (hu4 : (u t₀) ^ 4 = γ t₀ + 2 * y)
    (hu : HasDerivAt u (γ' * u t₀ / (4 * (γ t₀ + 2 * y))) t₀)
    (hφ : HasDerivAt φ (γ' * laxPhaseDeriv y ypp (u t₀) (γ t₀)) t₀)
    (hψ : HasDerivAt ψ (γ' • laxA x y yp (γ t₀) (ψ t₀)) t₀) :
    let m : 𝕜 → ℂ × ℂ := fun t ↦ Complex.exp (φ t) • laxGaugeTInv (u t) (ψ t)
    HasDerivAt (fun t ↦ (m t).1)
      (γ' * (2 * laxPhaseDeriv y ypp (u t₀) (γ t₀) * (m t₀).1 +
        laxQPlus y yp ypp (u t₀) (γ t₀) * (m t₀).2)) t₀ ∧
    HasDerivAt (fun t ↦ (m t).2)
      (γ' * (laxQMinus y yp ypp (u t₀) (γ t₀) * (m t₀).1)) t₀ := by
  intro m
  have hw_ne : γ t₀ + 2 * y ≠ 0 := by rw [← hu4]; exact pow_ne_zero 4 hu_ne
  have h2ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hψ1 : HasDerivAt (fun t ↦ (ψ t).1) (γ' * (laxA x y yp (γ t₀) (ψ t₀)).1) t₀ :=
    (ContinuousLinearMap.fst 𝕜 ℂ ℂ).hasFDerivAt.comp_hasDerivAt t₀ hψ
  have hψ2 : HasDerivAt (fun t ↦ (ψ t).2) (γ' * (laxA x y yp (γ t₀) (ψ t₀)).2) t₀ :=
    (ContinuousLinearMap.snd 𝕜 ℂ ℂ).hasFDerivAt.comp_hasDerivAt t₀ hψ
  have hexp : HasDerivAt (fun t ↦ Complex.exp (φ t))
      (Complex.exp (φ t₀) * (γ' * laxPhaseDeriv y ypp (u t₀) (γ t₀))) t₀ := hφ.cexp
  have hu_inv : HasDerivAt (fun t ↦ (u t)⁻¹)
      (-(γ' * u t₀ / (4 * (γ t₀ + 2 * y))) / (u t₀) ^ 2) t₀ := hu.inv hu_ne
  have h4 : γ t₀ = (u t₀) ^ 4 - 2 * y := eq_sub_of_add_eq hu4.symm
  constructor
  · have heq1 : (fun t ↦ (m t).1) = fun t ↦
        Complex.exp (φ t) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          ((u t)⁻¹ * (ψ t).1 + u t * (ψ t).2)) := by
      funext t; simp [m, laxGaugeTInv_def]
    rw [heq1]
    have hd := hexp.mul (((hu_inv.mul hψ1).add (hu.mul hψ2)).const_mul
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹))
    refine hd.congr_deriv ?_
    simp only [m, Prod.smul_fst, Prod.smul_snd, Pi.mul_apply, Pi.add_apply, smul_eq_mul,
      laxA_def, laxGaugeTInv_def, laxPhaseDeriv_def, laxQPlus_def]
    subst hpi; field_simp; rw [h4]; ring
  · have heq2 : (fun t ↦ (m t).2) = fun t ↦
        Complex.exp (φ t) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          ((u t)⁻¹ * (ψ t).1 - u t * (ψ t).2)) := by
      funext t; simp [m, laxGaugeTInv_def]
    rw [heq2]
    have hd := hexp.mul (((hu_inv.mul hψ1).sub (hu.mul hψ2)).const_mul
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹))
    refine hd.congr_deriv ?_
    simp only [m, Prod.smul_fst, Pi.mul_apply, Pi.sub_apply, smul_eq_mul,
      laxA_def, laxGaugeTInv_def, laxPhaseDeriv_def, laxQMinus_def]
    subst hpi; field_simp; rw [h4]; ring

/-- Gauge matrix identity $T(i u)(n_1, n_2) = i \cdot T(u)(n_2, n_1)$. -/
lemma laxGaugeT_I_mul (u : ℂ) (n : ℂ × ℂ) :
    laxGaugeT (Complex.I * u) n = Complex.I • laxGaugeT u (n.2, n.1) := by
  ext
  · simp only [laxGaugeT_def, Prod.smul_fst, smul_eq_mul]; ring
  · simp only [laxGaugeT_def, Prod.smul_snd, smul_eq_mul, mul_inv, Complex.inv_I]; ring

/-- Relation $\tilde u_{k+1}(\zeta; y) = i \tilde u_k(\zeta; y)$ at the midline point
$\zeta = R e^{i(\theta_k + \pi/5)}$ whenever $\|2y\| < R / 4$. -/
lemma stokesU_midline (k : ℤ) {y : ℂ} {R : ℝ} (hR : 0 < R) (hy : ‖2 * y‖ < R / 4) :
    let ζ : ℂ := (R : ℂ) * Complex.exp (((stokesAngle k + Real.pi / 5 : ℝ) : ℂ) * Complex.I)
    stokesU (k + 1) y ζ = Complex.I * stokesU k y ζ := by
  intro ζ
  let w : ℂ := (stokesDir k)⁻¹ * (ζ + 2 * y)
  have hw_eq : w = (R : ℂ) * Complex.exp (((Real.pi / 5 : ℝ) : ℂ) * Complex.I) +
      (stokesDir k)⁻¹ * (2 * y) := by
    dsimp [w, ζ, stokesDir, stokesAngle]
    rw [mul_add]
    congr 1
    calc (Complex.exp (↑(2 * Real.pi * ↑k / 5) * Complex.I))⁻¹ *
          ((R : ℂ) * Complex.exp (↑(2 * Real.pi * ↑k / 5 + Real.pi / 5) * Complex.I))
      _ = (R : ℂ) * (Complex.exp (-(↑(2 * Real.pi * ↑k / 5) * Complex.I)) *
          Complex.exp (↑(2 * Real.pi * ↑k / 5 + Real.pi / 5) * Complex.I)) := by
            rw [← Complex.exp_neg]; ring
      _ = (R : ℂ) * Complex.exp (↑(Real.pi / 5) * Complex.I) := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
  have hcos_gt : (1 / 2 : ℝ) < Real.cos (Real.pi / 5) := by
    have h1 : Real.cos (Real.pi / 3) < Real.cos (Real.pi / 5) :=
      Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
    rwa [Real.cos_pi_div_three] at h1
  have hsin_gt : (1 / 2 : ℝ) < Real.sin (Real.pi / 5) := by
    have h1 : Real.sin (Real.pi / 6) < Real.sin (Real.pi / 5) :=
      Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
    rwa [Real.sin_pi_div_six] at h1
  have hpert_le : ‖(stokesDir k)⁻¹ * (2 * y)‖ < R / 4 := by
    rw [norm_mul, norm_inv, norm_stokesDir, inv_one, one_mul]; exact hy
  have hw_re : 0 < w.re := by
    rw [hw_eq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.exp_ofReal_mul_I_re]
    have h1 := neg_abs_le ((stokesDir k)⁻¹ * (2 * y)).re
    have h2 := Complex.abs_re_le_norm ((stokesDir k)⁻¹ * (2 * y))
    nlinarith
  have hw_im : 0 < w.im := by
    rw [hw_eq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.exp_ofReal_mul_I_im]
    have h1 := neg_abs_le ((stokesDir k)⁻¹ * (2 * y)).im
    have h2 := Complex.abs_im_le_norm ((stokesDir k)⁻¹ * (2 * y))
    nlinarith
  have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_re
  have hw_arg_pos : 0 < w.arg := by
    refine lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hw_im.le) fun h0 ↦ ?_
    have h1 := congrArg Complex.im (Complex.norm_mul_exp_arg_mul_I w)
    rw [← h0] at h1; simp at h1; linarith
  have hw_arg_lt : w.arg < Real.pi / 2 := (Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hw_re))
  let rot : ℂ := Complex.exp (((-(2 * Real.pi / 5) : ℝ) : ℂ) * Complex.I)
  have hw1_eq : (stokesDir (k + 1))⁻¹ * (ζ + 2 * y) = rot * w := by
    dsimp [w, rot]
    rw [stokesDir_add, mul_inv, mul_comm (stokesDir k)⁻¹ (stokesDir 1)⁻¹, mul_assoc]
    congr 1
    dsimp [stokesDir, stokesAngle]
    rw [← Complex.exp_neg]; congr 1; push_cast; ring
  have hw1_ne : rot * w ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) hw_ne
  have hlog_eq : Complex.log (rot * w) =
      Complex.log w + ((-(2 * Real.pi / 5) : ℝ) : ℂ) * Complex.I := by
    have hnorm : ‖rot * w‖ = ‖w‖ := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have harg : (rot * w).arg = w.arg - 2 * Real.pi / 5 := by
      have h1 : rot * w =
          (‖w‖ : ℂ) * Complex.exp (((w.arg - 2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) := by
        nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I w]
        dsimp [rot]
        rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
      rw [h1, Complex.arg_ofReal_mul (norm_pos_iff.mpr hw_ne) _, Complex.exp_mul_I]
      exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [Complex.log, Complex.log, hnorm, harg]
    push_cast; ring
  dsimp [stokesU]
  rw [hw1_eq, Complex.cpow_def_of_ne_zero hw1_ne, Complex.cpow_def_of_ne_zero hw_ne, hlog_eq,
    add_mul, Complex.exp_add]
  have hpref : stokesUPref (k + 1) *
      Complex.exp (((-(2 * Real.pi / 5) : ℝ) : ℂ) * Complex.I * (1 / 4 : ℂ)) =
      Complex.I * stokesUPref k := by
    dsimp [stokesUPref]
    have hI : Complex.I = Complex.exp ((Real.pi / 2 : ℂ) * Complex.I) :=
      Complex.exp_pi_div_two_mul_I.symm
    conv_rhs => lhs; rw [hI]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  calc stokesUPref (k + 1) *
        (Complex.exp (Complex.log w * (1 / 4 : ℂ)) *
          Complex.exp (((-(2 * Real.pi / 5) : ℝ) : ℂ) * Complex.I * (1 / 4 : ℂ)))
    _ = (stokesUPref (k + 1) *
          Complex.exp (((-(2 * Real.pi / 5) : ℝ) : ℂ) * Complex.I * (1 / 4 : ℂ))) *
        Complex.exp (Complex.log w * (1 / 4 : ℂ)) := by ring
    _ = Complex.I * (stokesUPref k * Complex.exp (Complex.log w * (1 / 4 : ℂ))) := by
      rw [hpref]; ring

/-- Exact improper power integral $\int_0^\infty (a + s)^{-p}\,ds = a^{1-p} / (p - 1)$
for $a > 0$ and $p > 1$. -/
lemma integral_Ioi_add_rpow_neg {a p : ℝ} (ha : 0 < a) (hp : 1 < p) :
    IntegrableOn (fun s : ℝ ↦ (a + s) ^ (-p)) (Ioi 0) ∧
    ∫ s in Ioi (0 : ℝ), (a + s) ^ (-p) = a ^ (1 - p) / (p - 1) := by
  have hd : ∀ s ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -(a + t) ^ (1 - p) / (p - 1)) ((a + s) ^ (-p)) s := by
    intro s hs
    have hpos : 0 < a + s := by linarith [hs.out]
    have h1 : HasDerivAt (fun t : ℝ ↦ a + t) 1 s := (hasDerivAt_id s).const_add a
    have h2 := (h1.rpow_const (p := 1 - p) (Or.inl hpos.ne')).neg.div_const (p - 1)
    refine h2.congr_deriv ?_
    have h1p : p - 1 ≠ 0 := by linarith
    have hexp : (1 - p) - 1 = -p := by ring
    rw [hexp]; field_simp [h1p]; ring
  have hlim : Tendsto (fun t : ℝ ↦ -(a + t) ^ (1 - p) / (p - 1)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ (a + t) ^ (1 - p)) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop (by linarith : 0 < p - 1)).comp
        (tendsto_atTop_add_const_left atTop a tendsto_id)
      refine h.congr fun t ↦ ?_
      dsimp only [Function.comp_def, id_eq]
      congr 1; ring
    simpa using h0.neg.div_const (p - 1)
  have hint : IntegrableOn (fun s : ℝ ↦ (a + s) ^ (-p)) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' hd
      (fun s hs ↦ Real.rpow_nonneg (by linarith [hs.out]) _) hlim
  refine ⟨hint, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim]
  simp; ring

/-- Exact improper exponential integral $\int_r^\infty e^{-c (s - r)}\,ds = 1 / c$ for $c > 0$. -/
lemma integral_Ioi_exp_neg_sub {c r : ℝ} (hc : 0 < c) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-c * (s - r))) (Ioi r) ∧
    ∫ s in Ioi r, Real.exp (-c * (s - r)) = 1 / c := by
  have hd : ∀ s ∈ Ici r,
      HasDerivAt (fun t : ℝ ↦ -(Real.exp (-c * (t - r)) / c)) (Real.exp (-c * (s - r))) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ ↦ -c * (t - r)) (-c) s := by
      simpa using ((hasDerivAt_id s).sub_const r).const_mul (-c)
    refine ((h1.exp.div_const c).neg).congr_deriv ?_
    field_simp [hc.ne']
  have hlim : Tendsto (fun t : ℝ ↦ -(Real.exp (-c * (t - r)) / c)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-c * (t - r))) atTop (𝓝 0) := by
      have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_atTop_add_const_right atTop (-r) tendsto_id).const_mul_atTop hc)
      refine h.congr fun t ↦ ?_
      dsimp only [Function.comp_def, id_eq]; congr 1; ring
    simpa using (h0.div_const c).neg
  have hint : IntegrableOn (fun s : ℝ ↦ Real.exp (-c * (s - r))) (Ioi r) :=
    integrableOn_Ioi_deriv_of_nonneg' hd (fun s _ ↦ (Real.exp_pos _).le) hlim
  refine ⟨hint, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim]
  simp

/-- Exponential moment bound $\int_r^\infty (s - r) e^{-c (s - r)}\,ds = 1 / c^2$ for $c > 0$. -/
lemma integral_Ioi_mul_exp_neg_sub {c r : ℝ} (hc : 0 < c) :
    IntegrableOn (fun s : ℝ ↦ (s - r) * Real.exp (-c * (s - r))) (Ioi r) ∧
    ∫ s in Ioi r, (s - r) * Real.exp (-c * (s - r)) = 1 / c ^ 2 := by
  have hd : ∀ s ∈ Ici r,
      HasDerivAt (fun t : ℝ ↦ -((t - r) / c + 1 / c ^ 2) * Real.exp (-c * (t - r)))
        ((s - r) * Real.exp (-c * (s - r))) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ ↦ -((t - r) / c + 1 / c ^ 2)) (-(1 / c)) s := by
      have ha : HasDerivAt (fun t : ℝ ↦ (t - r) / c + 1 / c ^ 2) (1 / c) s := by
        simpa using ((hasDerivAt_id s).sub_const r).div_const c |>.add_const (1 / c ^ 2)
      exact ha.neg
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-c * (t - r)))
        (Real.exp (-c * (s - r)) * (-c)) s := by
      have ha : HasDerivAt (fun t : ℝ ↦ -c * (t - r)) (-c) s := by
        simpa using ((hasDerivAt_id s).sub_const r).const_mul (-c)
      exact ha.exp
    refine (h1.mul h2).congr_deriv ?_
    field_simp [hc.ne']; ring
  have hlim : Tendsto (fun t : ℝ ↦ -((t - r) / c + 1 / c ^ 2) * Real.exp (-c * (t - r)))
      atTop (𝓝 0) := by
    have hre1 : Tendsto (fun t : ℝ ↦ (t - r) * Real.exp (-c * (t - r))) atTop (𝓝 0) := by
      have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        ((tendsto_atTop_add_const_right atTop (-r) tendsto_id).const_mul_atTop hc)).div_const c
      rw [zero_div] at h
      refine h.congr fun t ↦ ?_
      dsimp only [Function.comp_def, id_eq]
      rw [pow_one, show -(c * (t + -r)) = -c * (t - r) by ring]
      field_simp [hc.ne']; ring
    have hre0 : Tendsto (fun t : ℝ ↦ Real.exp (-c * (t - r))) atTop (𝓝 0) := by
      have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_atTop_add_const_right atTop (-r) tendsto_id).const_mul_atTop hc)
      refine h.congr fun t ↦ ?_
      dsimp only [Function.comp_def, id_eq]; congr 1; ring
    have hsum : Tendsto (fun t : ℝ ↦
        -(((t - r) * Real.exp (-c * (t - r))) / c + (1 / c ^ 2) * Real.exp (-c * (t - r))))
        atTop (𝓝 0) := by
      have h := ((hre1.div_const c).add (hre0.const_mul (1 / c ^ 2))).neg
      rwa [zero_div, mul_zero, add_zero, neg_zero] at h
    refine hsum.congr fun t ↦ by ring
  have hint : IntegrableOn (fun s : ℝ ↦ (s - r) * Real.exp (-c * (s - r))) (Ioi r) :=
    integrableOn_Ioi_deriv_of_nonneg' hd
      (fun s hs ↦ mul_nonneg (sub_nonneg.mpr hs.out.le) (Real.exp_pos _).le) hlim
  refine ⟨hint, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim]
  simp

end StokesGeometry

/-! ### 2. Canonical Stokes Ray Contraction and Global Solution `stokesSolution` -/

section CanonicalSolution

/-- Lower bound on the radius $R_0$ along any Stokes ray $\lambda(r) = (R_0 + r) e_k$ guaranteeing
strict phase monotonicity, uniform potential bounds, and contraction norm $\le 1/2$ for the
weighted ray Volterra operator with weight $w(r) = (R_0 + r)^{5/4}$. -/
noncomputable def stokesRadius (x y yp : ℂ) : ℝ :=
  max 16 (max (16 * ‖y‖ + 1)
    (max (4 * (‖6 * y ^ 2 - x‖ + 1))
      ((32 * (‖yp‖ + ‖6 * y ^ 2 - x‖ + 2)) ^ (4 : ℕ))))

lemma stokesRadius_def (x y yp : ℂ) :
    stokesRadius x y yp = max 16 (max (16 * ‖y‖ + 1)
      (max (4 * (‖6 * y ^ 2 - x‖ + 1))
        ((32 * (‖yp‖ + ‖6 * y ^ 2 - x‖ + 2)) ^ (4 : ℕ)))) := by rfl

lemma stokesRadius_ge_16 (x y yp : ℂ) : 16 ≤ stokesRadius x y yp := le_max_left _ _

lemma stokesRadius_pos (x y yp : ℂ) : 0 < stokesRadius x y yp :=
  lt_of_lt_of_le (by norm_num) (stokesRadius_ge_16 x y yp)

/-- Phase-derivative lower bound along the ray $\lambda(r) = (R_0 + r) e_k$:
for $R_0 \ge \mathrm{stokesRadius}(x, y, y')$ and $r \ge 0$,
$\mathrm{Re}(e_k \Phi'(\tilde u_k(\lambda(r)), \lambda(r))) \ge (R_0 + r)^{3/2}$. -/
lemma stokes_ray_phaseDeriv_re_ge (k : ℤ) {x y yp : ℂ} {R₀ : ℝ}
    (hR₀ : stokesRadius x y yp ≤ R₀) {r : ℝ} (hr : 0 ≤ r) :
    let ζ : ℂ := ((R₀ + r : ℝ) : ℂ) * stokesDir k
    (R₀ + r) ^ (3 / 2 : ℝ) ≤
      (stokesDir k * laxPhaseDeriv y (6 * y ^ 2 - x) (stokesU k y ζ) ζ).re := by
  intro ζ
  have h16 : 16 ≤ R₀ := le_trans (stokesRadius_ge_16 x y yp) hR₀
  have h16y : 16 * ‖y‖ + 1 ≤ R₀ :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR₀
  have hypp_bd : 4 * (‖6 * y ^ 2 - x‖ + 1) ≤ R₀ :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hR₀
  set ρ : ℝ := R₀ + r
  have hρ_ge : 16 ≤ ρ := by linarith
  have hρ_pos : 0 < ρ := by linarith
  -- Write e_k⁻¹ (ζ + 2y) = ρ (1 + δ) with ‖δ‖ ≤ 1/8
  let δ : ℂ := (stokesDir k)⁻¹ * (2 * y) / (ρ : ℂ)
  have hδ_le : ‖δ‖ ≤ 1 / 8 := by
    dsimp [δ]
    rw [norm_div, norm_mul, norm_inv, norm_stokesDir, inv_one, one_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ_pos,
      div_le_iff₀ hρ_pos]
    linarith
  have hw_eq : (stokesDir k)⁻¹ * (ζ + 2 * y) = (ρ : ℂ) * (1 + δ) := by
    dsimp [ζ, δ]
    have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ_pos.ne'
    have hdne := stokesDir_ne_zero k
    field_simp; ring
  have h1δ_re : (7 / 8 : ℝ) ≤ (1 + δ).re := by
    rw [Complex.add_re, Complex.one_re]
    have := neg_abs_le δ.re
    have := Complex.abs_re_le_norm δ
    linarith
  have h1δ_ne : 1 + δ ≠ 0 := fun h0 ↦ by simp [h0] at h1δ_re; linarith
  have hρ_ne : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ_pos.ne'
  have hadd_ne : ζ + 2 * y ≠ 0 := by
    intro h0; have := hw_eq; rw [h0, mul_zero] at this
    exact mul_ne_zero hρ_ne h1δ_ne this.symm
  -- u^2 = (stokesUPref k)^2 * ρ^(1/2) * (1 + δ)^(1/2)
  have hu2_eq : (stokesU k y ζ) ^ 2 =
      (stokesUPref k) ^ 2 * ((ρ ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (1 + δ) ^ (1 / 2 : ℂ) := by
    dsimp [stokesU]
    rw [mul_pow, hw_eq]
    have hlog : Complex.log ((ρ : ℂ) * (1 + δ)) = Complex.log (ρ : ℂ) + Complex.log (1 + δ) := by
      rw [Complex.log_ofReal_mul hρ_pos h1δ_ne, Complex.ofReal_log hρ_pos.le]
    have hpow2 : (((ρ : ℂ) * (1 + δ)) ^ (1 / 4 : ℂ)) ^ (2 : ℕ) =
        ((ρ ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (1 + δ) ^ (1 / 2 : ℂ) := by
      rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hρ_ne h1δ_ne), ← exp_natCast_mul, hlog]
      have h1 : (2 : ℕ) * ((Complex.log (ρ : ℂ) + Complex.log (1 + δ)) * (1 / 4 : ℂ)) =
          Complex.log (ρ : ℂ) * (1 / 2 : ℂ) + Complex.log (1 + δ) * (1 / 2 : ℂ) := by
        push_cast; ring
      rw [h1, Complex.exp_add, ← Complex.cpow_def_of_ne_zero hρ_ne,
        ← Complex.cpow_def_of_ne_zero h1δ_ne, Complex.ofReal_cpow hρ_pos.le]
      norm_num
    rw [hpow2]; ring
  -- Bound ‖(1 + δ)^(1/2) - 1‖ ≤ ‖δ‖ ≤ 1/8 via ((1+δ)^(1/2) - 1)((1+δ)^(1/2) + 1) = δ
  have hsqrt_sq : ((1 + δ) ^ (1 / 2 : ℂ)) ^ 2 = 1 + δ := by
    rw [Complex.cpow_def_of_ne_zero h1δ_ne, ← exp_natCast_mul]
    have : (2 : ℕ) * (Complex.log (1 + δ) * (1 / 2 : ℂ)) = Complex.log (1 + δ) := by
      push_cast; ring
    rw [this, Complex.exp_log h1δ_ne]
  have hsqrt_re_pos : 0 < ((1 + δ) ^ (1 / 2 : ℂ)).re := by
    have harg : |((1 + δ).arg)| < Real.pi / 2 := abs_lt.mpr
      ⟨by linarith [Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl (by linarith : 0 < (1 + δ).re))],
       Complex.arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith : 0 < (1 + δ).re))⟩
    rw [Complex.cpow_def_of_ne_zero h1δ_ne, Complex.log, add_mul, Complex.exp_add,
      Complex.mul_re]
    have h1 : (Complex.exp ((Real.log ‖1 + δ‖ : ℂ) * (1 / 2 : ℂ))).im = 0 := by
      rw [show (Real.log ‖1 + δ‖ : ℂ) * (1 / 2 : ℂ) = ((Real.log ‖1 + δ‖ / 2 : ℝ) : ℂ) by
        push_cast; ring, ← Complex.ofReal_exp, Complex.ofReal_im]
    have h2 : 0 < (Complex.exp ((Real.log ‖1 + δ‖ : ℂ) * (1 / 2 : ℂ))).re := by
      rw [show (Real.log ‖1 + δ‖ : ℂ) * (1 / 2 : ℂ) = ((Real.log ‖1 + δ‖ / 2 : ℝ) : ℂ) by
        push_cast; ring, ← Complex.ofReal_exp, Complex.ofReal_re]
      exact Real.exp_pos _
    have h3 : 0 < (Complex.exp (((1 + δ).arg : ℂ) * Complex.I * (1 / 2 : ℂ))).re := by
      rw [show ((1 + δ).arg : ℂ) * Complex.I * (1 / 2 : ℂ) =
          ((((1 + δ).arg / 2 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_ofReal_mul_I_re]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, (abs_lt.mp harg).1],
        by linarith [Real.pi_pos, (abs_lt.mp harg).2]⟩
    rw [h1, zero_mul, sub_zero]
    exact mul_pos h2 h3
  have hsqrt_diff : ‖(1 + δ) ^ (1 / 2 : ℂ) - 1‖ ≤ 1 / 8 := by
    have hprod : ((1 + δ) ^ (1 / 2 : ℂ) - 1) * ((1 + δ) ^ (1 / 2 : ℂ) + 1) = δ := by
      linear_combination hsqrt_sq
    have hge1 : (1 : ℝ) ≤ ‖(1 + δ) ^ (1 / 2 : ℂ) + 1‖ := by
      have hre : (1 : ℝ) ≤ ((1 + δ) ^ (1 / 2 : ℂ) + 1).re := by simp; linarith
      exact hre.trans (Complex.re_le_norm _)
    have hnorm := congrArg norm hprod
    rw [norm_mul] at hnorm
    have h1 : ‖(1 + δ) ^ (1 / 2 : ℂ) - 1‖ * 1 ≤ ‖δ‖ := by
      rw [← hnorm]; exact mul_le_mul_of_nonneg_left hge1 (norm_nonneg _)
    linarith
  -- Compute e_k * laxPhaseDeriv = 2 ρ^(3/2) * (1 + δ)^(1/2) * (1 - δ/2) + e_k * y'' / (2 u^2)
  have hterm1 : stokesDir k * (2 * (stokesU k y ζ) ^ 2 * (ζ - y)) =
      ((2 * ρ ^ (3 / 2 : ℝ) : ℝ) : ℂ) * ((1 + δ) ^ (1 / 2 : ℂ) * (1 - δ / 2)) := by
    have hζy : ζ - y = (ρ : ℂ) * stokesDir k * (1 - δ / 2) := by
      dsimp [ζ, δ]; field_simp [stokesDir_ne_zero k]; ring
    have hpow32 : ((ρ ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (ρ : ℂ) = ((ρ ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1
      calc ρ ^ (1 / 2 : ℝ) * ρ = ρ ^ (1 / 2 : ℝ) * ρ ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = ρ ^ (1 / 2 + 1 : ℝ) := (Real.rpow_add hρ_pos _ _).symm
        _ = ρ ^ (3 / 2 : ℝ) := by norm_num
    rw [hu2_eq, hζy]
    have h1 := stokesUPref_sq_mul_stokesDir_sq k
    calc stokesDir k * (2 * ((stokesUPref k) ^ 2 * ((ρ ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
            (1 + δ) ^ (1 / 2 : ℂ)) * ((ρ : ℂ) * stokesDir k * (1 - δ / 2)))
      _ = 2 * ((stokesUPref k) ^ 2 * (stokesDir k) ^ 2) *
            (((ρ ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (ρ : ℂ)) *
            ((1 + δ) ^ (1 / 2 : ℂ) * (1 - δ / 2)) := by ring
      _ = ((2 * ρ ^ (3 / 2 : ℝ) : ℝ) : ℂ) * ((1 + δ) ^ (1 / 2 : ℂ) * (1 - δ / 2)) := by
        rw [h1, hpow32]; push_cast; ring
  have hprod_re : (3 / 4 : ℝ) ≤ ((1 + δ) ^ (1 / 2 : ℂ) * (1 - δ / 2)).re := by
    let s := (1 + δ) ^ (1 / 2 : ℂ) - 1
    have hdec : (1 + δ) ^ (1 / 2 : ℂ) * (1 - δ / 2) - 1 = s - δ / 2 - s * (δ / 2) := by
      dsimp [s]; ring
    have hbd : ‖(1 + δ) ^ (1 / 2 : ℂ) * (1 - δ / 2) - 1‖ ≤ 1 / 4 := by
      rw [hdec]
      have hs : ‖s‖ ≤ 1 / 8 := hsqrt_diff
      have hd2 : ‖δ / 2‖ ≤ 1 / 16 := by
        rw [norm_div, Complex.norm_ofNat]; linarith
      calc ‖s - δ / 2 - s * (δ / 2)‖
        _ ≤ ‖s - δ / 2‖ + ‖s * (δ / 2)‖ := norm_sub_le _ _
        _ ≤ ‖s‖ + ‖δ / 2‖ + ‖s‖ * ‖δ / 2‖ := by
          rw [norm_mul]; gcongr; exact norm_sub_le _ _
        _ ≤ 1 / 8 + 1 / 16 + (1 / 8) * (1 / 16) := by nlinarith [norm_nonneg s, norm_nonneg (δ / 2)]
        _ ≤ 1 / 4 := by norm_num
    have h1 := neg_abs_le ((1 + δ) ^ (1 / 2 : ℂ) * (1 - δ / 2) - 1).re
    have h2 := Complex.abs_re_le_norm ((1 + δ) ^ (1 / 2 : ℂ) * (1 - δ / 2) - 1)
    simp only [Complex.sub_re, Complex.one_re] at h1 h2
    linarith
  -- Bound second term ‖e_k * y'' / (2 u^2)‖ ≤ (1/2) ρ^(3/2)
  have hnorm_u2 : (1 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ) ≤ ‖(stokesU k y ζ) ^ 2‖ := by
    rw [norm_pow, norm_stokesU, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    have hadd_norm : (1 / 2 : ℝ) * ρ ≤ ‖ζ + 2 * y‖ := by
      have h1 : ‖ζ‖ = ρ := by
        dsimp [ζ]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ_pos,
          norm_stokesDir, mul_one]
      have h2 := norm_sub_norm_le ζ (-(2 * y))
      rw [h1, sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_ofNat] at h2
      linarith
    have hpow_le : ((1 / 2 : ℝ) * ρ) ^ (1 / 2 : ℝ) ≤ ‖ζ + 2 * y‖ ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hadd_norm (by norm_num)
    have hhalf : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
      have : (1 / 2 : ℝ) ^ (1 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      simpa using this
    calc (1 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ)
      _ ≤ (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hhalf (Real.rpow_nonneg hρ_pos.le _)
      _ = ((1 / 2 : ℝ) * ρ) ^ (1 / 2 : ℝ) := (Real.mul_rpow (by norm_num) hρ_pos.le).symm
      _ ≤ ‖ζ + 2 * y‖ ^ (1 / 2 : ℝ) := hpow_le
      _ = ‖ζ + 2 * y‖ ^ ((1 / 4 : ℝ) * (2 : ℕ)) := by norm_num
  have hterm2_bd : ‖stokesDir k * ((6 * y ^ 2 - x) / (2 * (stokesU k y ζ) ^ 2))‖ ≤
      (1 / 2 : ℝ) * ρ ^ (3 / 2 : ℝ) := by
    rw [norm_mul, norm_stokesDir, one_mul, norm_div, norm_mul, Complex.norm_ofNat]
    have hden : ρ ^ (1 / 2 : ℝ) ≤ 2 * ‖(stokesU k y ζ) ^ 2‖ := by linarith
    have hden_pos : 0 < ρ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hρ_pos _
    calc ‖6 * y ^ 2 - x‖ / (2 * ‖(stokesU k y ζ) ^ 2‖)
      _ ≤ ‖6 * y ^ 2 - x‖ / ρ ^ (1 / 2 : ℝ) :=
        div_le_div_of_nonneg_left (norm_nonneg _) hden_pos hden
      _ ≤ (ρ / 4) / ρ ^ (1 / 2 : ℝ) := by
        gcongr; linarith
      _ = (1 / 4 : ℝ) * ρ ^ (1 / 2 : ℝ) := by
        rw [div_div, mul_comm 4, ← div_div]
        have h1 : ρ / ρ ^ (1 / 2 : ℝ) = ρ ^ (1 / 2 : ℝ) := by
          nth_rw 1 [← Real.rpow_one ρ]
          rw [← Real.rpow_sub hρ_pos]; norm_num
        rw [h1]; ring
      _ ≤ (1 / 2 : ℝ) * ρ ^ (3 / 2 : ℝ) := by
        have hle : ρ ^ (1 / 2 : ℝ) ≤ ρ ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        nlinarith [Real.rpow_pos_of_pos hρ_pos (1 / 2 : ℝ)]
  -- Combine both terms
  rw [laxPhaseDeriv_def, mul_add, hterm1, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  have h1 := neg_abs_le (stokesDir k * ((6 * y ^ 2 - x) / (2 * (stokesU k y ζ) ^ 2))).re
  have h2 := Complex.abs_re_le_norm (stokesDir k * ((6 * y ^ 2 - x) / (2 * (stokesU k y ζ) ^ 2)))
  nlinarith [Real.rpow_pos_of_pos hρ_pos (3 / 2 : ℝ)]

private lemma stokesRay_mem_slitPlane (k : ℤ) {y : ℂ} {R₀ t : ℝ}
    (h16y : 16 * ‖y‖ + 1 ≤ R₀) (ht : 0 ≤ t) :
    (stokesDir k)⁻¹ * ((((R₀ + t : ℝ) : ℂ) * stokesDir k) + 2 * y) ∈ Complex.slitPlane := by
  left
  have hre : ((stokesDir k)⁻¹ * ((((R₀ + t : ℝ) : ℂ) * stokesDir k) + 2 * y)).re =
      (R₀ + t) + ((stokesDir k)⁻¹ * (2 * y)).re := by
    have hd := stokesDir_ne_zero k
    rw [mul_add, ← mul_assoc, mul_comm (stokesDir k)⁻¹, mul_assoc, inv_mul_cancel₀ hd, mul_one,
      Complex.add_re, Complex.ofReal_re]
  rw [hre]
  have h1 := neg_abs_le ((stokesDir k)⁻¹ * (2 * y)).re
  have h2 := Complex.abs_re_le_norm ((stokesDir k)⁻¹ * (2 * y))
  have h3 : ‖(stokesDir k)⁻¹ * (2 * y)‖ = 2 * ‖y‖ := by
    rw [norm_mul, norm_inv, norm_stokesDir, inv_one, one_mul, norm_mul, Complex.norm_ofNat]
  linarith [norm_nonneg y]

/-- Exponential phase decay bound along the ray $\lambda(r) = (R_0 + r) e_k$:
for $R_0 \ge \mathrm{stokesRadius}(x, y, y')$ and $0 \le r \le s$,
$\mathrm{Re}(\varphi(r) - \varphi(s)) \le -(R_0 + r)^{3/2} (s - r)$. -/
lemma stokes_ray_phase_re_sub_le (k : ℤ) {x y yp : ℂ} {R₀ : ℝ}
    (hR₀ : stokesRadius x y yp ≤ R₀) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    let φ : ℝ → ℂ := fun t ↦
      laxPhase y (6 * y ^ 2 - x) (stokesU k y (((R₀ + t : ℝ) : ℂ) * stokesDir k))
        (((R₀ + t : ℝ) : ℂ) * stokesDir k)
    (φ r).re - (φ s).re ≤ -((R₀ + r) ^ (3 / 2 : ℝ) * (s - r)) := by
  intro φ
  have h16 : 16 ≤ R₀ := le_trans (stokesRadius_ge_16 x y yp) hR₀
  have h16y : 16 * ‖y‖ + 1 ≤ R₀ :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR₀
  have hslit : ∀ t : ℝ, 0 ≤ t →
      (stokesDir k)⁻¹ * ((((R₀ + t : ℝ) : ℂ) * stokesDir k) + 2 * y) ∈ Complex.slitPlane :=
    fun t ht ↦ stokesRay_mem_slitPlane k h16y ht
  have hd : ∀ t ∈ Icc r s,
      HasDerivAt (fun τ : ℝ ↦ (φ τ).re)
        ((stokesDir k * laxPhaseDeriv y (6 * y ^ 2 - x)
          (stokesU k y (((R₀ + t : ℝ) : ℂ) * stokesDir k))
          (((R₀ + t : ℝ) : ℂ) * stokesDir k)).re) t := by
    intro t ht
    have ht0 : 0 ≤ t := le_trans hr ht.1
    have hγ : HasDerivAt (fun τ : ℝ ↦ ((R₀ + τ : ℝ) : ℂ) * stokesDir k) (stokesDir k) t := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ ((R₀ + τ : ℝ) : ℂ)) 1 t := by
        have h := ((hasDerivAt_id t).ofReal_comp).const_add (R₀ : ℂ)
        simpa [Complex.ofReal_add] using h
      simpa using h1.mul_const (stokesDir k)
    have hu := hasDerivAt_stokesU_comp k y hγ (hslit t ht0)
    have hadd_ne : ((R₀ + t : ℝ) : ℂ) * stokesDir k + 2 * y ≠ 0 := fun h0 ↦
      Complex.slitPlane_ne_zero (hslit t ht0) (by rw [h0, mul_zero])
    have hφc := hasDerivAt_laxPhase_lambda (ypp := 6 * y ^ 2 - x)
      (γ := fun τ : ℝ ↦ ((R₀ + τ : ℝ) : ℂ) * stokesDir k)
      (u := fun τ : ℝ ↦ stokesU k y (((R₀ + τ : ℝ) : ℂ) * stokesDir k))
      (stokesU_ne_zero k hadd_ne) (stokesU_pow_four k hadd_ne) hγ hu
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hφc
  have hmono : ∀ t ∈ Icc r s,
      (R₀ + r) ^ (3 / 2 : ℝ) ≤
        (stokesDir k * laxPhaseDeriv y (6 * y ^ 2 - x)
          (stokesU k y (((R₀ + t : ℝ) : ℂ) * stokesDir k))
          (((R₀ + t : ℝ) : ℂ) * stokesDir k)).re := by
    intro t ht
    have h1 := stokes_ray_phaseDeriv_re_ge k hR₀ (le_trans hr ht.1)
    exact (Real.rpow_le_rpow (by linarith) (by linarith [ht.1]) (by norm_num)).trans h1
  -- Apply MVT on [r, s] to g(t) = (φ t).re - (R₀ + r)^(3/2) * t
  have hg_mono : MonotoneOn (fun t : ℝ ↦ (φ t).re - (R₀ + r) ^ (3 / 2 : ℝ) * t) (Icc r s) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc r s) ?_ ?_ ?_
    · exact fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt.sub
        ((continuous_const.mul continuous_id).continuousAt.continuousWithinAt)
    · exact fun t ht ↦ ((hd t (interior_subset ht)).sub
        ((hasDerivAt_id t).const_mul _)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      have hdt : HasDerivAt (fun τ : ℝ ↦ (φ τ).re - (R₀ + r) ^ (3 / 2 : ℝ) * τ)
          ((stokesDir k * laxPhaseDeriv y (6 * y ^ 2 - x)
            (stokesU k y (((R₀ + t : ℝ) : ℂ) * stokesDir k))
            (((R₀ + t : ℝ) : ℂ) * stokesDir k)).re - (R₀ + r) ^ (3 / 2 : ℝ) * 1) t :=
        (hd t ht').sub ((hasDerivAt_id t).const_mul ((R₀ + r) ^ (3 / 2 : ℝ)))
      rw [hdt.deriv, mul_one]
      linarith [hmono t ht']
  have hle := hg_mono (left_mem_Icc.mpr hrs) (right_mem_Icc.mpr hrs) hrs
  dsimp at hle
  linarith

/-- Uniform potential bound along the ray $\lambda(r) = (R_0 + r) e_k$:
for $R_0 \ge \mathrm{stokesRadius}(x, y, y')$ and $r \ge 0$,
$\|e_k q_\pm(\lambda(r))\| \le \|y'\| + \|6y^2 - x\| + 2$. -/
lemma stokes_ray_q_norm_le (k : ℤ) {x y yp : ℂ} {R₀ : ℝ}
    (hR₀ : stokesRadius x y yp ≤ R₀) {r : ℝ} (hr : 0 ≤ r) :
    let ζ : ℂ := ((R₀ + r : ℝ) : ℂ) * stokesDir k
    ‖stokesDir k * laxQPlus y yp (6 * y ^ 2 - x) (stokesU k y ζ) ζ‖ ≤
      ‖yp‖ + ‖6 * y ^ 2 - x‖ + 2 ∧
    ‖stokesDir k * laxQMinus y yp (6 * y ^ 2 - x) (stokesU k y ζ) ζ‖ ≤
      ‖yp‖ + ‖6 * y ^ 2 - x‖ + 2 := by
  intro ζ
  have h16 : 16 ≤ R₀ := le_trans (stokesRadius_ge_16 x y yp) hR₀
  have h16y : 16 * ‖y‖ + 1 ≤ R₀ :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR₀
  have hadd_ge : (1 : ℝ) ≤ ‖ζ + 2 * y‖ := by
    have h1 : ‖ζ‖ = R₀ + r := by
      dsimp [ζ]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith), norm_stokesDir, mul_one]
    have h2 := norm_sub_norm_le ζ (-(2 * y))
    rw [h1, sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_ofNat] at h2
    linarith
  have hu2_ge : (1 : ℝ) ≤ ‖(stokesU k y ζ) ^ 2‖ := by
    rw [norm_pow, norm_stokesU, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    exact Real.one_le_rpow hadd_ge (by norm_num)
  have hq2 : ‖(6 * y ^ 2 - x) / (2 * (stokesU k y ζ) ^ 2)‖ ≤ ‖6 * y ^ 2 - x‖ := by
    rw [norm_div, norm_mul, Complex.norm_ofNat]
    exact div_le_self (norm_nonneg _) (by linarith)
  have hq3 : ‖(1 : ℂ) / (4 * (ζ + 2 * y))‖ ≤ 2 := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat]
    exact (div_le_one (by linarith)).mpr (by linarith) |>.trans (by norm_num)
  constructor
  · rw [norm_mul, norm_stokesDir, one_mul, laxQPlus_def]
    calc ‖yp - (6 * y ^ 2 - x) / (2 * (stokesU k y ζ) ^ 2) - 1 / (4 * (ζ + 2 * y))‖
      _ ≤ ‖yp - (6 * y ^ 2 - x) / (2 * (stokesU k y ζ) ^ 2)‖ + ‖(1 : ℂ) / (4 * (ζ + 2 * y))‖ :=
        norm_sub_le _ _
      _ ≤ ‖yp‖ + ‖(6 * y ^ 2 - x) / (2 * (stokesU k y ζ) ^ 2)‖ + ‖(1 : ℂ) / (4 * (ζ + 2 * y))‖ := by
        gcongr; exact norm_sub_le _ _
      _ ≤ ‖yp‖ + ‖6 * y ^ 2 - x‖ + 2 := by linarith
  · rw [norm_mul, norm_stokesDir, one_mul, laxQMinus_def]
    calc ‖yp + (6 * y ^ 2 - x) / (2 * (stokesU k y ζ) ^ 2) - 1 / (4 * (ζ + 2 * y))‖
      _ ≤ ‖yp + (6 * y ^ 2 - x) / (2 * (stokesU k y ζ) ^ 2)‖ + ‖(1 : ℂ) / (4 * (ζ + 2 * y))‖ :=
        norm_sub_le _ _
      _ ≤ ‖yp‖ + ‖(6 * y ^ 2 - x) / (2 * (stokesU k y ζ) ^ 2)‖ + ‖(1 : ℂ) / (4 * (ζ + 2 * y))‖ := by
        gcongr; exact norm_add_le _ _
      _ ≤ ‖yp‖ + ‖6 * y ^ 2 - x‖ + 2 := by linarith

/-- Existence of the weighted ray Volterra fixed point on the $k$-th Stokes ray
$\lambda(r) = (R_0 + r) e_k$ for any $R_0 \ge \mathrm{stokesRadius}(x, y, y')$. -/
theorem exists_stokesRay_fixedPoint (k : ℤ) (x y yp : ℂ) {R₀ : ℝ}
    (hR₀ : stokesRadius x y yp ≤ R₀) :
    let w : ℝ → ℝ := fun r ↦ (R₀ + r) ^ (5 / 4 : ℝ)
    let γ : ℝ → ℂ := fun r ↦ ((R₀ + r : ℝ) : ℂ) * stokesDir k
    let φ : ℝ → ℂ := fun r ↦ laxPhase y (6 * y ^ 2 - x) (stokesU k y (γ r)) (γ r)
    let q₁ : ℝ → ℂ := fun r ↦ stokesDir k * laxQPlus y yp (6 * y ^ 2 - x) (stokesU k y (γ r)) (γ r)
    let q₂ : ℝ → ℂ := fun r ↦ stokesDir k * laxQMinus y yp (6 * y ^ 2 - x) (stokesU k y (γ r)) (γ r)
    ∃ (K : RaySpace →L[ℂ] RaySpace) (hK : ‖K‖ ≤ 1 / 2),
      (∀ (g : RaySpace) (r : Ici (0 : ℝ)),
        (K g r).1 = -((w r : ℂ) * Complex.exp (2 * φ r) *
          ∫ s in Ioi (r : ℝ), Complex.exp (-2 * φ s) * q₁ s * (g (clampNonneg s)).2) ∧
        (K g r).2 = -∫ s in Ioi (r : ℝ), (w s : ℂ)⁻¹ * q₂ s * (g (clampNonneg s)).1) ∧
      (let g := linResolvent K hK rayConstOne
       let m : ℝ → ℂ × ℂ := fun r ↦ ((w r : ℂ)⁻¹ * (g (clampNonneg r)).1, (g (clampNonneg r)).2)
       (∀ r > 0, HasDerivAt (fun t ↦ (m t).1)
          (2 * (stokesDir k * laxPhaseDeriv y (6 * y ^ 2 - x) (stokesU k y (γ r)) (γ r)) *
            (m r).1 + q₁ r * (m r).2) r ∧
          HasDerivAt (fun t ↦ (m t).2) (q₂ r * (m r).1) r) ∧
       Tendsto m atTop (𝓝 (0, 1)) ∧
       ∀ r ≥ 0, ‖(m r).1‖ ≤ 2 * (R₀ + r) ^ (-(5 / 4 : ℝ)) ∧
         ‖(m r).2 - 1‖ ≤ 8 * (‖yp‖ + ‖6 * y ^ 2 - x‖ + 2) * (R₀ + r) ^ (-(1 / 4 : ℝ))) := by
  intro w γ φ q₁ q₂
  have h16 : 16 ≤ R₀ := le_trans (stokesRadius_ge_16 x y yp) hR₀
  have h16y : 16 * ‖y‖ + 1 ≤ R₀ :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR₀
  have hR₀_pos : 0 < R₀ := by linarith
  let M : ℝ := ‖yp‖ + ‖6 * y ^ 2 - x‖ + 2
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hR_pow : (32 * M) ^ (4 : ℕ) ≤ R₀ :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hR₀
  have hR14 : 32 * M ≤ R₀ ^ (1 / 4 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hR_pow (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
    norm_num at h1; exact h1
  have hw_cont : ContinuousOn w (Ici 0) :=
    (continuousOn_const.add continuousOn_id).rpow_const fun r hr ↦
      Or.inl (by dsimp; linarith [hr.out])
  have hw_pos : ∀ r ≥ 0, 0 < w r := fun r hr ↦ Real.rpow_pos_of_pos (by linarith) _
  have hslit : ∀ r ≥ 0, (stokesDir k)⁻¹ * (γ r + 2 * y) ∈ Complex.slitPlane :=
    fun r hr ↦ stokesRay_mem_slitPlane k h16y hr
  have hadd_ne : ∀ r ≥ 0, γ r + 2 * y ≠ 0 := fun r hr h0 ↦
    Complex.slitPlane_ne_zero (hslit r hr) (by simp [h0])
  have hγ_cont : ContinuousOn γ (Ici 0) :=
    ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).mul
      continuous_const).continuousOn
  have hu_cont : ContinuousOn (fun r : ℝ ↦ stokesU k y (γ r)) (Ici 0) := by
    refine continuousOn_const.mul ?_
    intro r hr
    have hw : ContinuousWithinAt (fun t : ℝ ↦ (stokesDir k)⁻¹ * (γ t + 2 * y)) (Ici 0) r :=
      (continuousOn_const.mul (hγ_cont.add continuousOn_const)) r hr
    have hcp : ContinuousAt (fun z : ℂ ↦ z ^ (1 / 4 : ℂ)) ((stokesDir k)⁻¹ * (γ r + 2 * y)) :=
      continuousAt_cpow_const (hslit r hr)
    exact hcp.tendsto.comp hw
  have hφ_cont : ContinuousOn φ (Ici 0) := by
    have heq : φ = fun r ↦ (stokesU k y (γ r)) ^ 2 *
        ((4 / 5 : ℂ) * (γ r + 2 * y) ^ 2 - 4 * y * (γ r + 2 * y) + (6 * y ^ 2 - x)) := by
      funext r; exact laxPhase_def _ _ _ _
    rw [heq]
    refine (hu_cont.pow 2).mul ?_
    exact ((continuousOn_const.mul ((hγ_cont.add continuousOn_const).pow 2)).sub
      (continuousOn_const.mul (hγ_cont.add continuousOn_const))).add continuousOn_const
  have hq₁_cont : ContinuousOn q₁ (Ici 0) := by
    have heq : q₁ = fun r ↦ stokesDir k *
        (yp - (6 * y ^ 2 - x) / (2 * (stokesU k y (γ r)) ^ 2) - 1 / (4 * (γ r + 2 * y))) := by
      funext r; dsimp [q₁]; rw [laxQPlus_def]
    rw [heq]
    refine continuousOn_const.mul ?_
    exact (continuousOn_const.sub (continuousOn_const.div (continuousOn_const.mul (hu_cont.pow 2))
      fun r hr ↦ mul_ne_zero (by norm_num) (pow_ne_zero 2 (stokesU_ne_zero k (hadd_ne r hr))))).sub
      (continuousOn_const.div (continuousOn_const.mul (hγ_cont.add continuousOn_const))
        fun r hr ↦ mul_ne_zero (by norm_num) (hadd_ne r hr))
  have hq₂_cont : ContinuousOn q₂ (Ici 0) := by
    have heq : q₂ = fun r ↦ stokesDir k *
        (yp + (6 * y ^ 2 - x) / (2 * (stokesU k y (γ r)) ^ 2) - 1 / (4 * (γ r + 2 * y))) := by
      funext r; dsimp [q₂]; rw [laxQMinus_def]
    rw [heq]
    refine continuousOn_const.mul ?_
    exact (continuousOn_const.add (continuousOn_const.div (continuousOn_const.mul (hu_cont.pow 2))
      fun r hr ↦ mul_ne_zero (by norm_num) (pow_ne_zero 2 (stokesU_ne_zero k (hadd_ne r hr))))).sub
      (continuousOn_const.div (continuousOn_const.mul (hγ_cont.add continuousOn_const))
        fun r hr ↦ mul_ne_zero (by norm_num) (hadd_ne r hr))
  have hC₁_bound : ∀ r ≥ 0,
      IntegrableOn (fun s : ℝ ↦ Real.exp (2 * ((φ r).re - (φ s).re)) * ‖q₁ s‖) (Ioi r) ∧
      w r * ∫ s in Ioi r, Real.exp (2 * ((φ r).re - (φ s).re)) * ‖q₁ s‖ ≤ 1 / 2 := by
    intro r hr
    let c : ℝ := 2 * (R₀ + r) ^ (3 / 2 : ℝ)
    have hc_pos : 0 < c := by dsimp [c]; positivity
    have hexp_int := (integral_Ioi_exp_neg_sub (c := c) (r := r) hc_pos).1
    have hexp_val := (integral_Ioi_exp_neg_sub (c := c) (r := r) hc_pos).2
    have hpt : ∀ s ∈ Ioi r,
        Real.exp (2 * ((φ r).re - (φ s).re)) * ‖q₁ s‖ ≤ M * Real.exp (-c * (s - r)) := by
      intro s hs
      have hph := stokes_ray_phase_re_sub_le k hR₀ hr (le_of_lt hs)
      have hq := (stokes_ray_q_norm_le k hR₀ (le_trans hr (le_of_lt hs))).1
      rw [mul_comm M]
      refine mul_le_mul ?_ hq (norm_nonneg _) (Real.exp_pos _).le
      exact Real.exp_le_exp.mpr (by dsimp [c]; linarith)
    have hint : IntegrableOn (fun s : ℝ ↦ Real.exp (2 * ((φ r).re - (φ s).re)) * ‖q₁ s‖)
        (Ioi r) := by
      refine (hexp_int.const_mul M).mono'
        (((Real.continuous_exp.comp_continuousOn
            (continuousOn_const.mul (continuousOn_const.sub
              (Complex.continuous_re.comp_continuousOn (hφ_cont.mono (Ioi_subset_Ici hr)))))).mul
            (hq₁_cont.mono (Ioi_subset_Ici hr)).norm).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
      exact hpt s hs
    refine ⟨hint, ?_⟩
    have hle_int : ∫ s in Ioi r, Real.exp (2 * ((φ r).re - (φ s).re)) * ‖q₁ s‖ ≤ M / c := by
      calc ∫ s in Ioi r, Real.exp (2 * ((φ r).re - (φ s).re)) * ‖q₁ s‖
        _ ≤ ∫ s in Ioi r, M * Real.exp (-c * (s - r)) :=
          setIntegral_mono_on hint (hexp_int.const_mul M) measurableSet_Ioi hpt
        _ = M * ∫ s in Ioi r, Real.exp (-c * (s - r)) := integral_const_mul _ _
        _ = M * (1 / c) := by rw [hexp_val]
        _ = M / c := by ring
    have hpow_ratio : w r / (2 * (R₀ + r) ^ (3 / 2 : ℝ)) = (R₀ + r) ^ (-(1 / 4 : ℝ)) / 2 := by
      dsimp [w]
      rw [div_mul_eq_div_div, div_right_comm, ← Real.rpow_sub (by linarith : 0 < R₀ + r)]
      norm_num
    calc w r * ∫ s in Ioi r, Real.exp (2 * ((φ r).re - (φ s).re)) * ‖q₁ s‖
      _ ≤ w r * (M / c) := mul_le_mul_of_nonneg_left hle_int (hw_pos r hr).le
      _ = M * (w r / (2 * (R₀ + r) ^ (3 / 2 : ℝ))) := by dsimp [c]; ring
      _ = M * ((R₀ + r) ^ (-(1 / 4 : ℝ)) / 2) := by rw [hpow_ratio]
      _ ≤ M * (R₀ ^ (-(1 / 4 : ℝ)) / 2) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos hR₀_pos (le_add_of_nonneg_right hr) (by norm_num))
            (by norm_num))
          hM_pos.le
      _ = M / (2 * R₀ ^ (1 / 4 : ℝ)) := by rw [Real.rpow_neg hR₀_pos.le]; field_simp
      _ ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
  have hf₁ : IntegrableOn (fun s : ℝ ↦ Complex.exp (-2 * φ s) * q₁ s) (Ioi 0) := by
    have h0 := (hC₁_bound 0 le_rfl).1
    have hmul := h0.const_mul (Real.exp (-2 * (φ 0).re))
    refine hmul.mono'
      ((((Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hφ_cont)).mul
          hq₁_cont).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
    rw [norm_mul, Complex.norm_exp, show (-2 * φ s).re = -2 * (φ s).re by simp]
    have heq : Real.exp (-2 * (φ 0).re) * (Real.exp (2 * ((φ 0).re - (φ s).re)) * ‖q₁ s‖) =
        Real.exp (-2 * (φ s).re) * ‖q₁ s‖ := by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [heq]
  have hpow54 := integral_Ioi_add_rpow_neg hR₀_pos (show (1 : ℝ) < 5 / 4 by norm_num)
  have hh_norm_int : IntegrableOn (fun s : ℝ ↦ (w s)⁻¹ * ‖q₂ s‖) (Ioi 0) := by
    refine (hpow54.1.const_mul M).mono'
      ((((hw_cont.inv₀ fun r hr ↦ (hw_pos r hr).ne').mul hq₂_cont.norm).mono
        Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hinv_eq : (w s)⁻¹ = (R₀ + s) ^ (-(5 / 4 : ℝ)) := by
      dsimp [w]; rw [← Real.rpow_neg (by linarith [hs.out])]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (hw_pos s hs.out.le).le)
      (norm_nonneg _)), hinv_eq, mul_comm]
    exact mul_le_mul_of_nonneg_right (stokes_ray_q_norm_le k hR₀ hs.out.le).2
      (Real.rpow_nonneg (by linarith [hs.out]) _)
  have hh : IntegrableOn (fun s : ℝ ↦ (w s : ℂ)⁻¹ * q₂ s) (Ioi 0) := by
    refine hh_norm_int.mono'
      (((((Complex.continuous_ofReal.comp_continuousOn hw_cont).inv₀ fun r hr ↦ by
            dsimp; exact_mod_cast (hw_pos r hr).ne').mul hq₂_cont).mono
        Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hw_pos s hs.out.le)]
  have hC₂_bound : ∫ s in Ioi (0 : ℝ), (w s)⁻¹ * ‖q₂ s‖ ≤ 1 / 2 := by
    calc ∫ s in Ioi (0 : ℝ), (w s)⁻¹ * ‖q₂ s‖
      _ ≤ ∫ s in Ioi (0 : ℝ), M * (R₀ + s) ^ (-(5 / 4 : ℝ)) := by
        refine setIntegral_mono_on hh_norm_int (hpow54.1.const_mul M) measurableSet_Ioi
          fun s hs ↦ ?_
        have hinv_eq : (w s)⁻¹ = (R₀ + s) ^ (-(5 / 4 : ℝ)) := by
          dsimp [w]; rw [← Real.rpow_neg (by linarith [hs.out])]
        rw [hinv_eq, mul_comm]
        exact mul_le_mul_of_nonneg_right (stokes_ray_q_norm_le k hR₀ hs.out.le).2
          (Real.rpow_nonneg (by linarith [hs.out]) _)
      _ = M * (R₀ ^ (1 - 5 / 4 : ℝ) / (5 / 4 - 1)) := by rw [integral_const_mul, hpow54.2]
      _ = 4 * M / R₀ ^ (1 / 4 : ℝ) := by
        rw [show (1 - 5 / 4 : ℝ) = -(1 / 4 : ℝ) by norm_num, Real.rpow_neg hR₀_pos.le]
        field_simp; ring
      _ ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
  let K := rayVolterraOp w φ q₁ q₂ hw_cont hw_pos hφ_cont hq₁_cont hq₂_cont hf₁ hh
    (1 / 2) (1 / 2) (by norm_num) (by norm_num) (fun r hr ↦ (hC₁_bound r hr).2) hC₂_bound
  have hK : ‖K‖ ≤ 1 / 2 := (norm_rayVolterraOp_le).trans (by norm_num)
  refine ⟨K, hK, fun g r ↦ ⟨rayVolterraOp_apply_fst g r, rayVolterraOp_apply_snd g r⟩, ?_⟩
  let g := linResolvent K hK rayConstOne
  have hg_eq : g = rayConstOne + K g := linResolvent_eq K hK rayConstOne
  have hg_norm : ‖g‖ ≤ 2 := by
    calc ‖g‖ ≤ 2 * ‖rayConstOne‖ := norm_linResolvent_le K hK rayConstOne
      _ = 2 := by rw [norm_rayConstOne, mul_one]
  refine ⟨fun r hr ↦ ?_, ?_, fun r hr ↦ ?_⟩
  · have hγd : HasDerivAt γ (stokesDir k) r := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ ((R₀ + τ : ℝ) : ℂ)) 1 r := by
        have h := ((hasDerivAt_id r).ofReal_comp).const_add (R₀ : ℂ)
        simpa [Complex.ofReal_add] using h
      simpa [γ] using h1.mul_const (stokesDir k)
    have hφd : HasDerivAt φ
        (stokesDir k * laxPhaseDeriv y (6 * y ^ 2 - x) (stokesU k y (γ r)) (γ r)) r :=
      hasDerivAt_laxPhase_lambda (γ := γ) (u := fun t ↦ stokesU k y (γ t))
        (stokesU_ne_zero k (hadd_ne r hr.le))
        (stokesU_pow_four k (hadd_ne r hr.le)) hγd (hasDerivAt_stokesU_comp k y hγd (hslit r hr.le))
    exact ⟨rayVolterra_hasDerivAt_fst hg_eq hr hφd, rayVolterra_hasDerivAt_snd hg_eq hr⟩
  · have hw_top : Tendsto w atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 4)).comp
        (tendsto_atTop_add_const_left atTop R₀ tendsto_id)
    exact (rayVolterra_tendsto_fst hw_pos hw_top g).prodMk_nhds (rayVolterra_tendsto_snd hg_eq)
  · constructor
    · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hw_pos r hr)]
      have hinv : (w r)⁻¹ = (R₀ + r) ^ (-(5 / 4 : ℝ)) := by
        dsimp [w]; rw [← Real.rpow_neg (by linarith)]
      rw [hinv, mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((norm_fst_le _).trans ((g.norm_coe_le_norm _).trans hg_norm))
        (Real.rpow_nonneg (by linarith) _)
    · have hgt := congrArg (fun f : RaySpace ↦ (f (clampNonneg r)).2) hg_eq
      simp only [FunLike.coe_add, Pi.add_apply, Prod.snd_add, rayConstOne_apply] at hgt
      rw [rayVolterraOp_apply_snd, clampNonneg_coe_of_nonneg hr] at hgt
      rw [hgt, add_sub_cancel_left, norm_neg]
      have hshift_r : ∫ s in Ioi r, (R₀ + s) ^ (-(5 / 4 : ℝ)) =
          (R₀ + r) ^ (-(1 / 4 : ℝ)) * 4 := by
        have hd_pow : ∀ s ∈ Ici r,
            HasDerivAt (fun t : ℝ ↦ -(4 * (R₀ + t) ^ (-(1 / 4 : ℝ))))
              ((R₀ + s) ^ (-(5 / 4 : ℝ))) s := fun s hs ↦ by
          have hpos : 0 < R₀ + s := by linarith [hs.out]
          have h1 : HasDerivAt (fun t : ℝ ↦ R₀ + t) 1 s := (hasDerivAt_id s).const_add R₀
          have h2 := ((h1.rpow_const (p := -(1 / 4 : ℝ)) (Or.inl hpos.ne')).const_mul 4).neg
          refine h2.congr_deriv ?_
          have hexp : -(1 / 4 : ℝ) - 1 = -(5 / 4 : ℝ) := by norm_num
          rw [hexp]; ring
        have hlim_pow : Tendsto (fun t : ℝ ↦ -(4 * (R₀ + t) ^ (-(1 / 4 : ℝ)))) atTop (𝓝 0) := by
          have h0 : Tendsto (fun t : ℝ ↦ (R₀ + t) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
            (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
              (tendsto_atTop_add_const_left atTop R₀ tendsto_id)
          simpa using (h0.const_mul 4).neg
        rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd_pow
          (hpow54.1.mono_set (Ioi_subset_Ioi hr)) hlim_pow]
        ring
      have hint_sub : IntegrableOn (fun s : ℝ ↦ (w s : ℂ)⁻¹ * q₂ s * (g (clampNonneg s)).1)
          (Ioi r) := by
        refine ((hh.mono_set (Ioi_subset_Ioi hr)).norm.mul_const ‖g‖).mono'
          ((((((Complex.continuous_ofReal.comp_continuousOn hw_cont).inv₀ fun s hs ↦ by
                dsimp; exact_mod_cast (hw_pos s hs).ne').mul hq₂_cont).mul
            (continuous_fst.comp (g.continuous.comp continuous_clampNonneg)).continuousOn).mono
            (Ioi_subset_Ici hr)).aestronglyMeasurable measurableSet_Ioi) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left
          ((norm_fst_le _).trans (g.norm_coe_le_norm _)) (norm_nonneg _)
      have hint_r : IntegrableOn (fun s : ℝ ↦ (R₀ + s) ^ (-(5 / 4 : ℝ))) (Ioi r) :=
        hpow54.1.mono_set (Ioi_subset_Ioi hr)
      calc ‖∫ s in Ioi r, (w s : ℂ)⁻¹ * q₂ s * (g (clampNonneg s)).1‖
        _ ≤ ∫ s in Ioi r, ‖(w s : ℂ)⁻¹ * q₂ s * (g (clampNonneg s)).1‖ :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ s in Ioi r, (2 * M) * (R₀ + s) ^ (-(5 / 4 : ℝ)) := by
          refine setIntegral_mono_on hint_sub.norm (hint_r.const_mul (2 * M)) measurableSet_Ioi
            fun s hs ↦ ?_
          have hs0 : 0 ≤ s := le_trans hr (le_of_lt hs)
          rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (hw_pos s hs0)]
          have hinv : (w s)⁻¹ = (R₀ + s) ^ (-(5 / 4 : ℝ)) := by
            dsimp [w]; rw [← Real.rpow_neg (by linarith)]
          rw [hinv]
          have hq : ‖q₂ s‖ ≤ M := (stokes_ray_q_norm_le k hR₀ hs0).2
          have hg1 : ‖(g (clampNonneg s)).1‖ ≤ 2 :=
            (norm_fst_le _).trans ((g.norm_coe_le_norm _).trans hg_norm)
          have hnn : 0 ≤ (R₀ + s) ^ (-(5 / 4 : ℝ)) := Real.rpow_nonneg (by linarith) _
          calc (R₀ + s) ^ (-(5 / 4 : ℝ)) * ‖q₂ s‖ * ‖(g (clampNonneg s)).1‖
            _ ≤ (R₀ + s) ^ (-(5 / 4 : ℝ)) * M * 2 := by
              have h1 := mul_le_mul_of_nonneg_left hq hnn
              exact mul_le_mul h1 hg1 (norm_nonneg _) (by positivity)
            _ = 2 * M * (R₀ + s) ^ (-(5 / 4 : ℝ)) := by ring
        _ = (2 * M) * ∫ s in Ioi r, (R₀ + s) ^ (-(5 / 4 : ℝ)) := integral_const_mul _ _
        _ = 8 * M * (R₀ + r) ^ (-(1 / 4 : ℝ)) := by rw [hshift_r]; ring

/-- Existence of a unique global Lax solution with canonical subdominant asymptotics along
ray $k$. -/
theorem existsUnique_stokesSolution (k : ℤ) (x y yp : ℂ) :
    ∃! ψ : ℂ → ℂ × ℂ,
      (∀ ζ : ℂ, HasDerivAt ψ (laxA x y yp ζ (ψ ζ)) ζ) ∧
      Tendsto (fun r : ℝ ↦
        let ζ : ℂ := ((stokesRadius x y yp + r : ℝ) : ℂ) * stokesDir k
        Complex.exp (laxPhase y (6 * y ^ 2 - x) (stokesU k y ζ) ζ) •
          laxGaugeTInv (stokesU k y ζ) (ψ ζ)) atTop (𝓝 (0, 1)) := by
  let R₀ := stokesRadius x y yp
  let w : ℝ → ℝ := fun r ↦ (R₀ + r) ^ (5 / 4 : ℝ)
  let γ : ℝ → ℂ := fun r ↦ ((R₀ + r : ℝ) : ℂ) * stokesDir k
  let φ : ℝ → ℂ := fun r ↦ laxPhase y (6 * y ^ 2 - x) (stokesU k y (γ r)) (γ r)
  obtain ⟨K, hK, _, hode, hlim, _⟩ := exists_stokesRay_fixedPoint k x y yp le_rfl
  let g := linResolvent K hK rayConstOne
  let m : ℝ → ℂ × ℂ := fun r ↦ ((w r : ℂ)⁻¹ * (g (clampNonneg r)).1, (g (clampNonneg r)).2)
  let v₀ : ℂ × ℂ := Complex.exp (-φ 1) • laxGaugeT (stokesU k y (γ 1)) (m 1)
  let ψ : ℂ → ℂ × ℂ := laxFlow x y yp (γ 1) v₀
  have h16 : 16 ≤ R₀ := stokesRadius_ge_16 x y yp
  have h16y : 16 * ‖y‖ + 1 ≤ R₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hslit : ∀ r ≥ 0, (stokesDir k)⁻¹ * (γ r + 2 * y) ∈ Complex.slitPlane :=
    fun r hr ↦ stokesRay_mem_slitPlane k h16y hr
  have hadd_ne : ∀ r ≥ 0, γ r + 2 * y ≠ 0 := fun r hr h0 ↦
    Complex.slitPlane_ne_zero (hslit r hr) (by simp [h0])
  -- Show ψ(γ r) = e^{-φ r} T(u r) m(r) for all r ≥ 1 via lax_ode_unique_segment
  have hmatch : ∀ r : ℝ, 1 ≤ r →
      ψ (γ r) = Complex.exp (-φ r) • laxGaugeT (stokesU k y (γ r)) (m r) := by
    intro r hr
    by_cases heq : r = 1
    · subst heq; exact laxFlow_eval_self x y yp (γ 1) v₀
    · have hr1 : 1 < r := lt_of_le_of_ne hr (Ne.symm heq)
      let seg : ℝ → ℝ := fun t ↦ 1 + t * (r - 1)
      have hseg_ge : ∀ t ∈ Icc (0 : ℝ) 1, 1 ≤ seg t := fun t ht ↦ by
        dsimp [seg]; nlinarith [ht.1]
      have hseg_γ : ∀ t : ℝ, γ (seg t) = γ 1 + (t : ℂ) * (γ r - γ 1) := fun t ↦ by
        dsimp [γ, seg]; push_cast; ring
      let lhs : ℝ → ℂ × ℂ := fun t ↦ ψ (γ (seg t))
      let rhs : ℝ → ℂ × ℂ := fun t ↦
        Complex.exp (-φ (seg t)) • laxGaugeT (stokesU k y (γ (seg t))) (m (seg t))
      have hseg_d : ∀ t : ℝ, HasDerivAt seg (r - 1) t := fun t ↦ by
        simpa [seg] using ((hasDerivAt_id t).mul_const (r - 1)).const_add 1
      have hγ_seg_d : ∀ t : ℝ, HasDerivAt (fun τ ↦ γ (seg τ)) (γ r - γ 1) t := fun t ↦ by
        have h1 : HasDerivAt (fun τ : ℝ ↦ γ 1 + (τ : ℂ) * (γ r - γ 1)) (γ r - γ 1) t := by
          simpa using
            ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (γ r - γ 1)).const_add (γ 1)
        exact h1.congr_of_eventuallyEq (Eventually.of_forall hseg_γ)
      have hlhs_d : ∀ t ∈ Icc (0 : ℝ) 1,
          HasDerivAt lhs ((γ r - γ 1) • laxA x y yp (γ (seg t)) (lhs t)) t := fun t _ ↦ by
        have h := ((hasDerivAt_laxFlow x y yp (γ 1) v₀ (γ (seg t))).hasFDerivAt.restrictScalars
          ℝ).comp_hasDerivAt t (hγ_seg_d t)
        simpa [lhs, Function.comp_def, smul_eq_mul] using h
      have hrhs_d : ∀ t ∈ Icc (0 : ℝ) 1,
          HasDerivAt rhs ((γ r - γ 1) • laxA x y yp (γ (seg t)) (rhs t)) t := fun t ht ↦ by
        have hs1 : 0 < seg t := lt_of_lt_of_le zero_lt_one (hseg_ge t ht)
        have hδ_eq : ((r - 1 : ℝ) : ℂ) * stokesDir k = γ r - γ 1 := by
          dsimp [γ]; push_cast; ring
        have hu_d : HasDerivAt (fun τ ↦ stokesU k y (γ (seg τ)))
            ((γ r - γ 1) * stokesU k y (γ (seg t)) / (4 * (γ (seg t) + 2 * y))) t :=
          hasDerivAt_stokesU_comp k y (hγ_seg_d t) (hslit (seg t) hs1.le)
        have hφ_d : HasDerivAt (fun τ ↦ φ (seg τ))
            ((γ r - γ 1) * laxPhaseDeriv y (6 * y ^ 2 - x) (stokesU k y (γ (seg t)))
              (γ (seg t))) t :=
          hasDerivAt_laxPhase_lambda (γ := fun τ ↦ γ (seg τ))
            (u := fun τ ↦ stokesU k y (γ (seg τ)))
            (stokesU_ne_zero k (hadd_ne (seg t) hs1.le))
            (stokesU_pow_four k (hadd_ne (seg t) hs1.le)) (hγ_seg_d t) hu_d
        have hm1_d : HasDerivAt (fun τ ↦ (m (seg τ)).1)
            ((γ r - γ 1) * (2 * laxPhaseDeriv y (6 * y ^ 2 - x) (stokesU k y (γ (seg t)))
                (γ (seg t)) * (m (seg t)).1 +
              laxQPlus y yp (6 * y ^ 2 - x) (stokesU k y (γ (seg t))) (γ (seg t)) *
                (m (seg t)).2)) t := by
          have hm1_r : HasDerivAt (fun τ ↦ (m τ).1)
              (2 * (stokesDir k * laxPhaseDeriv y (6 * y ^ 2 - x) (stokesU k y (γ (seg t)))
                  (γ (seg t))) * (m (seg t)).1 +
                (stokesDir k * laxQPlus y yp (6 * y ^ 2 - x) (stokesU k y (γ (seg t)))
                  (γ (seg t))) * (m (seg t)).2) (seg t) := (hode (seg t) hs1).1
          have hcomp := hm1_r.scomp t (hseg_d t)
          refine hcomp.congr_deriv ?_
          rw [Complex.real_smul, ← hδ_eq]; ring
        have hm2_d : HasDerivAt (fun τ ↦ (m (seg τ)).2)
            ((γ r - γ 1) * (laxQMinus y yp (6 * y ^ 2 - x) (stokesU k y (γ (seg t)))
              (γ (seg t)) * (m (seg t)).1)) t := by
          have hm2_r : HasDerivAt (fun τ ↦ (m τ).2)
              ((stokesDir k * laxQMinus y yp (6 * y ^ 2 - x) (stokesU k y (γ (seg t)))
                (γ (seg t))) * (m (seg t)).1) (seg t) := (hode (seg t) hs1).2
          have hcomp := hm2_r.scomp t (hseg_d t)
          refine hcomp.congr_deriv ?_
          rw [Complex.real_smul, ← hδ_eq]; ring
        exact hasDerivAt_lax_gauge_ode (x := x) (y := y) (yp := yp)
          (γ := fun τ ↦ γ (seg τ)) (u := fun τ ↦ stokesU k y (γ (seg τ)))
          (φ := fun τ ↦ φ (seg τ)) (m := fun τ ↦ m (seg τ)) rfl
          (stokesU_ne_zero k (hadd_ne (seg t) hs1.le))
          (stokesU_pow_four k (hadd_ne (seg t) hs1.le)) hu_d hφ_d hm1_d hm2_d
      have huniq := lax_ode_unique_segment (x := x) (y := y) (yp := yp) (ζ₀ := γ 1) (ζ₁ := γ r)
        (fun t ht ↦ (hlhs_d t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hrhs_d t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ by simpa [hseg_γ] using (hlhs_d t ht).hasDerivWithinAt)
        (fun t ht ↦ by simpa [hseg_γ] using (hrhs_d t ht).hasDerivWithinAt)
        (by dsimp [lhs, rhs, seg]; simp [ψ, laxFlow_eval_self, v₀])
      have h1 := huniq 1 (right_mem_Icc.mpr zero_le_one)
      dsimp [lhs, rhs, seg] at h1
      simpa using h1
  have hψ_lim : Tendsto (fun r : ℝ ↦
      Complex.exp (φ r) • laxGaugeTInv (stokesU k y (γ r)) (ψ (γ r))) atTop (𝓝 (0, 1)) := by
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    rw [hmatch r hr]
    have hexp : Complex.exp (φ r) * Complex.exp (-φ r) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hinv := laxGaugeT_inv_left (stokesU_ne_zero k (hadd_ne r (by linarith))) (m r)
    have hlin : laxGaugeTInv (stokesU k y (γ r))
        (Complex.exp (-φ r) • laxGaugeT (stokesU k y (γ r)) (m r)) =
        Complex.exp (-φ r) • m r := by
      have hsm : laxGaugeTInv (stokesU k y (γ r))
          (Complex.exp (-φ r) • laxGaugeT (stokesU k y (γ r)) (m r)) =
          Complex.exp (-φ r) • laxGaugeTInv (stokesU k y (γ r))
            (laxGaugeT (stokesU k y (γ r)) (m r)) := by
        ext <;> simp [laxGaugeTInv_def] <;> ring
      rw [hsm, hinv]
    rw [hlin, smul_smul, hexp, one_smul]
  refine ⟨ψ, ⟨hasDerivAt_laxFlow x y yp (γ 1) v₀, hψ_lim⟩, ?_⟩
  -- Uniqueness: any other solution with the same asymptotics has vanishing Wronskian with ψ
  rintro ψ' ⟨hψ'_ode, hψ'_lim⟩
  have hdet0 : laxDet (ψ' 0) (ψ 0) = 0 := by
    have hconst : ∀ r : ℝ, laxDet (ψ' (γ r)) (ψ (γ r)) = laxDet (ψ' 0) (ψ 0) :=
      fun r ↦ laxDet_const_of_lax_ode hψ'_ode (hasDerivAt_laxFlow x y yp (γ 1) v₀) (γ r) 0
    have hlim_det : Tendsto (fun r : ℝ ↦ laxDet (ψ' (γ r)) (ψ (γ r))) atTop (𝓝 0) := by
      have hexp0 : Tendsto (fun r : ℝ ↦ Complex.exp (-2 * φ r)) atTop (𝓝 0) := by
        have hdom : Tendsto (fun r : ℝ ↦
            Real.exp (-2 * (φ 0).re) * Real.exp (-(2 * R₀ ^ (3 / 2 : ℝ) * r))) atTop (𝓝 0) := by
          have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
            (tendsto_id.const_mul_atTop
              (show (0 : ℝ) < 2 * R₀ ^ (3 / 2 : ℝ) by positivity))).const_mul
            (Real.exp (-2 * (φ 0).re))
          simpa [Function.comp_def, mul_zero] using h
        refine squeeze_zero_norm' ?_ hdom
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
        rw [Complex.norm_exp, show (-2 * φ r).re = -2 * (φ r).re by simp, ← Real.exp_add]
        have hph := stokes_ray_phase_re_sub_le (x := x) (y := y) (yp := yp) (R₀ := R₀)
          k le_rfl (r := 0) (s := r) le_rfl hr
        simp only [add_zero, sub_zero] at hph
        apply Real.exp_le_exp.mpr
        dsimp only [φ, γ]
        simp only [add_zero]
        linarith
      have hdet_m : Tendsto (fun r : ℝ ↦
          laxDet (Complex.exp (φ r) • laxGaugeTInv (stokesU k y (γ r)) (ψ' (γ r)))
            (Complex.exp (φ r) • laxGaugeTInv (stokesU k y (γ r)) (ψ (γ r)))) atTop (𝓝 0) := by
        have h := ((continuous_fst.tendsto _).comp hψ'_lim |>.mul
          ((continuous_snd.tendsto _).comp hψ_lim)).sub
          (((continuous_snd.tendsto _).comp hψ'_lim).mul
            ((continuous_fst.tendsto _).comp hψ_lim))
        rw [show (0 : ℂ) * 1 - 1 * 0 = 0 by ring] at h
        exact h.congr fun r ↦ by
          simp only [Function.comp_def, laxDet_def]; rfl
      have hprod : Tendsto (fun r : ℝ ↦
          -Complex.exp (-2 * φ r) *
            laxDet (Complex.exp (φ r) • laxGaugeTInv (stokesU k y (γ r)) (ψ' (γ r)))
              (Complex.exp (φ r) • laxGaugeTInv (stokesU k y (γ r)) (ψ (γ r)))) atTop (𝓝 0) := by
        simpa using (hexp0.neg).mul hdet_m
      refine hprod.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      have hu_ne := stokesU_ne_zero k (hadd_ne r hr)
      have hT1 := laxGaugeT_inv_right hu_ne (ψ' (γ r))
      have hT2 := laxGaugeT_inv_right hu_ne (ψ (γ r))
      have hdetT := laxDet_laxGaugeT hu_ne
        (laxGaugeTInv (stokesU k y (γ r)) (ψ' (γ r)))
        (laxGaugeTInv (stokesU k y (γ r)) (ψ (γ r)))
      rw [hT1, hT2] at hdetT
      rw [laxDet_smul_left, laxDet_smul_right, hdetT]
      have hexp_c : Complex.exp (-2 * φ r) * (Complex.exp (φ r) * Complex.exp (φ r)) = 1 := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        have : -2 * φ r + (φ r + φ r) = 0 := by ring
        rw [this, Complex.exp_zero]
      linear_combination
        -laxDet (laxGaugeTInv (stokesU k y (γ r)) (ψ' (γ r)))
          (laxGaugeTInv (stokesU k y (γ r)) (ψ (γ r))) * hexp_c
    have hconst_lim : Tendsto (fun r : ℝ ↦ laxDet (ψ' (γ r)) (ψ (γ r))) atTop
        (𝓝 (laxDet (ψ' 0) (ψ 0))) := by
      simp [hconst]
    exact tendsto_nhds_unique hconst_lim hlim_det
  have hψ_ne : ψ 0 ≠ 0 := by
    intro h0
    have hzero : ψ = fun _ ↦ 0 := by
      have h1 := laxFlow_unique (x := x) (y := y) (yp := yp) (ζ₀ := 0) (v₀ := 0) h0
        (hasDerivAt_laxFlow x y yp (γ 1) v₀)
      have h2 := laxFlow_unique (x := x) (y := y) (yp := yp) (ζ₀ := 0) (v₀ := 0)
        (ψ := fun _ : ℂ ↦ (0 : ℂ × ℂ)) rfl
        (fun ζ ↦ by simpa [laxA_zero] using hasDerivAt_const ζ (0 : ℂ × ℂ))
      exact h1.trans h2.symm
    have hlim0 : Tendsto (fun r : ℝ ↦
        Complex.exp (φ r) • laxGaugeTInv (stokesU k y (γ r)) (ψ (γ r))) atTop (𝓝 (0, 0)) := by
      have hfun : (fun r : ℝ ↦ Complex.exp (φ r) • laxGaugeTInv (stokesU k y (γ r)) (ψ (γ r))) =
          fun _ ↦ (0, 0) := by
        funext r; rw [hzero]; simp [laxGaugeTInv_def]
      rw [hfun]; exact tendsto_const_nhds
    have h01 := tendsto_nhds_unique hlim0 hψ_lim
    have : (0 : ℂ) = 1 := congrArg Prod.snd h01
    exact zero_ne_one this
  obtain ⟨α, hα⟩ := eq_smul_of_laxDet_eq_zero hψ'_ode (hasDerivAt_laxFlow x y yp (γ 1) v₀)
    hψ_ne hdet0
  have hα_lim : Tendsto (fun r : ℝ ↦
      Complex.exp (φ r) • laxGaugeTInv (stokesU k y (γ r)) (ψ' (γ r))) atTop (𝓝 (α • (0, 1))) := by
    refine (hψ_lim.const_smul α).congr fun r ↦ ?_
    rw [hα (γ r)]
    ext <;> simp [laxGaugeTInv_def] <;> ring
  have hα_eq : α • ((0 : ℂ), (1 : ℂ)) = (0, 1) := tendsto_nhds_unique hα_lim hψ'_lim
  have hα1 : α = 1 := by simpa using congrArg Prod.snd hα_eq
  funext ζ; rw [hα ζ, hα1, one_smul]

/-- The unique canonical subdominant Lax solution $\psi_k(\cdot; x, y, y')$ along ray $k$. -/
noncomputable def stokesSolution (k : ℤ) (x y yp : ℂ) : ℂ → ℂ × ℂ :=
  (existsUnique_stokesSolution k x y yp).choose

lemma hasDerivAt_stokesSolution (k : ℤ) (x y yp ζ : ℂ) :
    HasDerivAt (stokesSolution k x y yp)
      (laxA x y yp ζ (stokesSolution k x y yp ζ)) ζ :=
  (existsUnique_stokesSolution k x y yp).choose_spec.1.1 ζ

lemma stokesSolution_tendsto (k : ℤ) (x y yp : ℂ) :
    Tendsto (fun r : ℝ ↦
      let ζ : ℂ := ((stokesRadius x y yp + r : ℝ) : ℂ) * stokesDir k
      Complex.exp (laxPhase y (6 * y ^ 2 - x) (stokesU k y ζ) ζ) •
        laxGaugeTInv (stokesU k y ζ) (stokesSolution k x y yp ζ)) atTop (𝓝 (0, 1)) :=
  (existsUnique_stokesSolution k x y yp).choose_spec.1.2

/-- Asymptotic uniqueness characterization of `stokesSolution k x y yp`: any global Lax solution
whose gauge-transformed value along any ray $\lambda(r) = (R + r) e_k$ tends to $(0, 1)$ as
$r \to \infty$ coincides with `stokesSolution k x y yp`. -/
lemma stokesSolution_eq_of_asymp (k : ℤ) {x y yp : ℂ} {R : ℝ} {ψ : ℂ → ℂ × ℂ}
    (hode : ∀ ζ : ℂ, HasDerivAt ψ (laxA x y yp ζ (ψ ζ)) ζ)
    (hlim : Tendsto (fun r : ℝ ↦
      let ζ : ℂ := ((R + r : ℝ) : ℂ) * stokesDir k
      Complex.exp (laxPhase y (6 * y ^ 2 - x) (stokesU k y ζ) ζ) •
        laxGaugeTInv (stokesU k y ζ) (ψ ζ)) atTop (𝓝 (0, 1))) :
    ψ = stokesSolution k x y yp := by
  refine (existsUnique_stokesSolution k x y yp).choose_spec.2 ψ ⟨hode, ?_⟩
  have hshift : Tendsto (fun r : ℝ ↦ r + (stokesRadius x y yp - R)) atTop atTop :=
    tendsto_atTop_add_const_right atTop _ tendsto_id
  refine (hlim.comp hshift).congr fun r ↦ ?_
  have hadd : R + (r + (stokesRadius x y yp - R)) = stokesRadius x y yp + r := by ring
  simp only [Function.comp_def, hadd]

/-- Periodicity with sign flip: $\psi_{k+5} = -\psi_k$. -/
lemma stokesSolution_add_five (k : ℤ) (x y yp : ℂ) :
    stokesSolution (k + 5) x y yp = fun ζ ↦ -stokesSolution k x y yp ζ := by
  symm
  refine stokesSolution_eq_of_asymp (k + 5) (R := stokesRadius x y yp)
    (fun ζ ↦ by
      have h := (hasDerivAt_stokesSolution k x y yp ζ).neg
      have hA : -laxA x y yp ζ (stokesSolution k x y yp ζ) =
          laxA x y yp ζ (-stokesSolution k x y yp ζ) := by
        simpa using (laxA_smul x y yp ζ (-1) (stokesSolution k x y yp ζ)).symm
      rwa [hA] at h) ?_
  refine (stokesSolution_tendsto k x y yp).congr fun r ↦ ?_
  dsimp only
  rw [stokesDir_add_five, stokesU_add_five]
  have hph : laxPhase y (6 * y ^ 2 - x) (-stokesU k y (((stokesRadius x y yp + r : ℝ) : ℂ) *
      stokesDir k)) (((stokesRadius x y yp + r : ℝ) : ℂ) * stokesDir k) =
      laxPhase y (6 * y ^ 2 - x) (stokesU k y (((stokesRadius x y yp + r : ℝ) : ℂ) *
      stokesDir k)) (((stokesRadius x y yp + r : ℝ) : ℂ) * stokesDir k) := by
    simp [laxPhase_def]
  rw [hph]
  congr 1
  ext <;> simp [laxGaugeTInv_def]

/-- Five-fold rotational symmetry of canonical solutions:
$\psi_k(\zeta; x, \omega^2 y, \omega^3 y') =
-D_\alpha \psi_{k-2}(\omega^{-2}\zeta; \omega x, y, y')$. -/
lemma stokesSolution_rot (k : ℤ) (x y yp ζ : ℂ) :
    stokesSolution k x (rotOmega ^ 2 * y) (rotOmega ^ 3 * yp) ζ =
      -laxRotGauge rotAlpha
        (stokesSolution (k - 2) (rotOmega * x) y yp ((rotOmega ^ 2)⁻¹ * ζ)) := by
  have hα_ne : rotAlpha ≠ 0 := rotAlpha_ne_zero
  have hα10 : rotAlpha ^ 10 = 1 := by
    rw [show (10 : ℕ) = 2 * 5 by norm_num, pow_mul, rotAlpha_sq, rotOmega_pow_five]
  have hα2 : rotAlpha ^ 2 = rotOmega := rotAlpha_sq
  have hα4 : rotAlpha ^ 4 = rotOmega ^ 2 := by rw [← hα2]; ring
  have hα6 : rotAlpha ^ 6 = rotOmega ^ 3 := by rw [← hα2]; ring
  have hfun : (fun w : ℂ ↦ -laxRotGauge rotAlpha
        (stokesSolution (k - 2) (rotOmega * x) y yp ((rotOmega ^ 2)⁻¹ * w))) =
      stokesSolution k x (rotOmega ^ 2 * y) (rotOmega ^ 3 * yp) := by
    refine stokesSolution_eq_of_asymp k (R := stokesRadius (rotOmega * x) y yp) ?_ ?_
    · intro w
      have hlin : HasDerivAt (fun z : ℂ ↦ (rotOmega ^ 2)⁻¹ * z) (rotOmega ^ 2)⁻¹ w := by
        simpa using (hasDerivAt_id w).const_mul (rotOmega ^ 2)⁻¹
      have hψ := (hasDerivAt_stokesSolution (k - 2) (rotOmega * x) y yp
        ((rotOmega ^ 2)⁻¹ * w)).hasFDerivAt.comp_hasDerivAt w hlin
      let hrot_lin : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
        LinearMap.mkContinuous
          { toFun := fun v ↦ -laxRotGauge rotAlpha v
            map_add' := fun u v ↦ by ext <;> simp [laxRotGauge_def] <;> ring
            map_smul' := fun c v ↦ by ext <;> simp [laxRotGauge_def] <;> ring }
          (‖rotAlpha‖ + ‖rotAlpha⁻¹‖)
          (fun v ↦ by
            dsimp; rw [norm_neg, Prod.norm_def]
            refine max_le ?_ ?_
            · simp only [laxRotGauge_def]; rw [norm_mul]
              exact (mul_le_mul_of_nonneg_left (norm_fst_le v) (norm_nonneg _)).trans
                (mul_le_mul_of_nonneg_right
                  (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _))
            · simp only [laxRotGauge_def]; rw [norm_mul]
              exact (mul_le_mul_of_nonneg_left (norm_snd_le v) (norm_nonneg _)).trans
                (mul_le_mul_of_nonneg_right
                  (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _)))
      have hd : HasDerivAt (fun z ↦ -laxRotGauge rotAlpha
          (stokesSolution (k - 2) (rotOmega * x) y yp ((rotOmega ^ 2)⁻¹ * z))) _ w :=
        (hrot_lin.hasFDerivAt.comp_hasDerivAt w hψ).congr_of_eventuallyEq
          (Eventually.of_forall fun z ↦ by simp [hrot_lin])
      refine hd.congr_deriv ?_
      have hsym := laxA_rot_symm hα_ne hα10 x y yp ((rotOmega ^ 2)⁻¹ * w)
        (stokesSolution (k - 2) (rotOmega * x) y yp ((rotOmega ^ 2)⁻¹ * w))
      rw [hα2, hα4, hα6] at hsym
      rw [mul_inv_cancel_left₀ (pow_ne_zero 2 rotOmega_ne_zero) w] at hsym
      have hsym' := congrArg (fun v : ℂ × ℂ ↦ (rotOmega ^ 2)⁻¹ • (-v)) hsym
      simp only [smul_neg, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 rotOmega_ne_zero),
        one_smul] at hsym'
      have hnegA : -laxA x (rotOmega ^ 2 * y) (rotOmega ^ 3 * yp) w
          (laxRotGauge rotAlpha (stokesSolution (k - 2) (rotOmega * x) y yp
            ((rotOmega ^ 2)⁻¹ * w))) =
          laxA x (rotOmega ^ 2 * y) (rotOmega ^ 3 * yp) w
            (-laxRotGauge rotAlpha (stokesSolution (k - 2) (rotOmega * x) y yp
              ((rotOmega ^ 2)⁻¹ * w))) := by
        simpa using (laxA_smul x (rotOmega ^ 2 * y) (rotOmega ^ 3 * yp) w (-1) _).symm
      rw [← hnegA, hsym']
      ext <;> simp [hrot_lin, laxRotGauge_def]
    · refine (stokesSolution_tendsto (k - 2) (rotOmega * x) y yp).congr fun r ↦ ?_
      dsimp only
      let ρ : ℝ := stokesRadius (rotOmega * x) y yp + r
      have hζ_rot : (rotOmega ^ 2)⁻¹ * ((ρ : ℂ) * stokesDir k) = (ρ : ℂ) * stokesDir (k - 2) := by
        have hk : stokesDir k = rotOmega ^ 2 * stokesDir (k - 2) := by
          rw [← stokesDir_two, ← stokesDir_add]; congr 1; omega
        rw [hk]; field_simp [rotOmega_ne_zero]
      rw [hζ_rot]
      have hu_rot := stokesU_rot k y ((ρ : ℂ) * stokesDir k)
      rw [hζ_rot] at hu_rot
      have hph_eq : laxPhase (rotOmega ^ 2 * y) (6 * (rotOmega ^ 2 * y) ^ 2 - x)
            (stokesU k (rotOmega ^ 2 * y) ((ρ : ℂ) * stokesDir k)) ((ρ : ℂ) * stokesDir k) =
          laxPhase y (6 * y ^ 2 - rotOmega * x)
            (stokesU (k - 2) y ((ρ : ℂ) * stokesDir (k - 2))) ((ρ : ℂ) * stokesDir (k - 2)) := by
        rw [hu_rot, ← hζ_rot, laxPhase_def, laxPhase_def]
        have hω5 : rotOmega ^ 5 = 1 := rotOmega_pow_five
        have hα_inv_sq : (-rotAlpha⁻¹) ^ 2 = rotOmega ^ 4 := by
          have h1 : rotAlpha ^ 2 * rotOmega ^ 4 = 1 := by rw [rotAlpha_sq, ← pow_succ', hω5]
          simpa using (inv_pow rotAlpha 2 ▸ inv_eq_of_mul_eq_one_right h1)
        have hω2_inv : (rotOmega ^ 2)⁻¹ = rotOmega ^ 3 :=
          inv_eq_of_mul_eq_one_right (by rw [← pow_add, hω5])
        rw [mul_pow (-rotAlpha⁻¹), hα_inv_sq, hω2_inv]
        have hω7 : rotOmega ^ 7 = rotOmega ^ 2 := by
          rw [show (7 : ℕ) = 5 + 2 by norm_num, pow_add, hω5, one_mul]
        have hω10 : rotOmega ^ 10 = 1 := by
          rw [show (10 : ℕ) = 5 * 2 by norm_num, pow_mul, hω5, one_pow]
        ring_nf; rw [hω10, hω7, hω5]; ring
      rw [hph_eq]
      congr 1
      have hT_rot : ∀ u : ℂ, u ≠ 0 → ∀ v : ℂ × ℂ,
          laxGaugeTInv u (-laxRotGauge rotAlpha v) = laxGaugeTInv (-rotAlpha⁻¹ * u) v := by
        intro u _ v
        ext <;> simp only [laxGaugeTInv_def, laxRotGauge_def, Prod.fst_neg, Prod.snd_neg] <;>
          field_simp [hα_ne]
      by_cases hu0 : stokesU k (rotOmega ^ 2 * y) ((ρ : ℂ) * stokesDir k) = 0
      · rw [hu_rot, hu0, mul_zero]; ext <;> simp [laxGaugeTInv_def, laxRotGauge_def]
      · rw [hT_rot _ hu0, ← hu_rot]
  exact (congrFun hfun ζ).symm

end CanonicalSolution

end PaperLib.Analysis.PainleveI

end
