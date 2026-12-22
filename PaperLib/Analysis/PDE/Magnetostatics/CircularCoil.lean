module

public import PaperLib.Analysis.PDE.Magnetostatics.Cylindrical
public import PaperLib.Analysis.PDE.Magnetostatics.RingKernel
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Massive Circular Current Turns: Biot–Savart Fields, Curl Relations, and Gauss–Legendre Quadrature

Magnetostatic field theory of a thick circular cylindrical winding (`MassiveCircularTurn`) of
rectangular meridian cross section $[R_1, R_2] \times [Z_1, Z_2]$ ($0 < R_1 < R_2$, $Z_1 < Z_2$)
carrying total azimuthal current $I$ with inverse-radius current density $J_\varphi(r) \propto 1/r$.

## Main declarations

* `PaperLib.Magnetostatics.MassiveCircularTurn`: thick circular current turn with rectangular
  meridian cross section $[R_1, R_2] \times [Z_1, Z_2]$ and total current $I$, together with its
  annular volume domain (`volumeDomain`, `volume_real_volumeDomain`) and axial midplane reflection
  (`reflectZ`).
* `PaperLib.Magnetostatics.MassiveCircularTurn.azimuthalCurrentDensity`,
  `PaperLib.Magnetostatics.MassiveCircularTurn.integral_azimuthalCurrentDensity`,
  `PaperLib.Magnetostatics.MassiveCircularTurn.coilConstant`,
  `PaperLib.Magnetostatics.MassiveCircularTurn.currentDensity3D`,
  `PaperLib.Magnetostatics.MassiveCircularTurn.vectorPotential`,
  `PaperLib.Magnetostatics.MassiveCircularTurn.magneticFluxDensity`,
  `PaperLib.Magnetostatics.MassiveCircularTurn.meridianPotential`,
  `PaperLib.Magnetostatics.MassiveCircularTurn.radialFluxDensity`,
  `PaperLib.Magnetostatics.MassiveCircularTurn.axialFluxDensity`: inverse-radius azimuthal current
  density normalized so $\int_{Z_1}^{Z_2}\int_{R_1}^{R_2} J_\varphi(r)\,\mathrm{d}r\,\mathrm{d}z =
  I$, coil constant $C_{\mathrm{coil}}$, 3D Biot--Savart vector potential and magnetic flux
  density, and meridian field components.
* `PaperLib.Magnetostatics.MassiveCircularTurn.vectorPotential_cylPoint`,
  `PaperLib.Magnetostatics.MassiveCircularTurn.magneticFluxDensity_cylPoint`,
  `PaperLib.Magnetostatics.MassiveCircularTurn.meridianPotential_eq_triple_integral`,
  `PaperLib.Magnetostatics.MassiveCircularTurn.radialFluxDensity_eq_triple_integral`,
  `PaperLib.Magnetostatics.MassiveCircularTurn.axialFluxDensity_eq_triple_integral`: full 3D
  axisymmetric frame decomposition and cylindrical triple-integral representations on the central
  bore $|R| < R_1$.
* `PaperLib.Magnetostatics.MassiveCircularTurn.hasDerivAt_meridianPotential_Z`,
  `PaperLib.Magnetostatics.MassiveCircularTurn.radialFluxDensity_eq_neg_deriv_Z`,
  `PaperLib.Magnetostatics.MassiveCircularTurn.hasDerivAt_mul_meridianPotential_R`,
  `PaperLib.Magnetostatics.MassiveCircularTurn.axialFluxDensity_eq_one_div_mul_deriv_R`,
  `PaperLib.Magnetostatics.MassiveCircularTurn.axialFluxDensity_eq_one_div_mul_triple_integral`:
  axisymmetric curl relations $B_R = -\partial_Z A_\varphi$ and
  $B_Z = \frac{1}{R}\partial_R(R A_\varphi)$ on the central bore.
* `PaperLib.Magnetostatics.MassiveCircularTurn.radialFluxDensity_eq_cornerSum`,
  `PaperLib.Magnetostatics.MassiveCircularTurn.axialFluxDensity_eq_cornerSum`,
  `PaperLib.Magnetostatics.MassiveCircularTurn.radialFluxDensity_reflectZ`,
  `PaperLib.Magnetostatics.MassiveCircularTurn.radialFluxDensity_zero_of_symm`,
  `PaperLib.Magnetostatics.MassiveCircularTurn.axialFluxDensity_reflectZ`,
  `PaperLib.Magnetostatics.MassiveCircularTurn.radialFluxDensity_zero_obs`,
  `PaperLib.Magnetostatics.MassiveCircularTurn.axialFluxDensity_zero_obs`,
  `PaperLib.Magnetostatics.MassiveCircularTurn.axialFluxDensity_zero_obs_pos`: semi-analytical
  four-corner logarithmic reduction, axial reflection symmetries, and on-axis ($R = 0$) closed-form
  positivity.
* `PaperLib.Magnetostatics.MassiveCircularTurn.radialCornerAngularIntegrand`,
  `PaperLib.Magnetostatics.MassiveCircularTurn.axialCornerAngularIntegrand`,
  `PaperLib.Magnetostatics.MassiveCircularTurn.gaussLegendreRadialFluxDensity`,
  `PaperLib.Magnetostatics.MassiveCircularTurn.gaussLegendreAxialFluxDensity`,
  `PaperLib.Magnetostatics.MassiveCircularTurn.gaussLegendreAxialFluxDensity_zero_obs_eq`,
  `PaperLib.Magnetostatics.MassiveCircularTurn.abs_radialFluxDensity_sub_gaussLegendre_le`,
  `PaperLib.Magnetostatics.MassiveCircularTurn.abs_axialFluxDensity_sub_gaussLegendre_le`,
  `PaperLib.Magnetostatics.MassiveCircularTurn.tendsto_gaussLegendreRadialFluxDensity`,
  `PaperLib.Magnetostatics.MassiveCircularTurn.tendsto_gaussLegendreAxialFluxDensity`:
  $(M + 1)$-point Gauss--Legendre angular quadrature on $[0, 2\pi]$, exactness on the symmetry
  axis, order-$O((2\pi)^{2M+3} / (2M+2)!)$ error bounds, and convergence as $M \to \infty$.

## References

* Pavel Karban, David Pánek, Tamás Orosz, Ivo Doležel, *Semi-Analytical Solution for a
  Multi-Objective TEAM Benchmark Problem*, arXiv:2008.06954 (2020) (source licensed under CC BY
  4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Interval Polynomial Real Topology

namespace PaperLib.Magnetostatics

/-! ### 1. Massive Circular Current Turn and Annular Domain -/

/-- A thick circular current turn of rectangular meridian cross section $[R_1, R_2] \times
[Z_1, Z_2]$ ($0 < R_1 < R_2$, $Z_1 < Z_2$) carrying total azimuthal current $I$. -/
@[ext]
structure MassiveCircularTurn where
  /-- Inner radius $R_1 > 0$ of the rectangular meridian cross section. -/
  R₁ : ℝ
  /-- Outer radius $R_2 > R_1$ of the rectangular meridian cross section. -/
  R₂ : ℝ
  /-- Lower axial coordinate $Z_1$ of the rectangular meridian cross section. -/
  Z₁ : ℝ
  /-- Upper axial coordinate $Z_2 > Z_1$ of the rectangular meridian cross section. -/
  Z₂ : ℝ
  /-- Total azimuthal winding current $I \in \mathbb{R}$. -/
  I : ℝ
  /-- Strict positivity of the inner radius $R_1$. -/
  hR₁ : 0 < R₁
  /-- Strict radial thickness $R_1 < R_2$. -/
  hR : R₁ < R₂
  /-- Strict axial height $Z_1 < Z_2$. -/
  hZ : Z₁ < Z₂

namespace MassiveCircularTurn

/-- Strict positivity of the outer radius $R_2$. -/
theorem hR₂ (T : MassiveCircularTurn) : 0 < T.R₂ :=
  T.hR₁.trans T.hR

/-- Strict positivity of the radial thickness $R_2 - R_1$. -/
theorem sub_R_pos (T : MassiveCircularTurn) : 0 < T.R₂ - T.R₁ :=
  sub_pos.mpr T.hR

/-- Strict positivity of the axial height $Z_2 - Z_1$. -/
theorem sub_Z_pos (T : MassiveCircularTurn) : 0 < T.Z₂ - T.Z₁ :=
  sub_pos.mpr T.hZ

/-- The radius ratio $R_2 / R_1$ exceeds $1$. -/
theorem one_lt_R₂_div_R₁ (T : MassiveCircularTurn) : 1 < T.R₂ / T.R₁ :=
  (one_lt_div T.hR₁).mpr T.hR

/-- Strict positivity of $\ln(R_2 / R_1)$. -/
theorem log_R₂_div_R₁_pos (T : MassiveCircularTurn) : 0 < Real.log (T.R₂ / T.R₁) :=
  Real.log_pos T.one_lt_R₂_div_R₁

/-- Three-dimensional solid annular domain occupied by the turn `T`. -/
@[expose] def volumeDomain (T : MassiveCircularTurn) : Set (EuclideanSpace ℝ (Fin 3)) :=
  annularRing T.R₁ T.R₂ T.Z₁ T.Z₂

theorem volumeDomain_def (T : MassiveCircularTurn) :
    T.volumeDomain = annularRing T.R₁ T.R₂ T.Z₁ T.Z₂ := rfl

@[grind =]
theorem mem_volumeDomain_iff (T : MassiveCircularTurn) (y : EuclideanSpace ℝ (Fin 3)) :
    y ∈ T.volumeDomain ↔
      T.R₁ ≤ cylRadius y ∧ cylRadius y ≤ T.R₂ ∧ T.Z₁ ≤ y 2 ∧ y 2 ≤ T.Z₂ := Iff.rfl

/-- Compactness of `T.volumeDomain` in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isCompact_volumeDomain (T : MassiveCircularTurn) : IsCompact T.volumeDomain :=
  isCompact_annularRing T.R₁ T.R₂ T.Z₁ T.Z₂

/-- Borel measurability of `T.volumeDomain`. -/
theorem measurableSet_volumeDomain (T : MassiveCircularTurn) : MeasurableSet T.volumeDomain :=
  measurableSet_annularRing T.R₁ T.R₂ T.Z₁ T.Z₂

/-- Nonemptiness of `T.volumeDomain`. -/
theorem nonempty_volumeDomain (T : MassiveCircularTurn) : T.volumeDomain.Nonempty :=
  nonempty_annularRing T.hR₁.le T.hR.le T.hZ.le

/-- The origin lies strictly inside the central bore and outside `T.volumeDomain`. -/
theorem zero_notMem_volumeDomain (T : MassiveCircularTurn) :
    (0 : EuclideanSpace ℝ (Fin 3)) ∉ T.volumeDomain :=
  zero_notMem_annularRing_of_pos T.hR₁

/-- Exact real Lebesgue volume $\pi (R_2^2 - R_1^2)(Z_2 - Z_1)$ of `T.volumeDomain`. -/
theorem volume_real_volumeDomain (T : MassiveCircularTurn) :
    volume.real T.volumeDomain = Real.pi * (T.R₂ ^ 2 - T.R₁ ^ 2) * (T.Z₂ - T.Z₁) :=
  volume_real_annularRing T.hR₁.le T.hR.le T.hZ.le

/-- Strict positivity of the three-dimensional Lebesgue volume of `T.volumeDomain`. -/
theorem volume_real_volumeDomain_pos (T : MassiveCircularTurn) :
    0 < volume.real T.volumeDomain :=
  volume_real_annularRing_pos T.hR₁.le T.hR T.hZ

/-- Reflection of a circular turn across the axial midplane $z = 0$, mapping
$[Z_1, Z_2] \mapsto [-Z_2, -Z_1]$. -/
@[expose] def reflectZ (T : MassiveCircularTurn) : MassiveCircularTurn where
  R₁ := T.R₁
  R₂ := T.R₂
  Z₁ := -T.Z₂
  Z₂ := -T.Z₁
  I := T.I
  hR₁ := T.hR₁
  hR := T.hR
  hZ := neg_lt_neg T.hZ

theorem reflectZ_def (T : MassiveCircularTurn) :
    T.reflectZ =
      { R₁ := T.R₁, R₂ := T.R₂, Z₁ := -T.Z₂, Z₂ := -T.Z₁, I := T.I,
        hR₁ := T.hR₁, hR := T.hR, hZ := neg_lt_neg T.hZ } := rfl

@[simp, grind =]
theorem reflectZ_R₁ (T : MassiveCircularTurn) : T.reflectZ.R₁ = T.R₁ := rfl

@[simp, grind =]
theorem reflectZ_R₂ (T : MassiveCircularTurn) : T.reflectZ.R₂ = T.R₂ := rfl

@[simp, grind =]
theorem reflectZ_Z₁ (T : MassiveCircularTurn) : T.reflectZ.Z₁ = -T.Z₂ := rfl

@[simp, grind =]
theorem reflectZ_Z₂ (T : MassiveCircularTurn) : T.reflectZ.Z₂ = -T.Z₁ := rfl

@[simp, grind =]
theorem reflectZ_I (T : MassiveCircularTurn) : T.reflectZ.I = T.I := rfl

/-- Axial midplane reflection `reflectZ` is an involution. -/
@[simp, grind =]
theorem reflectZ_reflectZ (T : MassiveCircularTurn) : T.reflectZ.reflectZ = T := by
  ext <;> simp

/-! ### 2. Inverse-Radius Current Density, Coil Constant, and 3D Biot–Savart Fields -/

/-- Inverse-radius azimuthal current density
$J_\varphi(r) = I / \bigl(r (Z_2 - Z_1) \ln(R_2 / R_1)\bigr)$ on $[R_1, R_2] \times [Z_1, Z_2]$. -/
@[expose] noncomputable def azimuthalCurrentDensity (T : MassiveCircularTurn) (r : ℝ) : ℝ :=
  T.I / (r * (T.Z₂ - T.Z₁) * Real.log (T.R₂ / T.R₁))

theorem azimuthalCurrentDensity_def (T : MassiveCircularTurn) (r : ℝ) :
    T.azimuthalCurrentDensity r = T.I / (r * (T.Z₂ - T.Z₁) * Real.log (T.R₂ / T.R₁)) := rfl

/-- Meridian normalization of `azimuthalCurrentDensity`: integrating $J_\varphi(r)$ over the
rectangular cross section $[R_1, R_2] \times [Z_1, Z_2]$ recovers the total current $I$. -/
theorem integral_azimuthalCurrentDensity (T : MassiveCircularTurn) :
    ∫ _ in T.Z₁..T.Z₂, ∫ r in T.R₁..T.R₂, T.azimuthalCurrentDensity r = T.I := by
  have hZ_ne : T.Z₂ - T.Z₁ ≠ 0 := T.sub_Z_pos.ne'
  have hlog_ne : Real.log (T.R₂ / T.R₁) ≠ 0 := T.log_R₂_div_R₁_pos.ne'
  set c : ℝ := T.I / ((T.Z₂ - T.Z₁) * Real.log (T.R₂ / T.R₁))
  have hfun : ∀ r : ℝ, T.azimuthalCurrentDensity r = c * r⁻¹ := fun r ↦ by
    rw [azimuthalCurrentDensity_def]
    simp only [c, div_eq_mul_inv, mul_inv]
    ring
  have hr : (∫ r in T.R₁..T.R₂, T.azimuthalCurrentDensity r) = T.I / (T.Z₂ - T.Z₁) := by
    simp_rw [hfun]
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos T.hR₁ T.hR₂]
    simp only [c]
    field_simp [hZ_ne, hlog_ne]
  simp_rw [hr]
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_div_cancel₀ _ hZ_ne]

/-- Magnetostatic coil constant
$C_{\mathrm{coil}} = \mu_0 I / \bigl(4\pi (Z_2 - Z_1) \ln(R_2 / R_1)\bigr)$. -/
@[expose] noncomputable def coilConstant (T : MassiveCircularTurn) (μ₀ : ℝ) : ℝ :=
  μ₀ * T.I / (4 * Real.pi * (T.Z₂ - T.Z₁) * Real.log (T.R₂ / T.R₁))

theorem coilConstant_def (T : MassiveCircularTurn) (μ₀ : ℝ) :
    T.coilConstant μ₀ = μ₀ * T.I / (4 * Real.pi * (T.Z₂ - T.Z₁) * Real.log (T.R₂ / T.R₁)) := rfl

/-- Strict positivity of `T.coilConstant μ₀` whenever $\mu_0 I > 0$. -/
theorem coilConstant_pos (T : MassiveCircularTurn) {μ₀ : ℝ} (hμI : 0 < μ₀ * T.I) :
    0 < T.coilConstant μ₀ := by
  rw [coilConstant_def]
  have hZ : 0 < T.Z₂ - T.Z₁ := T.sub_Z_pos
  have hlog : 0 < Real.log (T.R₂ / T.R₁) := T.log_R₂_div_R₁_pos
  positivity

/-- Invariance of `coilConstant` under midplane reflection `reflectZ`. -/
@[simp, grind =]
theorem coilConstant_reflectZ (T : MassiveCircularTurn) (μ₀ : ℝ) :
    T.reflectZ.coilConstant μ₀ = T.coilConstant μ₀ := by
  simp only [coilConstant_def, reflectZ_I, reflectZ_Z₂, reflectZ_Z₁, reflectZ_R₂, reflectZ_R₁]
  ring_nf

/-- Three-dimensional azimuthal current density vector field
$\mathbf{J}(y) = \mathbf{1}_{V}(y)\,\frac{J_\varphi(\rho(y))}{\rho(y)}\,(-y_1, y_0, 0)$
supported on `T.volumeDomain`. -/
@[expose] noncomputable def currentDensity3D (T : MassiveCircularTurn)
    (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  T.volumeDomain.indicator
    (fun w ↦ (T.azimuthalCurrentDensity (cylRadius w) / cylRadius w) •
      WithLp.toLp 2 ![-w 1, w 0, 0]) y

theorem currentDensity3D_def (T : MassiveCircularTurn) (y : EuclideanSpace ℝ (Fin 3)) :
    T.currentDensity3D y =
      T.volumeDomain.indicator
        (fun w ↦ (T.azimuthalCurrentDensity (cylRadius w) / cylRadius w) •
          WithLp.toLp 2 ![-w 1, w 0, 0]) y := rfl

/-- Vanishing of `T.currentDensity3D` outside `T.volumeDomain`. -/
theorem currentDensity3D_of_notMem (T : MassiveCircularTurn) {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∉ T.volumeDomain) : T.currentDensity3D y = 0 := by
  rw [currentDensity3D_def, indicator_of_notMem hy]

/-- Evaluation of `T.currentDensity3D` at a cylindrical source point `cylPoint r ψ z` inside the
cross section $r \in [R_1, R_2]$, $z \in [Z_1, Z_2]$. -/
theorem currentDensity3D_cylPoint (T : MassiveCircularTurn) {r ψ z : ℝ}
    (hr : r ∈ Icc T.R₁ T.R₂) (hz : z ∈ Icc T.Z₁ T.Z₂) :
    T.currentDensity3D (cylPoint r ψ z) = T.azimuthalCurrentDensity r • unitAzimuthalVec ψ := by
  have hmem : cylPoint r ψ z ∈ T.volumeDomain :=
    cylPoint_mem_annularRing T.hR₁.le hr hz
  have hr_pos : 0 < r := lt_of_lt_of_le T.hR₁ hr.1
  have hvec : WithLp.toLp 2 ![-(cylPoint r ψ z) 1, (cylPoint r ψ z) 0, 0] =
      r • unitAzimuthalVec ψ := by
    ext i
    fin_cases i <;> simp [unitAzimuthalVec_def]
  rw [currentDensity3D_def, indicator_of_mem hmem,
    cylRadius_cylPoint_of_nonneg hr_pos.le, hvec, smul_smul,
    div_mul_cancel₀ _ hr_pos.ne']

/-- Three-dimensional Biot--Savart magnetic vector potential
$\mathbf{A}(x) = \frac{\mu_0}{4\pi} \int_{V} \frac{\mathbf{J}(y)}{\|x - y\|}\,\mathrm{d}y$. -/
@[expose] noncomputable def vectorPotential (T : MassiveCircularTurn) (μ₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (μ₀ / (4 * Real.pi)) • ∫ y in T.volumeDomain, ‖x - y‖⁻¹ • T.currentDensity3D y

theorem vectorPotential_def (T : MassiveCircularTurn) (μ₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    T.vectorPotential μ₀ x =
      (μ₀ / (4 * Real.pi)) • ∫ y in T.volumeDomain, ‖x - y‖⁻¹ • T.currentDensity3D y := rfl

/-- Three-dimensional Biot--Savart magnetic flux density
$\mathbf{B}(x) = \frac{\mu_0}{4\pi} \int_{V} \frac{\mathbf{J}(y) \times (x - y)}{\|x - y\|^3}
\,\mathrm{d}y$. -/
@[expose] noncomputable def magneticFluxDensity (T : MassiveCircularTurn) (μ₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (μ₀ / (4 * Real.pi)) •
    ∫ y in T.volumeDomain, (‖x - y‖ ^ 3)⁻¹ • cross3D (T.currentDensity3D y) (x - y)

theorem magneticFluxDensity_def (T : MassiveCircularTurn) (μ₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    T.magneticFluxDensity μ₀ x =
      (μ₀ / (4 * Real.pi)) •
        ∫ y in T.volumeDomain, (‖x - y‖ ^ 3)⁻¹ • cross3D (T.currentDensity3D y) (x - y) := rfl

/-- Meridian azimuthal vector potential $A_\varphi(R, Z) = \langle \mathbf{A}(R, 0, Z),\,
\hat{e}_\varphi(0) \rangle$. -/
@[expose] noncomputable def meridianPotential (T : MassiveCircularTurn) (μ₀ R Z : ℝ) : ℝ :=
  inner ℝ (T.vectorPotential μ₀ (cylPoint R 0 Z)) (unitAzimuthalVec 0)

theorem meridianPotential_def (T : MassiveCircularTurn) (μ₀ R Z : ℝ) :
    T.meridianPotential μ₀ R Z =
      inner ℝ (T.vectorPotential μ₀ (cylPoint R 0 Z)) (unitAzimuthalVec 0) := rfl

/-- Meridian radial magnetic flux density $B_R(R, Z) = \langle \mathbf{B}(R, 0, Z),\,
\hat{e}_r(0) \rangle$. -/
@[expose] noncomputable def radialFluxDensity (T : MassiveCircularTurn) (μ₀ R Z : ℝ) : ℝ :=
  inner ℝ (T.magneticFluxDensity μ₀ (cylPoint R 0 Z)) (unitRadialVec 0)

theorem radialFluxDensity_def (T : MassiveCircularTurn) (μ₀ R Z : ℝ) :
    T.radialFluxDensity μ₀ R Z =
      inner ℝ (T.magneticFluxDensity μ₀ (cylPoint R 0 Z)) (unitRadialVec 0) := rfl

/-- Meridian axial magnetic flux density $B_Z(R, Z) = \langle \mathbf{B}(R, 0, Z),\,
\hat{e}_z \rangle$. -/
@[expose] noncomputable def axialFluxDensity (T : MassiveCircularTurn) (μ₀ R Z : ℝ) : ℝ :=
  inner ℝ (T.magneticFluxDensity μ₀ (cylPoint R 0 Z)) unitAxialVec

theorem axialFluxDensity_def (T : MassiveCircularTurn) (μ₀ R Z : ℝ) :
    T.axialFluxDensity μ₀ R Z =
      inner ℝ (T.magneticFluxDensity μ₀ (cylPoint R 0 Z)) unitAxialVec := rfl

/-! ### 3. 3D Axisymmetric Decomposition and Triple-Integral Formulas on Bore -/

private lemma norm_cylPoint_sub (R θ Z r φ z : ℝ) :
    ‖cylPoint R θ Z - cylPoint r (θ + φ) z‖ = chordDist r R φ (Z - z) := by
  have hsq : ‖cylPoint R θ Z - cylPoint r (θ + φ) z‖ ^ 2 = chordDist r R φ (Z - z) ^ 2 := by
    rw [norm_sq_cylPoint_sub, chordDist_sq]
  have h1 := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (chordDist_nonneg _ _ _ _)] at h1

private lemma sub_ne_zero_of_abs_lt_of_mem (T : MassiveCircularTurn) {R : ℝ} (hR : |R| < T.R₁)
    (θ Z : ℝ) {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ T.volumeDomain) :
    cylPoint R θ Z - y ≠ 0 := by
  intro hzero
  have heq : cylPoint R θ Z = y := sub_eq_zero.mp hzero
  have hr1 : cylRadius (cylPoint R θ Z) = |R| := cylRadius_cylPoint R θ Z
  rw [heq] at hr1
  have hr2 : T.R₁ ≤ cylRadius y := (T.mem_volumeDomain_iff y).mp hy |>.1
  linarith

private lemma continuousOn_currentDensity3D (T : MassiveCircularTurn) :
    ContinuousOn T.currentDensity3D T.volumeDomain := by
  have hcongr : EqOn T.currentDensity3D
      (fun y : EuclideanSpace ℝ (Fin 3) ↦
        (T.azimuthalCurrentDensity (cylRadius y) / cylRadius y) •
          WithLp.toLp 2 ![-y 1, y 0, 0]) T.volumeDomain := fun y hy ↦ by
    simp only [currentDensity3D_def, indicator_of_mem hy]
  refine ContinuousOn.congr ?_ hcongr
  have hρ_ne : ∀ y ∈ T.volumeDomain, cylRadius y ≠ 0 := fun y hy ↦
    (lt_of_lt_of_le T.hR₁ ((T.mem_volumeDomain_iff y).mp hy).1).ne'
  have hρ_den : ∀ y ∈ T.volumeDomain,
      cylRadius y * (T.Z₂ - T.Z₁) * Real.log (T.R₂ / T.R₁) ≠ 0 := fun y hy ↦
    mul_ne_zero (mul_ne_zero (hρ_ne y hy) T.sub_Z_pos.ne') T.log_R₂_div_R₁_pos.ne'
  have hJ : ContinuousOn (fun y : EuclideanSpace ℝ (Fin 3) ↦
      T.azimuthalCurrentDensity (cylRadius y)) T.volumeDomain :=
    continuousOn_const.div
      ((continuous_cylRadius.continuousOn.mul continuousOn_const).mul continuousOn_const)
      hρ_den
  have hvec : Continuous (fun y : EuclideanSpace ℝ (Fin 3) ↦
      WithLp.toLp 2 ![-y 1, y 0, 0]) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i <;> dsimp <;> fun_prop
  exact (hJ.div continuous_cylRadius.continuousOn hρ_ne).smul hvec.continuousOn

private lemma continuousOn_vectorPotential_integrand (T : MassiveCircularTurn) {R : ℝ}
    (hR : |R| < T.R₁) (θ Z : ℝ) :
    ContinuousOn (fun y : EuclideanSpace ℝ (Fin 3) ↦
      ‖cylPoint R θ Z - y‖⁻¹ • T.currentDensity3D y) T.volumeDomain := by
  have hnorm : ContinuousOn (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖cylPoint R θ Z - y‖⁻¹)
      T.volumeDomain :=
    (continuous_const.sub continuous_id).norm.continuousOn.inv₀ fun y hy ↦
      norm_ne_zero_iff.mpr (sub_ne_zero_of_abs_lt_of_mem T hR θ Z hy)
  exact hnorm.smul (continuousOn_currentDensity3D T)

private lemma continuousOn_magneticFluxDensity_integrand (T : MassiveCircularTurn) {R : ℝ}
    (hR : |R| < T.R₁) (θ Z : ℝ) :
    ContinuousOn (fun y : EuclideanSpace ℝ (Fin 3) ↦
      (‖cylPoint R θ Z - y‖ ^ 3)⁻¹ • cross3D (T.currentDensity3D y) (cylPoint R θ Z - y))
      T.volumeDomain := by
  have hnorm : ContinuousOn (fun y : EuclideanSpace ℝ (Fin 3) ↦ (‖cylPoint R θ Z - y‖ ^ 3)⁻¹)
      T.volumeDomain :=
    ((continuous_const.sub continuous_id).norm.pow 3).continuousOn.inv₀ fun y hy ↦
      pow_ne_zero 3 (norm_ne_zero_iff.mpr (sub_ne_zero_of_abs_lt_of_mem T hR θ Z hy))
  have hcross : ContinuousOn (fun y : EuclideanSpace ℝ (Fin 3) ↦
      cross3D (T.currentDensity3D y) (cylPoint R θ Z - y)) T.volumeDomain :=
    continuous_cross3D.comp_continuousOn
      ((continuousOn_currentDensity3D T).prodMk
        (continuous_const.sub continuous_id).continuousOn)
  exact hnorm.smul hcross

private lemma integral_zero_two_pi_eq_zero_of_reflect {f : ℝ → ℝ}
    (hf : ∀ φ : ℝ, f (2 * Real.pi - φ) = -f φ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), f φ = 0 := by
  have hsub := intervalIntegral.integral_comp_sub_left f (2 * Real.pi)
    (a := (0 : ℝ)) (b := 2 * Real.pi)
  rw [sub_self, sub_zero] at hsub
  simp_rw [hf, intervalIntegral.integral_neg] at hsub
  linarith

private lemma inner_vectorPotential_cylPoint (T : MassiveCircularTurn) {R : ℝ} (hR : |R| < T.R₁)
    (μ₀ θ Z : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (T.vectorPotential μ₀ (cylPoint R θ Z)) w =
      T.coilConstant μ₀ * ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in T.R₁..T.R₂, ∫ z in T.Z₁..T.Z₂,
        inner ℝ (unitAzimuthalVec (θ + φ)) w / chordDist r R φ (Z - z) := by
  have hint : IntegrableOn
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖cylPoint R θ Z - y‖⁻¹ • T.currentDensity3D y)
      T.volumeDomain volume :=
    (continuousOn_vectorPotential_integrand T hR θ Z).integrableOn_compact T.isCompact_volumeDomain
  have hint_inner : IntegrableOn
      (fun y : EuclideanSpace ℝ (Fin 3) ↦
        inner ℝ w (‖cylPoint R θ Z - y‖⁻¹ • T.currentDensity3D y))
      T.volumeDomain volume :=
    (innerSL ℝ w).integrable_comp hint
  rw [vectorPotential_def, real_inner_smul_left,
    real_inner_comm w (∫ y in T.volumeDomain, ‖cylPoint R θ Z - y‖⁻¹ • T.currentDensity3D y),
    ← innerSL_apply_apply (𝕜 := ℝ) w, ← (innerSL ℝ w).integral_comp_comm hint]
  simp only [innerSL_apply_apply]
  rw [volumeDomain_def, setIntegral_annularRing_shift T.hR₁.le T.hR.le T.hZ.le hint_inner θ]
  have hcongr :
      (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in T.R₁..T.R₂, ∫ z in T.Z₁..T.Z₂,
          r • inner ℝ w (‖cylPoint R θ Z - cylPoint r (θ + φ) z‖⁻¹ •
            T.currentDensity3D (cylPoint r (θ + φ) z))) =
        (T.I / ((T.Z₂ - T.Z₁) * Real.log (T.R₂ / T.R₁))) *
          ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in T.R₁..T.R₂, ∫ z in T.Z₁..T.Z₂,
            inner ℝ (unitAzimuthalVec (θ + φ)) w / chordDist r R φ (Z - z) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le T.hR.le] at hr
    have hr0 : r ≠ 0 := (lt_of_lt_of_le T.hR₁ hr.1).ne'
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [uIcc_of_le T.hZ.le] at hz
    rw [T.currentDensity3D_cylPoint hr hz, norm_cylPoint_sub, real_inner_smul_right,
      real_inner_smul_right, real_inner_comm w, smul_eq_mul, azimuthalCurrentDensity_def]
    have hZ : T.Z₂ - T.Z₁ ≠ 0 := T.sub_Z_pos.ne'
    have hlog : Real.log (T.R₂ / T.R₁) ≠ 0 := T.log_R₂_div_R₁_pos.ne'
    field_simp [hr0, hZ, hlog]
  rw [hcongr, ← mul_assoc]
  congr 1
  have hZ : T.Z₂ - T.Z₁ ≠ 0 := T.sub_Z_pos.ne'
  have hlog : Real.log (T.R₂ / T.R₁) ≠ 0 := T.log_R₂_div_R₁_pos.ne'
  rw [coilConstant_def]
  field_simp [hZ, hlog]

private lemma inner_magneticFluxDensity_cylPoint (T : MassiveCircularTurn) {R : ℝ}
    (hR : |R| < T.R₁) (μ₀ θ Z : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (T.magneticFluxDensity μ₀ (cylPoint R θ Z)) w =
      T.coilConstant μ₀ * ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in T.R₁..T.R₂, ∫ z in T.Z₁..T.Z₂,
        inner ℝ (cross3D (unitAzimuthalVec (θ + φ)) (cylPoint R θ Z - cylPoint r (θ + φ) z)) w /
          chordDist r R φ (Z - z) ^ 3 := by
  have hint : IntegrableOn
      (fun y : EuclideanSpace ℝ (Fin 3) ↦
        (‖cylPoint R θ Z - y‖ ^ 3)⁻¹ • cross3D (T.currentDensity3D y) (cylPoint R θ Z - y))
      T.volumeDomain volume :=
    (continuousOn_magneticFluxDensity_integrand T hR θ Z).integrableOn_compact
      T.isCompact_volumeDomain
  have hint_inner : IntegrableOn
      (fun y : EuclideanSpace ℝ (Fin 3) ↦
        inner ℝ w ((‖cylPoint R θ Z - y‖ ^ 3)⁻¹ •
          cross3D (T.currentDensity3D y) (cylPoint R θ Z - y)))
      T.volumeDomain volume :=
    (innerSL ℝ w).integrable_comp hint
  rw [magneticFluxDensity_def, real_inner_smul_left,
    real_inner_comm w (∫ y in T.volumeDomain,
      (‖cylPoint R θ Z - y‖ ^ 3)⁻¹ • cross3D (T.currentDensity3D y) (cylPoint R θ Z - y)),
    ← innerSL_apply_apply (𝕜 := ℝ) w, ← (innerSL ℝ w).integral_comp_comm hint]
  simp only [innerSL_apply_apply]
  rw [volumeDomain_def, setIntegral_annularRing_shift T.hR₁.le T.hR.le T.hZ.le hint_inner θ]
  have hcongr :
      (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in T.R₁..T.R₂, ∫ z in T.Z₁..T.Z₂,
          r • inner ℝ w ((‖cylPoint R θ Z - cylPoint r (θ + φ) z‖ ^ 3)⁻¹ •
            cross3D (T.currentDensity3D (cylPoint r (θ + φ) z))
              (cylPoint R θ Z - cylPoint r (θ + φ) z))) =
        (T.I / ((T.Z₂ - T.Z₁) * Real.log (T.R₂ / T.R₁))) *
          ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in T.R₁..T.R₂, ∫ z in T.Z₁..T.Z₂,
            inner ℝ (cross3D (unitAzimuthalVec (θ + φ))
              (cylPoint R θ Z - cylPoint r (θ + φ) z)) w / chordDist r R φ (Z - z) ^ 3 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le T.hR.le] at hr
    have hr0 : r ≠ 0 := (lt_of_lt_of_le T.hR₁ hr.1).ne'
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [uIcc_of_le T.hZ.le] at hz
    rw [T.currentDensity3D_cylPoint hr hz, cross3D_smul_left, norm_cylPoint_sub,
      real_inner_smul_right, real_inner_smul_right, real_inner_comm w, smul_eq_mul,
      azimuthalCurrentDensity_def]
    have hZ : T.Z₂ - T.Z₁ ≠ 0 := T.sub_Z_pos.ne'
    have hlog : Real.log (T.R₂ / T.R₁) ≠ 0 := T.log_R₂_div_R₁_pos.ne'
    field_simp [hr0, hZ, hlog]
  rw [hcongr, ← mul_assoc]
  congr 1
  have hZ : T.Z₂ - T.Z₁ ≠ 0 := T.sub_Z_pos.ne'
  have hlog : Real.log (T.R₂ / T.R₁) ≠ 0 := T.log_R₂_div_R₁_pos.ne'
  rw [coilConstant_def]
  field_simp [hZ, hlog]

/-- Cylindrical triple-integral representation of `meridianPotential` on the central bore
$|R| < R_1$. -/
theorem meridianPotential_eq_triple_integral (T : MassiveCircularTurn) {R : ℝ}
    (hR : |R| < T.R₁) (μ₀ Z : ℝ) :
    T.meridianPotential μ₀ R Z =
      T.coilConstant μ₀ * ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in T.R₁..T.R₂, ∫ z in T.Z₁..T.Z₂,
        Real.cos φ / chordDist r R φ (Z - z) := by
  have h0 : ∀ φ : ℝ, inner ℝ (unitAzimuthalVec φ) (unitAzimuthalVec 0) = Real.cos φ := fun φ ↦ by
    simpa using inner_unitAzimuthalVec_add_self 0 φ
  rw [meridianPotential_def, inner_vectorPotential_cylPoint T hR μ₀ 0 Z (unitAzimuthalVec 0)]
  simp only [zero_add, h0]

/-- Cylindrical triple-integral representation of `radialFluxDensity` on the central bore
$|R| < R_1$. -/
theorem radialFluxDensity_eq_triple_integral (T : MassiveCircularTurn) {R : ℝ}
    (hR : |R| < T.R₁) (μ₀ Z : ℝ) :
    T.radialFluxDensity μ₀ R Z =
      T.coilConstant μ₀ * ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in T.R₁..T.R₂, ∫ z in T.Z₁..T.Z₂,
        radialIntegrand r R φ z Z := by
  rw [radialFluxDensity_def, inner_magneticFluxDensity_cylPoint T hR μ₀ 0 Z (unitRadialVec 0)]
  simp only [inner_cross3D_azimuthal_sub_radial, ← radialIntegrand_eq_div_chordDist_cube]

/-- Cylindrical triple-integral representation of `axialFluxDensity` on the central bore
$|R| < R_1$. -/
theorem axialFluxDensity_eq_triple_integral (T : MassiveCircularTurn) {R : ℝ}
    (hR : |R| < T.R₁) (μ₀ Z : ℝ) :
    T.axialFluxDensity μ₀ R Z =
      T.coilConstant μ₀ * ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in T.R₁..T.R₂, ∫ z in T.Z₁..T.Z₂,
        axialBiotSavartIntegrand r R φ z Z := by
  rw [axialFluxDensity_def, inner_magneticFluxDensity_cylPoint T hR μ₀ 0 Z unitAxialVec]
  simp only [inner_cross3D_azimuthal_sub_axial, ← axialBiotSavartIntegrand_def]

/-- Three-dimensional azimuthal symmetry of `vectorPotential` on the bore $0 \le R < R_1$:
$\mathbf{A}(\mathrm{cylPoint}(R, \theta, Z)) = A_\varphi(R, Z)\, \hat{e}_\varphi(\theta)$. -/
theorem vectorPotential_cylPoint (T : MassiveCircularTurn) {R : ℝ} (hR : 0 ≤ R)
    (hR₁ : R < T.R₁) (μ₀ θ Z : ℝ) :
    T.vectorPotential μ₀ (cylPoint R θ Z) =
      T.meridianPotential μ₀ R Z • unitAzimuthalVec θ := by
  have habs : |R| < T.R₁ := by rwa [abs_of_nonneg hR]
  have hrad : inner ℝ (T.vectorPotential μ₀ (cylPoint R θ Z)) (unitRadialVec θ) = 0 := by
    rw [inner_vectorPotential_cylPoint T habs μ₀ θ Z (unitRadialVec θ)]
    simp only [inner_unitAzimuthalVec_add_unitRadialVec]
    have hzero : (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in T.R₁..T.R₂, ∫ z in T.Z₁..T.Z₂,
        -Real.sin φ / chordDist r R φ (Z - z)) = 0 := by
      refine integral_zero_two_pi_eq_zero_of_reflect fun φ ↦ ?_
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun z _ ↦ ?_
      simp only [chordDist_def, Real.sin_two_pi_sub, Real.cos_two_pi_sub]
      ring
    rw [hzero, mul_zero]
  have hazi : inner ℝ (T.vectorPotential μ₀ (cylPoint R θ Z)) (unitAzimuthalVec θ) =
      T.meridianPotential μ₀ R Z := by
    rw [inner_vectorPotential_cylPoint T habs μ₀ θ Z (unitAzimuthalVec θ),
      T.meridianPotential_eq_triple_integral habs μ₀ Z]
    simp only [inner_unitAzimuthalVec_add_self]
  have hax : inner ℝ (T.vectorPotential μ₀ (cylPoint R θ Z)) unitAxialVec = 0 := by
    rw [inner_vectorPotential_cylPoint T habs μ₀ θ Z unitAxialVec]
    simp
  rw [eq_cylindrical_frame_decomp (T.vectorPotential μ₀ (cylPoint R θ Z)) θ,
    hrad, hazi, hax, zero_smul, zero_add, zero_smul, add_zero]

/-- Three-dimensional axisymmetric decomposition of `magneticFluxDensity` on the bore
$0 \le R < R_1$:
$\mathbf{B}(\mathrm{cylPoint}(R, \theta, Z)) = B_R(R, Z)\, \hat{e}_r(\theta) + B_Z(R, Z)\,
\hat{e}_z$. -/
theorem magneticFluxDensity_cylPoint (T : MassiveCircularTurn) {R : ℝ} (hR : 0 ≤ R)
    (hR₁ : R < T.R₁) (μ₀ θ Z : ℝ) :
    T.magneticFluxDensity μ₀ (cylPoint R θ Z) =
      T.radialFluxDensity μ₀ R Z • unitRadialVec θ +
        T.axialFluxDensity μ₀ R Z • unitAxialVec := by
  have habs : |R| < T.R₁ := by rwa [abs_of_nonneg hR]
  have hrad : inner ℝ (T.magneticFluxDensity μ₀ (cylPoint R θ Z)) (unitRadialVec θ) =
      T.radialFluxDensity μ₀ R Z := by
    rw [inner_magneticFluxDensity_cylPoint T habs μ₀ θ Z (unitRadialVec θ),
      T.radialFluxDensity_eq_triple_integral habs μ₀ Z]
    simp only [inner_cross3D_azimuthal_sub_radial, ← radialIntegrand_eq_div_chordDist_cube]
  have hazi : inner ℝ (T.magneticFluxDensity μ₀ (cylPoint R θ Z)) (unitAzimuthalVec θ) = 0 := by
    rw [inner_magneticFluxDensity_cylPoint T habs μ₀ θ Z (unitAzimuthalVec θ)]
    simp only [inner_cross3D_azimuthal_sub_azimuthal]
    have hzero : (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in T.R₁..T.R₂, ∫ z in T.Z₁..T.Z₂,
        (Z - z) * Real.sin φ / chordDist r R φ (Z - z) ^ 3) = 0 := by
      refine integral_zero_two_pi_eq_zero_of_reflect fun φ ↦ ?_
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun z _ ↦ ?_
      simp only [chordDist_def, Real.sin_two_pi_sub, Real.cos_two_pi_sub]
      ring
    rw [hzero, mul_zero]
  have hax : inner ℝ (T.magneticFluxDensity μ₀ (cylPoint R θ Z)) unitAxialVec =
      T.axialFluxDensity μ₀ R Z := by
    rw [inner_magneticFluxDensity_cylPoint T habs μ₀ θ Z unitAxialVec,
      T.axialFluxDensity_eq_triple_integral habs μ₀ Z]
    simp only [inner_cross3D_azimuthal_sub_axial, ← axialBiotSavartIntegrand_def]
  rw [eq_cylindrical_frame_decomp (T.magneticFluxDensity μ₀ (cylPoint R θ Z)) θ,
    hrad, hazi, hax, zero_smul, add_zero]

/-! ### 4. Axisymmetric Curl Relations on Bore -/

private lemma hasDerivAt_intervalIntegral_of_contDiffOn {u v : Set ℝ} (hu : IsOpen u)
    (hv : IsOpen v) {x₀ a b : ℝ} (hx₀ : x₀ ∈ u) (hab : [[a, b]] ⊆ v)
    {g : ℝ → ℝ → ℝ} {g' : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g.uncurry (u ×ˢ v))
    (hderiv : ∀ t ∈ [[a, b]], HasDerivAt (fun x ↦ g x t) (g' t) x₀) :
    HasDerivAt (fun x ↦ ∫ t in a..b, g x t) (∫ t in a..b, g' t) x₀ := by
  have hsub : ContDiffOn ℝ 1 g.uncurry (u ×ˢ [[a, b]]) :=
    hg.mono fun _ hq ↦ ⟨hq.1, hab hq.2⟩
  have hd := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (hu.mem_nhds hx₀) hsub).hasDerivAt
  have hfd_cont : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ g.uncurry p) (u ×ˢ v) :=
    ContDiffOn.continuousOn_fderiv_of_isOpen hg (hu.prod hv) le_rfl
  have hfd_t : ContinuousOn (fun t : ℝ ↦ fderiv ℝ (fun x ↦ g x t) x₀) [[a, b]] := by
    have heq : EqOn (fun t : ℝ ↦ fderiv ℝ (fun x ↦ g x t) x₀)
        (fun t : ℝ ↦ (fderiv ℝ g.uncurry (x₀, t)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ))
        [[a, b]] := by
      intro t ht
      change fderiv ℝ (g.uncurry ∘ fun x ↦ (x, t)) x₀ =
        (fderiv ℝ g.uncurry (x₀, t)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)
      have hg_diff : DifferentiableAt ℝ g.uncurry (x₀, t) :=
        (ContDiffOn.differentiableOn hg (by decide) (x₀, t) ⟨hx₀, hab ht⟩).differentiableAt
          ((hu.prod hv).mem_nhds ⟨hx₀, hab ht⟩)
      have hlin : HasFDerivAt (fun x : ℝ ↦ (x, t)) (ContinuousLinearMap.inl ℝ ℝ ℝ) x₀ :=
        (hasFDerivAt_id x₀).prodMk (hasFDerivAt_const t x₀)
      exact (hg_diff.hasFDerivAt.comp x₀ hlin).fderiv
    have hmap : Continuous (fun t : ℝ ↦ (x₀, t)) := by fun_prop
    refine ContinuousOn.congr ?_ heq
    exact (ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ |>.flip (ContinuousLinearMap.inl ℝ ℝ ℝ)
      |>.continuous).comp_continuousOn
      (hfd_cont.comp hmap.continuousOn fun t ht ↦ ⟨hx₀, hab ht⟩)
  have hint_fd : IntervalIntegrable (fun t : ℝ ↦ fderiv ℝ (fun x ↦ g x t) x₀) volume a b :=
    hfd_t.intervalIntegrable
  have happly : (∫ t in a..b, fderiv ℝ (fun x ↦ g x t) x₀) 1 =
      ∫ t in a..b, fderiv ℝ (fun x ↦ g x t) x₀ 1 :=
    ((ContinuousLinearMap.apply ℝ ℝ 1).intervalIntegral_comp_comm hint_fd).symm
  have hcongr : (∫ t in a..b, fderiv ℝ (fun x ↦ g x t) x₀ 1) = ∫ t in a..b, g' t :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [HasFDerivAt.fderiv (hderiv t ht), ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  rwa [happly, hcongr] at hd

private lemma hasDerivAt_triple_intervalIntegral {u v₁ v₂ v₃ : Set ℝ} (hu : IsOpen u)
    (hv₁ : IsOpen v₁) (hv₂ : IsOpen v₂) (hv₃ : IsOpen v₃) {x₀ : ℝ} (hx₀ : x₀ ∈ u)
    {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} (hav₁ : [[a₁, b₁]] ⊆ v₁) (hav₂ : [[a₂, b₂]] ⊆ v₂)
    (hav₃ : [[a₃, b₃]] ⊆ v₃) (F : ℝ → ℝ → ℝ → ℝ → ℝ) (F' : ℝ → ℝ → ℝ → ℝ)
    (hF : ContDiffOn ℝ 1
      (fun q : ((ℝ × ℝ) × ℝ) × ℝ ↦ F q.1.1.1 q.1.1.2 q.1.2 q.2)
      (((u ×ˢ v₁) ×ˢ v₂) ×ˢ v₃))
    (hderiv : ∀ t₁ ∈ [[a₁, b₁]], ∀ t₂ ∈ [[a₂, b₂]], ∀ t₃ ∈ [[a₃, b₃]],
      HasDerivAt (fun x ↦ F x t₁ t₂ t₃) (F' t₁ t₂ t₃) x₀) :
    HasDerivAt
      (fun x ↦ ∫ t₁ in a₁..b₁, ∫ t₂ in a₂..b₂, ∫ t₃ in a₃..b₃, F x t₁ t₂ t₃)
      (∫ t₁ in a₁..b₁, ∫ t₂ in a₂..b₂, ∫ t₃ in a₃..b₃, F' t₁ t₂ t₃) x₀ := by
  let U₁ : Set ((ℝ × ℝ) × ℝ) := (u ×ˢ v₁) ×ˢ v₂
  have hU₁_open : IsOpen U₁ := (hu.prod hv₁).prod hv₂
  have hF_sub : ContDiffOn ℝ 1
      (Function.uncurry fun (p : (ℝ × ℝ) × ℝ) (t₃ : ℝ) ↦ F p.1.1 p.1.2 p.2 t₃)
      (U₁ ×ˢ [[a₃, b₃]]) :=
    hF.mono fun _ hq ↦ ⟨hq.1, hav₃ hq.2⟩
  let G₁ : (ℝ × ℝ) × ℝ → ℝ := fun p ↦ ∫ t₃ in a₃..b₃, F p.1.1 p.1.2 p.2 t₃
  have hG₁_cd : ContDiffOn ℝ 1 G₁ U₁ :=
    hF_sub.parametric_intervalIntegral (μ := volume) (n := 1) hU₁_open
  let U₂ : Set (ℝ × ℝ) := u ×ˢ v₁
  have hU₂_open : IsOpen U₂ := hu.prod hv₁
  have hG₁_sub : ContDiffOn ℝ 1
      (Function.uncurry fun (p : ℝ × ℝ) (t₂ : ℝ) ↦ G₁ (p, t₂)) (U₂ ×ˢ [[a₂, b₂]]) :=
    hG₁_cd.mono fun _ hq ↦ ⟨hq.1, hav₂ hq.2⟩
  let G₂ : ℝ × ℝ → ℝ := fun p ↦ ∫ t₂ in a₂..b₂, G₁ (p, t₂)
  have hG₂_cd : ContDiffOn ℝ 1 G₂ U₂ :=
    hG₁_sub.parametric_intervalIntegral (μ := volume) (n := 1) hU₂_open
  refine hasDerivAt_intervalIntegral_of_contDiffOn hu hv₁ hx₀ hav₁ hG₂_cd fun t₁ ht₁ ↦ ?_
  have hmap2 : ContDiffOn ℝ 1
      (Function.uncurry fun (x : ℝ) (t₂ : ℝ) ↦ G₁ ((x, t₁), t₂)) (u ×ˢ v₂) := by
    have hlin : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ ((q.1, t₁), q.2)) := by fun_prop
    exact hG₁_cd.comp hlin.contDiffOn fun _ hq ↦ ⟨⟨hq.1, hav₁ ht₁⟩, hq.2⟩
  refine hasDerivAt_intervalIntegral_of_contDiffOn hu hv₂ hx₀ hav₂ hmap2 fun t₂ ht₂ ↦ ?_
  have hmap3 : ContDiffOn ℝ 1
      (Function.uncurry fun (x : ℝ) (t₃ : ℝ) ↦ F x t₁ t₂ t₃) (u ×ˢ v₃) := by
    have hlin : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ (((q.1, t₁), t₂), q.2)) := by fun_prop
    exact hF.comp hlin.contDiffOn fun _ hq ↦ ⟨⟨⟨hq.1, hav₁ ht₁⟩, hav₂ ht₂⟩, hq.2⟩
  exact hasDerivAt_intervalIntegral_of_contDiffOn hu hv₃ hx₀ hav₃ hmap3 (hderiv t₁ ht₁ t₂ ht₂)

private lemma chordDist_radicand_pos_of_abs_lt_aux {r R : ℝ} (h : |R| < r) (φ ζ : ℝ) :
    0 < r ^ 2 + R ^ 2 - 2 * r * R * Real.cos φ + ζ ^ 2 := by
  have hr_pos : 0 < r := lt_of_le_of_lt (abs_nonneg R) h
  have : 0 < r - |R| := sub_pos.mpr h
  have hcos : r * R * Real.cos φ ≤ r * |R| := by
    calc r * R * Real.cos φ ≤ |r * R * Real.cos φ| := le_abs_self _
      _ = r * |R| * |Real.cos φ| := by
          rw [abs_mul, abs_mul, abs_of_pos hr_pos]
      _ ≤ r * |R| * 1 := by gcongr; exact Real.abs_cos_le_one φ
      _ = r * |R| := mul_one _
  have hR2 : |R| ^ 2 = R ^ 2 := sq_abs R
  have hsq : 0 < (r - |R|) ^ 2 + ζ ^ 2 := by positivity
  nlinarith

private lemma hasDerivAt_cos_div_chordDist_Z {r R φ z Z : ℝ} (h : |R| < r) :
    HasDerivAt (fun Z' ↦ Real.cos φ / chordDist r R φ (Z' - z))
      (-radialIntegrand r R φ z Z) Z := by
  have hrad_pos : 0 < r ^ 2 + R ^ 2 - 2 * r * R * Real.cos φ + (Z - z) ^ 2 :=
    chordDist_radicand_pos_of_abs_lt_aux h φ (Z - z)
  have hd_pos : 0 < chordDist r R φ (Z - z) := Real.sqrt_pos.mpr hrad_pos
  have hd_ne : chordDist r R φ (Z - z) ≠ 0 := hd_pos.ne'
  have hsub : HasDerivAt (fun Z' : ℝ ↦ Z' - z) 1 Z := (hasDerivAt_id' Z).sub_const z
  have hsq : HasDerivAt (fun Z' : ℝ ↦ (Z' - z) ^ 2) (2 * (Z - z)) Z := by
    convert hsub.pow 2 using 1
    ring
  have hu : HasDerivAt (fun Z' ↦ r ^ 2 + R ^ 2 - 2 * r * R * Real.cos φ + (Z' - z) ^ 2)
      (2 * (Z - z)) Z :=
    ((hasDerivAt_const Z (r ^ 2 + R ^ 2 - 2 * r * R * Real.cos φ)).add hsq).congr_deriv (by ring)
  have hd : HasDerivAt (fun Z' ↦ chordDist r R φ (Z' - z))
      ((Z - z) / chordDist r R φ (Z - z)) Z :=
    (hu.sqrt hrad_pos.ne').congr_deriv (by rw [chordDist_def]; ring)
  refine ((hasDerivAt_const Z (Real.cos φ)).div hd hd_ne).congr_deriv ?_
  rw [radialIntegrand_eq_div_chordDist_cube]
  field_simp [hd_ne]
  ring

private lemma hasDerivAt_mul_cos_div_chordDist_R {r R φ z Z : ℝ} (h : |R| < r) :
    HasDerivAt (fun R' ↦ R' * (Real.cos φ / chordDist r R' φ (Z - z)))
      (axialPotentialIntegrand r R φ z Z) R := by
  have hrad_pos : 0 < r ^ 2 + R ^ 2 - 2 * r * R * Real.cos φ + (Z - z) ^ 2 :=
    chordDist_radicand_pos_of_abs_lt_aux h φ (Z - z)
  have hd_pos : 0 < chordDist r R φ (Z - z) := Real.sqrt_pos.mpr hrad_pos
  have hd_ne : chordDist r R φ (Z - z) ≠ 0 := hd_pos.ne'
  have h1 : HasDerivAt (fun R' : ℝ ↦ R' ^ 2) (2 * R) R := by
    convert (hasDerivAt_id' R).pow 2 using 1
    ring
  have h2 : HasDerivAt (fun R' : ℝ ↦ 2 * r * R' * Real.cos φ) (2 * r * Real.cos φ) R := by
    have hid : HasDerivAt (fun R' : ℝ ↦ R' * (2 * r * Real.cos φ)) (2 * r * Real.cos φ) R := by
      simpa using (hasDerivAt_id' R).mul_const (2 * r * Real.cos φ)
    have hfun : (fun R' : ℝ ↦ 2 * r * R' * Real.cos φ) =
        fun R' : ℝ ↦ R' * (2 * r * Real.cos φ) := by ext R'; ring
    rw [hfun]
    exact hid
  have hu : HasDerivAt (fun R' ↦ r ^ 2 + R' ^ 2 - 2 * r * R' * Real.cos φ + (Z - z) ^ 2)
      (2 * (R - r * Real.cos φ)) R :=
    ((((hasDerivAt_const R (r ^ 2)).add h1).sub h2).add
      (hasDerivAt_const R ((Z - z) ^ 2))).congr_deriv (by ring)
  have hd : HasDerivAt (fun R' ↦ chordDist r R' φ (Z - z))
      ((R - r * Real.cos φ) / chordDist r R φ (Z - z)) R :=
    (hu.sqrt hrad_pos.ne').congr_deriv (by rw [chordDist_def]; ring)
  have hquot : HasDerivAt (fun R' ↦ Real.cos φ / chordDist r R' φ (Z - z))
      (-(Real.cos φ * ((R - r * Real.cos φ) / chordDist r R φ (Z - z))) /
        chordDist r R φ (Z - z) ^ 2) R := by
    convert (hasDerivAt_const R (Real.cos φ)).div hd hd_ne using 1
    rw [chordDist_sq]
    ring
  refine ((hasDerivAt_id' R).mul hquot).congr_deriv ?_
  rw [axialPotentialIntegrand_eq_div_chordDist_cube, one_mul]
  have hsq : chordDist r R φ (Z - z) ^ 2 =
      r ^ 2 + R ^ 2 - 2 * r * R * Real.cos φ + (Z - z) ^ 2 := chordDist_sq r R φ (Z - z)
  field_simp [hd_ne]
  linear_combination Real.cos φ * hsq

/-- Axial differentiability of `meridianPotential` with respect to $Z$ on the bore $|R| < R_1$,
with derivative equal to $-B_R(R, Z)$. -/
theorem hasDerivAt_meridianPotential_Z (T : MassiveCircularTurn) {R : ℝ} (hR : |R| < T.R₁)
    (μ₀ Z : ℝ) :
    HasDerivAt (fun Z' ↦ T.meridianPotential μ₀ R Z') (-T.radialFluxDensity μ₀ R Z) Z := by
  have hfun : (fun Z' ↦ T.meridianPotential μ₀ R Z') =
      fun Z' ↦ T.coilConstant μ₀ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ r in T.R₁..T.R₂, ∫ z in T.Z₁..T.Z₂, Real.cos φ / chordDist r R φ (Z' - z) :=
    funext fun Z' ↦ T.meridianPotential_eq_triple_integral hR μ₀ Z'
  rw [hfun]
  let U : Set (((ℝ × ℝ) × ℝ) × ℝ) :=
    ((univ ×ˢ univ) ×ˢ Ioi (|R|)) ×ˢ univ
  have hF : ContDiffOn ℝ 1
      (fun q : ((ℝ × ℝ) × ℝ) × ℝ ↦ Real.cos q.1.1.2 / chordDist q.1.2 R q.1.1.2 (q.1.1.1 - q.2))
      U := by
    have hrad : ContDiff ℝ 1 (fun q : ((ℝ × ℝ) × ℝ) × ℝ ↦
        q.1.2 ^ 2 + R ^ 2 - 2 * q.1.2 * R * Real.cos q.1.1.2 + (q.1.1.1 - q.2) ^ 2) := by
      fun_prop
    refine ContDiffOn.div (by fun_prop) (hrad.contDiffOn.sqrt fun q hq ↦ ?_) fun q hq ↦ ?_
    · exact (chordDist_radicand_pos_of_abs_lt_aux hq.1.2 q.1.1.2 (q.1.1.1 - q.2)).ne'
    · exact (Real.sqrt_pos.mpr
        (chordDist_radicand_pos_of_abs_lt_aux hq.1.2 q.1.1.2 (q.1.1.1 - q.2))).ne'
  have hsub_r : [[T.R₁, T.R₂]] ⊆ Ioi (|R|) := fun r hr ↦ by
    rw [uIcc_of_le T.hR.le] at hr
    exact hR.trans_le hr.1
  have hd := hasDerivAt_triple_intervalIntegral isOpen_univ isOpen_univ isOpen_Ioi isOpen_univ
    (mem_univ Z) (subset_univ [[(0 : ℝ), 2 * Real.pi]]) hsub_r
    (subset_univ [[T.Z₁, T.Z₂]])
    (fun Z' φ r z ↦ Real.cos φ / chordDist r R φ (Z' - z))
    (fun φ r z ↦ -radialIntegrand r R φ z Z) hF
    fun φ _ r hr z _ ↦ by
      rw [uIcc_of_le T.hR.le] at hr
      exact hasDerivAt_cos_div_chordDist_Z (hR.trans_le hr.1)
  refine (hd.const_mul (T.coilConstant μ₀)).congr_deriv ?_
  have hneg :
      (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in T.R₁..T.R₂, ∫ z in T.Z₁..T.Z₂,
          -radialIntegrand r R φ z Z) =
        -(∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in T.R₁..T.R₂, ∫ z in T.Z₁..T.Z₂,
          radialIntegrand r R φ z Z) := by
    simp_rw [intervalIntegral.integral_neg]
  rw [hneg, T.radialFluxDensity_eq_triple_integral hR μ₀ Z]
  ring

/-- Axisymmetric curl relation $B_R(R, Z) = -\partial_Z A_\varphi(R, Z)$ on the bore $|R| < R_1$. -/
theorem radialFluxDensity_eq_neg_deriv_Z (T : MassiveCircularTurn) {R : ℝ} (hR : |R| < T.R₁)
    (μ₀ Z : ℝ) :
    T.radialFluxDensity μ₀ R Z = -deriv (fun Z' ↦ T.meridianPotential μ₀ R Z') Z := by
  rw [(T.hasDerivAt_meridianPotential_Z hR μ₀ Z).deriv, neg_neg]

private lemma integral_axialPotentialIntegrand_eq_mul_biotSavart_of_abs_lt {r R z Z : ℝ}
    (h : |R| < r) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), axialPotentialIntegrand r R φ z Z) =
      R * ∫ φ in (0 : ℝ)..(2 * Real.pi), axialBiotSavartIntegrand r R φ z Z := by
  have hd_ne : ∀ φ, chordDist r R φ (Z - z) ≠ 0 := fun φ ↦
    (Real.sqrt_pos.mpr (chordDist_radicand_pos_of_abs_lt_aux h φ (Z - z))).ne'
  have hderiv : ∀ φ : ℝ,
      HasDerivAt (fun ψ ↦ Real.sin ψ / chordDist r R ψ (Z - z))
        (axialPotentialIntegrand r R φ z Z - R * axialBiotSavartIntegrand r R φ z Z) φ := by
    intro φ
    have hrad_pos := chordDist_radicand_pos_of_abs_lt_aux h φ (Z - z)
    have hc : HasDerivAt (fun ψ ↦ 2 * r * R * Real.cos ψ) (2 * r * R * -Real.sin φ) φ :=
      (Real.hasDerivAt_cos φ).const_mul (2 * r * R)
    have hu : HasDerivAt (fun ψ ↦ r ^ 2 + R ^ 2 - 2 * r * R * Real.cos ψ + (Z - z) ^ 2)
        (2 * r * R * Real.sin φ) φ :=
      (((hasDerivAt_const φ (r ^ 2 + R ^ 2)).sub hc).add
        (hasDerivAt_const φ ((Z - z) ^ 2))).congr_deriv (by ring)
    have hcd : HasDerivAt (fun ψ ↦ chordDist r R ψ (Z - z))
        (r * R * Real.sin φ / chordDist r R φ (Z - z)) φ :=
      (hu.sqrt hrad_pos.ne').congr_deriv (by rw [chordDist_def]; ring)
    refine ((Real.hasDerivAt_sin φ).div hcd (hd_ne φ)).congr_deriv ?_
    symm
    calc axialPotentialIntegrand r R φ z Z - R * axialBiotSavartIntegrand r R φ z Z
        = ((r * (r - R * Real.cos φ) + (Z - z) ^ 2) * Real.cos φ -
            R * (r - R * Real.cos φ)) / chordDist r R φ (Z - z) ^ 3 := by
          rw [axialPotentialIntegrand_eq_div_chordDist_cube, axialBiotSavartIntegrand_def]; ring
      _ = (Real.cos φ * chordDist r R φ (Z - z) ^ 2 - r * R * Real.sin φ ^ 2) /
            chordDist r R φ (Z - z) ^ 3 := by
          congr 1; rw [chordDist_sq]; linear_combination r * R * Real.cos_sq_add_sin_sq φ
      _ = (Real.cos φ * chordDist r R φ (Z - z) -
            Real.sin φ * (r * R * Real.sin φ / chordDist r R φ (Z - z))) /
            chordDist r R φ (Z - z) ^ 2 := by
          field_simp [hd_ne φ]
  have hcd_cont : Continuous (fun φ ↦ chordDist r R φ (Z - z)) := by
    simp_rw [chordDist_def]; fun_prop
  have hint_pot : IntervalIntegrable (fun φ ↦ axialPotentialIntegrand r R φ z Z)
      volume 0 (2 * Real.pi) := by
    simp_rw [axialPotentialIntegrand_eq_div_chordDist_cube]
    exact (Continuous.div (by fun_prop) (hcd_cont.pow 3) fun φ ↦
      pow_ne_zero 3 (hd_ne φ)).intervalIntegrable 0 (2 * Real.pi)
  have hint_bs : IntervalIntegrable (fun φ ↦ axialBiotSavartIntegrand r R φ z Z)
      volume 0 (2 * Real.pi) := by
    simp_rw [axialBiotSavartIntegrand_def]
    exact (Continuous.div (by fun_prop) (hcd_cont.pow 3) fun φ ↦
      pow_ne_zero 3 (hd_ne φ)).intervalIntegrable 0 (2 * Real.pi)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun φ _ ↦ hderiv φ) (hint_pot.sub (hint_bs.const_mul R))
  rw [Real.sin_two_pi, Real.sin_zero, zero_div, zero_div, sub_zero,
    intervalIntegral.integral_sub hint_pot (hint_bs.const_mul R),
    intervalIntegral.integral_const_mul] at hftc
  exact sub_eq_zero.mp hftc

private lemma swap_phi_triple_integral_abs_lt {R R₁ R₂ Z₁ Z₂ : ℝ}
    (hR : |R| < R₁) (hR₁₂ : R₁ ≤ R₂) (hZ₁₂ : Z₁ ≤ Z₂)
    {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ContDiffOn ℝ 1
      (Function.uncurry fun (p : ℝ × ℝ) (z : ℝ) ↦ F p.1 p.2 z)
      ({p : ℝ × ℝ | |R| < p.2} ×ˢ [[Z₁, Z₂]])) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in R₁..R₂, ∫ z in Z₁..Z₂, F φ r z) =
      ∫ r in R₁..R₂, ∫ z in Z₁..Z₂, ∫ φ in (0 : ℝ)..(2 * Real.pi), F φ r z := by
  have hopen : IsOpen {p : ℝ × ℝ | |R| < p.2} := isOpen_lt continuous_const continuous_snd
  have hsub_r : ∀ r ∈ Icc R₁ R₂, |R| < r := fun r hr ↦ hR.trans_le hr.1
  have hparam : ContDiffOn ℝ 1
      (fun p : ℝ × ℝ ↦ ∫ z in Z₁..Z₂, F p.1 p.2 z) {p : ℝ × ℝ | |R| < p.2} :=
    hF.parametric_intervalIntegral (μ := volume) (n := 1) hopen
  have hcont_outer : ContinuousOn
      (Function.uncurry fun φ r ↦ ∫ z in Z₁..Z₂, F φ r z)
      (Icc 0 (2 * Real.pi) ×ˢ Icc R₁ R₂) :=
    hparam.continuousOn.mono fun p hp ↦ hsub_r p.2 hp.2
  have hint_outer : IntegrableOn
      (Function.uncurry fun φ r ↦ ∫ z in Z₁..Z₂, F φ r z)
      (uIoc 0 (2 * Real.pi) ×ˢ uIoc R₁ R₂) := by
    refine (hcont_outer.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set ?_
    rw [uIoc_of_le Real.two_pi_pos.le, uIoc_of_le hR₁₂]
    exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  rw [intervalIntegral_intervalIntegral_swap hint_outer]
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [uIcc_of_le hR₁₂] at hr
  have hRr : |R| < r := hsub_r r hr
  have hcont_inner : ContinuousOn (Function.uncurry fun φ z ↦ F φ r z)
      (Icc 0 (2 * Real.pi) ×ˢ Icc Z₁ Z₂) := by
    have hmap : Continuous (fun q : ℝ × ℝ ↦ ((q.1, r), q.2)) := by fun_prop
    refine hF.continuousOn.comp hmap.continuousOn fun q hq ↦ ⟨hRr, ?_⟩
    rw [uIcc_of_le hZ₁₂]
    exact hq.2
  have hint_inner : IntegrableOn
      (Function.uncurry fun φ z ↦ F φ r z) (uIoc 0 (2 * Real.pi) ×ˢ uIoc Z₁ Z₂) := by
    refine (hcont_inner.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set ?_
    rw [uIoc_of_le Real.two_pi_pos.le, uIoc_of_le hZ₁₂]
    exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  exact intervalIntegral_intervalIntegral_swap hint_inner

private lemma triple_integral_axialPotentialIntegrand_eq_mul_of_abs_lt {R R₁ R₂ Z₁ Z₂ : ℝ}
    (hR : |R| < R₁) (hR₁₂ : R₁ ≤ R₂) (hZ₁₂ : Z₁ ≤ Z₂) (Z : ℝ) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ r in R₁..R₂, ∫ z in Z₁..Z₂, axialPotentialIntegrand r R φ z Z) =
      R * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ r in R₁..R₂, ∫ z in Z₁..Z₂, axialBiotSavartIntegrand r R φ z Z := by
  have hcd_cube : ContDiffOn ℝ 1
      (fun q : (ℝ × ℝ) × ℝ ↦ chordDist q.1.2 R q.1.1 (Z - q.2) ^ 3)
      ({p : ℝ × ℝ | |R| < p.2} ×ˢ [[Z₁, Z₂]]) := by
    have hrad : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦
        q.1.2 ^ 2 + R ^ 2 - 2 * q.1.2 * R * Real.cos q.1.1 + (Z - q.2) ^ 2) := by
      fun_prop
    refine (hrad.contDiffOn.sqrt fun q hq ↦ ?_).pow 3
    exact (chordDist_radicand_pos_of_abs_lt_aux hq.1 q.1.1 (Z - q.2)).ne'
  have hpot_smooth : ContDiffOn ℝ 1
      (Function.uncurry fun (p : ℝ × ℝ) (z : ℝ) ↦ axialPotentialIntegrand p.2 R p.1 z Z)
      ({p : ℝ × ℝ | |R| < p.2} ×ˢ [[Z₁, Z₂]]) := by
    change ContDiffOn ℝ 1
      (fun q : (ℝ × ℝ) × ℝ ↦ axialPotentialIntegrand q.1.2 R q.1.1 q.2 Z)
      ({p : ℝ × ℝ | |R| < p.2} ×ˢ [[Z₁, Z₂]])
    simp_rw [axialPotentialIntegrand_eq_div_chordDist_cube]
    refine ContDiffOn.div (by fun_prop) hcd_cube fun q hq ↦ ?_
    exact pow_ne_zero 3
      (Real.sqrt_pos.mpr (chordDist_radicand_pos_of_abs_lt_aux hq.1 q.1.1 (Z - q.2))).ne'
  have hbs_smooth : ContDiffOn ℝ 1
      (Function.uncurry fun (p : ℝ × ℝ) (z : ℝ) ↦ axialBiotSavartIntegrand p.2 R p.1 z Z)
      ({p : ℝ × ℝ | |R| < p.2} ×ˢ [[Z₁, Z₂]]) := by
    change ContDiffOn ℝ 1
      (fun q : (ℝ × ℝ) × ℝ ↦ axialBiotSavartIntegrand q.1.2 R q.1.1 q.2 Z)
      ({p : ℝ × ℝ | |R| < p.2} ×ˢ [[Z₁, Z₂]])
    simp_rw [axialBiotSavartIntegrand_def]
    refine ContDiffOn.div (by fun_prop) hcd_cube fun q hq ↦ ?_
    exact pow_ne_zero 3
      (Real.sqrt_pos.mpr (chordDist_radicand_pos_of_abs_lt_aux hq.1 q.1.1 (Z - q.2))).ne'
  rw [swap_phi_triple_integral_abs_lt hR hR₁₂ hZ₁₂ hpot_smooth]
  have hcongr :
      (∫ r in R₁..R₂, ∫ z in Z₁..Z₂, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          axialPotentialIntegrand r R φ z Z) =
        R * ∫ r in R₁..R₂, ∫ z in Z₁..Z₂, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          axialBiotSavartIntegrand r R φ z Z := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hR₁₂] at hr
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z _ ↦ ?_
    exact integral_axialPotentialIntegrand_eq_mul_biotSavart_of_abs_lt (hR.trans_le hr.1)
  rw [hcongr, ← swap_phi_triple_integral_abs_lt hR hR₁₂ hZ₁₂ hbs_smooth]

/-- Radial differentiability of `R' * T.meridianPotential μ₀ R' Z` on the central bore
$|R| < R_1$, with derivative equal to $R\, B_Z(R, Z)$. -/
theorem hasDerivAt_mul_meridianPotential_R (T : MassiveCircularTurn) {R : ℝ} (hR : |R| < T.R₁)
    (μ₀ Z : ℝ) :
    HasDerivAt (fun R' ↦ R' * T.meridianPotential μ₀ R' Z) (R * T.axialFluxDensity μ₀ R Z) R := by
  let r₀ : ℝ := (|R| + T.R₁) / 2
  have hR_lt : |R| < r₀ := by simp only [r₀]; linarith
  have hr₀_lt : r₀ < T.R₁ := by simp only [r₀]; linarith
  let uR : Set ℝ := Ioo (-r₀) r₀
  have hRu : R ∈ uR := ⟨by linarith [neg_abs_le R], lt_of_le_of_lt (le_abs_self R) hR_lt⟩
  have hcongr : (fun R' ↦ R' * T.meridianPotential μ₀ R' Z) =ᶠ[𝓝 R]
      fun R' ↦ T.coilConstant μ₀ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ r in T.R₁..T.R₂, ∫ z in T.Z₁..T.Z₂,
          R' * (Real.cos φ / chordDist r R' φ (Z - z)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hRu] with R' hR'
    have habs' : |R'| < T.R₁ := (abs_lt.mpr hR').trans hr₀_lt
    rw [T.meridianPotential_eq_triple_integral habs' μ₀ Z, ← mul_assoc,
      mul_comm R' (T.coilConstant μ₀), mul_assoc]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
  let U : Set (((ℝ × ℝ) × ℝ) × ℝ) :=
    ((uR ×ˢ univ) ×ˢ Ioi r₀) ×ˢ univ
  have hF : ContDiffOn ℝ 1
      (fun q : ((ℝ × ℝ) × ℝ) × ℝ ↦
        q.1.1.1 * (Real.cos q.1.1.2 / chordDist q.1.2 q.1.1.1 q.1.1.2 (Z - q.2))) U := by
    have hrad : ContDiff ℝ 1 (fun q : ((ℝ × ℝ) × ℝ) × ℝ ↦
        q.1.2 ^ 2 + q.1.1.1 ^ 2 - 2 * q.1.2 * q.1.1.1 * Real.cos q.1.1.2 + (Z - q.2) ^ 2) := by
      fun_prop
    refine contDiffOn_fst.fst.fst.mul
      (ContDiffOn.div (by fun_prop) (hrad.contDiffOn.sqrt fun q hq ↦ ?_) fun q hq ↦ ?_)
    · exact (chordDist_radicand_pos_of_abs_lt_aux
        ((abs_lt.mpr hq.1.1.1).trans hq.1.2) q.1.1.2 (Z - q.2)).ne'
    · exact (Real.sqrt_pos.mpr (chordDist_radicand_pos_of_abs_lt_aux
        ((abs_lt.mpr hq.1.1.1).trans hq.1.2) q.1.1.2 (Z - q.2))).ne'
  have hsub_r : [[T.R₁, T.R₂]] ⊆ Ioi r₀ := fun r hr ↦ by
    rw [uIcc_of_le T.hR.le] at hr
    exact hr₀_lt.trans_le hr.1
  have hd := hasDerivAt_triple_intervalIntegral isOpen_Ioo isOpen_univ isOpen_Ioi isOpen_univ
    hRu (subset_univ [[(0 : ℝ), 2 * Real.pi]]) hsub_r
    (subset_univ [[T.Z₁, T.Z₂]])
    (fun R' φ r z ↦ R' * (Real.cos φ / chordDist r R' φ (Z - z)))
    (fun φ r z ↦ axialPotentialIntegrand r R φ z Z) hF
    fun φ _ r hr z _ ↦ by
      rw [uIcc_of_le T.hR.le] at hr
      exact hasDerivAt_mul_cos_div_chordDist_R (hR.trans_le hr.1)
  refine ((hd.const_mul (T.coilConstant μ₀)).congr_of_eventuallyEq hcongr).congr_deriv ?_
  rw [triple_integral_axialPotentialIntegrand_eq_mul_of_abs_lt hR T.hR.le T.hZ.le Z,
    T.axialFluxDensity_eq_triple_integral hR μ₀ Z]
  ring

/-- Off-axis curl relation $B_Z(R, Z) = R^{-1} \partial_R\bigl(R A_\varphi(R, Z)\bigr)$ on the
punctured central bore $0 < |R| < R_1$. -/
theorem axialFluxDensity_eq_one_div_mul_deriv_R (T : MassiveCircularTurn) {R : ℝ}
    (hR₀ : 0 < |R|) (hR₁ : |R| < T.R₁) (μ₀ Z : ℝ) :
    T.axialFluxDensity μ₀ R Z =
      R⁻¹ * deriv (fun R' ↦ R' * T.meridianPotential μ₀ R' Z) R := by
  have hne : R ≠ 0 := abs_pos.mp hR₀
  rw [(T.hasDerivAt_mul_meridianPotential_R hR₁ μ₀ Z).deriv, inv_mul_cancel_left₀ hne]

/-- Off-axis triple-integral representation of $B_Z(R, Z)$ via `axialPotentialIntegrand` on
$0 < R < R_1$. -/
theorem axialFluxDensity_eq_one_div_mul_triple_integral (T : MassiveCircularTurn) {R : ℝ}
    (hR : 0 < R) (hR₁ : R < T.R₁) (μ₀ Z : ℝ) :
    T.axialFluxDensity μ₀ R Z =
      (T.coilConstant μ₀ / R) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ r in T.R₁..T.R₂, ∫ z in T.Z₁..T.Z₂, axialPotentialIntegrand r R φ z Z := by
  have habs : |R| < T.R₁ := by rwa [abs_of_nonneg hR.le]
  rw [T.axialFluxDensity_eq_triple_integral habs μ₀ Z,
    triple_integral_axialPotentialIntegrand_eq_mul_of_abs_lt habs T.hR.le T.hZ.le Z]
  field_simp [hR.ne']

/-! ### 5. Semi-Analytical Logarithmic Reduction, Reflection Symmetries, and On-Axis Evaluation -/

/-- Semi-analytical four-corner logarithmic formula for `radialFluxDensity` on $0 \le R < R_1$. -/
theorem radialFluxDensity_eq_cornerSum (T : MassiveCircularTurn) {R : ℝ} (hR : 0 ≤ R)
    (hR₁ : R < T.R₁) (μ₀ Z : ℝ) :
    T.radialFluxDensity μ₀ R Z =
      T.coilConstant μ₀ *
        cornerAlternatingSum (fun r ζ ↦ radialLogKernel r R ζ) T.R₁ T.R₂ T.Z₁ T.Z₂ Z := by
  have habs : |R| < T.R₁ := by rwa [abs_of_nonneg hR]
  rw [T.radialFluxDensity_eq_triple_integral habs μ₀ Z,
    triple_integral_radialIntegrand_eq hR hR₁ T.hR.le T.hZ.le Z]

/-- Semi-analytical four-corner logarithmic formula for `axialFluxDensity` on $0 \le R < R_1$. -/
theorem axialFluxDensity_eq_cornerSum (T : MassiveCircularTurn) {R : ℝ} (hR : 0 ≤ R)
    (hR₁ : R < T.R₁) (μ₀ Z : ℝ) :
    T.axialFluxDensity μ₀ R Z =
      T.coilConstant μ₀ *
        cornerAlternatingSum (fun r ζ ↦ axialLogKernel r R ζ) T.R₁ T.R₂ T.Z₁ T.Z₂ Z := by
  have habs : |R| < T.R₁ := by rwa [abs_of_nonneg hR]
  rw [T.axialFluxDensity_eq_triple_integral habs μ₀ Z,
    triple_integral_axialBiotSavartIntegrand_eq hR hR₁ T.hR.le T.hZ.le Z]

/-- Odd midplane reflection symmetry of `radialFluxDensity`:
$B_R^{\mathrm{refl}}(R, -Z) = -B_R(R, Z)$ for $0 \le R < R_1$. -/
theorem radialFluxDensity_reflectZ (T : MassiveCircularTurn) {R : ℝ} (hR : 0 ≤ R)
    (hR₁ : R < T.R₁) (μ₀ Z : ℝ) :
    T.reflectZ.radialFluxDensity μ₀ R (-Z) = -T.radialFluxDensity μ₀ R Z := by
  rw [T.reflectZ.radialFluxDensity_eq_cornerSum hR hR₁,
    T.radialFluxDensity_eq_cornerSum hR hR₁, coilConstant_reflectZ,
    reflectZ_R₁, reflectZ_R₂, reflectZ_Z₁, reflectZ_Z₂,
    cornerAlternatingSum_radialLogKernel_reflect, mul_neg]

/-- Midplane vanishing of `radialFluxDensity` for a vertically symmetric turn ($Z_1 = -Z_2$) at
$Z = 0$ and $0 \le R < R_1$. -/
theorem radialFluxDensity_zero_of_symm (T : MassiveCircularTurn) {R : ℝ} (hR : 0 ≤ R)
    (hR₁ : R < T.R₁) (hsymm : T.Z₁ = -T.Z₂) (μ₀ : ℝ) :
    T.radialFluxDensity μ₀ R 0 = 0 := by
  have hT : T.reflectZ = T := by
    ext <;> simp [hsymm]
  have h := T.radialFluxDensity_reflectZ hR hR₁ μ₀ 0
  rw [hT, neg_zero] at h
  linarith

/-- Even midplane reflection symmetry of `axialFluxDensity`:
$B_Z^{\mathrm{refl}}(R, -Z) = B_Z(R, Z)$ for $0 \le R < R_1$. -/
theorem axialFluxDensity_reflectZ (T : MassiveCircularTurn) {R : ℝ} (hR : 0 ≤ R)
    (hR₁ : R < T.R₁) (μ₀ Z : ℝ) :
    T.reflectZ.axialFluxDensity μ₀ R (-Z) = T.axialFluxDensity μ₀ R Z := by
  rw [T.reflectZ.axialFluxDensity_eq_cornerSum hR hR₁,
    T.axialFluxDensity_eq_cornerSum hR hR₁, coilConstant_reflectZ,
    reflectZ_R₁, reflectZ_R₂, reflectZ_Z₁, reflectZ_Z₂,
    cornerAlternatingSum_axialLogKernel_reflect hR hR₁ T.hR.le]

/-- Identical vanishing of the radial magnetic flux density on the symmetry axis $R = 0$. -/
@[simp, grind =]
theorem radialFluxDensity_zero_obs (T : MassiveCircularTurn) (μ₀ Z : ℝ) :
    T.radialFluxDensity μ₀ 0 Z = 0 := by
  rw [T.radialFluxDensity_eq_cornerSum le_rfl T.hR₁]
  simp [cornerAlternatingSum_def]

/-- Closed-form four-corner evaluation of `axialFluxDensity` on the symmetry axis $R = 0$. -/
theorem axialFluxDensity_zero_obs (T : MassiveCircularTurn) (μ₀ Z : ℝ) :
    T.axialFluxDensity μ₀ 0 Z =
      T.coilConstant μ₀ *
        cornerAlternatingSum (fun r ζ ↦ axialLogKernel r 0 ζ) T.R₁ T.R₂ T.Z₁ T.Z₂ Z :=
  T.axialFluxDensity_eq_cornerSum le_rfl T.hR₁ μ₀ Z

/-- Strict positivity of the on-axis axial magnetic flux density $B_Z(0, Z)$ whenever
$\mu_0 I > 0$. -/
theorem axialFluxDensity_zero_obs_pos (T : MassiveCircularTurn) {μ₀ : ℝ}
    (hμI : 0 < μ₀ * T.I) (Z : ℝ) :
    0 < T.axialFluxDensity μ₀ 0 Z := by
  rw [T.axialFluxDensity_zero_obs]
  exact mul_pos (T.coilConstant_pos hμI)
    (cornerAlternatingSum_axialLogKernel_zero_pos T.hR₁ T.hR T.hZ Z)

/-! ### 6. Gauss–Legendre Angular Quadrature on `[0, 2π]` -/

/-- One-dimensional radial corner angular integrand over $[0, 2\pi]$. -/
@[expose] noncomputable def radialCornerAngularIntegrand (T : MassiveCircularTurn)
    (μ₀ R Z φ : ℝ) : ℝ :=
  T.coilConstant μ₀ *
    cornerAlternatingSum (fun r ζ ↦ radialLogIntegrand r R ζ φ) T.R₁ T.R₂ T.Z₁ T.Z₂ Z

theorem radialCornerAngularIntegrand_def (T : MassiveCircularTurn) (μ₀ R Z φ : ℝ) :
    T.radialCornerAngularIntegrand μ₀ R Z φ =
      T.coilConstant μ₀ *
        cornerAlternatingSum (fun r ζ ↦ radialLogIntegrand r R ζ φ) T.R₁ T.R₂ T.Z₁ T.Z₂ Z :=
  rfl

/-- One-dimensional axial corner angular integrand over $[0, 2\pi]$. -/
@[expose] noncomputable def axialCornerAngularIntegrand (T : MassiveCircularTurn)
    (μ₀ R Z φ : ℝ) : ℝ :=
  T.coilConstant μ₀ *
    cornerAlternatingSum (fun r ζ ↦ axialLogIntegrand r R ζ φ) T.R₁ T.R₂ T.Z₁ T.Z₂ Z

theorem axialCornerAngularIntegrand_def (T : MassiveCircularTurn) (μ₀ R Z φ : ℝ) :
    T.axialCornerAngularIntegrand μ₀ R Z φ =
      T.coilConstant μ₀ *
        cornerAlternatingSum (fun r ζ ↦ axialLogIntegrand r R ζ φ) T.R₁ T.R₂ T.Z₁ T.Z₂ Z :=
  rfl

/-- Smoothness ($C^\infty$) of `T.radialCornerAngularIntegrand μ₀ R Z` on $\mathbb{R}$ when
$0 \le R < R_1$. -/
theorem contDiff_radialCornerAngularIntegrand (T : MassiveCircularTurn) {R : ℝ}
    (hR : 0 ≤ R) (hR₁ : R < T.R₁) (μ₀ Z : ℝ) :
    ContDiff ℝ ⊤ (T.radialCornerAngularIntegrand μ₀ R Z) := by
  have hR₂ : R < T.R₂ := hR₁.trans T.hR
  have hfun : T.radialCornerAngularIntegrand μ₀ R Z = fun φ ↦
      T.coilConstant μ₀ * (radialLogIntegrand T.R₂ R (T.Z₂ - Z) φ -
        radialLogIntegrand T.R₂ R (T.Z₁ - Z) φ -
        radialLogIntegrand T.R₁ R (T.Z₂ - Z) φ +
        radialLogIntegrand T.R₁ R (T.Z₁ - Z) φ) := rfl
  rw [hfun]
  exact contDiff_const.mul
    ((((contDiff_radialLogIntegrand hR hR₂ (T.Z₂ - Z)).sub
      (contDiff_radialLogIntegrand hR hR₂ (T.Z₁ - Z))).sub
      (contDiff_radialLogIntegrand hR hR₁ (T.Z₂ - Z))).add
      (contDiff_radialLogIntegrand hR hR₁ (T.Z₁ - Z)))

/-- Smoothness ($C^\infty$) of `T.axialCornerAngularIntegrand μ₀ R Z` on $\mathbb{R}$ when
$0 \le R < R_1$. -/
theorem contDiff_axialCornerAngularIntegrand (T : MassiveCircularTurn) {R : ℝ}
    (hR : 0 ≤ R) (hR₁ : R < T.R₁) (μ₀ Z : ℝ) :
    ContDiff ℝ ⊤ (T.axialCornerAngularIntegrand μ₀ R Z) := by
  have hR₂ : R < T.R₂ := hR₁.trans T.hR
  have hfun : T.axialCornerAngularIntegrand μ₀ R Z = fun φ ↦
      T.coilConstant μ₀ * (axialLogIntegrand T.R₂ R (T.Z₂ - Z) φ -
        axialLogIntegrand T.R₂ R (T.Z₁ - Z) φ -
        axialLogIntegrand T.R₁ R (T.Z₂ - Z) φ +
        axialLogIntegrand T.R₁ R (T.Z₁ - Z) φ) := rfl
  rw [hfun]
  exact contDiff_const.mul
    ((((contDiff_axialLogIntegrand hR hR₂ (T.Z₂ - Z)).sub
      (contDiff_axialLogIntegrand hR hR₂ (T.Z₁ - Z))).sub
      (contDiff_axialLogIntegrand hR hR₁ (T.Z₂ - Z))).add
      (contDiff_axialLogIntegrand hR hR₁ (T.Z₁ - Z)))

/-- Exact identity $\int_0^{2\pi} \text{radialCornerAngularIntegrand}\,\mathrm{d}\varphi =
B_R(R, Z)$ on $0 \le R < R_1$. -/
theorem integral_radialCornerAngularIntegrand (T : MassiveCircularTurn) {R : ℝ}
    (hR : 0 ≤ R) (hR₁ : R < T.R₁) (μ₀ Z : ℝ) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), T.radialCornerAngularIntegrand μ₀ R Z φ) =
      T.radialFluxDensity μ₀ R Z := by
  have hR₂ : R < T.R₂ := hR₁.trans T.hR
  have h11 : IntervalIntegrable (radialLogIntegrand T.R₁ R (T.Z₁ - Z)) volume 0 (2 * Real.pi) :=
    (contDiff_radialLogIntegrand hR hR₁ (T.Z₁ - Z)).continuous.intervalIntegrable 0 (2 * Real.pi)
  have h12 : IntervalIntegrable (radialLogIntegrand T.R₁ R (T.Z₂ - Z)) volume 0 (2 * Real.pi) :=
    (contDiff_radialLogIntegrand hR hR₁ (T.Z₂ - Z)).continuous.intervalIntegrable 0 (2 * Real.pi)
  have h21 : IntervalIntegrable (radialLogIntegrand T.R₂ R (T.Z₁ - Z)) volume 0 (2 * Real.pi) :=
    (contDiff_radialLogIntegrand hR hR₂ (T.Z₁ - Z)).continuous.intervalIntegrable 0 (2 * Real.pi)
  have h22 : IntervalIntegrable (radialLogIntegrand T.R₂ R (T.Z₂ - Z)) volume 0 (2 * Real.pi) :=
    (contDiff_radialLogIntegrand hR hR₂ (T.Z₂ - Z)).continuous.intervalIntegrable 0 (2 * Real.pi)
  simp_rw [radialCornerAngularIntegrand_def, cornerAlternatingSum_def]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((h22.sub h21).sub h12) h11,
    intervalIntegral.integral_sub (h22.sub h21) h12,
    intervalIntegral.integral_sub h22 h21,
    T.radialFluxDensity_eq_cornerSum hR hR₁, cornerAlternatingSum_def]
  simp only [radialLogKernel_def]

/-- Exact identity $\int_0^{2\pi} \text{axialCornerAngularIntegrand}\,\mathrm{d}\varphi =
B_Z(R, Z)$ on $0 \le R < R_1$. -/
theorem integral_axialCornerAngularIntegrand (T : MassiveCircularTurn) {R : ℝ}
    (hR : 0 ≤ R) (hR₁ : R < T.R₁) (μ₀ Z : ℝ) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), T.axialCornerAngularIntegrand μ₀ R Z φ) =
      T.axialFluxDensity μ₀ R Z := by
  have hR₂ : R < T.R₂ := hR₁.trans T.hR
  have h11 : IntervalIntegrable (axialLogIntegrand T.R₁ R (T.Z₁ - Z)) volume 0 (2 * Real.pi) :=
    (contDiff_axialLogIntegrand hR hR₁ (T.Z₁ - Z)).continuous.intervalIntegrable 0 (2 * Real.pi)
  have h12 : IntervalIntegrable (axialLogIntegrand T.R₁ R (T.Z₂ - Z)) volume 0 (2 * Real.pi) :=
    (contDiff_axialLogIntegrand hR hR₁ (T.Z₂ - Z)).continuous.intervalIntegrable 0 (2 * Real.pi)
  have h21 : IntervalIntegrable (axialLogIntegrand T.R₂ R (T.Z₁ - Z)) volume 0 (2 * Real.pi) :=
    (contDiff_axialLogIntegrand hR hR₂ (T.Z₁ - Z)).continuous.intervalIntegrable 0 (2 * Real.pi)
  have h22 : IntervalIntegrable (axialLogIntegrand T.R₂ R (T.Z₂ - Z)) volume 0 (2 * Real.pi) :=
    (contDiff_axialLogIntegrand hR hR₂ (T.Z₂ - Z)).continuous.intervalIntegrable 0 (2 * Real.pi)
  simp_rw [axialCornerAngularIntegrand_def, cornerAlternatingSum_def]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((h22.sub h21).sub h12) h11,
    intervalIntegral.integral_sub (h22.sub h21) h12,
    intervalIntegral.integral_sub h22 h21,
    T.axialFluxDensity_eq_cornerSum hR hR₁, cornerAlternatingSum_def]
  simp only [axialLogKernel_eq_integral_axialLogIntegrand]

/-- $(M + 1)$-point Gauss--Legendre angular quadrature approximation to `radialFluxDensity` on
$[0, 2\pi]$. -/
@[expose] noncomputable def gaussLegendreRadialFluxDensity (T : MassiveCircularTurn)
    (M : ℕ) (μ₀ R Z : ℝ) : ℝ :=
  (Quadrature.gaussLegendreUnitRule M).evalInterval 0 (2 * Real.pi)
    (T.radialCornerAngularIntegrand μ₀ R Z)

theorem gaussLegendreRadialFluxDensity_def (T : MassiveCircularTurn) (M : ℕ) (μ₀ R Z : ℝ) :
    T.gaussLegendreRadialFluxDensity M μ₀ R Z =
      (Quadrature.gaussLegendreUnitRule M).evalInterval 0 (2 * Real.pi)
        (T.radialCornerAngularIntegrand μ₀ R Z) := rfl

/-- $(M + 1)$-point Gauss--Legendre angular quadrature approximation to `axialFluxDensity` on
$[0, 2\pi]$. -/
@[expose] noncomputable def gaussLegendreAxialFluxDensity (T : MassiveCircularTurn)
    (M : ℕ) (μ₀ R Z : ℝ) : ℝ :=
  (Quadrature.gaussLegendreUnitRule M).evalInterval 0 (2 * Real.pi)
    (T.axialCornerAngularIntegrand μ₀ R Z)

theorem gaussLegendreAxialFluxDensity_def (T : MassiveCircularTurn) (M : ℕ) (μ₀ R Z : ℝ) :
    T.gaussLegendreAxialFluxDensity M μ₀ R Z =
      (Quadrature.gaussLegendreUnitRule M).evalInterval 0 (2 * Real.pi)
        (T.axialCornerAngularIntegrand μ₀ R Z) := rfl

/-- Exactness of $(M + 1)$-point Gauss--Legendre quadrature for the axial field on the symmetry
axis $R = 0$ for every $M \in \mathbb{N}$. -/
theorem gaussLegendreAxialFluxDensity_zero_obs_eq (T : MassiveCircularTurn)
    (M : ℕ) (μ₀ Z : ℝ) :
    T.gaussLegendreAxialFluxDensity M μ₀ 0 Z = T.axialFluxDensity μ₀ 0 Z := by
  have hconst : T.axialCornerAngularIntegrand μ₀ 0 Z =
      fun _ ↦ T.axialCornerAngularIntegrand μ₀ 0 Z 0 := by
    ext φ
    simp only [axialCornerAngularIntegrand_def, cornerAlternatingSum_def,
      axialLogIntegrand_zero_obs]
  have hdeg0 : (Quadrature.gaussLegendreUnitRule M).IsExactOfDegree 0 :=
    (Quadrature.isExactOfDegree_gaussLegendreUnitRule M).mono (Nat.zero_le _)
  rw [gaussLegendreAxialFluxDensity_def, ← T.integral_axialCornerAngularIntegrand le_rfl T.hR₁,
    hconst]
  simpa [Polynomial.eval_C] using
    hdeg0.evalInterval_poly 0 (2 * Real.pi)
      (p := Polynomial.C (T.axialCornerAngularIntegrand μ₀ 0 Z 0))
      (Polynomial.natDegree_C _).le

private lemma abs_integral_sub_gaussLegendre_le_of_contDiff {f : ℝ → ℝ} (M : ℕ) {B : ℝ}
    (hf : ContDiff ℝ ⊤ f)
    (hB : ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi), |iteratedDeriv (2 * M + 2) f φ| ≤ B) :
    |(∫ φ in (0 : ℝ)..(2 * Real.pi), f φ) -
        (Quadrature.gaussLegendreUnitRule M).evalInterval 0 (2 * Real.pi) f| ≤
      2 * B / ((2 * M + 2).factorial : ℝ) * (2 * Real.pi) ^ (2 * M + 3) := by
  have hf_cd : ContDiffOn ℝ ((2 * M + 1) + 1) f (Icc 0 (0 + 2 * Real.pi)) :=
    (hf.of_le le_top).contDiffOn
  have hB' : ∀ s ∈ Icc (0 : ℝ) (0 + 2 * Real.pi),
      ‖iteratedDerivWithin ((2 * M + 1) + 1) f (Icc 0 (0 + 2 * Real.pi)) s‖ ≤ B := by
    intro s hs
    rw [zero_add] at hs ⊢
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc Real.two_pi_pos)
      (hf.of_le le_top).contDiffAt hs, Real.norm_eq_abs]
    exact hB s hs
  have hbound := Quadrature.UnitRule.norm_integral_sub_evalInterval_le_of_contDiff
    (Quadrature.isInUnitInterval_gaussLegendreUnitRule M)
    (Quadrature.isExactOfDegree_gaussLegendreUnitRule M)
    Real.two_pi_pos hf_cd hB'
  rw [zero_add, Quadrature.weightNorm_gaussLegendreUnitRule M, Real.norm_eq_abs] at hbound
  have h11 : (1 : ℝ) + 1 = 2 := by norm_num
  have hd1 : (2 * M + 1) + 1 = 2 * M + 2 := by omega
  have hd2 : (2 * M + 1) + 2 = 2 * M + 3 := by omega
  rwa [h11, hd1, hd2] at hbound

/-- Order-$(2M + 2)$ Gauss--Legendre error bound for the radial magnetic flux density on
$0 \le R < R_1$. -/
theorem abs_radialFluxDensity_sub_gaussLegendre_le (T : MassiveCircularTurn)
    (M : ℕ) {μ₀ R Z B : ℝ} (hR : 0 ≤ R) (hR₁ : R < T.R₁)
    (hB : ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      |iteratedDeriv (2 * M + 2) (T.radialCornerAngularIntegrand μ₀ R Z) φ| ≤ B) :
    |T.radialFluxDensity μ₀ R Z - T.gaussLegendreRadialFluxDensity M μ₀ R Z| ≤
      2 * B / ((2 * M + 2).factorial : ℝ) * (2 * Real.pi) ^ (2 * M + 3) := by
  rw [← T.integral_radialCornerAngularIntegrand hR hR₁ μ₀ Z, gaussLegendreRadialFluxDensity_def]
  exact abs_integral_sub_gaussLegendre_le_of_contDiff M
    (T.contDiff_radialCornerAngularIntegrand hR hR₁ μ₀ Z) hB

/-- Order-$(2M + 2)$ Gauss--Legendre error bound for the axial magnetic flux density on
$0 \le R < R_1$. -/
theorem abs_axialFluxDensity_sub_gaussLegendre_le (T : MassiveCircularTurn)
    (M : ℕ) {μ₀ R Z B : ℝ} (hR : 0 ≤ R) (hR₁ : R < T.R₁)
    (hB : ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      |iteratedDeriv (2 * M + 2) (T.axialCornerAngularIntegrand μ₀ R Z) φ| ≤ B) :
    |T.axialFluxDensity μ₀ R Z - T.gaussLegendreAxialFluxDensity M μ₀ R Z| ≤
      2 * B / ((2 * M + 2).factorial : ℝ) * (2 * Real.pi) ^ (2 * M + 3) := by
  rw [← T.integral_axialCornerAngularIntegrand hR hR₁ μ₀ Z, gaussLegendreAxialFluxDensity_def]
  exact abs_integral_sub_gaussLegendre_le_of_contDiff M
    (T.contDiff_axialCornerAngularIntegrand hR hR₁ μ₀ Z) hB

private lemma tendsto_gaussLegendre_zero_two_pi {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun M : ℕ ↦ (Quadrature.gaussLegendreUnitRule M).evalInterval 0 (2 * Real.pi) f)
      atTop (nhds (∫ φ in (0 : ℝ)..(2 * Real.pi), f φ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / (8 * Real.pi)
  have hδ : 0 < δ := by
    have : 0 < Real.pi := Real.pi_pos
    positivity
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 (2 * Real.pi) f
    hf.continuousOn δ hδ
  refine ⟨P.natDegree, fun M hM ↦ ?_⟩
  set Q := Quadrature.gaussLegendreUnitRule M
  have hP_deg : P.natDegree ≤ 2 * M + 1 := by omega
  have hP_exact : Q.evalInterval 0 (2 * Real.pi) (fun φ ↦ P.eval φ) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), P.eval φ := by
    simpa only [zero_add] using
      (Quadrature.isExactOfDegree_gaussLegendreUnitRule M).evalInterval_poly 0 (2 * Real.pi) hP_deg
  have hP_cont : Continuous fun φ : ℝ ↦ P.eval φ :=
    continuous_iff_continuousAt.mpr fun φ ↦ (P.hasDerivAt φ).continuousAt
  have hsplit : Q.evalInterval 0 (2 * Real.pi) f - (∫ φ in (0 : ℝ)..(2 * Real.pi), f φ) =
      Q.evalInterval 0 (2 * Real.pi) (fun φ ↦ f φ - P.eval φ) -
        ∫ φ in (0 : ℝ)..(2 * Real.pi), (f φ - P.eval φ) := by
    rw [Q.evalInterval_sub,
      intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hP_cont.intervalIntegrable _ _),
      hP_exact]
    abel
  have hrem : ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi), ‖f φ - P.eval φ‖ ≤ δ := fun φ hφ ↦ by
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact (hP φ hφ).le
  have hquad : ‖Q.evalInterval 0 (2 * Real.pi) (fun φ ↦ f φ - P.eval φ)‖ ≤ 2 * Real.pi * δ := by
    have h1 := Q.norm_evalInterval_le (t₀ := 0) (dt := 2 * Real.pi) (C := δ)
      (f := fun φ ↦ f φ - P.eval φ) Real.two_pi_pos.le fun j ↦ by
        have hj := Quadrature.isInUnitInterval_gaussLegendreUnitRule M j
        exact hrem (0 + 2 * Real.pi * Q.nodes j)
          ⟨by nlinarith [hj.1, Real.two_pi_pos], by nlinarith [hj.2, Real.two_pi_pos]⟩
    rwa [Quadrature.weightNorm_gaussLegendreUnitRule M, mul_one] at h1
  have hint : ‖∫ φ in (0 : ℝ)..(2 * Real.pi), (f φ - P.eval φ)‖ ≤ 2 * Real.pi * δ := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
      (b := 2 * Real.pi) (C := δ) (f := fun φ ↦ f φ - P.eval φ) fun φ hφ ↦ by
      rw [uIoc_of_le Real.two_pi_pos.le] at hφ
      exact hrem φ (Ioc_subset_Icc_self hφ)
    rw [sub_zero, abs_of_pos Real.two_pi_pos] at h1
    linarith
  rw [Real.dist_eq, hsplit]
  calc ‖Q.evalInterval 0 (2 * Real.pi) (fun φ ↦ f φ - P.eval φ) -
          ∫ φ in (0 : ℝ)..(2 * Real.pi), (f φ - P.eval φ)‖
      ≤ ‖Q.evalInterval 0 (2 * Real.pi) (fun φ ↦ f φ - P.eval φ)‖ +
          ‖∫ φ in (0 : ℝ)..(2 * Real.pi), (f φ - P.eval φ)‖ := norm_sub_le _ _
    _ ≤ 2 * Real.pi * δ + 2 * Real.pi * δ := add_le_add hquad hint
    _ = ε / 2 := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        simp only [δ]
        field_simp [hpi]
        norm_num
    _ < ε := half_lt_self hε

/-- Convergence of $(M + 1)$-point Gauss--Legendre angular quadrature to `radialFluxDensity` as
$M \to \infty$ on the central bore $0 \le R < R_1$. -/
theorem tendsto_gaussLegendreRadialFluxDensity (T : MassiveCircularTurn) {R : ℝ}
    (hR : 0 ≤ R) (hR₁ : R < T.R₁) (μ₀ Z : ℝ) :
    Tendsto (fun M : ℕ ↦ T.gaussLegendreRadialFluxDensity M μ₀ R Z)
      atTop (nhds (T.radialFluxDensity μ₀ R Z)) := by
  rw [← T.integral_radialCornerAngularIntegrand hR hR₁ μ₀ Z]
  exact tendsto_gaussLegendre_zero_two_pi
    (T.contDiff_radialCornerAngularIntegrand hR hR₁ μ₀ Z).continuous

/-- Convergence of $(M + 1)$-point Gauss--Legendre angular quadrature to `axialFluxDensity` as
$M \to \infty$ on the central bore $0 \le R < R_1$. -/
theorem tendsto_gaussLegendreAxialFluxDensity (T : MassiveCircularTurn) {R : ℝ}
    (hR : 0 ≤ R) (hR₁ : R < T.R₁) (μ₀ Z : ℝ) :
    Tendsto (fun M : ℕ ↦ T.gaussLegendreAxialFluxDensity M μ₀ R Z)
      atTop (nhds (T.axialFluxDensity μ₀ R Z)) := by
  rw [← T.integral_axialCornerAngularIntegrand hR hR₁ μ₀ Z]
  exact tendsto_gaussLegendre_zero_two_pi
    (T.contDiff_axialCornerAngularIntegrand hR hR₁ μ₀ Z).continuous

end MassiveCircularTurn

end PaperLib.Magnetostatics
