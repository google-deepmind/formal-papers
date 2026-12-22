module

public import PaperLib.Analysis.PlanarElasticScattering.HelmholtzDecomposition
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Planar Elastic Herglotz Wave Functions and Injectivity

Theory of 2D scalar and elastic Herglotz wave functions on
`EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℂ (Fin 2)`, built from `longitudinalPlaneWave` and
`shearPlaneWave` in `HelmholtzDecomposition`:
- Unit-circle frame `unitCircleDir θ = (cos θ, sin θ)`, `unitCircleTan θ = (-sin θ, cos θ)`,
  and phase prefactor `herglotzPrefactor = exp(-i π / 4)`.
- Scalar Herglotz waves `scalarHerglotzWave k g x = ∫_0^{2π} e^{i k ⟨d(θ), x⟩} g(θ) dθ`:
  linearity, entire real power series of infinite radius `⊤`, `AnalyticOnNhd`, `ContDiff`,
  coordinate partial derivatives, and the planar Helmholtz equation `(Δ + k²) v = 0`.
- standard Lean axioms `L¹` Fourier uniqueness on `(0, 2π]` via `span_fourier_closure_eq_top`
  and dominated
  convergence on closed sets, yielding unconditional `L¹` ball-injectivity of `scalarHerglotzWave`
  for `k ≠ 0` without Bessel zeros or Jacobi–Anger expansions.
- Planar elastic Herglotz waves `herglotzWave2D lam mu rho omega gp gs`: explicit integral form,
  coordinate reduction to `scalarHerglotzWave`, linearity, entire real-analyticity and `C^n`
  regularity, exact divergence/curl decoupling of `(gp, gs)`, Kupradze–Navier PDE
  `K_{λ,μ,ρ,ω} u_g = 0`, unique continuation, sharp `iff` ball-injectivity, bundled `L²` operator
  `herglotzWave2DLp`, and explicit non-vacuity/sharpness witnesses (`k = 0`, `ω = 0`).

## Main declarations

- `Elasticity.unitCircleDir`, `Elasticity.unitCircleTan`, `Elasticity.norm_unitCircleDir`,
  `Elasticity.unitCircleDir_periodic`, `Elasticity.herglotzPrefactor`.
- `Elasticity.scalarHerglotzWave`, `Elasticity.scalarHerglotzSeries`,
  `Elasticity.hasFPowerSeriesOnBall_scalarHerglotzWave`,
  `Elasticity.analyticOnNhd_scalarHerglotzWave`, `Elasticity.contDiff_scalarHerglotzWave`,
  `Elasticity.planarPartial_scalarHerglotzWave`,
  `Elasticity.planarScalarLaplacian_scalarHerglotzWave`, `Elasticity.helmholtz_scalarHerglotzWave`.
- `Elasticity.ae_eq_zero_of_forall_fourier_integral_eq_zero`,
  `Elasticity.scalarHerglotzWave_eq_zero_of_eqOn_ball`,
  `Elasticity.ae_eq_zero_of_scalarHerglotzWave_eq_zero`,
  `Elasticity.scalarHerglotzWave_eqOn_zero_ball_iff`.
- `Elasticity.herglotzWave2D`, `Elasticity.herglotzWave2D_eq_explicit_integral`,
  `Elasticity.herglotzWave2D_apply`, `Elasticity.analyticOnNhd_herglotzWave2D`,
  `Elasticity.contDiff_herglotzWave2D`, `Elasticity.planarDiv_herglotzWave2D`,
  `Elasticity.planarCurl_herglotzWave2D`, `Elasticity.kupradzeNavierOp_herglotzWave2D`,
  `Elasticity.herglotzWave2D_eq_zero_of_eqOn_ball`,
  `Elasticity.ae_eq_zero_of_herglotzWave2D_eqOn_zero_ball`,
  `Elasticity.herglotzWave2D_eqOn_zero_ball_iff`.
- `Elasticity.herglotzWave2DLp`, `Elasticity.eq_of_herglotzWave2DLp_eqOn_ball`,
  `Elasticity.injective_herglotzWave2DLp`.
- `Elasticity.exists_herglotzWave2D_nonzero_solution`,
  `Elasticity.exists_herglotzWave2D_shear_nonzero_solution`,
  `Elasticity.scalarHerglotzWave_zero_waveNumber_not_injective`,
  `Elasticity.herglotzWave2D_zero_freq_not_injective`.
-/

@[expose] public section

namespace Elasticity

open Filter InnerProductSpace MeasureTheory Set
open scoped ContDiff Real Topology Nat

/-! ### Unit-Circle Direction Frame and Herglotz Phase Prefactor -/

section UnitCircleAndPrefactor

/-- Unit direction vector `d(θ) = (cos θ, sin θ)` on the planar unit circle `𝕊¹`. -/
noncomputable def unitCircleDir (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planarRealVecMk (Real.cos θ) (Real.sin θ)

/-- Definitional unfolding of `unitCircleDir`. -/
lemma unitCircleDir_def (θ : ℝ) :
    unitCircleDir θ = planarRealVecMk (Real.cos θ) (Real.sin θ) := rfl

/-- First coordinate `(unitCircleDir θ) 0 = cos θ`. -/
@[simp, grind =] lemma unitCircleDir_zero_apply (θ : ℝ) : unitCircleDir θ 0 = Real.cos θ := rfl

/-- Second coordinate `(unitCircleDir θ) 1 = sin θ`. -/
@[simp, grind =] lemma unitCircleDir_one_apply (θ : ℝ) : unitCircleDir θ 1 = Real.sin θ := rfl

/-- Counterclockwise unit tangent `d^⊥(θ) = orthogVec (unitCircleDir θ) = (-sin θ, cos θ)`. -/
noncomputable def unitCircleTan (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := orthogVec (unitCircleDir θ)

/-- Definitional unfolding of `unitCircleTan`. -/
lemma unitCircleTan_def (θ : ℝ) : unitCircleTan θ = orthogVec (unitCircleDir θ) := rfl

/-- Simplification `orthogVec (unitCircleDir θ) = unitCircleTan θ`. -/
@[simp, grind =] lemma orthogVec_unitCircleDir (θ : ℝ) :
    orthogVec (unitCircleDir θ) = unitCircleTan θ := rfl

/-- First coordinate `(unitCircleTan θ) 0 = -sin θ`. -/
@[simp, grind =] lemma unitCircleTan_zero_apply (θ : ℝ) : unitCircleTan θ 0 = -Real.sin θ := rfl

/-- Second coordinate `(unitCircleTan θ) 1 = cos θ`. -/
@[simp, grind =] lemma unitCircleTan_one_apply (θ : ℝ) : unitCircleTan θ 1 = Real.cos θ := rfl

/-- Unit Euclidean norm `‖unitCircleDir θ‖ = 1` for every angle `θ ∈ ℝ`. -/
@[simp, grind =] theorem norm_unitCircleDir (θ : ℝ) : ‖unitCircleDir θ‖ = 1 := by
  have hsq : ‖unitCircleDir θ‖ ^ 2 = 1 := by
    rw [unitCircleDir_def, norm_sq_planarRealVecMk, Real.cos_sq_add_sin_sq]
  nlinarith [hsq, norm_nonneg (unitCircleDir θ)]

/-- Unit Euclidean norm `‖unitCircleTan θ‖ = 1` for every angle `θ ∈ ℝ`. -/
@[simp, grind =] theorem norm_unitCircleTan (θ : ℝ) : ‖unitCircleTan θ‖ = 1 := by
  rw [unitCircleTan_def, norm_orthogVec, norm_unitCircleDir]

/-- Orthogonality `⟪unitCircleDir θ, unitCircleTan θ⟫_ℝ = 0`. -/
@[simp, grind =] theorem inner_unitCircleDir_unitCircleTan (θ : ℝ) :
    ⟪unitCircleDir θ, unitCircleTan θ⟫_ℝ = 0 := by rw [unitCircleTan_def, inner_self_orthogVec]

/-- The unit-circle direction `θ ↦ unitCircleDir θ` is `2π`-periodic. -/
theorem unitCircleDir_periodic : Function.Periodic unitCircleDir (2 * Real.pi) := fun θ ↦
  euclideanRealFinTwo_ext (by simp [Real.cos_add_two_pi]) (by simp [Real.sin_add_two_pi])

/-- The unit-circle tangent `θ ↦ unitCircleTan θ` is `2π`-periodic. -/
theorem unitCircleTan_periodic : Function.Periodic unitCircleTan (2 * Real.pi) := fun θ ↦
  euclideanRealFinTwo_ext (by simp [Real.sin_add_two_pi]) (by simp [Real.cos_add_two_pi])

/-- Continuity of `θ ↦ unitCircleDir θ`. -/
lemma continuous_unitCircleDir : Continuous unitCircleDir := by
  rw [show unitCircleDir = fun θ ↦ Real.cos θ • planarRealVecMk 1 0 +
    Real.sin θ • planarRealVecMk 0 1 by ext θ i; fin_cases i <;> simp]
  exact (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)

/-- Continuity of `θ ↦ unitCircleTan θ`. -/
lemma continuous_unitCircleTan : Continuous unitCircleTan := by
  rw [show unitCircleTan = fun θ ↦ (-Real.sin θ) • planarRealVecMk 1 0 +
    Real.cos θ • planarRealVecMk 0 1 by ext θ i; fin_cases i <;> simp]
  exact (Real.continuous_sin.neg.smul continuous_const).add
    (Real.continuous_cos.smul continuous_const)

/-- Explicit inner product formula `⟪unitCircleDir θ, x⟫_ℝ = cos θ * x 0 + sin θ * x 1`. -/
lemma inner_unitCircleDir_eq (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪unitCircleDir θ, x⟫_ℝ = Real.cos θ * x 0 + Real.sin θ * x 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-- Standard 2D Herglotz phase prefactor `e^{-iπ/4}`. -/
noncomputable def herglotzPrefactor : ℂ := Complex.exp (-Complex.I * Real.pi / 4)

/-- Definitional unfolding of `herglotzPrefactor`. -/
lemma herglotzPrefactor_def : herglotzPrefactor = Complex.exp (-Complex.I * Real.pi / 4) := rfl

/-- The Herglotz phase prefactor has unit modulus: `‖herglotzPrefactor‖ = 1`. -/
@[simp, grind =] lemma norm_herglotzPrefactor : ‖herglotzPrefactor‖ = 1 := by
  rw [herglotzPrefactor_def, show -Complex.I * (Real.pi : ℂ) / 4 =
    ((-Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- The Herglotz phase prefactor is nonzero. -/
@[simp] lemma herglotzPrefactor_ne_zero : herglotzPrefactor ≠ 0 := Complex.exp_ne_zero _

end UnitCircleAndPrefactor

/-! ### Scalar Herglotz Wave Functions, Analyticity, and Helmholtz PDE -/

section ScalarHerglotz

/-- Scalar 2D Herglotz wave `v(x) = ∫_0^{2π} exp(i k ⟪unitCircleDir θ, x⟫_ℝ) g(θ) dθ`. -/
noncomputable def scalarHerglotzWave (k : ℝ) (g : ℝ → ℂ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    Complex.exp (Complex.I * (k : ℂ) * (⟪unitCircleDir θ, x⟫_ℝ : ℂ)) * g θ

/-- Definitional unfolding of `scalarHerglotzWave`. -/
lemma scalarHerglotzWave_def (k : ℝ) (g : ℝ → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    scalarHerglotzWave k g x = ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * (k : ℂ) * (⟪unitCircleDir θ, x⟫_ℝ : ℂ)) * g θ := rfl

private lemma two_pi_nonneg : (0 : ℝ) ≤ 2 * Real.pi := by positivity

private lemma volume_Ioc_two_pi_lt_top : volume (Ioc (0 : ℝ) (2 * Real.pi)) < ⊤ := by
  rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top

private lemma cos_sq_add_sin_sq_complex (θ : ℝ) :
    (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by exact_mod_cast Real.cos_sq_add_sin_sq θ

private lemma abs_inner_dir_le (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    |⟪unitCircleDir θ, v⟫_ℝ| ≤ ‖v‖ := by
  simpa [norm_unitCircleDir] using abs_real_inner_le_norm (unitCircleDir θ) v

private lemma phase_norm (k θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖Complex.exp (Complex.I * (k : ℂ) * (⟪unitCircleDir θ, x⟫_ℝ : ℂ))‖ = 1 := by
  rw [show Complex.I * (k : ℂ) * (⟪unitCircleDir θ, x⟫_ℝ : ℂ) =
    ((k * ⟪unitCircleDir θ, x⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma continuous_phase_angle (k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun θ : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (⟪unitCircleDir θ, x⟫_ℝ : ℂ))) :=
  Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (Continuous.inner continuous_unitCircleDir continuous_const)))

private lemma integrableOn_mul_bdd {f g : ℝ → ℂ} (C : ℝ) (hf : Continuous f)
    (hC : ∀ θ, ‖f θ‖ ≤ C) (hg : IntegrableOn g (Ioc 0 (2 * Real.pi)) volume) :
    IntegrableOn (fun θ ↦ f θ * g θ) (Ioc 0 (2 * Real.pi)) volume :=
  hg.bdd_mul hf.aestronglyMeasurable (.of_forall hC)

private lemma intervalIntegrable_Ioc {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : IntegrableOn f (Ioc 0 (2 * Real.pi)) volume) :
    IntervalIntegrable f volume 0 (2 * Real.pi) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_nonneg).mpr hf

private lemma intervalIntegrable_scalarHerglotz (k : ℝ) {g : ℝ → ℂ}
    (hg : IntegrableOn g (Ioc 0 (2 * Real.pi)) volume) (x : EuclideanSpace ℝ (Fin 2)) :
    IntervalIntegrable (fun θ ↦ Complex.exp (Complex.I * (k : ℂ) *
      (⟪unitCircleDir θ, x⟫_ℝ : ℂ)) * g θ) volume 0 (2 * Real.pi) :=
  intervalIntegrable_Ioc <| integrableOn_mul_bdd 1 (continuous_phase_angle k x)
    (fun θ ↦ (phase_norm k θ x).le) hg

private lemma integrableOn_coord_mul {g : ℝ → ℂ}
    (hg : IntegrableOn g (Ioc 0 (2 * Real.pi)) volume) (j : Fin 2) :
    IntegrableOn (fun θ ↦ (unitCircleDir θ j : ℂ) * g θ) (Ioc 0 (2 * Real.pi)) volume := by
  refine integrableOn_mul_bdd 1 ?_ (fun θ ↦ ?_) hg
  · fin_cases j
    · exact Complex.continuous_ofReal.comp Real.continuous_cos
    · exact Complex.continuous_ofReal.comp Real.continuous_sin
  · rw [Complex.norm_real]; fin_cases j
    · exact Real.abs_cos_le_one θ
    · exact Real.abs_sin_le_one θ

private lemma integrableOn_tan_coord_mul {g : ℝ → ℂ}
    (hg : IntegrableOn g (Ioc 0 (2 * Real.pi)) volume) (j : Fin 2) :
    IntegrableOn (fun θ ↦ (unitCircleTan θ j : ℂ) * g θ) (Ioc 0 (2 * Real.pi)) volume := by
  refine integrableOn_mul_bdd 1 ?_ (fun θ ↦ ?_) hg
  · fin_cases j
    · exact Complex.continuous_ofReal.comp Real.continuous_sin.neg
    · exact Complex.continuous_ofReal.comp Real.continuous_cos
  · rw [Complex.norm_real]; fin_cases j
    · simpa [unitCircleTan_zero_apply] using Real.abs_sin_le_one θ
    · exact Real.abs_cos_le_one θ

/-- The scalar Herglotz wave with zero density vanishes identically. -/
@[simp, grind =] lemma scalarHerglotzWave_zero_density (k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    scalarHerglotzWave k (0 : ℝ → ℂ) x = 0 := by simp [scalarHerglotzWave_def]

/-- At wavenumber `k = 0`, the scalar Herglotz wave equals `∫_0^{2π} g(θ) dθ`. -/
lemma scalarHerglotzWave_zero_waveNumber (g : ℝ → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    scalarHerglotzWave 0 g x = ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
  simp [scalarHerglotzWave_def]

/-- Explicit trigonometric representation of `scalarHerglotzWave`. -/
lemma scalarHerglotzWave_eq_integral_cos_sin (k : ℝ) (g : ℝ → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    scalarHerglotzWave k g x = ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * (k : ℂ) * ((Real.cos θ * x 0 + Real.sin θ * x 1 : ℝ) : ℂ)) * g θ :=
  by simp_rw [scalarHerglotzWave_def, inner_unitCircleDir_eq]

/-- Negation commutes with `scalarHerglotzWave`. -/
@[simp] lemma scalarHerglotzWave_neg (k : ℝ) (g : ℝ → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    scalarHerglotzWave k (fun θ ↦ -g θ) x = -scalarHerglotzWave k g x := by
  simp [scalarHerglotzWave_def, intervalIntegral.integral_neg]

/-- Left multiplication by a complex scalar commutes with `scalarHerglotzWave`. -/
@[simp] lemma scalarHerglotzWave_const_mul (k : ℝ) (c : ℂ) (g : ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    scalarHerglotzWave k (fun θ ↦ c * g θ) x = c * scalarHerglotzWave k g x := by
  rw [scalarHerglotzWave_def, scalarHerglotzWave_def]
  simp_rw [show ∀ θ, Complex.exp (Complex.I * (k : ℂ) * (⟪unitCircleDir θ, x⟫_ℝ : ℂ)) * (c * g θ) =
    c * (Complex.exp (Complex.I * (k : ℂ) * (⟪unitCircleDir θ, x⟫_ℝ : ℂ)) * g θ) from
      fun θ ↦ by ring]
  exact intervalIntegral.integral_const_mul c _

/-- Additivity of `scalarHerglotzWave` in the density. -/
lemma scalarHerglotzWave_add (k : ℝ) {g₁ g₂ : ℝ → ℂ}
    (h₁ : IntegrableOn g₁ (Ioc 0 (2 * Real.pi)) volume)
    (h₂ : IntegrableOn g₂ (Ioc 0 (2 * Real.pi)) volume) (x : EuclideanSpace ℝ (Fin 2)) :
    scalarHerglotzWave k (fun θ ↦ g₁ θ + g₂ θ) x =
      scalarHerglotzWave k g₁ x + scalarHerglotzWave k g₂ x := by
  rw [scalarHerglotzWave_def, scalarHerglotzWave_def, scalarHerglotzWave_def]; simp_rw [mul_add]
  exact intervalIntegral.integral_add (intervalIntegrable_scalarHerglotz k h₁ x)
    (intervalIntegrable_scalarHerglotz k h₂ x)

/-- Subtractivity of `scalarHerglotzWave` in the density. -/
lemma scalarHerglotzWave_sub (k : ℝ) {g₁ g₂ : ℝ → ℂ}
    (h₁ : IntegrableOn g₁ (Ioc 0 (2 * Real.pi)) volume)
    (h₂ : IntegrableOn g₂ (Ioc 0 (2 * Real.pi)) volume) (x : EuclideanSpace ℝ (Fin 2)) :
    scalarHerglotzWave k (fun θ ↦ g₁ θ - g₂ θ) x =
      scalarHerglotzWave k g₁ x - scalarHerglotzWave k g₂ x := by
  rw [scalarHerglotzWave_def, scalarHerglotzWave_def, scalarHerglotzWave_def]; simp_rw [mul_sub]
  exact intervalIntegral.integral_sub (intervalIntegrable_scalarHerglotz k h₁ x)
    (intervalIntegrable_scalarHerglotz k h₂ x)

/-- Two densities equal a.e. on `(0, 2π]` generate the same scalar Herglotz wave everywhere. -/
lemma scalarHerglotzWave_congr_ae (k : ℝ) {g₁ g₂ : ℝ → ℂ}
    (h : g₁ =ᵐ[volume.restrict (Ioc 0 (2 * Real.pi))] g₂) (x : EuclideanSpace ℝ (Fin 2)) :
    scalarHerglotzWave k g₁ x = scalarHerglotzWave k g₂ x := by
  rw [scalarHerglotzWave_def, scalarHerglotzWave_def,
    intervalIntegral.integral_of_le two_pi_nonneg, intervalIntegral.integral_of_le two_pi_nonneg]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp h] with θ hθ hmem; rw [hθ hmem]

private lemma norm_prod_inner_le {n : ℕ} (θ : ℝ) (v : Fin n → EuclideanSpace ℝ (Fin 2)) :
    ‖∏ j : Fin n, (⟪unitCircleDir θ, v j⟫_ℝ : ℂ)‖ ≤ ∏ j : Fin n, ‖v j‖ := by
  rw [norm_prod]; gcongr with j _
  simpa only [Complex.norm_real, Real.norm_eq_abs] using abs_inner_dir_le θ (v j)

private lemma integrableOn_prod_inner (k : ℝ) {g : ℝ → ℂ}
    (hg : IntegrableOn g (Ioc 0 (2 * Real.pi)) volume) (x₀ : EuclideanSpace ℝ (Fin 2))
    (n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin 2)) :
    IntegrableOn (fun θ ↦ (∏ j : Fin n, (⟪unitCircleDir θ, v j⟫_ℝ : ℂ)) *
      (Complex.exp (Complex.I * (k : ℂ) * (⟪unitCircleDir θ, x₀⟫_ℝ : ℂ)) * g θ))
      (Ioc 0 (2 * Real.pi)) volume := by
  have hcont : ∀ s : Finset (Fin n),
      Continuous (fun θ : ℝ ↦ ∏ j ∈ s, (⟪unitCircleDir θ, v j⟫_ℝ : ℂ)) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (Complex.continuous_ofReal.comp
        (Continuous.inner continuous_unitCircleDir continuous_const)).mul ih
  exact integrableOn_mul_bdd (∏ j : Fin n, ‖v j‖) (hcont Finset.univ)
    (fun θ ↦ norm_prod_inner_le θ v)
    (integrableOn_mul_bdd 1 (continuous_phase_angle k x₀) (fun θ ↦ (phase_norm k θ x₀).le) hg)

private lemma prod_inner_update {n : ℕ} [DecidableEq (Fin n)] (θ : ℝ)
    (v : Fin n → EuclideanSpace ℝ (Fin 2)) (i : Fin n) (w : EuclideanSpace ℝ (Fin 2)) :
    (∏ j : Fin n, (⟪unitCircleDir θ, Function.update v i w j⟫_ℝ : ℂ)) =
      (⟪unitCircleDir θ, w⟫_ℝ : ℂ) *
        ∏ j ∈ Finset.univ.erase i, (⟪unitCircleDir θ, v j⟫_ℝ : ℂ) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  exact congrArg _ <| Finset.prod_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Formal multilinear power series at `x₀` of the scalar Herglotz wave `scalarHerglotzWave k g`. -/
noncomputable def scalarHerglotzSeries (k : ℝ) (g : ℝ → ℂ)
    (hg : IntegrableOn g (Ioc 0 (2 * Real.pi)) volume) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin 2)) ℂ := fun n ↦
  MultilinearMap.mkContinuous
    { toFun := fun v ↦ ((Complex.I * (k : ℂ)) ^ n / (n ! : ℂ)) *
        ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), (∏ j : Fin n, (⟪unitCircleDir θ, v j⟫_ℝ : ℂ)) *
          (Complex.exp (Complex.I * (k : ℂ) * (⟪unitCircleDir θ, x₀⟫_ℝ : ℂ)) * g θ)
      map_update_add' := fun v i a b ↦ by
        simp_rw [show ∀ θ, (∏ j : Fin n, (⟪unitCircleDir θ, Function.update v i (a + b) j⟫_ℝ : ℂ))
            = (∏ j : Fin n, (⟪unitCircleDir θ, Function.update v i a j⟫_ℝ : ℂ)) +
              (∏ j : Fin n, (⟪unitCircleDir θ, Function.update v i b j⟫_ℝ : ℂ)) from fun θ ↦ by
          rw [prod_inner_update, prod_inner_update, prod_inner_update, inner_add_right,
            Complex.ofReal_add, add_mul], add_mul]
        rw [integral_add (integrableOn_prod_inner k hg x₀ n _)
          (integrableOn_prod_inner k hg x₀ n _), mul_add]
      map_update_smul' := fun v i c a ↦ by
        simp_rw [show ∀ θ, (∏ j : Fin n, (⟪unitCircleDir θ, Function.update v i (c • a) j⟫_ℝ : ℂ))
            = (c : ℂ) * (∏ j : Fin n, (⟪unitCircleDir θ, Function.update v i a j⟫_ℝ : ℂ)) from
          fun θ ↦ by
            rw [prod_inner_update, prod_inner_update, inner_smul_right, Complex.ofReal_mul,
              mul_assoc], mul_assoc]
        rw [integral_const_mul]; simp only [RingHom.id_apply, Complex.real_smul]; ring }
    ((|k| ^ n / (n ! : ℝ)) * ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), ‖g θ‖)
    (fun v ↦ by
      change ‖((Complex.I * (k : ℂ)) ^ n / (n ! : ℂ)) * _‖ ≤ _
      have hconst : ‖(Complex.I * (k : ℂ)) ^ n / (n ! : ℂ)‖ = |k| ^ n / (n ! : ℝ) := by
        rw [norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, Complex.norm_natCast]
      have hint_le : ‖∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
            (∏ j : Fin n, (⟪unitCircleDir θ, v j⟫_ℝ : ℂ)) *
              (Complex.exp (Complex.I * (k : ℂ) * (⟪unitCircleDir θ, x₀⟫_ℝ : ℂ)) * g θ)‖ ≤
          (∫ θ in Ioc (0 : ℝ) (2 * Real.pi), ‖g θ‖) * ∏ j : Fin n, ‖v j‖ :=
        calc _ ≤ ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
                ‖(∏ j : Fin n, (⟪unitCircleDir θ, v j⟫_ℝ : ℂ)) *
                  (Complex.exp (Complex.I * (k : ℂ) * (⟪unitCircleDir θ, x₀⟫_ℝ : ℂ)) * g θ)‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), (∏ j : Fin n, ‖v j‖) * ‖g θ‖ :=
              integral_mono (integrableOn_prod_inner k hg x₀ n v).norm (hg.norm.const_mul _)
                fun θ ↦ by
                  rw [norm_mul, norm_mul, phase_norm, one_mul]
                  exact mul_le_mul_of_nonneg_right (norm_prod_inner_le θ v) (norm_nonneg _)
          _ = _ := by rw [integral_const_mul, mul_comm]
      rw [norm_mul, hconst]
      calc (|k| ^ n / (n ! : ℝ)) * _ ≤ (|k| ^ n / (n ! : ℝ)) *
            ((∫ θ in Ioc (0 : ℝ) (2 * Real.pi), ‖g θ‖) * ∏ j : Fin n, ‖v j‖) :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = _ := by ring)

/-- Evaluation of the `n`-th multilinear term of `scalarHerglotzSeries`. -/
lemma scalarHerglotzSeries_apply (k : ℝ) {g : ℝ → ℂ}
    (hg : IntegrableOn g (Ioc 0 (2 * Real.pi)) volume) (x₀ : EuclideanSpace ℝ (Fin 2)) (n : ℕ)
    (v : Fin n → EuclideanSpace ℝ (Fin 2)) :
    scalarHerglotzSeries k g hg x₀ n v = ((Complex.I * (k : ℂ)) ^ n / (n ! : ℂ)) *
      ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), (∏ j : Fin n, (⟪unitCircleDir θ, v j⟫_ℝ : ℂ)) *
        (Complex.exp (Complex.I * (k : ℂ) * (⟪unitCircleDir θ, x₀⟫_ℝ : ℂ)) * g θ) := rfl

private lemma norm_scalarHerglotzSeries_le (k : ℝ) {g : ℝ → ℂ}
    (hg : IntegrableOn g (Ioc 0 (2 * Real.pi)) volume) (x₀ : EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    ‖scalarHerglotzSeries k g hg x₀ n‖ ≤
      (|k| ^ n / (n ! : ℝ)) * ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), ‖g θ‖ :=
  MultilinearMap.mkContinuous_norm_le _
    (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)) _

/-- Every scalar Herglotz wave with `L¹` density `g` admits an entire real power-series expansion
of infinite radius `⊤` around any center `x₀ ∈ ℝ²`. -/
theorem hasFPowerSeriesOnBall_scalarHerglotzWave (k : ℝ) {g : ℝ → ℂ}
    (hg : IntegrableOn g (Ioc 0 (2 * Real.pi)) volume) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    HasFPowerSeriesOnBall (scalarHerglotzWave k g) (scalarHerglotzSeries k g hg x₀) x₀ ⊤ := by
  refine ⟨?_, ENNReal.zero_lt_top, fun {y} _ ↦ ?_⟩
  · rw [FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r ↦
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦
        calc ‖scalarHerglotzSeries k g hg x₀ n‖ * (r : ℝ) ^ n
            ≤ ((|k| ^ n / (n ! : ℝ)) * ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), ‖g θ‖) * (r : ℝ) ^ n :=
              mul_le_mul_of_nonneg_right (norm_scalarHerglotzSeries_le k hg x₀ n) (by positivity)
          _ = (∫ θ in Ioc (0 : ℝ) (2 * Real.pi), ‖g θ‖) * ((|k| * (r : ℝ)) ^ n / (n ! : ℝ)) := by
              rw [mul_pow]; ring)
        ((Real.summable_pow_div_factorial (|k| * (r : ℝ))).mul_left _)]
  · rw [scalarHerglotzWave_def, intervalIntegral.integral_of_le two_pi_nonneg]
    let F : ℕ → ℝ → ℂ := fun n θ ↦
      ((Complex.I * (k : ℂ) * (⟪unitCircleDir θ, y⟫_ℝ : ℂ)) ^ n / (n ! : ℂ)) *
        (Complex.exp (Complex.I * (k : ℂ) * (⟪unitCircleDir θ, x₀⟫_ℝ : ℂ)) * g θ)
    have hF_term : ∀ n, scalarHerglotzSeries k g hg x₀ n (fun _ ↦ y) =
        ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), F n θ := fun n ↦ by
      rw [scalarHerglotzSeries_apply, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
      simp only [F, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rw [mul_pow]; ring
    have hF_meas : ∀ n, AEStronglyMeasurable (F n) (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) :=
      fun n ↦ by
        rw [show F n = fun θ ↦ ((Complex.I * (k : ℂ)) ^ n / (n ! : ℂ)) *
            ((∏ _j : Fin n, (⟪unitCircleDir θ, y⟫_ℝ : ℂ)) *
              (Complex.exp (Complex.I * (k : ℂ) * (⟪unitCircleDir θ, x₀⟫_ℝ : ℂ)) * g θ)) by
          ext θ; simp only [F, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [mul_pow]; ring]
        exact (integrableOn_prod_inner k hg x₀ n (fun _ ↦ y)).aestronglyMeasurable.const_mul _
    have hbd_int : Integrable (fun θ ↦ ∑' n : ℕ, ((|k| * ‖y‖) ^ n / (n ! : ℝ)) * ‖g θ‖)
        (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) := by
      rw [show (fun θ ↦ ∑' n : ℕ, ((|k| * ‖y‖) ^ n / (n ! : ℝ)) * ‖g θ‖) =
          fun θ ↦ Real.exp (|k| * ‖y‖) * ‖g θ‖ by
        ext θ; rw [tsum_mul_right, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]]
      exact hg.norm.const_mul _
    simpa only [hF_term] using hasSum_integral_of_dominated_convergence
      (fun n θ ↦ ((|k| * ‖y‖) ^ n / (n ! : ℝ)) * ‖g θ‖) hF_meas
      (fun n ↦ .of_forall fun θ ↦ by
        simp only [F, norm_mul, norm_div, norm_pow, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, Complex.norm_natCast, phase_norm]
        gcongr; exact abs_inner_dir_le θ y)
      (.of_forall fun θ ↦ (Real.summable_pow_div_factorial (|k| * ‖y‖)).mul_right _) hbd_int
      (.of_forall fun θ ↦ by
        have hexp : HasSum (fun n : ℕ ↦ (Complex.I * (k : ℂ) *
              (⟪unitCircleDir θ, y⟫_ℝ : ℂ)) ^ n / (n ! : ℂ))
            (Complex.exp (Complex.I * (k : ℂ) * (⟪unitCircleDir θ, y⟫_ℝ : ℂ))) := by
          rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp _
        convert hexp.mul_right
          (Complex.exp (Complex.I * (k : ℂ) * (⟪unitCircleDir θ, x₀⟫_ℝ : ℂ)) * g θ) using 1
        rw [inner_add_right, Complex.ofReal_add, mul_add, Complex.exp_add]; ring)

/-- Every scalar Herglotz wave with `L¹` density `g` is entire real-analytic on `ℝ²`. -/
theorem analyticOnNhd_scalarHerglotzWave (k : ℝ) {g : ℝ → ℂ}
    (hg : IntegrableOn g (Ioc 0 (2 * Real.pi)) volume) :
    AnalyticOnNhd ℝ (scalarHerglotzWave k g) Set.univ := fun x₀ _ ↦
  ⟨scalarHerglotzSeries k g hg x₀, ⊤, hasFPowerSeriesOnBall_scalarHerglotzWave k hg x₀⟩

/-- Every scalar Herglotz wave with `L¹` density `g` is `C^n` for any `n : ℕ∞ω`. -/
theorem contDiff_scalarHerglotzWave (k : ℝ) {g : ℝ → ℂ}
    (hg : IntegrableOn g (Ioc 0 (2 * Real.pi)) volume) (n : ℕ∞ω) :
    ContDiff ℝ n (scalarHerglotzWave k g) := (analyticOnNhd_scalarHerglotzWave k hg).contDiff

/-- Every scalar Herglotz wave with `L¹` density `g` is everywhere Fréchet differentiable. -/
theorem differentiable_scalarHerglotzWave (k : ℝ) {g : ℝ → ℂ}
    (hg : IntegrableOn g (Ioc 0 (2 * Real.pi)) volume) :
    Differentiable ℝ (scalarHerglotzWave k g) := fun x ↦
  (analyticOnNhd_scalarHerglotzWave k hg x (mem_univ x)).differentiableAt

/-- Exact coordinate partial derivative `∂_j v(x) = i k ∫_0^{2π} e^{i k ⟨d, x⟩} d_j g dθ`. -/
theorem planarPartial_scalarHerglotzWave (k : ℝ) {g : ℝ → ℂ}
    (hg : IntegrableOn g (Ioc 0 (2 * Real.pi)) volume) (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    planarPartial j (scalarHerglotzWave k g) x =
      Complex.I * (k : ℂ) * scalarHerglotzWave k (fun θ ↦ (unitCircleDir θ j : ℂ) * g θ) x := by
  have hps : HasFPowerSeriesAt (scalarHerglotzWave k g) (scalarHerglotzSeries k g hg x) x :=
    ⟨⊤, hasFPowerSeriesOnBall_scalarHerglotzWave k hg x⟩
  rw [hps.hasFDerivAt.planarPartial j, continuousMultilinearCurryFin1_apply,
    scalarHerglotzSeries_apply, scalarHerglotzWave_def,
    intervalIntegral.integral_of_le two_pi_nonneg]
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, Fin.prod_univ_one]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
  have hsnoc : Fin.snoc (α := fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)) 0 (planarBasis j) 0 =
      planarBasis j := by simp [Fin.snoc]
  have hinner : ⟪unitCircleDir θ, planarBasis j⟫_ℝ = unitCircleDir θ j := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; fin_cases j <;> simp
  rw [hsnoc, hinner]; ring

private lemma scalarHerglotzWave_dir_sq_sum (k : ℝ) {g : ℝ → ℂ}
    (hg : IntegrableOn g (Ioc 0 (2 * Real.pi)) volume) (x : EuclideanSpace ℝ (Fin 2)) :
    scalarHerglotzWave k (fun θ ↦ (unitCircleDir θ 0 : ℂ) * ((unitCircleDir θ 0 : ℂ) * g θ)) x +
      scalarHerglotzWave k (fun θ ↦ (unitCircleDir θ 1 : ℂ) * ((unitCircleDir θ 1 : ℂ) * g θ)) x =
      scalarHerglotzWave k g x := by
  rw [← scalarHerglotzWave_add k (integrableOn_coord_mul (integrableOn_coord_mul hg 0) 0)
    (integrableOn_coord_mul (integrableOn_coord_mul hg 1) 1)]
  congr 1; ext θ; simp only [unitCircleDir_zero_apply, unitCircleDir_one_apply]
  linear_combination g θ * cos_sq_add_sin_sq_complex θ

/-- Exact planar Laplacian `Δ v = -k² v` of a scalar Herglotz wave with `L¹` density `g`. -/
theorem planarScalarLaplacian_scalarHerglotzWave (k : ℝ) {g : ℝ → ℂ}
    (hg : IntegrableOn g (Ioc 0 (2 * Real.pi)) volume) (x : EuclideanSpace ℝ (Fin 2)) :
    planarScalarLaplacian (scalarHerglotzWave k g) x = -(k : ℂ) ^ 2 * scalarHerglotzWave k g x := by
  have hd : ∀ j : Fin 2, planarPartial j (scalarHerglotzWave k g) = fun y ↦ (Complex.I * (k : ℂ)) *
      scalarHerglotzWave k (fun θ ↦ (unitCircleDir θ j : ℂ) * g θ) y := fun j ↦
    funext (planarPartial_scalarHerglotzWave k hg j)
  rw [planarScalarLaplacian_def, hd 0, hd 1, planarPartial_const_mul, planarPartial_const_mul,
    planarPartial_scalarHerglotzWave k (integrableOn_coord_mul hg 0) 0,
    planarPartial_scalarHerglotzWave k (integrableOn_coord_mul hg 1) 1]
  linear_combination (Complex.I * (k : ℂ)) ^ 2 * scalarHerglotzWave_dir_sq_sum k hg x +
    (k : ℂ) ^ 2 * scalarHerglotzWave k g x * (by rw [Complex.I_sq] : Complex.I ^ 2 = -1)

/-- Every scalar Herglotz wave with `L¹` density `g` solves `Δ v(x) + k² v(x) = 0` on `ℝ²`. -/
theorem helmholtz_scalarHerglotzWave (k : ℝ) {g : ℝ → ℂ}
    (hg : IntegrableOn g (Ioc 0 (2 * Real.pi)) volume) (x : EuclideanSpace ℝ (Fin 2)) :
    planarScalarLaplacian (scalarHerglotzWave k g) x +
      (k : ℂ) ^ 2 * scalarHerglotzWave k g x = 0 := by
  rw [planarScalarLaplacian_scalarHerglotzWave k hg x]; ring

end ScalarHerglotz

/-! ### `L¹` Fourier Uniqueness and Scalar Herglotz Injectivity -/

section ScalarHerglotzInjectivity

private lemma addCircle_integral_mul_eq_zero_of_fourier {T : ℝ} [Fact (0 < T)]
    {G : AddCircle T → ℂ} (hG : Integrable G volume)
    (hfourier : ∀ n : ℤ, ∫ t : AddCircle T, AddCircle.fourier n t * G t =
        0) (f : C(AddCircle T, ℂ)) :
    ∫ t : AddCircle T, f t * G t = 0 := by
  let S := Submodule.span ℂ (Set.range (@AddCircle.fourier T))
  have hint_c : ∀ h : C(AddCircle T, ℂ), Integrable (fun t ↦ h t * G t) volume := fun h ↦
    hG.bdd_mul h.continuous.aestronglyMeasurable
      (.of_forall fun t ↦ ContinuousMap.norm_coe_le_norm h t)
  have hS : ∀ p ∈ S, ∫ t : AddCircle T, p t * G t = 0 := fun p hp ↦ by
    induction hp using Submodule.span_induction with
    | mem _ hmem => rcases hmem with ⟨n, rfl⟩; exact hfourier n
    | zero => simp
    | add p q _ _ hp hq =>
      simp only [add_apply, add_mul, integral_add (hint_c p) (hint_c q), hp, hq,
        add_zero]
    | smul c p _ hp =>
      simp only [smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, hp, mul_zero]
  have hdense : f ∈ closure (S : Set C(AddCircle T, ℂ)) := by
    change f ∈ S.topologicalClosure; rw [AddCircle.span_fourier_closure_eq_top]; trivial
  refine norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _))
  rw [zero_add]
  have hint_nn : 0 ≤ ∫ t : AddCircle T, ‖G t‖ := integral_nonneg fun _ ↦ norm_nonneg _
  let δ : ℝ := ε / ((∫ t : AddCircle T, ‖G t‖) + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  rcases Metric.mem_closure_iff.mp hdense δ hδ with ⟨p, hpS, hp_dist⟩
  rw [show ∫ t : AddCircle T, f t * G t = ∫ t : AddCircle T, (f t - p t) * G t by
    simp_rw [sub_mul]; rw [integral_sub (hint_c f) (hint_c p), hS p hpS, sub_zero]]
  calc ‖∫ t : AddCircle T, (f t - p t) * G t‖
      ≤ ∫ t : AddCircle T, ‖(f t - p t) * G t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t : AddCircle T, ‖f - p‖ * ‖G t‖ :=
        integral_mono (hint_c (f - p)).norm (hG.norm.const_mul _) fun t ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right
            (ContinuousMap.norm_coe_le_norm (f - p) t) (norm_nonneg _)
    _ = ‖f - p‖ * ∫ t : AddCircle T, ‖G t‖ := integral_const_mul _ _
    _ ≤ δ * ∫ t : AddCircle T, ‖G t‖ :=
        mul_le_mul_of_nonneg_right (by simpa [dist_eq_norm] using hp_dist.le) hint_nn
    _ ≤ δ * ((∫ t : AddCircle T, ‖G t‖) + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
    _ = ε := div_mul_cancel₀ ε (by linarith)

/-- standard Lean axioms `L¹` uniqueness of Fourier coefficients on `(0, 2π]`: if `g` is
integrable on
`(0, 2π]` and `∫_0^{2π} e^{i n θ} g(θ) dθ = 0` for every `n : ℤ`, then `g =ᵐ 0` on `(0, 2π]`. -/
theorem ae_eq_zero_of_forall_fourier_integral_eq_zero {g : ℝ → ℂ}
    (hg : IntegrableOn g (Ioc 0 (2 * Real.pi)) volume)
    (h : ∀ n : ℤ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * g θ = 0) :
    g =ᵐ[volume.restrict (Ioc 0 (2 * Real.pi))] 0 := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let G : AddCircle (2 * Real.pi) → ℂ := AddCircle.liftIoc (2 * Real.pi) 0 g
  have hmem : MemLp g 1 (volume.restrict (Ioc 0 (0 + 2 * Real.pi))) := by
    rw [zero_add]; exact memLp_one_iff_integrable.mpr hg
  have hG_int : Integrable G volume := memLp_one_iff_integrable.mp hmem.memLp_liftIoc
  have hfourier : ∀ n : ℤ, ∫ t : AddCircle (2 * Real.pi), AddCircle.fourier n t * G t = 0 :=
      fun n ↦ by
    rw [← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0 (fun t ↦ AddCircle.fourier n t * G t),
      zero_add]
    have heq : (∫ θ in (0 : ℝ)..(2 * Real.pi),
          AddCircle.fourier (T := 2 * Real.pi) n (θ : AddCircle (2 * Real.pi)) * G θ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * g θ := by
      refine intervalIntegral.integral_congr_ae (.of_forall fun θ hθ ↦ ?_)
      rw [uIoc_of_le two_pi_nonneg] at hθ; dsimp only [G]
      rw [AddCircle.liftIoc_zero_coe_apply hθ, AddCircle.fourier_coe_apply]; congr 2
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpi]; push_cast; ring
    rw [heq]; exact h n
  have hG_closed : ∀ s : Set (AddCircle (2 * Real.pi)), IsClosed s → ∫ t in s, G t = 0 := by
    intro s hs; by_cases hne : s.Nonempty
    · let bump : ℕ → C(AddCircle (2 * Real.pi), ℂ) := fun m ↦
        ⟨fun t ↦ (Real.exp (-(m : ℝ) * Metric.infDist t s) : ℂ), Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp (continuous_const.mul (Metric.continuous_infDist_pt s)))⟩
      have hle : ∀ m t, ‖bump m t‖ ≤ 1 := fun m t ↦ by
        simp only [bump, ContinuousMap.coe_mk, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg m))
            Metric.infDist_nonneg)
      have htend : Tendsto
          (fun m : ℕ ↦ ∫ t : AddCircle (2 * Real.pi), bump m t * G t) atTop
          (𝓝 (∫ t : AddCircle (2 * Real.pi), s.indicator G t)) :=
        tendsto_integral_of_dominated_convergence (fun t ↦ ‖G t‖)
          (fun m ↦ (hG_int.bdd_mul (bump m).continuous.aestronglyMeasurable
            (.of_forall (hle m))).1)
          hG_int.norm (fun m ↦ .of_forall fun t ↦ by
            rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hle m t))
          (.of_forall fun t ↦ by
            by_cases ht : t ∈ s
            · simp only [bump, ContinuousMap.coe_mk, Metric.infDist_zero_of_mem ht, mul_zero,
                Real.exp_zero, Complex.ofReal_one, one_mul, Set.indicator_of_mem ht]
              exact tendsto_const_nhds
            · have hpos : 0 < Metric.infDist t s := (hs.notMem_iff_infDist_pos hne).mp ht
              simp only [Set.indicator_of_notMem ht]
              have h1 : Tendsto (fun m : ℕ ↦ -(m : ℝ) * Metric.infDist t s) atTop atBot :=
                (tendsto_neg_atTop_atBot.comp
                  (Tendsto.atTop_mul_const hpos tendsto_natCast_atTop_atTop)).congr
                    fun m ↦ by simp [neg_mul]
              have h2 : Tendsto (fun m : ℕ ↦ (Real.exp (-(m : ℝ) * Metric.infDist t s) : ℂ))
                  atTop (𝓝 0) := by
                simpa only [Function.comp_def, Complex.ofReal_zero] using
                  (Complex.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_atBot.comp h1)
              simpa only [bump, ContinuousMap.coe_mk, zero_mul] using h2.mul_const (G t))
      simp_rw [fun m ↦ addCircle_integral_mul_eq_zero_of_fourier hG_int hfourier (bump m)] at htend
      rw [← integral_indicator hs.measurableSet]; exact (tendsto_const_nhds_iff.mp htend).symm
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, setIntegral_empty]
  have hcomp := (AddCircle.measurePreserving_mk (2 * Real.pi) 0).quasiMeasurePreserving.ae_eq_comp
    (ae_eq_zero_of_forall_setIntegral_isClosed_eq_zero hG_int hG_closed)
  rw [zero_add] at hcomp; refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hcomp] with θ hθ hmem
  simpa only [Function.comp_apply, Pi.zero_apply, G, AddCircle.liftIoc_zero_coe_apply hmem] using
    hθ hmem

/-- Unique continuation for scalar Herglotz waves: vanishing on any nonempty open ball implies
vanishing identically on `ℝ²`. -/
theorem scalarHerglotzWave_eq_zero_of_eqOn_ball (k : ℝ) {g : ℝ → ℂ}
    (hg : IntegrableOn g (Ioc 0 (2 * Real.pi)) volume) {x₀ : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hr : 0 < r) (hball : ∀ x ∈ Metric.ball x₀ r, scalarHerglotzWave k g x = 0)
    (x : EuclideanSpace ℝ (Fin 2)) : scalarHerglotzWave k g x = 0 :=
  (analyticOnNhd_scalarHerglotzWave k hg).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ x₀)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ hr) fun y hy ↦ hball y hy) (mem_univ x)

private lemma integrableOn_cos_sin_pow {g : ℝ → ℂ}
    (hg : IntegrableOn g (Ioc 0 (2 * Real.pi)) volume) (a b : ℕ) :
    IntervalIntegrable (fun θ ↦ (Real.cos θ : ℂ) ^ a * (Real.sin θ : ℂ) ^ b * g θ)
      volume 0 (2 * Real.pi) :=
  intervalIntegrable_Ioc <| integrableOn_mul_bdd 1
    (((Complex.continuous_ofReal.comp Real.continuous_cos).pow a).mul
      ((Complex.continuous_ofReal.comp Real.continuous_sin).pow b))
    (fun θ ↦ by
      rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real]
      have h1 : ‖Real.cos θ‖ ^ a ≤ 1 := pow_le_one₀ (norm_nonneg _) (Real.abs_cos_le_one θ)
      have h2 : ‖Real.sin θ‖ ^ b ≤ 1 := pow_le_one₀ (norm_nonneg _) (Real.abs_sin_le_one θ)
      nlinarith [pow_nonneg (norm_nonneg (Real.cos θ)) a, pow_nonneg (norm_nonneg (Real.sin θ)) b])
    hg

private lemma integral_cos_sin_pow_eq_zero_of_scalarHerglotzWave_eq_zero {k : ℝ} (hk : k ≠ 0)
    {g : ℝ → ℂ} (hg : IntegrableOn g (Ioc 0 (2 * Real.pi)) volume)
    (hzero : ∀ x : EuclideanSpace ℝ (Fin 2), scalarHerglotzWave k g x = 0) (a b : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ : ℂ) ^ a * (Real.sin θ : ℂ) ^ b * g θ = 0 := by
  have hline : ∀ (s : ℝ) (n : ℕ), ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((s : ℂ) * (Real.cos θ : ℂ) + (Real.sin θ : ℂ)) ^ n * g θ = 0 := fun s n ↦ by
    let y : EuclideanSpace ℝ (Fin 2) := planarRealVecMk s 1
    let u : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) y
    have hps0 : HasFPowerSeriesAt (scalarHerglotzWave k g) (scalarHerglotzSeries k g hg 0) (u 0) :=
      by simpa [u] using (hasFPowerSeriesOnBall_scalarHerglotzWave k hg 0).hasFPowerSeriesAt
    have hcoeff0 := HasFPowerSeriesAt.eq_zero
      ((show scalarHerglotzWave k g ∘ u = 0 from funext fun t ↦ hzero (u t)) ▸
        hps0.compContinuousLinearMap)
    have hcn : scalarHerglotzSeries k g hg 0 n (fun _ ↦ y) = 0 := by
      simpa [u, FormalMultilinearSeries.compContinuousLinearMap] using
        congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℂ ↦ p n (fun _ ↦ (1 : ℝ))) hcoeff0
    simp only [scalarHerglotzSeries_apply, inner_zero_right, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hcn
    have hfac_ne : (Complex.I * (k : ℂ)) ^ n / (n ! : ℂ) ≠ 0 :=
      div_ne_zero (pow_ne_zero n (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hk)))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    rw [intervalIntegral.integral_of_le two_pi_nonneg]
    convert (mul_eq_zero.mp hcn).resolve_left hfac_ne using 1
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
    rw [inner_unitCircleDir_eq]; simp [y, mul_comm]
  let n : ℕ := a + b
  let coeffFn : ℕ → ℂ := fun j ↦ (Nat.choose n j : ℂ) *
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ : ℂ) ^ j * (Real.sin θ : ℂ) ^ (n - j) * g θ
  let P : Polynomial ℂ := ∑ j ∈ Finset.range (n + 1), Polynomial.C (coeffFn j) * Polynomial.X ^ j
  have hP_eval : ∀ s : ℝ, P.eval (s : ℂ) = 0 := fun s ↦ by
    have hbin : (fun θ ↦ ((s : ℂ) * (Real.cos θ : ℂ) + (Real.sin θ : ℂ)) ^ n * g θ) =
        fun θ ↦ ∑ j ∈ Finset.range (n + 1), ((Nat.choose n j : ℂ) * (s : ℂ) ^ j) *
          ((Real.cos θ : ℂ) ^ j * (Real.sin θ : ℂ) ^ (n - j) * g θ) := by
      ext θ; rw [add_pow, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow]; ring
    have hsum := hline s n
    rw [hbin, intervalIntegral.integral_finsetSum fun j _ ↦
      (integrableOn_cos_sin_pow hg j (n - j)).const_mul _] at hsum
    rw [← hsum]; change Polynomial.evalRingHom (s : ℂ) P = _
    rw [show P = _ from rfl, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X,
        coeffFn, intervalIntegral.integral_const_mul]; ring
  have hP_zero : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P <|
    (Set.infinite_range_of_injective Complex.ofReal_injective).mono (by
      rintro _ ⟨s, rfl⟩; exact hP_eval s)
  have hcoeff_a : P.coeff a = coeffFn a := by
    change Polynomial.lcoeff ℂ a P = coeffFn a
    rw [show P = _ from rfl, map_sum, Finset.sum_eq_single a]
    · simp [Polynomial.lcoeff_apply]
    · intro j _ hja; simp [Polynomial.lcoeff_apply, hja.symm]
    · intro hna; exact absurd (Finset.mem_range.mpr (by omega)) hna
  have h0 : coeffFn a = 0 := by rw [← hcoeff_a, hP_zero, Polynomial.coeff_zero]
  simpa [n, Nat.add_sub_cancel_left] using (mul_eq_zero.mp h0).resolve_left
    (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right a b)).ne')

/-- standard Lean axioms `L¹` injectivity of `scalarHerglotzWave`: for `k ≠ 0` and integrable
`g`, if
`scalarHerglotzWave k g x = 0` for all `x ∈ ℝ²`, then `g =ᵐ 0` on `(0, 2π]`. -/
theorem ae_eq_zero_of_scalarHerglotzWave_eq_zero {k : ℝ} (hk : k ≠ 0) {g : ℝ → ℂ}
    (hg : IntegrableOn g (Ioc 0 (2 * Real.pi)) volume)
    (hzero : ∀ x : EuclideanSpace ℝ (Fin 2), scalarHerglotzWave k g x = 0) :
    g =ᵐ[volume.restrict (Ioc 0 (2 * Real.pi))] 0 := by
  refine ae_eq_zero_of_forall_fourier_integral_eq_zero hg fun n ↦ ?_
  have htrig : ∀ (m : ℕ) (sgn : ℂ), ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((Real.cos θ : ℂ) + sgn * (Real.sin θ : ℂ)) ^ m * g θ = 0 := fun m sgn ↦ by
    have hbin : (fun θ ↦ ((Real.cos θ : ℂ) + sgn * (Real.sin θ : ℂ)) ^ m * g θ) =
        fun θ ↦ ∑ j ∈ Finset.range (m + 1), ((Nat.choose m j : ℂ) * sgn ^ (m - j)) *
          ((Real.cos θ : ℂ) ^ j * (Real.sin θ : ℂ) ^ (m - j) * g θ) := by
      ext θ; rw [add_pow, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow]; ring
    rw [hbin, intervalIntegral.integral_finsetSum fun j _ ↦
      (integrableOn_cos_sin_pow hg j (m - j)).const_mul _]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [intervalIntegral.integral_const_mul,
        integral_cos_sin_pow_eq_zero_of_scalarHerglotzWave_eq_zero hk hg hzero j (m - j), mul_zero]
  cases n with
  | ofNat m =>
    have heq : ∀ θ : ℝ, Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) =
        ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) ^ m := fun θ ↦ by
      rw [show Complex.I * (m : ℂ) * (θ : ℂ) = (m : ℂ) * ((θ : ℂ) * Complex.I) by ring,
        Complex.exp_natCast_mul, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin,
        mul_comm Complex.I]
    simpa only [Int.ofNat_eq_natCast, Int.cast_natCast, heq] using htrig m Complex.I
  | negSucc m =>
    have heq : ∀ θ : ℝ, Complex.exp (Complex.I * (Int.negSucc m : ℂ) * (θ : ℂ)) =
        ((Real.cos θ : ℂ) + (-Complex.I) * (Real.sin θ : ℂ)) ^ (m + 1) := fun θ ↦ by
      rw [show Complex.I * (Int.negSucc m : ℂ) * (θ : ℂ) =
            ((m + 1 : ℕ) : ℂ) * (((-θ : ℝ) : ℂ) * Complex.I) by
          simp only [Int.cast_negSucc, Complex.ofReal_neg]; push_cast; ring,
        Complex.exp_natCast_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]; ring
    simpa only [heq] using htrig (m + 1) (-Complex.I)

/-- Sharp `iff` characterization of vanishing on a nonempty open ball for a scalar Herglotz wave
with nonzero wavenumber `k ≠ 0` and `L¹` density `g`. -/
theorem scalarHerglotzWave_eqOn_zero_ball_iff {k : ℝ} (hk : k ≠ 0) {g : ℝ → ℂ}
    (hg : IntegrableOn g (Ioc 0 (2 * Real.pi)) volume)
    {x₀ : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r) :
    (∀ x ∈ Metric.ball x₀ r, scalarHerglotzWave k g x = 0) ↔
      g =ᵐ[volume.restrict (Ioc 0 (2 * Real.pi))] 0 :=
  ⟨fun hball ↦ ae_eq_zero_of_scalarHerglotzWave_eq_zero hk hg
      (scalarHerglotzWave_eq_zero_of_eqOn_ball k hg hr hball),
   fun hae x _ ↦ by rw [scalarHerglotzWave_congr_ae k hae x, scalarHerglotzWave_zero_density]⟩

end ScalarHerglotzInjectivity

/-! ### 2D Elastic Herglotz Wave Functions -/

section ElasticHerglotz

/-- 2D elastic Herglotz wave function
`u_g(x) = e^{-iπ/4} ∫_0^{2π} { √(k_p/ω) g_p(θ) u^p(x; d(θ)) + √(k_s/ω) g_s(θ) u^s(x; d(θ)) } dθ`. -/
noncomputable def herglotzWave2D (lam mu rho omega : ℝ) (gp gs : ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  herglotzPrefactor • ∫ θ in (0 : ℝ)..(2 * Real.pi),
    (((Real.sqrt (pWaveNumber lam mu rho omega / omega) : ℝ) : ℂ) * gp θ) •
      longitudinalPlaneWave lam mu rho omega (unitCircleDir θ) x +
    (((Real.sqrt (sWaveNumber mu rho omega / omega) : ℝ) : ℂ) * gs θ) •
      shearPlaneWave mu rho omega (unitCircleDir θ) x

/-- Definitional unfolding of `herglotzWave2D`. -/
lemma herglotzWave2D_def (lam mu rho omega : ℝ) (gp gs : ℝ → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    herglotzWave2D lam mu rho omega gp gs x = herglotzPrefactor • ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (((Real.sqrt (pWaveNumber lam mu rho omega / omega) : ℝ) : ℂ) * gp θ) •
        longitudinalPlaneWave lam mu rho omega (unitCircleDir θ) x +
      (((Real.sqrt (sWaveNumber mu rho omega / omega) : ℝ) : ℂ) * gs θ) •
        shearPlaneWave mu rho omega (unitCircleDir θ) x := rfl

/-- Explicit integral matching
`u_g(x) = e^{-iπ/4} ∫ { √(k_p/ω) e^{i k_p d·x} d g_p + √(k_s/ω) e^{i k_s d·x} d^⊥ g_s } dθ`. -/
theorem herglotzWave2D_eq_explicit_integral (lam mu rho omega : ℝ) (gp gs : ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    herglotzWave2D lam mu rho omega gp gs x =
      Complex.exp (-Complex.I * Real.pi / 4) • ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((Real.sqrt (pWaveNumber lam mu rho omega / omega) : ℂ) *
          Complex.exp (Complex.I * (pWaveNumber lam mu rho omega : ℂ) *
            (⟪unitCircleDir θ, x⟫_ℝ : ℂ)) * gp θ) • realToComplexVec (unitCircleDir θ) +
        ((Real.sqrt (sWaveNumber mu rho omega / omega) : ℂ) *
          Complex.exp (Complex.I * (sWaveNumber mu rho omega : ℂ) *
            (⟪unitCircleDir θ, x⟫_ℝ : ℂ)) * gs θ) •
            realToComplexVec (orthogVec (unitCircleDir θ)) := by
  rw [herglotzWave2D_def, herglotzPrefactor_def]; congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [longitudinalPlaneWave_def, shearPlaneWave_def, smul_smul, smul_smul]
  congr 1 <;> (congr 1; ring)

private lemma intervalIntegrable_weighted_mode {k c : ℝ} {g : ℝ → ℂ}
    (hg : IntegrableOn g (Ioc 0 (2 * Real.pi)) volume)
    {p : ℝ → EuclideanSpace ℂ (Fin 2)} (hp_cont : Continuous p) (hp_norm : ∀ θ, ‖p θ‖ = 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    IntervalIntegrable (fun θ ↦ ((c : ℂ) * g θ) •
      (Complex.exp (Complex.I * (k : ℂ) * (⟪unitCircleDir θ, x⟫_ℝ : ℂ)) • p θ))
      volume 0 (2 * Real.pi) :=
  intervalIntegrable_Ioc <| Integrable.mono' (hg.norm.const_mul |c|)
    ((hg.aestronglyMeasurable.const_mul _).smul
      ((continuous_phase_angle k x).smul hp_cont).aestronglyMeasurable)
    (.of_forall fun θ ↦ by
      rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_smul, phase_norm,
        one_mul, hp_norm, mul_one])

/-- Exact coordinate reduction of `herglotzWave2D` to two `scalarHerglotzWave` terms. -/
theorem herglotzWave2D_apply (lam mu rho omega : ℝ) {gp gs : ℝ → ℂ}
    (hgp : IntegrableOn gp (Ioc 0 (2 * Real.pi)) volume)
    (hgs : IntegrableOn gs (Ioc 0 (2 * Real.pi)) volume)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    herglotzWave2D lam mu rho omega gp gs x i = herglotzPrefactor *
      ((Real.sqrt (pWaveNumber lam mu rho omega / omega) : ℂ) *
        scalarHerglotzWave (pWaveNumber lam mu rho omega)
          (fun θ ↦ (unitCircleDir θ i : ℂ) * gp θ) x +
       (Real.sqrt (sWaveNumber mu rho omega / omega) : ℂ) *
        scalarHerglotzWave (sWaveNumber mu rho omega)
          (fun θ ↦ (unitCircleTan θ i : ℂ) * gs θ) x) := by
  have hcont_d : Continuous (fun θ ↦ realToComplexVec (unitCircleDir θ)) := by
    rw [show (fun θ ↦ realToComplexVec (unitCircleDir θ)) = fun θ ↦ (Real.cos θ : ℂ) •
      planarVecMk 1 0 + (Real.sin θ : ℂ) • planarVecMk 0 1 by ext θ j; fin_cases j <;> simp]
    exact ((Complex.continuous_ofReal.comp Real.continuous_cos).smul continuous_const).add
      ((Complex.continuous_ofReal.comp Real.continuous_sin).smul continuous_const)
  have hcont_t : Continuous (fun θ ↦ realToComplexVec (orthogVec (unitCircleDir θ))) := by
    rw [show (fun θ ↦ realToComplexVec (orthogVec (unitCircleDir θ))) = fun θ ↦
      ((-Real.sin θ : ℝ) : ℂ) • planarVecMk 1 0 + (Real.cos θ : ℂ) • planarVecMk 0 1 by
      ext θ j; fin_cases j <;> simp]
    exact ((Complex.continuous_ofReal.comp Real.continuous_sin.neg).smul continuous_const).add
      ((Complex.continuous_ofReal.comp Real.continuous_cos).smul continuous_const)
  have hint : IntervalIntegrable (fun θ ↦
      (((Real.sqrt (pWaveNumber lam mu rho omega / omega) : ℝ) : ℂ) * gp θ) •
        longitudinalPlaneWave lam mu rho omega (unitCircleDir θ) x +
      (((Real.sqrt (sWaveNumber mu rho omega / omega) : ℝ) : ℂ) * gs θ) •
        shearPlaneWave mu rho omega (unitCircleDir θ) x) volume 0 (2 * Real.pi) := by
    simpa only [longitudinalPlaneWave_def, shearPlaneWave_def] using
      (intervalIntegrable_weighted_mode (k := pWaveNumber lam mu rho omega)
        (c := Real.sqrt (pWaveNumber lam mu rho omega / omega)) hgp hcont_d
        (fun θ ↦ by simp) x).add
      (intervalIntegrable_weighted_mode (k := sWaveNumber mu rho omega)
        (c := Real.sqrt (sWaveNumber mu rho omega / omega)) hgs hcont_t
        (fun θ ↦ by simp) x)
  rw [herglotzWave2D_def, PiLp.smul_apply, smul_eq_mul]; congr 1
  let L : EuclideanSpace ℂ (Fin 2) →L[ℝ] ℂ := (EuclideanSpace.proj i).restrictScalars ℝ
  have hL : ∀ v : EuclideanSpace ℂ (Fin 2), L v = v i := fun _ ↦ rfl
  change L (∫ θ in (0 : ℝ)..(2 * Real.pi), _) = _
  rw [← L.intervalIntegral_comp_comm hint]
  simp_rw [hL, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, longitudinalPlaneWave_apply,
    shearPlaneWave_apply, orthogVec_unitCircleDir,
    show ∀ (a b c d : ℂ), a * b * (c * d) = a * (c * (d * b)) from fun _ _ _ _ ↦ by ring]
  rw [intervalIntegral.integral_add
      ((intervalIntegrable_scalarHerglotz _ (integrableOn_coord_mul hgp i) x).const_mul _)
      ((intervalIntegrable_scalarHerglotz _ (integrableOn_tan_coord_mul hgs i) x).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    scalarHerglotzWave_def, scalarHerglotzWave_def]

/-- The elastic Herglotz wave with zero densities vanishes identically. -/
@[simp, grind =] lemma herglotzWave2D_zero (lam mu rho omega : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    herglotzWave2D lam mu rho omega (0 : ℝ → ℂ) (0 : ℝ → ℂ) x = 0 := by simp [herglotzWave2D_def]

/-- Negation commutes with `herglotzWave2D`. -/
@[simp] lemma herglotzWave2D_neg (lam mu rho omega : ℝ) (gp gs : ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    herglotzWave2D lam mu rho omega (fun θ ↦ -gp θ) (fun θ ↦ -gs θ) x =
      -herglotzWave2D lam mu rho omega gp gs x := by
  rw [herglotzWave2D_def, herglotzWave2D_def]
  simp_rw [mul_neg, neg_smul, ← neg_add, intervalIntegral.integral_neg, smul_neg]

/-- Complex scalar multiplication commutes with `herglotzWave2D`. -/
@[simp] lemma herglotzWave2D_const_smul (lam mu rho omega : ℝ) (c : ℂ) (gp gs : ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    herglotzWave2D lam mu rho omega (fun θ ↦ c * gp θ) (fun θ ↦ c * gs θ) x =
      c • herglotzWave2D lam mu rho omega gp gs x := by
  rw [herglotzWave2D_def, herglotzWave2D_def]
  simp_rw [show ∀ θ,
      (((Real.sqrt (pWaveNumber lam mu rho omega / omega) : ℝ) : ℂ) * (c * gp θ)) •
          longitudinalPlaneWave lam mu rho omega (unitCircleDir θ) x +
      (((Real.sqrt (sWaveNumber mu rho omega / omega) : ℝ) : ℂ) * (c * gs θ)) •
          shearPlaneWave mu rho omega (unitCircleDir θ) x =
      c • ((((Real.sqrt (pWaveNumber lam mu rho omega / omega) : ℝ) : ℂ) * gp θ) •
            longitudinalPlaneWave lam mu rho omega (unitCircleDir θ) x +
          (((Real.sqrt (sWaveNumber mu rho omega / omega) : ℝ) : ℂ) * gs θ) •
            shearPlaneWave mu rho omega (unitCircleDir θ) x)
    from fun θ ↦ by rw [smul_add, smul_smul, smul_smul]; congr 1 <;> (congr 1; ring)]
  rw [intervalIntegral.integral_smul, smul_comm herglotzPrefactor c]

/-- Additivity of `herglotzWave2D` in `(gp, gs)`. -/
lemma herglotzWave2D_add (lam mu rho omega : ℝ) {gp₁ gs₁ gp₂ gs₂ : ℝ → ℂ}
    (hgp₁ : IntegrableOn gp₁ (Ioc 0 (2 * Real.pi)) volume)
    (hgs₁ : IntegrableOn gs₁ (Ioc 0 (2 * Real.pi)) volume)
    (hgp₂ : IntegrableOn gp₂ (Ioc 0 (2 * Real.pi)) volume)
    (hgs₂ : IntegrableOn gs₂ (Ioc 0 (2 * Real.pi)) volume) (x : EuclideanSpace ℝ (Fin 2)) :
    herglotzWave2D lam mu rho omega (fun θ ↦ gp₁ θ + gp₂ θ) (fun θ ↦ gs₁ θ + gs₂ θ) x =
      herglotzWave2D lam mu rho omega gp₁ gs₁ x + herglotzWave2D lam mu rho omega gp₂ gs₂ x := by
  ext i
  have hp : IntegrableOn (fun θ ↦ gp₁ θ + gp₂ θ) (Ioc 0 (2 * Real.pi)) volume := hgp₁.add hgp₂
  have hs : IntegrableOn (fun θ ↦ gs₁ θ + gs₂ θ) (Ioc 0 (2 * Real.pi)) volume := hgs₁.add hgs₂
  rw [PiLp.add_apply, herglotzWave2D_apply lam mu rho omega hp hs x i,
    herglotzWave2D_apply lam mu rho omega hgp₁ hgs₁ x i,
    herglotzWave2D_apply lam mu rho omega hgp₂ hgs₂ x i]
  simp_rw [mul_add]
  rw [scalarHerglotzWave_add _ (integrableOn_coord_mul hgp₁ i) (integrableOn_coord_mul hgp₂ i),
    scalarHerglotzWave_add _ (integrableOn_tan_coord_mul hgs₁ i)
      (integrableOn_tan_coord_mul hgs₂ i)]; ring

/-- Subtractivity of `herglotzWave2D` in `(gp, gs)`. -/
lemma herglotzWave2D_sub (lam mu rho omega : ℝ) {gp₁ gs₁ gp₂ gs₂ : ℝ → ℂ}
    (hgp₁ : IntegrableOn gp₁ (Ioc 0 (2 * Real.pi)) volume)
    (hgs₁ : IntegrableOn gs₁ (Ioc 0 (2 * Real.pi)) volume)
    (hgp₂ : IntegrableOn gp₂ (Ioc 0 (2 * Real.pi)) volume)
    (hgs₂ : IntegrableOn gs₂ (Ioc 0 (2 * Real.pi)) volume) (x : EuclideanSpace ℝ (Fin 2)) :
    herglotzWave2D lam mu rho omega (fun θ ↦ gp₁ θ - gp₂ θ) (fun θ ↦ gs₁ θ - gs₂ θ) x =
      herglotzWave2D lam mu rho omega gp₁ gs₁ x - herglotzWave2D lam mu rho omega gp₂ gs₂ x := by
  ext i
  have hp : IntegrableOn (fun θ ↦ gp₁ θ - gp₂ θ) (Ioc 0 (2 * Real.pi)) volume := hgp₁.sub hgp₂
  have hs : IntegrableOn (fun θ ↦ gs₁ θ - gs₂ θ) (Ioc 0 (2 * Real.pi)) volume := hgs₁.sub hgs₂
  rw [PiLp.sub_apply, herglotzWave2D_apply lam mu rho omega hp hs x i,
    herglotzWave2D_apply lam mu rho omega hgp₁ hgs₁ x i,
    herglotzWave2D_apply lam mu rho omega hgp₂ hgs₂ x i]
  simp_rw [mul_sub]
  rw [scalarHerglotzWave_sub _ (integrableOn_coord_mul hgp₁ i) (integrableOn_coord_mul hgp₂ i),
    scalarHerglotzWave_sub _ (integrableOn_tan_coord_mul hgs₁ i)
      (integrableOn_tan_coord_mul hgs₂ i)]; ring

/-- Pairs of densities agreeing a.e. on `(0, 2π]` generate the same elastic Herglotz wave. -/
lemma herglotzWave2D_congr_ae (lam mu rho omega : ℝ) {gp₁ gs₁ gp₂ gs₂ : ℝ → ℂ}
    (hp : gp₁ =ᵐ[volume.restrict (Ioc 0 (2 * Real.pi))] gp₂)
    (hs : gs₁ =ᵐ[volume.restrict (Ioc 0 (2 * Real.pi))] gs₂) (x : EuclideanSpace ℝ (Fin 2)) :
    herglotzWave2D lam mu rho omega gp₁ gs₁ x = herglotzWave2D lam mu rho omega gp₂ gs₂ x := by
  rw [herglotzWave2D_def, herglotzWave2D_def,
    intervalIntegral.integral_of_le two_pi_nonneg, intervalIntegral.integral_of_le two_pi_nonneg]
  congr 1; refine setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hp,
    (ae_restrict_iff' measurableSet_Ioc).mp hs] with θ hθp hθs hmem; rw [hθp hmem, hθs hmem]

/-- Every 2D elastic Herglotz wave with `L¹` densities `(gp, gs)` is entire real-analytic. -/
theorem analyticOnNhd_herglotzWave2D (lam mu rho omega : ℝ) {gp gs : ℝ → ℂ}
    (hgp : IntegrableOn gp (Ioc 0 (2 * Real.pi)) volume)
    (hgs : IntegrableOn gs (Ioc 0 (2 * Real.pi)) volume) :
    AnalyticOnNhd ℝ (herglotzWave2D lam mu rho omega gp gs) Set.univ := by
  have hcoord : ∀ i : Fin 2,
      AnalyticOnNhd ℝ (fun x ↦ herglotzWave2D lam mu rho omega gp gs x i) Set.univ := fun i ↦ by
    rw [funext fun x ↦ herglotzWave2D_apply lam mu rho omega hgp hgs x i]
    exact analyticOnNhd_const.mul
      ((analyticOnNhd_const.mul
          (analyticOnNhd_scalarHerglotzWave _ (integrableOn_coord_mul hgp i))).add
        (analyticOnNhd_const.mul
          (analyticOnNhd_scalarHerglotzWave _ (integrableOn_tan_coord_mul hgs i))))
  rw [show herglotzWave2D lam mu rho omega gp gs = fun x ↦ herglotzWave2D lam mu rho omega gp gs
    x 0 • planarVecMk 1 0 + herglotzWave2D lam mu rho omega gp gs x 1 • planarVecMk 0 1 by
    ext x i; fin_cases i <;> simp]
  exact ((hcoord 0).smul analyticOnNhd_const).add ((hcoord 1).smul analyticOnNhd_const)

/-- Every 2D elastic Herglotz wave with `L¹` densities `(gp, gs)` is `C^n` for any `n : ℕ∞ω`. -/
theorem contDiff_herglotzWave2D (lam mu rho omega : ℝ) {gp gs : ℝ → ℂ}
    (hgp : IntegrableOn gp (Ioc 0 (2 * Real.pi)) volume)
    (hgs : IntegrableOn gs (Ioc 0 (2 * Real.pi)) volume) (n : ℕ∞ω) :
    ContDiff ℝ n (herglotzWave2D lam mu rho omega gp gs) :=
  (analyticOnNhd_herglotzWave2D lam mu rho omega hgp hgs).contDiff

/-- Every 2D elastic Herglotz wave with `L¹` densities `(gp, gs)` is everywhere differentiable. -/
theorem differentiable_herglotzWave2D (lam mu rho omega : ℝ) {gp gs : ℝ → ℂ}
    (hgp : IntegrableOn gp (Ioc 0 (2 * Real.pi)) volume)
    (hgs : IntegrableOn gs (Ioc 0 (2 * Real.pi)) volume) :
    Differentiable ℝ (herglotzWave2D lam mu rho omega gp gs) := fun x ↦
  (analyticOnNhd_herglotzWave2D lam mu rho omega hgp hgs x (mem_univ x)).differentiableAt

private lemma planarPartial_herglotzWave2D_coord (lam mu rho omega : ℝ) {gp gs : ℝ → ℂ}
    (hgp : IntegrableOn gp (Ioc 0 (2 * Real.pi)) volume)
    (hgs : IntegrableOn gs (Ioc 0 (2 * Real.pi)) volume)
    (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    planarPartial j (fun y ↦ herglotzWave2D lam mu rho omega gp gs y i) x = herglotzPrefactor *
      ((Real.sqrt (pWaveNumber lam mu rho omega / omega) : ℂ) *
        (Complex.I * (pWaveNumber lam mu rho omega : ℂ)) *
        scalarHerglotzWave (pWaveNumber lam mu rho omega)
          (fun θ ↦ (unitCircleDir θ j : ℂ) * ((unitCircleDir θ i : ℂ) * gp θ)) x +
       (Real.sqrt (sWaveNumber mu rho omega / omega) : ℂ) *
        (Complex.I * (sWaveNumber mu rho omega : ℂ)) *
        scalarHerglotzWave (sWaveNumber mu rho omega)
          (fun θ ↦ (unitCircleDir θ j : ℂ) * ((unitCircleTan θ i : ℂ) * gs θ)) x) := by
  rw [funext fun y ↦ herglotzWave2D_apply lam mu rho omega hgp hgs y i, planarPartial_const_mul,
    planarPartial_add j
      ((differentiable_scalarHerglotzWave _ (integrableOn_coord_mul hgp i) x).const_mul _)
      ((differentiable_scalarHerglotzWave _ (integrableOn_tan_coord_mul hgs i) x).const_mul _),
    planarPartial_const_mul, planarPartial_const_mul,
    planarPartial_scalarHerglotzWave _ (integrableOn_coord_mul hgp i) j x,
    planarPartial_scalarHerglotzWave _ (integrableOn_tan_coord_mul hgs i) j x]; ring

/-- Exact divergence of a 2D elastic Herglotz wave: the shear part is killed and only `gp`
survives (`div u_g = e^{-iπ/4} i k_p √(k_p/ω) scalarHerglotzWave k_p gp`). -/
theorem planarDiv_herglotzWave2D (lam mu rho omega : ℝ) {gp gs : ℝ → ℂ}
    (hgp : IntegrableOn gp (Ioc 0 (2 * Real.pi)) volume)
    (hgs : IntegrableOn gs (Ioc 0 (2 * Real.pi)) volume) (x : EuclideanSpace ℝ (Fin 2)) :
    planarDiv (herglotzWave2D lam mu rho omega gp gs) x =
      herglotzPrefactor * Complex.I * (pWaveNumber lam mu rho omega : ℂ) *
        (Real.sqrt (pWaveNumber lam mu rho omega / omega) : ℂ) *
        scalarHerglotzWave (pWaveNumber lam mu rho omega) gp x := by
  rw [planarDiv_def, planarPartial_herglotzWave2D_coord lam mu rho omega hgp hgs x 0 0,
    planarPartial_herglotzWave2D_coord lam mu rho omega hgp hgs x 1 1]
  have hs_sum :
      scalarHerglotzWave (sWaveNumber mu rho omega)
          (fun θ ↦ (unitCircleDir θ 0 : ℂ) * ((unitCircleTan θ 0 : ℂ) * gs θ)) x +
      scalarHerglotzWave (sWaveNumber mu rho omega)
          (fun θ ↦ (unitCircleDir θ 1 : ℂ) * ((unitCircleTan θ 1 : ℂ) * gs θ)) x = 0 := by
    rw [← scalarHerglotzWave_add _ (integrableOn_coord_mul (integrableOn_tan_coord_mul hgs 0) 0)
      (integrableOn_coord_mul (integrableOn_tan_coord_mul hgs 1) 1),
      show (fun θ ↦ (unitCircleDir θ 0 : ℂ) * ((unitCircleTan θ 0 : ℂ) * gs θ) +
        (unitCircleDir θ 1 : ℂ) * ((unitCircleTan θ 1 : ℂ) * gs θ)) = 0 by
      ext θ; simp only [unitCircleDir_zero_apply, unitCircleDir_one_apply,
        unitCircleTan_zero_apply, unitCircleTan_one_apply, Complex.ofReal_neg, Pi.zero_apply]; ring,
      scalarHerglotzWave_zero_density]
  linear_combination
    herglotzPrefactor * (Real.sqrt (pWaveNumber lam mu rho omega / omega) : ℂ) *
      (Complex.I * (pWaveNumber lam mu rho omega : ℂ)) *
        scalarHerglotzWave_dir_sq_sum (pWaveNumber lam mu rho omega) hgp x +
    herglotzPrefactor * (Real.sqrt (sWaveNumber mu rho omega / omega) : ℂ) *
      (Complex.I * (sWaveNumber mu rho omega : ℂ)) * hs_sum

/-- Exact scalar curl of a 2D elastic Herglotz wave: the longitudinal part is killed and only `gs`
survives (`curl_2 u_g = e^{-iπ/4} i k_s √(k_s/ω) scalarHerglotzWave k_s gs`). -/
theorem planarCurl_herglotzWave2D (lam mu rho omega : ℝ) {gp gs : ℝ → ℂ}
    (hgp : IntegrableOn gp (Ioc 0 (2 * Real.pi)) volume)
    (hgs : IntegrableOn gs (Ioc 0 (2 * Real.pi)) volume) (x : EuclideanSpace ℝ (Fin 2)) :
    planarCurl (herglotzWave2D lam mu rho omega gp gs) x =
      herglotzPrefactor * Complex.I * (sWaveNumber mu rho omega : ℂ) *
        (Real.sqrt (sWaveNumber mu rho omega / omega) : ℂ) *
        scalarHerglotzWave (sWaveNumber mu rho omega) gs x := by
  rw [planarCurl_def, planarPartial_herglotzWave2D_coord lam mu rho omega hgp hgs x 1 0,
    planarPartial_herglotzWave2D_coord lam mu rho omega hgp hgs x 0 1]
  have hp_sub :
      scalarHerglotzWave (pWaveNumber lam mu rho omega)
          (fun θ ↦ (unitCircleDir θ 0 : ℂ) * ((unitCircleDir θ 1 : ℂ) * gp θ)) x -
      scalarHerglotzWave (pWaveNumber lam mu rho omega)
          (fun θ ↦ (unitCircleDir θ 1 : ℂ) * ((unitCircleDir θ 0 : ℂ) * gp θ)) x = 0 := by
    rw [← scalarHerglotzWave_sub _ (integrableOn_coord_mul (integrableOn_coord_mul hgp 1) 0)
      (integrableOn_coord_mul (integrableOn_coord_mul hgp 0) 1),
      show (fun θ ↦ (unitCircleDir θ 0 : ℂ) * ((unitCircleDir θ 1 : ℂ) * gp θ) -
        (unitCircleDir θ 1 : ℂ) * ((unitCircleDir θ 0 : ℂ) * gp θ)) = 0 by
      ext θ; simp only [Pi.zero_apply]; ring, scalarHerglotzWave_zero_density]
  have hs_sub :
      scalarHerglotzWave (sWaveNumber mu rho omega)
          (fun θ ↦ (unitCircleDir θ 0 : ℂ) * ((unitCircleTan θ 1 : ℂ) * gs θ)) x -
      scalarHerglotzWave (sWaveNumber mu rho omega)
          (fun θ ↦ (unitCircleDir θ 1 : ℂ) * ((unitCircleTan θ 0 : ℂ) * gs θ)) x =
      scalarHerglotzWave (sWaveNumber mu rho omega) gs x := by
    rw [← scalarHerglotzWave_sub _ (integrableOn_coord_mul (integrableOn_tan_coord_mul hgs 1) 0)
      (integrableOn_coord_mul (integrableOn_tan_coord_mul hgs 0) 1)]
    congr 1; ext θ
    simp only [unitCircleDir_zero_apply, unitCircleDir_one_apply, unitCircleTan_zero_apply,
      unitCircleTan_one_apply, Complex.ofReal_neg]
    linear_combination gs θ * cos_sq_add_sin_sq_complex θ
  linear_combination
    herglotzPrefactor * (Real.sqrt (pWaveNumber lam mu rho omega / omega) : ℂ) *
      (Complex.I * (pWaveNumber lam mu rho omega : ℂ)) * hp_sub +
    herglotzPrefactor * (Real.sqrt (sWaveNumber mu rho omega / omega) : ℂ) *
      (Complex.I * (sWaveNumber mu rho omega : ℂ)) * hs_sub

/-- Every 2D elastic Herglotz wave with `L¹` densities `(gp, gs)` is an entire solution of the
Kupradze–Navier equation `K_{λ,μ,ρ,ω} u_g = 0` for `IsPlanarStronglyElliptic lam mu`, `0 ≤ rho`. -/
theorem kupradzeNavierOp_herglotzWave2D {lam mu rho : ℝ} (omega : ℝ)
    (hell : IsPlanarStronglyElliptic lam mu) (hrho : 0 ≤ rho) {gp gs : ℝ → ℂ}
    (hgp : IntegrableOn gp (Ioc 0 (2 * Real.pi)) volume)
    (hgs : IntegrableOn gs (Ioc 0 (2 * Real.pi)) volume) (x : EuclideanSpace ℝ (Fin 2)) :
    kupradzeNavierOp lam mu rho omega (herglotzWave2D lam mu rho omega gp gs) x = 0 := by
  let kp := pWaveNumber lam mu rho omega; let ks := sWaveNumber mu rho omega
  let ap : ℂ := (Real.sqrt (kp / omega) : ℂ); let as_ : ℂ := (Real.sqrt (ks / omega) : ℂ)
  have hkp_disp : (kp : ℂ) ^ 2 * ((lam + 2 * mu : ℝ) : ℂ) = ((rho * omega ^ 2 : ℝ) : ℂ) := by
    simpa [kp, mul_comm] using congr_arg Complex.ofReal (mul_pWaveNumber_sq hrho hell.2 omega)
  have hks_disp : (ks : ℂ) ^ 2 * (mu : ℂ) = ((rho * omega ^ 2 : ℝ) : ℂ) := by
    simpa [ks, mul_comm] using congr_arg Complex.ofReal (mul_sWaveNumber_sq hrho hell.1 omega)
  ext i; rw [kupradzeNavierOp_apply, lameNavierOp_apply, PiLp.zero_apply]
  let vp := scalarHerglotzWave kp (fun θ ↦ (unitCircleDir θ i : ℂ) * gp θ)
  let vs := scalarHerglotzWave ks (fun θ ↦ (unitCircleTan θ i : ℂ) * gs θ)
  have hcoord_fn : (fun y ↦ herglotzWave2D lam mu rho omega gp gs y i) =
      fun y ↦ herglotzPrefactor * (ap * vp y + as_ * vs y) :=
    funext fun y ↦ herglotzWave2D_apply lam mu rho omega hgp hgs y i
  have hlap_i : planarScalarLaplacian (fun y ↦ herglotzWave2D lam mu rho omega gp gs y i) x =
      herglotzPrefactor * (ap * (-(kp : ℂ) ^ 2 * vp x) + as_ * (-(ks : ℂ) ^ 2 * vs x)) := by
    have hpd : ∀ j : Fin 2, planarPartial j (fun y ↦ herglotzWave2D lam mu rho omega gp gs y i) =
        fun y ↦ herglotzPrefactor * (ap * planarPartial j vp y + as_ * planarPartial j vs y) :=
      fun j ↦ funext fun y ↦ by
        rw [hcoord_fn, planarPartial_const_mul,
          planarPartial_add j ((differentiable_scalarHerglotzWave _
            (integrableOn_coord_mul hgp i) y).const_mul _)
            ((differentiable_scalarHerglotzWave _
              (integrableOn_tan_coord_mul hgs i) y).const_mul _),
          planarPartial_const_mul, planarPartial_const_mul]
    have hdp : ∀ j : Fin 2, DifferentiableAt ℝ (planarPartial j vp) x := fun j ↦
      ((contDiff_scalarHerglotzWave _ (integrableOn_coord_mul hgp i)
        2).contDiffAt).differentiableAt_planarPartial j
    have hds : ∀ j : Fin 2, DifferentiableAt ℝ (planarPartial j vs) x := fun j ↦
      ((contDiff_scalarHerglotzWave _ (integrableOn_tan_coord_mul hgs i)
        2).contDiffAt).differentiableAt_planarPartial j
    rw [planarScalarLaplacian_def, hpd 0, hpd 1, planarPartial_const_mul, planarPartial_const_mul,
      planarPartial_add 0 ((hdp 0).const_mul _) ((hds 0).const_mul _),
      planarPartial_add 1 ((hdp 1).const_mul _) ((hds 1).const_mul _),
      planarPartial_const_mul, planarPartial_const_mul,
      planarPartial_const_mul, planarPartial_const_mul]
    have hlp := planarScalarLaplacian_scalarHerglotzWave kp (integrableOn_coord_mul hgp i) x
    have hls := planarScalarLaplacian_scalarHerglotzWave ks (integrableOn_tan_coord_mul hgs i) x
    rw [planarScalarLaplacian_def] at hlp hls
    linear_combination herglotzPrefactor * ap * hlp + herglotzPrefactor * as_ * hls
  have hgrad_div_i : planarPartial i (planarDiv (herglotzWave2D lam mu rho omega gp gs)) x =
      herglotzPrefactor * ap * (-(kp : ℂ) ^ 2 * vp x) := by
    rw [funext (planarDiv_herglotzWave2D lam mu rho omega hgp hgs), planarPartial_const_mul,
      planarPartial_scalarHerglotzWave kp hgp i x]
    dsimp only [kp, ap, vp]
    linear_combination herglotzPrefactor *
      (Real.sqrt (pWaveNumber lam mu rho omega / omega) : ℂ) *
      (pWaveNumber lam mu rho omega : ℂ) ^ 2 *
      scalarHerglotzWave (pWaveNumber lam mu rho omega)
        (fun θ ↦ (unitCircleDir θ i : ℂ) * gp θ) x *
      (by rw [Complex.I_sq] : Complex.I ^ 2 = -1)
  rw [hlap_i, hgrad_div_i, herglotzWave2D_apply lam mu rho omega hgp hgs x i]
  push_cast at hkp_disp hks_disp ⊢
  linear_combination -herglotzPrefactor * ap * vp x * hkp_disp -
    herglotzPrefactor * as_ * vs x * hks_disp

/-- Unique continuation for 2D elastic Herglotz waves: vanishing on any nonempty open ball implies
vanishing identically on `ℝ²`. -/
theorem herglotzWave2D_eq_zero_of_eqOn_ball (lam mu rho omega : ℝ) {gp gs : ℝ → ℂ}
    (hgp : IntegrableOn gp (Ioc 0 (2 * Real.pi)) volume)
    (hgs : IntegrableOn gs (Ioc 0 (2 * Real.pi)) volume) {x₀ : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hr : 0 < r) (hball : ∀ x ∈ Metric.ball x₀ r, herglotzWave2D lam mu rho omega gp gs x = 0)
    (x : EuclideanSpace ℝ (Fin 2)) : herglotzWave2D lam mu rho omega gp gs x = 0 :=
  (analyticOnNhd_herglotzWave2D lam mu rho omega hgp
    hgs).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ x₀)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ hr) fun y hy ↦ hball y hy) (mem_univ x)

private lemma herglotz_coeff_ne_zero {k omega : ℝ} (hk : 0 < k) (homega : 0 < omega) :
    herglotzPrefactor * Complex.I * (k : ℂ) * (Real.sqrt (k / omega) : ℂ) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero herglotzPrefactor_ne_zero Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hk.ne'))
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos hk homega)).ne')

private lemma planarDiv_zero_eq (x : EuclideanSpace ℝ (Fin 2)) :
    planarDiv (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) x = 0 := by
  simp [planarDiv_def]

/-- standard Lean axioms `L¹` injectivity of 2D elastic Herglotz waves from any nonempty open
ball:
if `u_g = 0` on `Metric.ball x₀ r` (`0 < r`), then both `gp =ᵐ 0` and `gs =ᵐ 0` on `(0, 2π]`. -/
theorem ae_eq_zero_of_herglotzWave2D_eqOn_zero_ball {lam mu rho omega : ℝ}
    (hell : IsPlanarStronglyElliptic lam mu) (hrho : 0 < rho) (homega : 0 < omega)
    {gp gs : ℝ → ℂ} (hgp : IntegrableOn gp (Ioc 0 (2 * Real.pi)) volume)
    (hgs : IntegrableOn gs (Ioc 0 (2 * Real.pi)) volume) {x₀ : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hr : 0 < r) (hball : ∀ x ∈ Metric.ball x₀ r, herglotzWave2D lam mu rho omega gp gs x = 0) :
    gp =ᵐ[volume.restrict (Ioc 0 (2 * Real.pi))] 0 ∧
      gs =ᵐ[volume.restrict (Ioc 0 (2 * Real.pi))] 0 := by
  have hzero : herglotzWave2D lam mu rho omega gp gs = 0 :=
    funext (herglotzWave2D_eq_zero_of_eqOn_ball lam mu rho omega hgp hgs hr hball)
  have hkp : 0 < pWaveNumber lam mu rho omega := pWaveNumber_pos hrho homega hell.2
  have hks : 0 < sWaveNumber mu rho omega := sWaveNumber_pos hrho homega hell.1
  refine ⟨ae_eq_zero_of_scalarHerglotzWave_eq_zero hkp.ne' hgp fun x ↦ ?_,
    ae_eq_zero_of_scalarHerglotzWave_eq_zero hks.ne' hgs fun x ↦ ?_⟩
  · have hdiv := planarDiv_herglotzWave2D lam mu rho omega hgp hgs x
    rw [hzero, planarDiv_zero_eq] at hdiv
    exact (mul_eq_zero.mp hdiv.symm).resolve_left (herglotz_coeff_ne_zero hkp homega)
  · have hcurl := planarCurl_herglotzWave2D lam mu rho omega hgp hgs x
    rw [hzero, planarCurl_zero] at hcurl
    exact (mul_eq_zero.mp hcurl.symm).resolve_left (herglotz_coeff_ne_zero hks homega)

/-- Sharp `iff` characterization of vanishing on a nonempty open ball for a 2D elastic Herglotz
wave with `L¹` densities `(gp, gs)`. -/
theorem herglotzWave2D_eqOn_zero_ball_iff {lam mu rho omega : ℝ}
    (hell : IsPlanarStronglyElliptic lam mu) (hrho : 0 < rho) (homega : 0 < omega)
    {gp gs : ℝ → ℂ} (hgp : IntegrableOn gp (Ioc 0 (2 * Real.pi)) volume)
    (hgs : IntegrableOn gs (Ioc 0 (2 * Real.pi)) volume)
    {x₀ : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r) :
    (∀ x ∈ Metric.ball x₀ r, herglotzWave2D lam mu rho omega gp gs x = 0) ↔
      gp =ᵐ[volume.restrict (Ioc 0 (2 * Real.pi))] 0 ∧
        gs =ᵐ[volume.restrict (Ioc 0 (2 * Real.pi))] 0 :=
  ⟨ae_eq_zero_of_herglotzWave2D_eqOn_zero_ball hell hrho homega hgp hgs hr,
   fun ⟨hp, hs⟩ x _ ↦ by rw [herglotzWave2D_congr_ae lam mu rho omega hp hs x, herglotzWave2D_zero]⟩

end ElasticHerglotz

/-! ### `L²` Herglotz Wave Operator and Injectivity -/

section HerglotzLpOperator

private lemma integrableOn_of_lp (f : Lp ℂ 2 (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))) :
    IntegrableOn f (Ioc 0 (2 * Real.pi)) volume := by
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_Ioc_two_pi_lt_top⟩
  exact (Lp.memLp f).integrable one_le_two

/-- Bundled `ℂ`-linear 2D elastic Herglotz wave operator mapping `[L²(0, 2π)]²` into entire
displacement fields `ℝ² → ℂ²`. -/
noncomputable def herglotzWave2DLp (lam mu rho omega : ℝ) :
    (Lp ℂ 2 (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) ×
      Lp ℂ 2 (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))) →ₗ[ℂ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) where
  toFun g := herglotzWave2D lam mu rho omega g.1 g.2
  map_add' g₁ g₂ := by
    ext x i
    exact congrArg (fun u : EuclideanSpace ℂ (Fin 2) ↦ u i) <|
      (herglotzWave2D_congr_ae lam mu rho omega (Lp.coeFn_add g₁.1 g₂.1)
        (Lp.coeFn_add g₁.2 g₂.2) x).trans
        (herglotzWave2D_add lam mu rho omega (integrableOn_of_lp g₁.1) (integrableOn_of_lp g₁.2)
          (integrableOn_of_lp g₂.1) (integrableOn_of_lp g₂.2) x)
  map_smul' c g := by
    ext x i
    exact congrArg (fun u : EuclideanSpace ℂ (Fin 2) ↦ u i) <|
      (herglotzWave2D_congr_ae lam mu rho omega (Lp.coeFn_smul c g.1)
        (Lp.coeFn_smul c g.2) x).trans
        (herglotzWave2D_const_smul lam mu rho omega c g.1 g.2 x)

/-- Evaluation lemma for `herglotzWave2DLp`. -/
@[simp, grind =] lemma herglotzWave2DLp_apply (lam mu rho omega : ℝ)
    (g : Lp ℂ 2 (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) ×
      Lp ℂ 2 (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))) (x : EuclideanSpace ℝ (Fin 2)) :
    herglotzWave2DLp lam mu rho omega g x = herglotzWave2D lam mu rho omega g.1 g.2 x := rfl

/-- Ball-injectivity of `herglotzWave2DLp`: if two `L²` density pairs agree on any nonempty open
ball `Metric.ball x₀ r` (`0 < r`), they are equal in `[L²(0, 2π)]²`. -/
theorem eq_of_herglotzWave2DLp_eqOn_ball {lam mu rho omega : ℝ}
    (hell : IsPlanarStronglyElliptic lam mu) (hrho : 0 < rho) (homega : 0 < omega)
    {g₁ g₂ : Lp ℂ 2 (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) ×
      Lp ℂ 2 (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r)
    (hball : ∀ x ∈ Metric.ball x₀ r,
      herglotzWave2DLp lam mu rho omega g₁ x = herglotzWave2DLp lam mu rho omega g₂ x) :
    g₁ = g₂ := by
  have hsub : ∀ x ∈ Metric.ball x₀ r, herglotzWave2DLp lam mu rho omega (g₁ - g₂) x = 0 :=
    fun x hx ↦ by rw [map_sub, Pi.sub_apply, sub_eq_zero]; exact hball x hx
  rcases ae_eq_zero_of_herglotzWave2D_eqOn_zero_ball hell hrho homega
      (integrableOn_of_lp (g₁ - g₂).1) (integrableOn_of_lp (g₁ - g₂).2) hr hsub with ⟨hp, hs⟩
  exact sub_eq_zero.mp (Prod.ext (Lp.ext_iff.mpr (hp.trans (Lp.coeFn_zero _ _ _).symm))
    (Lp.ext_iff.mpr (hs.trans (Lp.coeFn_zero _ _ _).symm)))

/-- Global injectivity of `herglotzWave2DLp` under strong ellipticity, `0 < rho`, `0 < omega`. -/
theorem injective_herglotzWave2DLp {lam mu rho omega : ℝ}
    (hell : IsPlanarStronglyElliptic lam mu) (hrho : 0 < rho) (homega : 0 < omega) :
    Function.Injective (herglotzWave2DLp lam mu rho omega) := fun _ _ h ↦
  eq_of_herglotzWave2DLp_eqOn_ball hell hrho homega (x₀ := 0) (r := 1) one_pos fun x _ ↦
    congrFun h x

end HerglotzLpOperator

/-! ### Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness: `(gp, gs) = (1, 0)` produces a nonzero entire Kupradze–Navier solution. -/
theorem exists_herglotzWave2D_nonzero_solution :
    IsPlanarStronglyElliptic 1 1 ∧
      (∀ x, kupradzeNavierOp 1 1 1 1
        (herglotzWave2D 1 1 1 1 (fun _ ↦ 1) (fun _ ↦ 0)) x = 0) ∧
      herglotzWave2D 1 1 1 1 (fun _ ↦ 1) (fun _ ↦ 0) ≠ 0 := by
  have hell : IsPlanarStronglyElliptic 1 1 := ⟨by norm_num, by norm_num⟩
  have hgp : IntegrableOn (fun _ : ℝ ↦ (1 : ℂ)) (Ioc 0 (2 * Real.pi)) volume :=
    integrableOn_const volume_Ioc_two_pi_lt_top.ne
  refine ⟨hell, kupradzeNavierOp_herglotzWave2D 1 hell zero_le_one hgp integrableOn_zero, ?_⟩
  intro hzero
  have hdiv := planarDiv_herglotzWave2D 1 1 1 1 hgp integrableOn_zero 0
  rw [hzero, planarDiv_zero_eq, show scalarHerglotzWave (pWaveNumber 1 1 1 1) (fun _ ↦ 1) 0 =
    (2 * Real.pi : ℂ) by simp [scalarHerglotzWave_def, Complex.real_smul]] at hdiv
  exact mul_ne_zero (herglotz_coeff_ne_zero (pWaveNumber_pos one_pos one_pos hell.2) one_pos)
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hdiv.symm

/-- Non-vacuity witness for the shear branch: `(gp, gs) = (0, 1)` produces a nonzero entire
Kupradze–Navier solution detected by `planarCurl` at the origin. -/
theorem exists_herglotzWave2D_shear_nonzero_solution :
    (∀ x, kupradzeNavierOp 1 1 1 1
      (herglotzWave2D 1 1 1 1 (fun _ ↦ 0) (fun _ ↦ 1)) x = 0) ∧
      herglotzWave2D 1 1 1 1 (fun _ ↦ 0) (fun _ ↦ 1) ≠ 0 := by
  have hell : IsPlanarStronglyElliptic 1 1 := ⟨by norm_num, by norm_num⟩
  have hgs : IntegrableOn (fun _ : ℝ ↦ (1 : ℂ)) (Ioc 0 (2 * Real.pi)) volume :=
    integrableOn_const volume_Ioc_two_pi_lt_top.ne
  refine ⟨kupradzeNavierOp_herglotzWave2D 1 hell zero_le_one integrableOn_zero hgs, ?_⟩
  intro hzero
  have hcurl := planarCurl_herglotzWave2D 1 1 1 1 integrableOn_zero hgs 0
  rw [hzero, planarCurl_zero, show scalarHerglotzWave (sWaveNumber 1 1 1) (fun _ ↦ 1) 0 =
    (2 * Real.pi : ℂ) by simp [scalarHerglotzWave_def, Complex.real_smul]] at hcurl
  exact mul_ne_zero (herglotz_coeff_ne_zero (sWaveNumber_pos one_pos one_pos hell.1) one_pos)
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hcurl.symm

/-- Sharpness witness for `k ≠ 0` in scalar Herglotz injectivity: at `k = 0`, `g(θ) = cos θ`
yields `scalarHerglotzWave 0 g ≡ 0` everywhere, yet `g ≠ᵐ 0` on `(0, 2π]`. -/
theorem scalarHerglotzWave_zero_waveNumber_not_injective :
    IntegrableOn (fun θ : ℝ ↦ (Real.cos θ : ℂ)) (Ioc 0 (2 * Real.pi)) volume ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        scalarHerglotzWave 0 (fun θ : ℝ ↦ (Real.cos θ : ℂ)) x = 0) ∧
      ¬ ((fun θ : ℝ ↦ (Real.cos θ : ℂ)) =ᵐ[volume.restrict (Ioc 0 (2 * Real.pi))] 0) := by
  have hint : IntegrableOn (fun θ : ℝ ↦ (Real.cos θ : ℂ)) (Ioc 0 (2 * Real.pi)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_nonneg).mp
      ((Complex.continuous_ofReal.comp Real.continuous_cos).intervalIntegrable (μ := volume)
        0 (2 * Real.pi))
  refine ⟨hint, fun _ ↦ ?_, fun hae ↦ ?_⟩
  · rw [scalarHerglotzWave_zero_waveNumber]
    change ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.ofRealCLM (Real.cos θ) = 0
    rw [Complex.ofRealCLM.intervalIntegral_comp_comm
      (Real.continuous_cos.intervalIntegrable (μ := volume) 0 (2 * Real.pi))]; simp [integral_cos]
  · have hz : (fun θ : ℝ ↦ (Real.cos θ : ℂ) * (Real.cos θ : ℂ)) =ᵐ[
        volume.restrict (Ioc 0 (2 * Real.pi))] 0 := by
      filter_upwards [hae] with θ hθ; simp [hθ]
    have h0 : ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ : ℂ) * (Real.cos θ : ℂ) = 0 := by
      rw [intervalIntegral.integral_of_le two_pi_nonneg,
        setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp hz)]; simp
    have hre : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2 = Real.pi := by
      have := integral_cos_sq (a := (0 : ℝ)) (b := 2 * Real.pi)
      simp only [Real.sin_two_pi, mul_zero, Real.sin_zero, sub_zero, zero_add] at this; linarith
    have hc : ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ : ℂ) * (Real.cos θ : ℂ) =
        ((∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2 : ℝ) : ℂ) := by
      simpa [sq, Complex.ofReal_pow] using Complex.ofRealCLM.intervalIntegral_comp_comm
        ((Real.continuous_cos.pow 2).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
    rw [hc, hre, Complex.ofReal_eq_zero] at h0; exact Real.pi_ne_zero h0

/-- Sharpness witness for `0 < omega` in elastic Herglotz injectivity: at `ω = 0`, `(1, 0)` yields
`herglotzWave2D 1 1 1 0 (fun _ ↦ 1) (fun _ ↦ 0) ≡ 0`, yet `1 ≠ᵐ 0` on `(0, 2π]`. -/
theorem herglotzWave2D_zero_freq_not_injective :
    (∀ x : EuclideanSpace ℝ (Fin 2),
      herglotzWave2D 1 1 1 0 (fun _ ↦ 1) (fun _ ↦ 0) x = 0) ∧
      ¬ ((fun _ : ℝ ↦ (1 : ℂ)) =ᵐ[volume.restrict (Ioc 0 (2 * Real.pi))] 0) := by
  refine ⟨fun _ ↦ by simp [herglotzWave2D_def, pWaveNumber_def, sWaveNumber_def], fun hae ↦ ?_⟩
  have hvol : ∫ _ in Ioc (0 : ℝ) (2 * Real.pi), (1 : ℂ) = (2 * Real.pi : ℂ) := by
    simp [Complex.real_smul, max_eq_left two_pi_nonneg]
  have hzero : ∫ _ in Ioc (0 : ℝ) (2 * Real.pi), (1 : ℂ) = 0 := by
    rw [setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp hae)]; simp
  exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (hvol.symm.trans hzero)

end Witnesses

end Elasticity
