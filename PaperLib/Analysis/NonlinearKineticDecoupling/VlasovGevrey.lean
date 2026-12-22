module

public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Fourier.AddCircleMulti

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Periodic Vlasov–Poisson Operators, Gevrey–Sobolev Spaces, and Linear Phase Mixing

This module formulates the periodic toroidal Vlasov–Poisson differential operators, the
free-streaming transport group and pulled-back gliding profile, the mixed space-velocity Fourier
transform and Hilbertian Gevrey–Sobolev phase-space norms on $\mathbb{T}^d \times \mathbb{R}^d$,
and the Bessel-potential Euclidean Sobolev spaces $H^s(\mathbb{R}^d)$. It proves unconditionally:

1. **Toroidal calculus and periodic Vlasov–Poisson operators**: canonical quotient projection
   $\mathbb{R}^d \to \mathbb{T}^d$, integer mode embedding $\mathbb{Z}^d \to \mathbb{R}^d$,
   spatial tangent Fréchet derivative, gradient, Laplacian, neutralized charge fluctuation,
   zero-mean periodic Poisson potential and repulsive electric field, and the linear
   free-transport and nonlinear Vlasov–Poisson operators and solution predicates.
2. **Free-streaming semigroup and gliding-frame differentiation**: the free-streaming map
   $(S_0(t) g)(x, v) = g(x - t v, v)$, the gliding profile $g(t, x, v) = f(t, x + t v, v)$, the
   exact chain-rule identity $\partial_t g(t, x, v) = (\partial_t + v \cdot \nabla_x) f(t, x + t v,
   v)$, and the characterization of classical free-transport solutions via $\partial_t g = 0$.
3. **Mixed phase-space Fourier transform and Gevrey–Sobolev norms**: the transform
   $\widetilde{g}(k, \eta)$ on $\mathbb{Z}^d \times \mathbb{R}^d$, the Hilbertian Gevrey–Sobolev
   norm $\lVert g \rVert_{\mathcal{F}^{\lambda, \mu; \nu}}$, the measure-preserving toroidal shear
   equivalence, the free-streaming Fourier shift identity
   $\widetilde{S_0(t) g}(k, \eta) = \widetilde{g}(k, \eta + t k)$, and the macroscopic density
   mode identity $\widehat{\rho_0}(t, k) = \widetilde{g}(k, t k)$.
4. **Euclidean Sobolev embedding and linear Landau damping**: the Bessel-potential Sobolev space
   $H^s(\mathbb{R}^d)$, compatibility with `TemperedDistribution.MemSobolev`, pointwise Fourier
   inversion for continuous $L^2$ functions with integrable Fourier transform, the quantitative
   embedding $H^s(\mathbb{R}^d) \hookrightarrow L^\infty(\mathbb{R}^d)$ for $s > d / 2$, and the
   stretched-exponential linear phase-mixing bound
   $\lvert \widehat{\rho_0}(t, k) \rvert \le C_{d, s} e^{-\lambda \lVert k \rVert^\nu
   (1 + \lvert t \rvert)^\nu} \lVert F_k \rVert_{H^s(\mathbb{R}^d)}$.
5. **Non-vacuity and sharpness witnesses**: nontrivial positive and negative witnesses for
   `IsFreeTransportSolution`, `IsVlasovPoissonSolution`, `MemEuclidSobolev` (via bandlimited
   unit-ball Fourier indicators), and `MemGevreySobolev` (via analytic phase-space Gaussians).

## Main declarations

- `MeasureTheory.toUnitAddTorus`, `MeasureTheory.intModeToEuclid`,
  `MeasureTheory.mFourier_neg_toUnitAddTorus`, `MeasureTheory.integral_mFourier_neg_eq_zero`,
  `MeasureTheory.torusFDeriv`, `MeasureTheory.unitTorusGrad`, `MeasureTheory.unitTorusLaplacian`
- `MeasureTheory.vlasovSpatialDensity`, `MeasureTheory.vlasovChargeFluctuation`,
  `MeasureTheory.torusSpatialMode`, `MeasureTheory.periodicPoissonSummand`,
  `MeasureTheory.periodicPoissonPotential`, `MeasureTheory.vlasovElectricPotential`,
  `MeasureTheory.vlasovElectricField`, `MeasureTheory.freeTransportOp`,
  `MeasureTheory.vlasovPoissonOp`, `MeasureTheory.IsFreeTransportSolution`,
  `MeasureTheory.IsVlasovPoissonSolution`
- `MeasureTheory.freeStreaming`, `MeasureTheory.glidingProfile`,
  `MeasureTheory.deriv_glidingProfile_eq`,
  `MeasureTheory.isFreeTransportSolution_iff_deriv_glidingProfile_eq_zero`
- `MeasureTheory.phaseFourierTransform`, `MeasureTheory.gevreySobolevENorm`,
  `MeasureTheory.gevreySobolevNorm`, `MeasureTheory.MemGevreySobolev`,
  `MeasureTheory.gevreyVelocityProfile`, `MeasureTheory.freeStreamingDensityMode`,
  `MeasureTheory.torusShearMeasurableEquiv`, `MeasureTheory.measurePreserving_torusShear`,
  `MeasureTheory.integrable_phaseFourierIntegrand`,
  `MeasureTheory.phaseFourierTransform_freeStreaming`,
  `MeasureTheory.freeStreamingDensityMode_eq_phaseFourierTransform`,
  `MeasureTheory.continuous_gevreyVelocityProfile`
- `MeasureTheory.euclidSobolevENorm`, `MeasureTheory.euclidSobolevNorm`,
  `MeasureTheory.MemEuclidSobolev`, `MeasureTheory.sobolevEmbeddingConst`,
  `MeasureTheory.sobolevEmbeddingConst_pos`,
  `MeasureTheory.eq_fourierInv_of_continuous_memLp_two`,
  `MeasureTheory.memSobolev_of_memEuclidSobolev`,
  `MeasureTheory.norm_le_sobolevEmbeddingConst_mul_euclidSobolevNorm`
- `MeasureTheory.norm_freeStreamingDensityMode_le`
- `MeasureTheory.exists_isFreeTransportSolution`,
  `MeasureTheory.exists_not_isFreeTransportSolution`,
  `MeasureTheory.exists_isVlasovPoissonSolution`,
  `MeasureTheory.exists_not_isVlasovPoissonSolution`,
  `MeasureTheory.fourierInvBallIndicator`, `MeasureTheory.memEuclidSobolev_fourierInvBallIndicator`,
  `MeasureTheory.exists_memEuclidSobolev`, `MeasureTheory.exists_not_memEuclidSobolev`,
  `MeasureTheory.phaseSpaceGaussian`, `MeasureTheory.memGevreySobolev_phaseSpaceGaussian`,
  `MeasureTheory.exists_memGevreySobolev`, `MeasureTheory.exists_not_memGevreySobolev`

## Source correspondence

- `MeasureTheory.toUnitAddTorus`,
  `MeasureTheory.intModeToEuclid`, `MeasureTheory.torusFDeriv`, `MeasureTheory.unitTorusGrad`,
  `MeasureTheory.unitTorusLaplacian`, `MeasureTheory.vlasovSpatialDensity`,
  `MeasureTheory.vlasovChargeFluctuation`, `MeasureTheory.torusSpatialMode`,
  `MeasureTheory.periodicPoissonSummand`, `MeasureTheory.periodicPoissonPotential`,
  `MeasureTheory.vlasovElectricPotential`, `MeasureTheory.vlasovElectricField`,
  `MeasureTheory.phaseFourierTransform`.
- `MeasureTheory.freeTransportOp`,
  `MeasureTheory.vlasovPoissonOp`, `MeasureTheory.IsFreeTransportSolution`,
  `MeasureTheory.IsVlasovPoissonSolution`.
- `MeasureTheory.gevreySobolevENorm`,
  `MeasureTheory.gevreySobolevNorm`, `MeasureTheory.MemGevreySobolev`.
- `MeasureTheory.freeStreaming`,
  `MeasureTheory.glidingProfile`, `MeasureTheory.deriv_glidingProfile_eq`,
  `MeasureTheory.isFreeTransportSolution_iff_deriv_glidingProfile_eq_zero`,
  `MeasureTheory.gevreyVelocityProfile`, `MeasureTheory.freeStreamingDensityMode`,
  `MeasureTheory.torusShearMeasurableEquiv`, `MeasureTheory.phaseFourierTransform_freeStreaming`,
  `MeasureTheory.freeStreamingDensityMode_eq_phaseFourierTransform`,
  `MeasureTheory.continuous_gevreyVelocityProfile`, `MeasureTheory.euclidSobolevENorm`,
  `MeasureTheory.euclidSobolevNorm`, `MeasureTheory.MemEuclidSobolev`,
  `MeasureTheory.sobolevEmbeddingConst`, `MeasureTheory.sobolevEmbeddingConst_pos`,
  `MeasureTheory.eq_fourierInv_of_continuous_memLp_two`,
  `MeasureTheory.memSobolev_of_memEuclidSobolev`,
  `MeasureTheory.norm_le_sobolevEmbeddingConst_mul_euclidSobolevNorm`.
- `MeasureTheory.norm_freeStreamingDensityMode_le`.
-/

@[expose] public section

open Complex Real TemperedDistribution FourierTransform
open scoped RealInnerProductSpace ENNReal ContDiff TemperedDistribution SchwartzMap

namespace MeasureTheory

/-! ### Section 1: Toroidal Coordinates and Spatial Differential Operators -/

section TorusCalculus

variable {d : ℕ}

/-- Canonical quotient projection $\mathbb{R}^d \to \mathbb{T}^d = (\mathbb{R} / \mathbb{Z})^d$
mapping each coordinate modulo $1$. -/
noncomputable def toUnitAddTorus (v : EuclideanSpace ℝ (Fin d)) : UnitAddTorus (Fin d) :=
  fun i ↦ (v i : UnitAddCircle)

@[simp, grind =]
lemma toUnitAddTorus_apply (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    toUnitAddTorus v i = (v i : UnitAddCircle) := rfl

@[simp, grind =]
lemma toUnitAddTorus_zero : toUnitAddTorus (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  ext i; simp [toUnitAddTorus]

@[simp, grind =]
lemma toUnitAddTorus_add (v w : EuclideanSpace ℝ (Fin d)) :
    toUnitAddTorus (v + w) = toUnitAddTorus v + toUnitAddTorus w := by
  ext i; simp [toUnitAddTorus]

@[simp, grind =]
lemma toUnitAddTorus_neg (v : EuclideanSpace ℝ (Fin d)) :
    toUnitAddTorus (-v) = -toUnitAddTorus v := by
  ext i; simp [toUnitAddTorus]

@[simp, grind =]
lemma toUnitAddTorus_sub (v w : EuclideanSpace ℝ (Fin d)) :
    toUnitAddTorus (v - w) = toUnitAddTorus v - toUnitAddTorus w := by
  ext i; simp [toUnitAddTorus]

/-- Continuity of the canonical quotient projection $\mathbb{R}^d \to \mathbb{T}^d$. -/
@[fun_prop]
lemma continuous_toUnitAddTorus :
    Continuous (toUnitAddTorus : EuclideanSpace ℝ (Fin d) → UnitAddTorus (Fin d)) :=
  continuous_pi fun i ↦ Continuous.comp (@QuotientAddGroup.continuous_mk ℝ _ _ _)
    (EuclideanSpace.proj i).continuous

/-- Embedding of an integer spatial wavevector $k \in \mathbb{Z}^d$ into the Euclidean frequency
space $\mathbb{R}^d$. -/
noncomputable def intModeToEuclid (k : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (k i : ℝ)

@[simp, grind =]
lemma intModeToEuclid_apply (k : Fin d → ℤ) (i : Fin d) :
    intModeToEuclid k i = (k i : ℝ) := rfl

@[simp, grind =]
lemma intModeToEuclid_zero : intModeToEuclid (0 : Fin d → ℤ) = 0 := by
  ext i; simp [intModeToEuclid]

@[simp, grind =]
lemma intModeToEuclid_eq_zero_iff {k : Fin d → ℤ} :
    intModeToEuclid k = 0 ↔ k = 0 := by
  constructor
  · intro hk
    ext i
    have hi : (k i : ℝ) = 0 := by
      simpa [intModeToEuclid] using congr_arg (fun v ↦ v i) hk
    exact Int.cast_eq_zero.mp hi
  · rintro rfl; exact intModeToEuclid_zero

/-- Explicit exponential evaluation of the negated toroidal Fourier character
$e^{-2\pi i k \cdot (w \bmod \mathbb{Z}^d)}$ on lifted Euclidean vectors $w \in \mathbb{R}^d$. -/
lemma mFourier_neg_toUnitAddTorus (k : Fin d → ℤ) (w : EuclideanSpace ℝ (Fin d)) :
    UnitAddTorus.mFourier (-k) (toUnitAddTorus w) =
      Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (intModeToEuclid k) w : ℝ) : ℂ)) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply, toUnitAddTorus,
    AddCircle.fourier_coe_apply, Int.cast_neg, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    intModeToEuclid, star_trivial, ← Complex.exp_sum]
  congr 1
  push_cast [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Vanishing of the integral over $\mathbb{T}^d$ of any nontrivial negated Fourier character
$e^{-2\pi i k \cdot x}$ with $k \in \mathbb{Z}^d \setminus \{0\}$. -/
lemma integral_mFourier_neg_eq_zero {k : Fin d → ℤ} (hk : k ≠ 0) :
    ∫ x : UnitAddTorus (Fin d), UnitAddTorus.mFourier (-k) x = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  have hki : ((k i : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hi
  let w : EuclideanSpace ℝ (Fin d) := ((2 * (k i : ℝ))⁻¹ : ℝ) • EuclideanSpace.single i 1
  have hshift := integral_add_right_eq_self (μ := volume)
    (fun x : UnitAddTorus (Fin d) ↦ UnitAddTorus.mFourier (-k) x) (toUnitAddTorus w)
  have hmul : ∀ x : UnitAddTorus (Fin d),
      UnitAddTorus.mFourier (-k) (x + toUnitAddTorus w) = -UnitAddTorus.mFourier (-k) x := by
    intro x
    have hmF : UnitAddTorus.mFourier (-k) (x + toUnitAddTorus w) =
        UnitAddTorus.mFourier (-k) x * UnitAddTorus.mFourier (-k) (toUnitAddTorus w) := by
      simp [UnitAddTorus.mFourier, AddCircle.toCircle_add, Finset.prod_mul_distrib]
    rw [hmF, mFourier_neg_toUnitAddTorus]
    have hinner : inner ℝ (intModeToEuclid k) w = (2 : ℝ)⁻¹ := by
      rw [real_inner_smul_right, EuclideanSpace.inner_single_right]
      simp only [intModeToEuclid_apply, one_mul, RCLike.conj_to_real]
      field_simp [hki]
    rw [hinner]
    have hexp : Complex.exp (-2 * ↑π * I * ((2 : ℝ)⁻¹ : ℝ)) = -1 := by
      have harg : -2 * (↑π : ℂ) * I * ((2 : ℝ)⁻¹ : ℝ) = -(↑π * I) := by push_cast; ring
      rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    rw [hexp, mul_neg_one]
  simp_rw [hmul, integral_neg] at hshift
  exact CharZero.eq_neg_self_iff.mp hshift.symm

/-- Spatial tangent Fréchet derivative of $u : \mathbb{T}^d \to F$ at $x \in \mathbb{T}^d$,
obtained by differentiating the local Euclidean lift $h \mapsto u(x + h \bmod \mathbb{Z}^d)$ at
$0 \in \mathbb{R}^d$. -/
noncomputable def torusFDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : UnitAddTorus (Fin d) → F) (x : UnitAddTorus (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] F :=
  fderiv ℝ (fun h : EuclideanSpace ℝ (Fin d) ↦ u (x + toUnitAddTorus h)) 0

lemma torusFDeriv_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : UnitAddTorus (Fin d) → F) (x : UnitAddTorus (Fin d)) :
    torusFDeriv u x =
      fderiv ℝ (fun h : EuclideanSpace ℝ (Fin d) ↦ u (x + toUnitAddTorus h)) 0 := rfl

/-- Spatial Euclidean gradient $\nabla_x u(x) \in \mathbb{R}^d$ of a scalar function
$u : \mathbb{T}^d \to \mathbb{R}$. -/
noncomputable def unitTorusGrad (u : UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ torusFDeriv u x (EuclideanSpace.single i 1)

@[simp, grind =]
lemma unitTorusGrad_apply (u : UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) (i : Fin d) :
    unitTorusGrad u x i = torusFDeriv u x (EuclideanSpace.single i 1) := rfl

/-- Spatial Laplacian $\Delta_x u(x) = \sum_{i=1}^d \partial_{x_i}^2 u(x)$ of a scalar function
$u : \mathbb{T}^d \to \mathbb{R}$. -/
noncomputable def unitTorusLaplacian (u : UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) : ℝ :=
  ∑ i : Fin d,
    torusFDeriv (fun y ↦ torusFDeriv u y (EuclideanSpace.single i 1)) x
      (EuclideanSpace.single i 1)

lemma unitTorusLaplacian_def (u : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) :
    unitTorusLaplacian u x =
      ∑ i : Fin d,
        torusFDeriv (fun y ↦ torusFDeriv u y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1) := rfl

end TorusCalculus

/-! ### Section 2: Periodic Vlasov–Poisson Operators and Solution Predicates -/

section VlasovPoissonOperators

variable {d : ℕ}

/-- Macroscopic spatial density $\rho_f(t, x) = \int_{\mathbb{R}^d} f(t, x, v) \, dv$ of a kinetic
phase-space distribution $f : \mathbb{R} \times \mathbb{T}^d \times \mathbb{R}^d \to \mathbb{R}$. -/
noncomputable def vlasovSpatialDensity
    (f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : UnitAddTorus (Fin d)) : ℝ :=
  ∫ v : EuclideanSpace ℝ (Fin d), f t x v

lemma vlasovSpatialDensity_def
    (f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : UnitAddTorus (Fin d)) :
    vlasovSpatialDensity f t x = ∫ v : EuclideanSpace ℝ (Fin d), f t x v := rfl

/-- Neutralized charge-density fluctuation
$\rho[f](t, x) = \int_{\mathbb{R}^d} f(t, x, v) \, dv - 1$ around a unit-mass background on
$\mathbb{T}^d$. -/
noncomputable def vlasovChargeFluctuation
    (f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : UnitAddTorus (Fin d)) : ℝ :=
  vlasovSpatialDensity f t x - 1

lemma vlasovChargeFluctuation_def
    (f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : UnitAddTorus (Fin d)) :
    vlasovChargeFluctuation f t x = vlasovSpatialDensity f t x - 1 := rfl

/-- Spatial Fourier coefficient
$\widehat{u}(k) = \int_{\mathbb{T}^d} u(x) e^{-2\pi i k \cdot x} \, dx$ of a real-valued function
$u : \mathbb{T}^d \to \mathbb{R}$ at mode $k \in \mathbb{Z}^d$. -/
noncomputable def torusSpatialMode (u : UnitAddTorus (Fin d) → ℝ) (k : Fin d → ℤ) : ℂ :=
  UnitAddTorus.mFourierCoeff (fun x ↦ (u x : ℂ)) k

lemma torusSpatialMode_def (u : UnitAddTorus (Fin d) → ℝ) (k : Fin d → ℤ) :
    torusSpatialMode u k = UnitAddTorus.mFourierCoeff (fun x ↦ (u x : ℂ)) k := rfl

/-- Single mode summand of the zero-mean periodic Poisson potential Fourier series at mode
$k \in \mathbb{Z}^d$ and point $x \in \mathbb{T}^d$. -/
noncomputable def periodicPoissonSummand (ρ : UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) (k : Fin d → ℤ) : ℂ :=
  (if k = 0 then (0 : ℂ)
    else ((4 * Real.pi ^ 2 * ‖intModeToEuclid k‖ ^ 2 : ℝ) : ℂ)⁻¹ * torusSpatialMode ρ k) *
    UnitAddTorus.mFourier k x

@[simp, grind =]
lemma periodicPoissonSummand_apply (ρ : UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) (k : Fin d → ℤ) :
    periodicPoissonSummand ρ x k =
      (if k = 0 then (0 : ℂ)
        else ((4 * Real.pi ^ 2 * ‖intModeToEuclid k‖ ^ 2 : ℝ) : ℂ)⁻¹ * torusSpatialMode ρ k) *
        UnitAddTorus.mFourier k x := rfl

/-- Zero-mean periodic Poisson potential $U[\rho] : \mathbb{T}^d \to \mathbb{R}$ solving
$-\Delta_x U = \rho$ on $\mathbb{T}^d$ via the Fourier multiplier $(4\pi^2 \lVert k \rVert^2)^{-1}$
for $k \in \mathbb{Z}^d \setminus \{0\}$ and zero zero-mode. -/
noncomputable def periodicPoissonPotential (ρ : UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) : ℝ :=
  (∑' k : Fin d → ℤ, periodicPoissonSummand ρ x k).re

lemma periodicPoissonPotential_def (ρ : UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) :
    periodicPoissonPotential ρ x = (∑' k : Fin d → ℤ, periodicPoissonSummand ρ x k).re := rfl

/-- Self-consistent electrostatic potential $U[f](t, x)$ generated by the charge fluctuation
$\rho[f](t, \cdot)$ on $\mathbb{T}^d$. -/
noncomputable def vlasovElectricPotential
    (f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : UnitAddTorus (Fin d)) : ℝ :=
  periodicPoissonPotential (vlasovChargeFluctuation f t) x

lemma vlasovElectricPotential_def
    (f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : UnitAddTorus (Fin d)) :
    vlasovElectricPotential f t x = periodicPoissonPotential (vlasovChargeFluctuation f t) x := rfl

/-- Self-consistent repulsive electrostatic force field $E[f](t, x) = -\nabla_x U[f](t, x)$ on
$\mathbb{T}^d$. -/
noncomputable def vlasovElectricField
    (f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : UnitAddTorus (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  -unitTorusGrad (vlasovElectricPotential f t) x

lemma vlasovElectricField_def
    (f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : UnitAddTorus (Fin d)) :
    vlasovElectricField f t x = -unitTorusGrad (vlasovElectricPotential f t) x := rfl

/-- Linear free-transport differential operator $(\partial_t + v \cdot \nabla_x) f(t, x, v)$ on
$\mathbb{R} \times \mathbb{T}^d \times \mathbb{R}^d$. -/
noncomputable def freeTransportOp
    (f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  deriv (fun s ↦ f s x v) t + torusFDeriv (fun y ↦ f t y v) x v

lemma freeTransportOp_def
    (f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    freeTransportOp f t x v = deriv (fun s ↦ f s x v) t + torusFDeriv (fun y ↦ f t y v) x v := rfl

/-- Nonlinear repulsive Vlasov–Poisson differential operator
$(\partial_t + v \cdot \nabla_x + E[f](t, x) \cdot \nabla_v) f(t, x, v)$ on
$\mathbb{R} \times \mathbb{T}^d \times \mathbb{R}^d$. -/
noncomputable def vlasovPoissonOp
    (f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  freeTransportOp f t x v + fderiv ℝ (fun w ↦ f t x w) v (vlasovElectricField f t x)

lemma vlasovPoissonOp_def
    (f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    vlasovPoissonOp f t x v =
      freeTransportOp f t x v + fderiv ℝ (fun w ↦ f t x w) v (vlasovElectricField f t x) := rfl

/-- Classical solution predicate for the linear free-transport equation
$(\partial_t + v \cdot \nabla_x) f = 0$ on $\mathbb{R} \times \mathbb{T}^d \times \mathbb{R}^d$. -/
def IsFreeTransportSolution
    (f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ x₀ v, Differentiable ℝ
    (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ f p.1 (x₀ + toUnitAddTorus p.2) v)) ∧
    ∀ t x v, freeTransportOp f t x v = 0

@[simp, grind =]
lemma isFreeTransportSolution_iff
    {f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsFreeTransportSolution f ↔
      (∀ x₀ v, Differentiable ℝ
        (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ f p.1 (x₀ + toUnitAddTorus p.2) v)) ∧
        ∀ t x v, freeTransportOp f t x v = 0 := Iff.rfl

/-- Joint space-time differentiability of a classical free-transport solution in periodic local
coordinates. -/
lemma IsFreeTransportSolution.differentiable
    {f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsFreeTransportSolution f) :
    ∀ x₀ v, Differentiable ℝ
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ f p.1 (x₀ + toUnitAddTorus p.2) v) := hf.1

/-- Pointwise vanishing of the free-transport operator for a classical free-transport solution. -/
lemma IsFreeTransportSolution.freeTransportOp_eq_zero
    {f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsFreeTransportSolution f) : ∀ t x v, freeTransportOp f t x v = 0 := hf.2

/-- Classical unit-mass non-negative solution predicate for the periodic repulsive Vlasov–Poisson
system $\partial_t f + v \cdot \nabla_x f + E[f] \cdot \nabla_v f = 0$ coupled to
$-\Delta_x U[f] = \rho[f]$ with zero spatial mean on $\mathbb{T}^d \times \mathbb{R}^d$. -/
def IsVlasovPoissonSolution
    (f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ t x v, 0 ≤ f t x v) ∧
    (∀ t, Integrable (Function.uncurry (f t)) (volume.prod volume)) ∧
    (∀ t x, Integrable (f t x) volume) ∧
    (∀ t, ∫ x : UnitAddTorus (Fin d), vlasovSpatialDensity f t x = 1) ∧
    (∀ x₀, Differentiable ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f p.1 (x₀ + toUnitAddTorus p.2.1) p.2.2)) ∧
    (∀ t x, Summable (periodicPoissonSummand (vlasovChargeFluctuation f t) x)) ∧
    (∀ t x₀, ContDiff ℝ 2 (fun h : EuclideanSpace ℝ (Fin d) ↦
      vlasovElectricPotential f t (x₀ + toUnitAddTorus h))) ∧
    (∀ t x, -unitTorusLaplacian (vlasovElectricPotential f t) x = vlasovChargeFluctuation f t x) ∧
    (∀ t, ∫ x : UnitAddTorus (Fin d), vlasovElectricPotential f t x = 0) ∧
    ∀ t x v, vlasovPoissonOp f t x v = 0

section Projections

variable {f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

@[simp, grind =]
lemma isVlasovPoissonSolution_iff :
    IsVlasovPoissonSolution f ↔
      (∀ t x v, 0 ≤ f t x v) ∧
        (∀ t, Integrable (Function.uncurry (f t)) (volume.prod volume)) ∧
        (∀ t x, Integrable (f t x) volume) ∧
        (∀ t, ∫ x : UnitAddTorus (Fin d), vlasovSpatialDensity f t x = 1) ∧
        (∀ x₀, Differentiable ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          f p.1 (x₀ + toUnitAddTorus p.2.1) p.2.2)) ∧
        (∀ t x, Summable (periodicPoissonSummand (vlasovChargeFluctuation f t) x)) ∧
        (∀ t x₀, ContDiff ℝ 2 (fun h : EuclideanSpace ℝ (Fin d) ↦
          vlasovElectricPotential f t (x₀ + toUnitAddTorus h))) ∧
        (∀ t x, -unitTorusLaplacian (vlasovElectricPotential f t) x =
          vlasovChargeFluctuation f t x) ∧
        (∀ t, ∫ x : UnitAddTorus (Fin d), vlasovElectricPotential f t x = 0) ∧
        ∀ t x v, vlasovPoissonOp f t x v = 0 := Iff.rfl

/-- Pointwise non-negativity of a classical Vlasov–Poisson solution. -/
lemma IsVlasovPoissonSolution.nonneg : IsVlasovPoissonSolution f → ∀ t x v, 0 ≤ f t x v
  | ⟨h, _⟩ => h

/-- Joint phase-space integrability of a classical Vlasov–Poisson solution at time $t$. -/
lemma IsVlasovPoissonSolution.integrable_uncurry :
    IsVlasovPoissonSolution f → ∀ t, Integrable (Function.uncurry (f t)) (volume.prod volume)
  | ⟨_, h, _⟩ => h

/-- Velocity-space integrability of a classical Vlasov–Poisson solution at $(t, x)$. -/
lemma IsVlasovPoissonSolution.integrable_vel :
    IsVlasovPoissonSolution f → ∀ t x, Integrable (f t x) volume
  | ⟨_, _, h, _⟩ => h

/-- Unit total spatial mass normalization of a classical Vlasov–Poisson solution. -/
lemma IsVlasovPoissonSolution.integral_vlasovSpatialDensity :
    IsVlasovPoissonSolution f → ∀ t, ∫ x : UnitAddTorus (Fin d), vlasovSpatialDensity f t x = 1
  | ⟨_, _, _, h, _⟩ => h

/-- Joint space-time-velocity differentiability of a classical Vlasov–Poisson solution in periodic
local coordinates. -/
lemma IsVlasovPoissonSolution.differentiable :
    IsVlasovPoissonSolution f →
      ∀ x₀, Differentiable ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        f p.1 (x₀ + toUnitAddTorus p.2.1) p.2.2)
  | ⟨_, _, _, _, h, _⟩ => h

/-- Absolute summability of the periodic Poisson Fourier series of a classical Vlasov–Poisson
solution. -/
lemma IsVlasovPoissonSolution.summable_periodicPoissonSummand :
    IsVlasovPoissonSolution f →
      ∀ t x, Summable (periodicPoissonSummand (vlasovChargeFluctuation f t) x)
  | ⟨_, _, _, _, _, h, _⟩ => h

/-- Spatial $C^2$ regularity of the self-consistent electric potential of a classical
Vlasov–Poisson solution. -/
lemma IsVlasovPoissonSolution.contDiff_vlasovElectricPotential :
    IsVlasovPoissonSolution f →
      ∀ t x₀, ContDiff ℝ 2 (fun h : EuclideanSpace ℝ (Fin d) ↦
        vlasovElectricPotential f t (x₀ + toUnitAddTorus h))
  | ⟨_, _, _, _, _, _, h, _⟩ => h

/-- Pointwise periodic Poisson equation $-\Delta_x U[f] = \rho[f]$ for a classical Vlasov–Poisson
solution. -/
lemma IsVlasovPoissonSolution.neg_torusLaplacian_vlasovElectricPotential :
    IsVlasovPoissonSolution f →
      ∀ t x, -unitTorusLaplacian (vlasovElectricPotential f t) x = vlasovChargeFluctuation f t x
  | ⟨_, _, _, _, _, _, _, h, _⟩ => h

/-- Zero spatial mean of the self-consistent electric potential of a classical Vlasov–Poisson
solution. -/
lemma IsVlasovPoissonSolution.integral_vlasovElectricPotential :
    IsVlasovPoissonSolution f → ∀ t, ∫ x : UnitAddTorus (Fin d), vlasovElectricPotential f t x = 0
  | ⟨_, _, _, _, _, _, _, _, h, _⟩ => h

/-- Pointwise satisfaction of the Vlasov–Poisson transport equation by a classical solution. -/
lemma IsVlasovPoissonSolution.vlasovPoissonOp_eq_zero :
    IsVlasovPoissonSolution f → ∀ t x v, vlasovPoissonOp f t x v = 0
  | ⟨_, _, _, _, _, _, _, _, _, h⟩ => h

end Projections

end VlasovPoissonOperators

/-! ### Section 3: Free-Streaming Group and Gliding-Frame Differentiation -/

section FreeStreamingAndGliding

variable {d : ℕ}

/-- Free-streaming group $(S_0(t) g)(x, v) = g(x - t v, v)$ along rectilinear phase-space
trajectories on $\mathbb{T}^d \times \mathbb{R}^d$. -/
noncomputable def freeStreaming {α : Type*}
    (g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → α)
    (t : ℝ) (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) : α :=
  g (x - toUnitAddTorus (t • v)) v

@[simp, grind =]
lemma freeStreaming_apply {α : Type*}
    (g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → α)
    (t : ℝ) (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    freeStreaming g t x v = g (x - toUnitAddTorus (t • v)) v := rfl

/-- Pulled-back gliding profile $g(t, x, v) = f(t, x + t v, v)$ filtering out rectilinear
free-streaming transport on $\mathbb{T}^d \times \mathbb{R}^d$. -/
noncomputable def glidingProfile {α : Type*}
    (f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → α)
    (t : ℝ) (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) : α :=
  f t (x + toUnitAddTorus (t • v)) v

@[simp, grind =]
lemma glidingProfile_apply {α : Type*}
    (f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → α)
    (t : ℝ) (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    glidingProfile f t x v = f t (x + toUnitAddTorus (t • v)) v := rfl

@[simp, grind =]
lemma glidingProfile_freeStreaming {α : Type*}
    (g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → α) (t : ℝ) :
    glidingProfile (freeStreaming g) t = g := by
  ext x v; simp [glidingProfile, freeStreaming]

@[simp, grind =]
lemma freeStreaming_glidingProfile {α : Type*}
    (f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → α) (t : ℝ) :
    freeStreaming (glidingProfile f t) t = f t := by
  ext x v; simp [freeStreaming, glidingProfile]

/-- Time differentiation of the pulled-back gliding profile $g(t, x, v) = f(t, x + t v, v)$
evaluates the free-transport operator $(\partial_t + v \cdot \nabla_x) f$ at the translated
spatial position $x + t v \in \mathbb{T}^d$. -/
theorem deriv_glidingProfile_eq
    {f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {t : ℝ} {x : UnitAddTorus (Fin d)} {v : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      f p.1 ((x + toUnitAddTorus (t • v)) + toUnitAddTorus p.2) v) (t, 0)) :
    deriv (fun s ↦ glidingProfile f s x v) t =
      freeTransportOp f t (x + toUnitAddTorus (t • v)) v := by
  let x₁ : UnitAddTorus (Fin d) := x + toUnitAddTorus (t • v)
  let Ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ f p.1 (x₁ + toUnitAddTorus p.2) v
  let Φ : ℝ → ℝ × EuclideanSpace ℝ (Fin d) := fun s ↦ (s, (s - t) • v)
  have h_eq : (fun s ↦ glidingProfile f s x v) = Ψ ∘ Φ := by
    ext s
    simp [glidingProfile, Function.comp_apply, Ψ, Φ, x₁, add_assoc, ← toUnitAddTorus_add, sub_smul]
  have hv : HasDerivAt (fun s : ℝ ↦ (s - t) • v) v t := by
    simpa using ((hasDerivAt_id t).sub_const t).smul_const v
  have hΦ : HasDerivAt Φ (1, v) t := (hasDerivAt_id t).prodMk hv
  have hΦ0 : Φ t = (t, 0) := by simp [Φ]
  have hΨ : HasFDerivAt Ψ (fderiv ℝ Ψ (t, 0)) (Φ t) := hΦ0 ▸ hf.hasFDerivAt
  have hcomp : HasDerivAt (Ψ ∘ Φ) ((fderiv ℝ Ψ (t, 0)) (1, v)) t := hΨ.comp_hasDerivAt t hΦ
  rw [h_eq, hcomp.deriv]
  have h1_in : HasDerivAt (fun s : ℝ ↦ (s, (0 : EuclideanSpace ℝ (Fin d)))) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin d)))
  have h1 : HasDerivAt (Ψ ∘ fun s : ℝ ↦ (s, (0 : EuclideanSpace ℝ (Fin d))))
      ((fderiv ℝ Ψ (t, 0)) (1, 0)) t :=
    hf.hasFDerivAt.comp_hasDerivAt t h1_in
  have h2 : HasFDerivAt (fun h ↦ Ψ (t, h))
      ((fderiv ℝ Ψ (t, 0)).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) 0 :=
    hf.hasFDerivAt.comp 0 (hasFDerivAt_prodMk_right t 0)
  have hsplit : ((1, v) : ℝ × EuclideanSpace ℝ (Fin d)) = (1, 0) + (0, v) := by ext <;> simp
  rw [hsplit, ContinuousLinearMap.map_add, ← h1.deriv]
  have h1_simp : (Ψ ∘ fun s : ℝ ↦ (s, (0 : EuclideanSpace ℝ (Fin d)))) = fun s ↦ f s x₁ v := by
    ext s; simp [Ψ]
  have h2_simp : torusFDeriv (fun y ↦ f t y v) x₁ v = (fderiv ℝ Ψ (t, 0)) (0, v) := by
    rw [torusFDeriv, h2.fderiv]; rfl
  rw [h1_simp, ← h2_simp]; rfl

/-- Under joint differentiability in $(t, x)$, a phase-space distribution $f$ solves the free
transport equation $(\partial_t + v \cdot \nabla_x) f = 0$ if and only if its pulled-back gliding
profile $g(t, x, v) = f(t, x + t v, v)$ satisfies $\partial_t g = 0$ everywhere. -/
theorem isFreeTransportSolution_iff_deriv_glidingProfile_eq_zero
    {f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ x₀ v, Differentiable ℝ
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ f p.1 (x₀ + toUnitAddTorus p.2) v)) :
    IsFreeTransportSolution f ↔ ∀ t x v, deriv (fun s ↦ glidingProfile f s x v) t = 0 := by
  rw [isFreeTransportSolution_iff, and_iff_right hf]
  constructor
  · intro hzero t x v
    rw [deriv_glidingProfile_eq (hf (x + toUnitAddTorus (t • v)) v (t, 0))]
    exact hzero t (x + toUnitAddTorus (t • v)) v
  · intro hglid t x v
    have h := hglid t (x - toUnitAddTorus (t • v)) v
    rw [deriv_glidingProfile_eq (hf (x - toUnitAddTorus (t • v) + toUnitAddTorus (t • v)) v (t, 0))]
      at h
    simpa [sub_add_cancel] using h

end FreeStreamingAndGliding

/-! ### Section 4: Mixed Phase-Space Fourier Transform and Gevrey–Sobolev Spaces -/

section GevreySobolev

variable {d : ℕ}

/-- Mixed space-velocity Fourier transform
$\widetilde{g}(k, \eta) = \int_{\mathbb{T}^d} \int_{\mathbb{R}^d} g(x, v)
e^{-2\pi i (k \cdot x + \eta \cdot v)} \, dv \, dx$ for $(k, \eta) \in \mathbb{Z}^d \times
\mathbb{R}^d$. -/
noncomputable def phaseFourierTransform
    (g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ x : UnitAddTorus (Fin d), ∫ v : EuclideanSpace ℝ (Fin d),
    g x v * UnitAddTorus.mFourier (-k) x *
      Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ η v : ℝ) : ℂ))

lemma phaseFourierTransform_def
    (g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) :
    phaseFourierTransform g k η =
      ∫ x : UnitAddTorus (Fin d), ∫ v : EuclideanSpace ℝ (Fin d),
        g x v * UnitAddTorus.mFourier (-k) x *
          Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ η v : ℝ) : ℂ)) := rfl

/-- Extended Hilbertian Gevrey–Sobolev norm on $\mathbb{T}^d \times \mathbb{R}^d$ with Gevrey
radius $\lambda$, Sobolev weight $\mu$, and Gevrey exponent $\nu$:
$\bigl(\sum_{k \in \mathbb{Z}^d} \int_{\mathbb{R}^d} \lvert \widetilde{g}(k, \eta) \rvert^2
e^{2\lambda (\lVert k \rVert + \lVert \eta \rVert)^\nu}
(1 + \lVert k \rVert^2 + \lVert \eta \rVert^2)^\mu \, d\eta\bigr)^{1/2}$. -/
noncomputable def gevreySobolevENorm (lam mu nu : ℝ)
    (g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ) : ℝ≥0∞ :=
  (∑' k : Fin d → ℤ, ∫⁻ η : EuclideanSpace ℝ (Fin d),
    ENNReal.ofReal (‖phaseFourierTransform g k η‖ ^ 2 *
      Real.exp (2 * lam * (‖intModeToEuclid k‖ + ‖η‖) ^ nu) *
      (1 + ‖intModeToEuclid k‖ ^ 2 + ‖η‖ ^ 2) ^ mu)) ^ (1 / 2 : ℝ)

lemma gevreySobolevENorm_def (lam mu nu : ℝ)
    (g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ) :
    gevreySobolevENorm lam mu nu g =
      (∑' k : Fin d → ℤ, ∫⁻ η : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (‖phaseFourierTransform g k η‖ ^ 2 *
          Real.exp (2 * lam * (‖intModeToEuclid k‖ + ‖η‖) ^ nu) *
          (1 + ‖intModeToEuclid k‖ ^ 2 + ‖η‖ ^ 2) ^ mu)) ^ (1 / 2 : ℝ) := rfl

/-- Real-valued Hilbertian Gevrey–Sobolev phase-space norm
$\lVert g \rVert_{\mathcal{F}^{\lambda, \mu; \nu}}$. -/
noncomputable def gevreySobolevNorm (lam mu nu : ℝ)
    (g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ) : ℝ :=
  (gevreySobolevENorm lam mu nu g).toReal

lemma gevreySobolevNorm_def (lam mu nu : ℝ)
    (g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ) :
    gevreySobolevNorm lam mu nu g = (gevreySobolevENorm lam mu nu g).toReal := rfl

/-- Membership predicate for $L^1(\mathbb{T}^d \times \mathbb{R}^d) \cap
\mathcal{F}^{\lambda, \mu; \nu}$, requiring joint phase-space integrability and finiteness of the
extended Gevrey–Sobolev norm. -/
def MemGevreySobolev (lam mu nu : ℝ)
    (g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  Integrable (Function.uncurry g) (volume.prod volume) ∧ gevreySobolevENorm lam mu nu g < ⊤

@[simp, grind =]
lemma memGevreySobolev_iff {lam mu nu : ℝ}
    {g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ} :
    MemGevreySobolev lam mu nu g ↔
      Integrable (Function.uncurry g) (volume.prod volume) ∧ gevreySobolevENorm lam mu nu g < ⊤ :=
  Iff.rfl

/-- A phase-space profile in $L^1 \cap \mathcal{F}^{\lambda, \mu; \nu}$ is jointly integrable on
$\mathbb{T}^d \times \mathbb{R}^d$. -/
lemma MemGevreySobolev.integrable_uncurry {lam mu nu : ℝ}
    {g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : MemGevreySobolev lam mu nu g) :
    Integrable (Function.uncurry g) (volume.prod volume) := hg.1

/-- A phase-space profile in $L^1 \cap \mathcal{F}^{\lambda, \mu; \nu}$ has finite extended
Gevrey–Sobolev norm. -/
lemma MemGevreySobolev.gevreySobolevENorm_lt_top {lam mu nu : ℝ}
    {g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : MemGevreySobolev lam mu nu g) : gevreySobolevENorm lam mu nu g < ⊤ := hg.2

/-- Gevrey-weighted velocity-Fourier profile
$F_k(\eta) = e^{\lambda (\lVert k \rVert + \lVert \eta \rVert)^\nu} \widetilde{g}(k, \eta)$ at
spatial mode $k \in \mathbb{Z}^d$. -/
noncomputable def gevreyVelocityProfile (lam nu : ℝ)
    (g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (Real.exp (lam * (‖intModeToEuclid k‖ + ‖η‖) ^ nu) : ℝ) • phaseFourierTransform g k η

@[simp, grind =]
lemma gevreyVelocityProfile_apply (lam nu : ℝ)
    (g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) :
    gevreyVelocityProfile lam nu g k η =
      (Real.exp (lam * (‖intModeToEuclid k‖ + ‖η‖) ^ nu) : ℝ) • phaseFourierTransform g k η := rfl

/-- Spatial Fourier mode
$\widehat{\rho_0}(t, k) = \int_{\mathbb{T}^d} \bigl(\int_{\mathbb{R}^d} (S_0(t) g)(x, v) \, dv\bigr)
e^{-2\pi i k \cdot x} \, dx$ of the free-streaming macroscopic density. -/
noncomputable def freeStreamingDensityMode
    (g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ) (t : ℝ) (k : Fin d → ℤ) : ℂ :=
  ∫ x : UnitAddTorus (Fin d),
    (∫ v : EuclideanSpace ℝ (Fin d), freeStreaming g t x v) * UnitAddTorus.mFourier (-k) x

lemma freeStreamingDensityMode_def
    (g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ) (t : ℝ) (k : Fin d → ℤ) :
    freeStreamingDensityMode g t k =
      ∫ x : UnitAddTorus (Fin d),
        (∫ v : EuclideanSpace ℝ (Fin d), freeStreaming g t x v) * UnitAddTorus.mFourier (-k) x :=
  rfl

/-- Phase-space shear homeomorphism $(x, v) \mapsto (x + t v \bmod \mathbb{Z}^d, v)$ on
$\mathbb{T}^d \times \mathbb{R}^d$. -/
noncomputable def torusShearMeasurableEquiv (t : ℝ) :
    (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ≃ᵐ
      (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  (Homeomorph.mk
    ⟨fun p ↦ (p.1 + toUnitAddTorus (t • p.2), p.2),
     fun p ↦ (p.1 - toUnitAddTorus (t • p.2), p.2),
     fun p ↦ by simp,
     fun p ↦ by simp⟩
    (by fun_prop) (by fun_prop)).toMeasurableEquiv

@[simp, grind =]
lemma torusShearMeasurableEquiv_apply (t : ℝ)
    (p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) :
    torusShearMeasurableEquiv t p = (p.1 + toUnitAddTorus (t • p.2), p.2) := rfl

@[simp, grind =]
lemma torusShearMeasurableEquiv_symm_apply (t : ℝ)
    (p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (torusShearMeasurableEquiv t).symm p = (p.1 - toUnitAddTorus (t • p.2), p.2) := rfl

/-- The toroidal phase-space shear $(x, v) \mapsto (x + t v \bmod \mathbb{Z}^d, v)$ preserves the
product Lebesgue measure on $\mathbb{T}^d \times \mathbb{R}^d$. -/
lemma measurePreserving_torusShear (t : ℝ) :
    MeasurePreserving (torusShearMeasurableEquiv (d := d) t)
      (volume.prod volume) (volume.prod volume) := by
  have hswap1 : MeasurePreserving (@Prod.swap (UnitAddTorus (Fin d)) (EuclideanSpace ℝ (Fin d)))
      (volume.prod volume) (volume.prod volume) := Measure.measurePreserving_swap
  have hswap2 : MeasurePreserving (@Prod.swap (EuclideanSpace ℝ (Fin d)) (UnitAddTorus (Fin d)))
      (volume.prod volume) (volume.prod volume) := Measure.measurePreserving_swap
  have h1 : MeasurePreserving
      (fun q : EuclideanSpace ℝ (Fin d) × UnitAddTorus (Fin d) ↦
        (q.1, q.2 + toUnitAddTorus (t • q.1)))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id (volume : Measure (EuclideanSpace ℝ (Fin d)))).skew_product
      (by fun_prop)
      (Filter.Eventually.of_forall fun v ↦
        (measurePreserving_add_right volume (toUnitAddTorus (t • v))).map_eq)
  exact hswap2.comp (h1.comp hswap1)

/-- Joint phase-space integrability of the mixed Fourier integrand for any
$g \in L^1(\mathbb{T}^d \times \mathbb{R}^d)$. -/
lemma integrable_phaseFourierIntegrand
    {g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : Integrable (Function.uncurry g) (volume.prod volume))
    (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      g p.1 p.2 * UnitAddTorus.mFourier (-k) p.1 *
        Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ η p.2 : ℝ) : ℂ)))
      (volume.prod volume) := by
  have hmul : (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      g p.1 p.2 * UnitAddTorus.mFourier (-k) p.1 *
        Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ η p.2 : ℝ) : ℂ))) =
      fun p ↦ (UnitAddTorus.mFourier (-k) p.1 *
        Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ η p.2 : ℝ) : ℂ))) * g p.1 p.2 := by
    ext p; ring
  rw [hmul]
  refine Integrable.bdd_mul (c := 1) hg (Continuous.aestronglyMeasurable (by fun_prop))
    (Filter.Eventually.of_forall fun p ↦ ?_)
  simp [UnitAddTorus.mFourier, Complex.norm_exp]

/-- Mixed space-velocity Fourier shift identity for the free-streaming semigroup:
$\widetilde{S_0(t) g}(k, \eta) = \widetilde{g}(k, \eta + t k)$ for every
$g \in L^1(\mathbb{T}^d \times \mathbb{R}^d)$ and
$(k, \eta) \in \mathbb{Z}^d \times \mathbb{R}^d$. -/
theorem phaseFourierTransform_freeStreaming
    {g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : Integrable (Function.uncurry g) (volume.prod volume))
    (t : ℝ) (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) :
    phaseFourierTransform (freeStreaming g t) k η =
      phaseFourierTransform g k (η + t • intModeToEuclid k) := by
  unfold phaseFourierTransform
  have hcomp : Function.uncurry (freeStreaming g t) =
      Function.uncurry g ∘ torusShearMeasurableEquiv (-t) := by
    ext ⟨x, v⟩
    simp [torusShearMeasurableEquiv, freeStreaming, sub_eq_add_neg, neg_smul]
  have hg_shift : Integrable (Function.uncurry (freeStreaming g t)) (volume.prod volume) := by
    rw [hcomp]
    exact (measurePreserving_torusShear (-t)).integrable_comp_of_integrable hg
  have h1 := integral_prod _ (integrable_phaseFourierIntegrand hg_shift k η)
  have h2 := integral_prod _ (integrable_phaseFourierIntegrand hg k (η + t • intModeToEuclid k))
  dsimp only at h1 h2
  rw [← h1, ← h2, ← (measurePreserving_torusShear t).integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only [torusShearMeasurableEquiv_apply, freeStreaming]
  have hmF : UnitAddTorus.mFourier (-k) (p.1 + toUnitAddTorus (t • p.2)) =
      UnitAddTorus.mFourier (-k) p.1 * UnitAddTorus.mFourier (-k) (toUnitAddTorus (t • p.2)) := by
    simp [UnitAddTorus.mFourier, AddCircle.toCircle_add, Finset.prod_mul_distrib]
  rw [add_sub_cancel_right, hmF, mFourier_neg_toUnitAddTorus]
  have hexp :
      Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (intModeToEuclid k) (t • p.2) : ℝ) : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ η p.2 : ℝ) : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I *
        ((inner ℝ (η + t • intModeToEuclid k) p.2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_right]
    push_cast; ring
  linear_combination g p.1 p.2 * UnitAddTorus.mFourier (-k) p.1 * hexp

/-- Spatial Fourier mode identity $\widehat{\rho_0}(t, k) = \widetilde{g}(k, t k)$ for the
macroscopic density of the free-streaming semigroup $S_0(t) g$. -/
theorem freeStreamingDensityMode_eq_phaseFourierTransform
    {g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : Integrable (Function.uncurry g) (volume.prod volume))
    (t : ℝ) (k : Fin d → ℤ) :
    freeStreamingDensityMode g t k = phaseFourierTransform g k (t • intModeToEuclid k) := by
  have h0 : freeStreamingDensityMode g t k = phaseFourierTransform (freeStreaming g t) k 0 := by
    unfold freeStreamingDensityMode phaseFourierTransform
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [integral_mul_const]
  rw [h0, phaseFourierTransform_freeStreaming hg t k 0, zero_add]

/-- Continuity of the Gevrey-weighted velocity-Fourier profile $F_k(\eta)$ on $\mathbb{R}^d$ for
any $\nu > 0$ and $g \in L^1(\mathbb{T}^d \times \mathbb{R}^d)$. -/
theorem continuous_gevreyVelocityProfile {lam nu : ℝ} (hnu : 0 < nu)
    {g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : Integrable (Function.uncurry g) (volume.prod volume)) (k : Fin d → ℤ) :
    Continuous (gevreyVelocityProfile lam nu g k) := by
  have h_eq : phaseFourierTransform g k = fun η ↦
      ∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        g p.1 p.2 * UnitAddTorus.mFourier (-k) p.1 *
          Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ η p.2 : ℝ) : ℂ))
        ∂(volume.prod volume) := by
    ext η
    exact (integral_prod _ (integrable_phaseFourierIntegrand hg k η)).symm
  have hcont_four : Continuous (phaseFourierTransform g k) := by
    rw [h_eq]
    refine continuous_iff_continuousAt.mpr fun η₀ ↦
      continuousAt_of_dominated (bound := fun p ↦ ‖Function.uncurry g p‖)
        (Filter.Eventually.of_forall fun η ↦
          (integrable_phaseFourierIntegrand hg k η).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun η ↦ Filter.Eventually.of_forall fun p ↦ ?_) hg.norm
        (Filter.Eventually.of_forall fun p ↦ by fun_prop)
    simp [Function.uncurry, UnitAddTorus.mFourier, Complex.norm_exp]
  unfold gevreyVelocityProfile
  have hcont_wt : Continuous (fun η : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (lam * (‖intModeToEuclid k‖ + ‖η‖) ^ nu)) :=
    Real.continuous_exp.comp (continuous_const.mul
      ((continuous_const.add continuous_norm).rpow continuous_const fun _ ↦ Or.inr hnu))
  exact hcont_wt.smul hcont_four

end GevreySobolev

/-! ### Section 5: Euclidean Sobolev Embedding and Linear Landau Damping -/

section EuclidSobolevAndLandauDamping

variable {d : ℕ}

/-- Extended Bessel-potential Euclidean Sobolev norm
$\lVert F \rVert_{H^s(\mathbb{R}^d)} = \bigl(\int_{\mathbb{R}^d}
(1 + \lVert \xi \rVert^2)^s \lvert \widehat{F}(\xi) \rvert^2 \, d\xi\bigr)^{1/2}$ on
$\mathbb{R}^d$, equal to $\infty$ when $F \notin L^2(\mathbb{R}^d)$. -/
noncomputable def euclidSobolevENorm (s : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℂ) : ℝ≥0∞ := by
  classical
  exact if hF : MemLp F 2 volume then
    eLpNorm (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) •
        ((𝓕 (hF.toLp F) : Lp ℂ 2 volume) : EuclideanSpace ℝ (Fin d) → ℂ) ξ) 2 volume
  else ⊤

lemma euclidSobolevENorm_of_memLp (s : ℝ)
    {F : EuclideanSpace ℝ (Fin d) → ℂ} (hF : MemLp F 2 volume) :
    euclidSobolevENorm s F =
      eLpNorm (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        ((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) •
          ((𝓕 (hF.toLp F) : Lp ℂ 2 volume) : EuclideanSpace ℝ (Fin d) → ℂ) ξ) 2 volume := by
  simp [euclidSobolevENorm, hF]

lemma euclidSobolevENorm_of_not_memLp (s : ℝ)
    {F : EuclideanSpace ℝ (Fin d) → ℂ} (hF : ¬ MemLp F 2 volume) :
    euclidSobolevENorm s F = ⊤ := by
  simp [euclidSobolevENorm, hF]

/-- Real-valued Bessel-potential Euclidean Sobolev norm $\lVert F \rVert_{H^s(\mathbb{R}^d)}$. -/
noncomputable def euclidSobolevNorm (s : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℂ) : ℝ :=
  (euclidSobolevENorm s F).toReal

lemma euclidSobolevNorm_def (s : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℂ) :
    euclidSobolevNorm s F = (euclidSobolevENorm s F).toReal := rfl

/-- Membership predicate for the Euclidean Sobolev space $H^s(\mathbb{R}^d; \mathbb{C})$. -/
def MemEuclidSobolev (s : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  MemLp F 2 volume ∧ euclidSobolevENorm s F < ⊤

@[simp, grind =]
lemma memEuclidSobolev_iff {s : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℂ} :
    MemEuclidSobolev s F ↔ MemLp F 2 volume ∧ euclidSobolevENorm s F < ⊤ := Iff.rfl

/-- A function in the Euclidean Sobolev space $H^s(\mathbb{R}^d)$ is square-integrable. -/
lemma MemEuclidSobolev.memLp_two {s : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℂ}
    (hF : MemEuclidSobolev s F) : MemLp F 2 volume := hF.1

/-- A function in the Euclidean Sobolev space $H^s(\mathbb{R}^d)$ has finite extended Sobolev
norm. -/
lemma MemEuclidSobolev.euclidSobolevENorm_lt_top {s : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℂ} (hF : MemEuclidSobolev s F) :
    euclidSobolevENorm s F < ⊤ := hF.2

/-- Explicit Euclidean Sobolev embedding constant
$C_{d, s} = \bigl(\int_{\mathbb{R}^d} (1 + \lVert \xi \rVert^2)^{-s} \, d\xi\bigr)^{1/2}$
governing $H^s(\mathbb{R}^d) \hookrightarrow C_0(\mathbb{R}^d)$ for $s > d / 2$. -/
noncomputable def sobolevEmbeddingConst (d : ℕ) (s : ℝ) : ℝ :=
  (∫ ξ : EuclideanSpace ℝ (Fin d), (1 + ‖ξ‖ ^ 2) ^ (-s)) ^ (1 / 2 : ℝ)

lemma sobolevEmbeddingConst_def (d : ℕ) (s : ℝ) :
    sobolevEmbeddingConst d s =
      (∫ ξ : EuclideanSpace ℝ (Fin d), (1 + ‖ξ‖ ^ 2) ^ (-s)) ^ (1 / 2 : ℝ) := rfl

private lemma continuous_besselWeight (r : ℝ) :
    Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖ξ‖ ^ 2) ^ r) :=
  (continuous_const.add (continuous_norm.pow 2)).rpow continuous_const fun ξ ↦
    Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2))

private lemma integrable_besselWeight_neg {s : ℝ} (hs : (d : ℝ) < 2 * s) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖ξ‖ ^ 2) ^ (-s)) volume := by
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < 2 * s := by
    simpa [finrank_euclideanSpace, Fintype.card_fin] using hs
  convert integrable_rpow_neg_one_add_norm_sq (μ := volume) hdim using 2 with ξ
  ring_nf

/-- Positivity of the Sobolev embedding constant $C_{d, s} > 0$ above the critical threshold
$s > d / 2$. -/
theorem sobolevEmbeddingConst_pos {s : ℝ} (hs : (d : ℝ) < 2 * s) :
    0 < sobolevEmbeddingConst d s := by
  unfold sobolevEmbeddingConst
  refine Real.rpow_pos_of_pos ?_ (1 / 2 : ℝ)
  exact integral_pos_of_integrable_nonneg_ne_zero (continuous_besselWeight (-s))
    (integrable_besselWeight_neg hs) (fun _ ↦ by positivity)
    (by norm_num : (1 + ‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2) ^ (-s) ≠ 0)

/-- Pointwise Fourier inversion for any continuous $L^2(\mathbb{R}^d)$ function whose Plancherel
Fourier transform is integrable on $\mathbb{R}^d$. -/
theorem eq_fourierInv_of_continuous_memLp_two
    {F : EuclideanSpace ℝ (Fin d) → ℂ} (hcont : Continuous F) (hL2 : MemLp F 2 volume)
    (hint : Integrable
      (((𝓕 (hL2.toLp F) : Lp ℂ 2 volume) : EuclideanSpace ℝ (Fin d) → ℂ)) volume) :
    F = 𝓕⁻ (((𝓕 (hL2.toLp F) : Lp ℂ 2 volume) : EuclideanSpace ℝ (Fin d) → ℂ)) := by
  set f2 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := hL2.toLp F
  set v : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin d))) := hint.toL1 _
  have hdist : 𝓕 (f2 : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) = (v : 𝓢'(_, ℂ)) := by
    rw [Lp.fourier_toTemperedDistribution_eq]
    ext φ
    simp only [Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (hint.coeFn_toL1.symm.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
  have hae : F =ᵐ[volume] 𝓕⁻ (v : EuclideanSpace ℝ (Fin d) → ℂ) :=
    hL2.coeFn_toLp.symm.trans (Lp.ae_eq_fourierInv_of_fourier_eq hdist)
  have hF_eq_v : F = 𝓕⁻ (v : EuclideanSpace ℝ (Fin d) → ℂ) :=
    (hcont.ae_eq_iff_eq volume (L1.integrable_coeFn v).continuous_fourierInv).mp hae
  ext x
  rw [congr_fun hF_eq_v x, Real.fourierInv_eq, Real.fourierInv_eq]
  exact integral_congr_ae (hint.coeFn_toL1.mono fun ξ hξ ↦ by dsimp only; rw [hξ])

/-- If $F : \mathbb{R}^d \to \mathbb{C}$ satisfies `MemEuclidSobolev` of order $s$, then its $L^2$
tempered distribution satisfies `TemperedDistribution.MemSobolev` of order $s$ and integrability
exponent $2$. -/
theorem memSobolev_of_memEuclidSobolev {s : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℂ} (hF : MemEuclidSobolev s F) :
    TemperedDistribution.MemSobolev s 2 (Lp.toTemperedDistribution (hF.memLp_two.toLp F)) := by
  obtain ⟨hL2, hfin⟩ := hF
  rw [euclidSobolevENorm_of_memLp s hL2] at hfin
  set f2 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := hL2.toLp F
  have hu : MemLp (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) • ((𝓕 f2 : Lp ℂ 2 volume) : _ → ℂ) ξ) 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr hfin
  rw [TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier]
  refine ⟨hu.toLp _, ?_⟩
  rw [Lp.fourier_toTemperedDistribution_eq]
  ext φ
  have htemp : (fun x : EuclideanSpace ℝ (Fin d) ↦
      ((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ)).HasTemperateGrowth := by fun_prop
  have htempC : (fun x : EuclideanSpace ℝ (Fin d) ↦
      (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp htemp
  rw [Lp.smulLeftCLM_toTemperedDistribution_apply htempC, Lp.toTemperedDistribution_apply]
  refine integral_congr_ae (hu.coeFn_toLp.mono fun ξ hξ ↦ ?_)
  dsimp only at hξ ⊢
  rw [hξ, Complex.real_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]

/-- Quantitative Euclidean Sobolev $H^s(\mathbb{R}^d) \hookrightarrow L^\infty(\mathbb{R}^d)$
embedding above the critical threshold $s > d / 2$. -/
theorem norm_le_sobolevEmbeddingConst_mul_euclidSobolevNorm {s : ℝ}
    (hs : (d : ℝ) < 2 * s) {F : EuclideanSpace ℝ (Fin d) → ℂ}
    (hcont : Continuous F) (hF : MemEuclidSobolev s F) (η : EuclideanSpace ℝ (Fin d)) :
    ‖F η‖ ≤ sobolevEmbeddingConst d s * euclidSobolevNorm s F := by
  obtain ⟨hL2, hfin⟩ := hF
  have hfin_eq := euclidSobolevENorm_of_memLp s hL2
  set f2 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := hL2.toLp F
  set u : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ ↦
    ((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) • ((𝓕 f2 : Lp ℂ 2 volume) : _ → ℂ) ξ
  have hu : MemLp u 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr (hfin_eq ▸ hfin)
  have hb : MemLp (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖ξ‖ ^ 2) ^ (-s / 2)) 2 volume := by
    refine (memLp_two_iff_integrable_sq
      (continuous_besselWeight (-s / 2)).aestronglyMeasurable).mpr
      ((integrable_besselWeight_neg hs).congr (Filter.Eventually.of_forall fun ξ ↦ ?_))
    dsimp only
    have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
    rw [← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ (-s / 2)) 2, ← Real.rpow_mul hpos.le]
    push_cast; ring_nf
  have hmul_eq : (((𝓕 f2 : Lp ℂ 2 volume) : EuclideanSpace ℝ (Fin d) → ℂ)) =
      fun ξ ↦ Complex.ofReal ((1 + ‖ξ‖ ^ 2) ^ (-s / 2)) * u ξ := by
    ext ξ
    simp only [u, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2), neg_div, neg_add_cancel,
      Real.rpow_zero, Complex.ofReal_one, one_mul]
  have hint : Integrable (((𝓕 f2 : Lp ℂ 2 volume) : EuclideanSpace ℝ (Fin d) → ℂ)) volume := by
    rw [hmul_eq]; exact hb.ofReal.integrable_mul hu
  have hhold := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (by simpa [ENNReal.ofReal_ofNat] using hb) (by simpa [ENNReal.ofReal_ofNat] using hu.norm)
  have hb_sq : (∫ ξ : EuclideanSpace ℝ (Fin d),
      ‖(1 + ‖ξ‖ ^ 2) ^ (-s / 2)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = sobolevEmbeddingConst d s := by
    unfold sobolevEmbeddingConst; congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only; rw [Real.norm_of_nonneg (by positivity), ← Real.rpow_mul (by positivity)]; ring_nf
  have hu_sq : (∫ ξ, ‖‖u ξ‖‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = euclidSobolevNorm s F := by
    rw [euclidSobolevNorm, hfin_eq,
      hu.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofReal (by positivity)]
    simp only [ENNReal.toReal_ofNat, one_div, norm_norm]
  calc
    ‖F η‖ = ‖𝓕⁻ (((𝓕 f2 : Lp ℂ 2 volume) : _ → ℂ)) η‖ := by
      rw [eq_fourierInv_of_continuous_memLp_two hcont hL2 hint]
    _ ≤ ∫ ξ, ‖((𝓕 f2 : Lp ℂ 2 volume) : _ → ℂ) ξ‖ := by
      simpa [Real.fourierInv_eq, VectorFourier.fourierIntegral] using
        VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
          (-(innerₗ (EuclideanSpace ℝ (Fin d)))) _ η
    _ = ∫ ξ, ‖(1 + ‖ξ‖ ^ 2) ^ (-s / 2)‖ * ‖‖u ξ‖‖ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      dsimp only; rw [congr_fun hmul_eq ξ, norm_mul, Complex.norm_real, norm_norm]
    _ ≤ sobolevEmbeddingConst d s * euclidSobolevNorm s F := by
      rw [← hb_sq, ← hu_sq]; exact hhold

/-- Stretched-exponential linear Landau damping bound for the free-streaming macroscopic density
mode: whenever $s > d / 2$, $\nu > 0$, $g \in L^1(\mathbb{T}^d \times \mathbb{R}^d)$, and the
Gevrey-weighted velocity-Fourier profile $F_k(\eta) = e^{\lambda (\lVert k \rVert + \lVert \eta
\rVert)^\nu} \widetilde{g}(k, \eta)$ lies in $H^s(\mathbb{R}^d)$, one has
$\lvert \widehat{\rho_0}(t, k) \rvert \le C_{d, s} e^{-\lambda \lVert k \rVert^\nu
(1 + \lvert t \rvert)^\nu} \lVert F_k \rVert_{H^s(\mathbb{R}^d)}$ for all $t \in \mathbb{R}$. -/
theorem norm_freeStreamingDensityMode_le {lam nu s : ℝ}
    (hnu : 0 < nu) (hs : (d : ℝ) < 2 * s)
    {g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : Integrable (Function.uncurry g) (volume.prod volume))
    (k : Fin d → ℤ) (hF : MemEuclidSobolev s (gevreyVelocityProfile lam nu g k)) (t : ℝ) :
    ‖freeStreamingDensityMode g t k‖ ≤
      sobolevEmbeddingConst d s *
        Real.exp (-lam * ‖intModeToEuclid k‖ ^ nu * (1 + |t|) ^ nu) *
        euclidSobolevNorm s (gevreyVelocityProfile lam nu g k) := by
  rw [freeStreamingDensityMode_eq_phaseFourierTransform hg]
  have hbound := norm_le_sobolevEmbeddingConst_mul_euclidSobolevNorm hs
    (continuous_gevreyVelocityProfile hnu hg k) hF (t • intModeToEuclid k)
  have hlin : ‖intModeToEuclid k‖ + |t| * ‖intModeToEuclid k‖ =
      ‖intModeToEuclid k‖ * (1 + |t|) := by ring
  have hnorm_sum : (‖intModeToEuclid k‖ + ‖t • intModeToEuclid k‖) ^ nu =
      ‖intModeToEuclid k‖ ^ nu * (1 + |t|) ^ nu := by
    rw [norm_smul, Real.norm_eq_abs, hlin, Real.mul_rpow (norm_nonneg _) (by positivity)]
  have hgev : ‖gevreyVelocityProfile lam nu g k (t • intModeToEuclid k)‖ =
      Real.exp (lam * ‖intModeToEuclid k‖ ^ nu * (1 + |t|) ^ nu) *
        ‖phaseFourierTransform g k (t • intModeToEuclid k)‖ := by
    rw [gevreyVelocityProfile, hnorm_sum]
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_assoc]
  calc
    ‖phaseFourierTransform g k (t • intModeToEuclid k)‖ =
        Real.exp (-lam * ‖intModeToEuclid k‖ ^ nu * (1 + |t|) ^ nu) *
          ‖gevreyVelocityProfile lam nu g k (t • intModeToEuclid k)‖ := by
      rw [hgev, ← mul_assoc, ← Real.exp_add]; ring_nf; simp
    _ ≤ Real.exp (-lam * ‖intModeToEuclid k‖ ^ nu * (1 + |t|) ^ nu) *
          (sobolevEmbeddingConst d s * euclidSobolevNorm s (gevreyVelocityProfile lam nu g k)) :=
      mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
    _ = sobolevEmbeddingConst d s *
          Real.exp (-lam * ‖intModeToEuclid k‖ ^ nu * (1 + |t|) ^ nu) *
          euclidSobolevNorm s (gevreyVelocityProfile lam nu g k) := by ring

end EuclidSobolevAndLandauDamping

/-! ### Section 6: Positive and Negative Non-Vacuity Witnesses -/

section Witnesses

private lemma realGaussian_zero_ne_single :
    Real.exp (-Real.pi * ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) ≠
      Real.exp (-Real.pi * ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ ^ 2) := by
  simp only [norm_zero, PiLp.norm_single, norm_one]
  exact (Real.exp_lt_exp.mpr (by linarith [Real.pi_pos])).ne'

private lemma isVlasovPoissonSolution_realGaussian (d : ℕ) :
    IsVlasovPoissonSolution
      (fun (_ : ℝ) (_ : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) ↦
        Real.exp (-Real.pi * ‖v‖ ^ 2)) := by
  set f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun _ _ v ↦ Real.exp (-Real.pi * ‖v‖ ^ 2)
  have hint_v : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-Real.pi * ‖v‖ ^ 2))
      volume := by
    have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := EuclideanSpace ℝ (Fin d)) (b := Real.pi) (by simpa using Real.pi_pos) 0 0
    refine hc.norm.congr (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only; rw [zero_mul, add_zero, Complex.norm_exp]; simp [sq]
  have hdens : ∀ t x, vlasovSpatialDensity f t x = 1 := fun _ _ ↦ by
    rw [vlasovSpatialDensity_def, GaussianFourier.integral_rexp_neg_mul_sq_norm Real.pi_pos,
      div_self Real.pi_ne_zero, Real.one_rpow]
  have hfluc : ∀ t, vlasovChargeFluctuation f t = 0 := fun t ↦ by
    ext x; simp [vlasovChargeFluctuation, hdens]
  have hpot : ∀ t, vlasovElectricPotential f t = 0 := fun t ↦ by
    ext x
    simp [vlasovElectricPotential, hfluc, periodicPoissonPotential, periodicPoissonSummand,
      torusSpatialMode, UnitAddTorus.mFourierCoeff]
  have hdiff_v : Differentiable ℝ
      (fun v : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-Real.pi * ‖v‖ ^ 2)) :=
    Real.differentiable_exp.comp
      (((contDiff_norm_sq ℝ (n := 1)).differentiable one_ne_zero).const_mul (-Real.pi))
  have hint_prod : Integrable
      (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦ Real.exp (-Real.pi * ‖p.2‖ ^ 2))
      (volume.prod volume) := by
    simpa [one_mul] using (integrable_const (1 : ℝ)).mul_prod hint_v
  refine ⟨fun _ _ _ ↦ (Real.exp_pos _).le,
    fun _ ↦ hint_prod,
    fun _ _ ↦ hint_v,
    fun _ ↦ by simp [hdens],
    fun _ ↦ hdiff_v.comp differentiable_snd.snd,
    fun t x ↦ summable_zero.congr fun k ↦ by
      simp [periodicPoissonSummand, hfluc, torusSpatialMode, UnitAddTorus.mFourierCoeff],
    fun t _ ↦ by simpa [hpot] using (contDiff_const : ContDiff ℝ 2 fun _ ↦ (0 : ℝ)),
    fun t x ↦ by simp [hpot, hfluc, unitTorusLaplacian, torusFDeriv],
    fun t ↦ by simp [hpot],
    fun t x v ↦ ?_⟩
  have hzero : (WithLp.toLp 2 fun _ : Fin d ↦ (0 : ℝ)) = 0 := rfl
  rw [vlasovPoissonOp_def, freeTransportOp_def, vlasovElectricField_def, hpot]
  simp [torusFDeriv, unitTorusGrad, f, hzero]

/-- Existence of a spatially homogeneous, non-constant classical solution of the periodic
free-transport equation on $\mathbb{T}^2 \times \mathbb{R}^2$. -/
theorem exists_isFreeTransportSolution :
    ∃ f : {f : ℝ → UnitAddTorus (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ //
        f 0 0 0 ≠ f 0 0 (EuclideanSpace.single 0 1)},
      IsFreeTransportSolution f.val :=
  ⟨⟨fun _ _ v ↦ Real.exp (-Real.pi * ‖v‖ ^ 2), realGaussian_zero_ne_single⟩,
    ⟨fun _ _ ↦ differentiable_const _, fun _ _ _ ↦ by simp [freeTransportOp, torusFDeriv]⟩⟩

/-- Existence of a function failing `IsFreeTransportSolution` on
$\mathbb{T}^2 \times \mathbb{R}^2$. -/
theorem exists_not_isFreeTransportSolution :
    ∃ f : ℝ → UnitAddTorus (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ,
      ¬ IsFreeTransportSolution f := by
  refine ⟨fun t _ _ ↦ t, fun h ↦ ?_⟩
  have h0 := h.freeTransportOp_eq_zero 0 0 0
  simp [freeTransportOp, torusFDeriv] at h0

/-- Existence of a spatially homogeneous, non-constant classical unit-mass solution of the
periodic repulsive Vlasov–Poisson system on $\mathbb{T}^2 \times \mathbb{R}^2$. -/
theorem exists_isVlasovPoissonSolution :
    ∃ f : {f : ℝ → UnitAddTorus (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ //
        f 0 0 0 ≠ f 0 0 (EuclideanSpace.single 0 1)},
      IsVlasovPoissonSolution f.val :=
  ⟨⟨fun _ _ v ↦ Real.exp (-Real.pi * ‖v‖ ^ 2), realGaussian_zero_ne_single⟩,
    isVlasovPoissonSolution_realGaussian 2⟩

/-- Existence of a function failing `IsVlasovPoissonSolution` on
$\mathbb{T}^2 \times \mathbb{R}^2$. -/
theorem exists_not_isVlasovPoissonSolution :
    ∃ f : ℝ → UnitAddTorus (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ,
      ¬ IsVlasovPoissonSolution f :=
  ⟨fun _ _ _ ↦ -1, fun h ↦ by linarith [h.nonneg 0 0 0]⟩

/-- Bandlimited test profile on $\mathbb{R}^d$ defined as the pointwise inverse Fourier transform
of the closed unit ball indicator. -/
noncomputable def fourierInvBallIndicator (d : ℕ) : EuclideanSpace ℝ (Fin d) → ℂ :=
  𝓕⁻ (Set.indicator (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) (fun _ ↦ (1 : ℂ)))

lemma fourierInvBallIndicator_def (d : ℕ) :
    fourierInvBallIndicator d =
      𝓕⁻ (Set.indicator (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) (fun _ ↦ (1 : ℂ))) :=
  rfl

/-- The bandlimited unit-ball indicator profile is nonzero at the origin. -/
lemma fourierInvBallIndicator_zero_ne_zero (d : ℕ) :
    fourierInvBallIndicator d 0 ≠ 0 := by
  rw [fourierInvBallIndicator, Real.fourierInv_eq',
    integral_congr_ae (g := (Metric.closedBall 0 1).indicator (fun _ ↦ (1 : ℂ)))
      (Filter.Eventually.of_forall fun v ↦ by simp),
    integral_indicator measurableSet_closedBall, setIntegral_const, smul_ne_zero_iff]
  exact ⟨(ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 zero_lt_one).ne'
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).measure_lt_top.ne).ne', one_ne_zero⟩

/-- The bandlimited unit-ball indicator profile is not almost everywhere zero. -/
lemma not_ae_eq_zero_fourierInvBallIndicator (d : ℕ) :
    ¬ (fourierInvBallIndicator d =ᵐ[volume] 0) := fun h ↦ by
  have hfin : (volume : Measure (EuclideanSpace ℝ (Fin d))) (Metric.closedBall 0 1) ≠ ⊤ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).measure_lt_top.ne
  have hcont : Continuous (fourierInvBallIndicator d) :=
    (memLp_one_iff_integrable.mp
      (memLp_indicator_const 1 measurableSet_closedBall.nullMeasurableSet (1 : ℂ)
        (Or.inr hfin))).continuous_fourierInv
  exact fourierInvBallIndicator_zero_ne_zero d
    (congr_fun ((hcont.ae_eq_iff_eq volume continuous_zero).mp h) 0)

/-- Every bandlimited unit-ball Fourier indicator belongs to $H^s(\mathbb{R}^d)$ for all
$s \in \mathbb{R}$. -/
theorem memEuclidSobolev_fourierInvBallIndicator (d : ℕ) (s : ℝ) :
    MemEuclidSobolev s (fourierInvBallIndicator d) := by
  set ind : EuclideanSpace ℝ (Fin d) → ℂ :=
    Set.indicator (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) (fun _ ↦ (1 : ℂ))
  have hfin : (volume : Measure (EuclideanSpace ℝ (Fin d))) (Metric.closedBall 0 1) ≠ ⊤ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).measure_lt_top.ne
  have hint : Integrable ind volume :=
    memLp_one_iff_integrable.mp
      (memLp_indicator_const 1 measurableSet_closedBall.nullMeasurableSet (1 : ℂ) (Or.inr hfin))
  set hball : MemLp ind 2 volume :=
    memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet (1 : ℂ) (Or.inr hfin)
  set w : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := hball.toLp ind
  have hae : fourierInvBallIndicator d =ᵐ[volume] (𝓕⁻ w : Lp ℂ 2 volume) := by
    refine (Lp.ae_eq_of_toTemperedDistribution_apply_eq (𝓕⁻ w)
      hint.continuous_fourierInv.locallyIntegrable fun φ ↦ ?_).symm
    rw [← Lp.fourierInv_toTemperedDistribution_eq]
    exact Lp.fourierInv_toTemperedDistribution_apply w hint hball.coeFn_toLp φ
  have hmem : MemLp (fourierInvBallIndicator d) 2 volume :=
    (Lp.memLp (𝓕⁻ w : Lp ℂ 2 volume)).ae_eq hae.symm
  refine ⟨hmem, ?_⟩
  rw [euclidSobolevENorm_of_memLp s hmem,
    show hmem.toLp (fourierInvBallIndicator d) = 𝓕⁻ w from Lp.ext (hmem.coeFn_toLp.trans hae),
    fourier_fourierInv_eq]
  have hle : ∀ᵐ ξ : EuclideanSpace ℝ (Fin d),
      ‖((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) • (w : _ → ℂ) ξ‖ ≤ (2 : ℝ) ^ |s / 2| * ‖ind ξ‖ := by
    filter_upwards [hball.coeFn_toLp] with ξ hξ
    rw [hξ]; dsimp only [ind]
    by_cases h : ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
    · have hnorm : ‖ξ‖ ≤ 1 := by simpa using h
      have hrpow : (1 + ‖ξ‖ ^ 2) ^ (s / 2) ≤ (2 : ℝ) ^ |s / 2| :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖ξ‖]) (le_abs_self _)).trans
          (Real.rpow_le_rpow (by positivity) (by nlinarith [norm_nonneg ξ]) (abs_nonneg _))
      simp [Set.indicator_of_mem h, abs_of_pos (by positivity : 0 < (1 + ‖ξ‖ ^ 2) ^ (s / 2)),
        hrpow]
    · simp [Set.indicator_of_notMem h]
  exact (MemLp.of_le_mul hball
    ((continuous_besselWeight (s / 2)).aestronglyMeasurable.smul (Lp.aestronglyMeasurable w))
    hle).eLpNorm_lt_top

/-- Existence of a non-zero element of $H^s(\mathbb{R}^2)$ for every $s \in \mathbb{R}$. -/
theorem exists_memEuclidSobolev (s : ℝ) :
    ∃ F : {F : EuclideanSpace ℝ (Fin 2) → ℂ // ¬ (F =ᵐ[volume] 0)},
      MemEuclidSobolev s F.val :=
  ⟨⟨fourierInvBallIndicator 2, not_ae_eq_zero_fourierInvBallIndicator 2⟩,
    memEuclidSobolev_fourierInvBallIndicator 2 s⟩

/-- Existence of a function failing `MemEuclidSobolev s` on $\mathbb{R}^2$ for every
$s \in \mathbb{R}$. -/
theorem exists_not_memEuclidSobolev (s : ℝ) :
    ∃ F : EuclideanSpace ℝ (Fin 2) → ℂ, ¬ MemEuclidSobolev s F := by
  refine ⟨fun _ ↦ 1, fun h ↦ ?_⟩
  have hmem := h.memLp_two
  rw [memLp_const_iff ENNReal.ofNat_ne_top] at hmem
  rcases hmem with hzero | hfin
  · exact one_ne_zero hzero
  · exact absurd hfin.ne (by simp)

/-- Canonical analytic Gaussian phase-space profile
$g(x, v) = e^{-\pi \lVert v \rVert^2}$ on $\mathbb{T}^d \times \mathbb{R}^d$. -/
noncomputable def phaseSpaceGaussian (d : ℕ) (_ : UnitAddTorus (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2)

@[simp, grind =]
lemma phaseSpaceGaussian_apply (d : ℕ) (x : UnitAddTorus (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    phaseSpaceGaussian d x v = Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2) := rfl

/-- The Gaussian phase-space profile $e^{-\pi \lVert v \rVert^2}$ belongs to the analytic
Gevrey–Sobolev class $\mathcal{F}^{1, 1; 1}(\mathbb{T}^d \times \mathbb{R}^d)$. -/
theorem memGevreySobolev_phaseSpaceGaussian (d : ℕ) :
    MemGevreySobolev 1 1 1 (phaseSpaceGaussian d) := by
  have hg_v : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2)) volume := by
    simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := EuclideanSpace ℝ (Fin d)) (b := Real.pi) (by simpa using Real.pi_pos) 0 0
  have hg_int : Integrable (Function.uncurry (phaseSpaceGaussian d)) (volume.prod volume) :=
    ((integrable_const (1 : ℂ) :
      Integrable (fun _ : UnitAddTorus (Fin d) ↦ (1 : ℂ)) volume).mul_prod
      hg_v).congr (Filter.Eventually.of_forall fun p ↦ by
        simp [Function.uncurry, phaseSpaceGaussian])
  refine ⟨hg_int, ?_⟩
  have hphase0 : ∀ η, phaseFourierTransform (phaseSpaceGaussian d) 0 η =
      Complex.exp (-(Real.pi : ℂ) * (‖η‖ : ℂ) ^ 2) := fun η ↦ by
    unfold phaseFourierTransform
    have h1 : ∀ x : UnitAddTorus (Fin d),
        (∫ v, phaseSpaceGaussian d x v * UnitAddTorus.mFourier (-(0 : Fin d → ℤ)) x *
          Complex.exp (-2 * ↑π * I * ((inner ℝ η v : ℝ) : ℂ))) =
        𝓕 (fun v : EuclideanSpace ℝ (Fin d) ↦
          Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2)) η := fun x ↦ by
      rw [neg_zero, UnitAddTorus.mFourier_zero, one_apply, Real.fourier_eq]
      refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
      dsimp only [phaseSpaceGaussian]
      rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, real_inner_comm]
      push_cast; ring_nf
    simp_rw [h1]
    rw [integral_const, probReal_univ, one_smul, fourier_gaussian_innerProductSpace
      (V := EuclideanSpace ℝ (Fin d)) (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos) η,
      div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), Complex.one_cpow, one_mul]
    congr 1; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  have hphase_ne : ∀ {k : Fin d → ℤ}, k ≠ 0 →
      ∀ η, phaseFourierTransform (phaseSpaceGaussian d) k η = 0 := fun {k} hk η ↦ by
    unfold phaseFourierTransform
    have h1 : (fun x : UnitAddTorus (Fin d) ↦ ∫ v, phaseSpaceGaussian d x v *
        UnitAddTorus.mFourier (-k) x * Complex.exp (-2 * ↑π * I * ((inner ℝ η v : ℝ) : ℂ))) =
        fun x ↦ UnitAddTorus.mFourier (-k) x * ∫ v, phaseSpaceGaussian d 0 v *
          Complex.exp (-2 * ↑π * I * ((inner ℝ η v : ℝ) : ℂ)) := by
      ext x; rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
      dsimp only [phaseSpaceGaussian]; ring
    rw [h1, integral_mul_const, integral_mFourier_neg_eq_zero hk, zero_mul]
  rw [gevreySobolevENorm, tsum_eq_single 0 fun k hk ↦ by simp [hphase_ne hk]]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  have hint_dom : Integrable (fun η : EuclideanSpace ℝ (Fin d) ↦
      Real.exp 2 * Real.exp (-‖η‖ ^ 2)) volume := by
    have hv1 := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := EuclideanSpace ℝ (Fin d)) (b := 1) (by norm_num) 0 0
    simpa [neg_one_mul] using (hv1.norm.congr (Filter.Eventually.of_forall fun η ↦ by
      dsimp only; rw [zero_mul, add_zero, Complex.norm_exp]; simp [sq])).const_mul (Real.exp 2)
  refine ne_of_lt ((lintegral_mono fun η ↦ ENNReal.ofReal_le_ofReal ?_).trans_lt
    hint_dom.lintegral_lt_top)
  rw [hphase0 η, intModeToEuclid_zero, norm_zero, zero_add, sq (0 : ℝ), mul_zero, add_zero,
    Real.rpow_one, Real.rpow_one, show ‖Complex.exp (-(Real.pi : ℂ) * (‖η‖ : ℂ) ^ 2)‖ =
      Real.exp (-Real.pi * ‖η‖ ^ 2) by rw [Complex.norm_exp]; simp [sq],
    ← Real.exp_natCast_mul, Nat.cast_ofNat, ← Real.exp_add]
  refine (mul_le_mul_of_nonneg_left
    (show 1 + ‖η‖ ^ 2 ≤ Real.exp (‖η‖ ^ 2) by linarith [Real.add_one_le_exp (‖η‖ ^ 2)])
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith [Real.two_le_pi, sq_nonneg (‖η‖ - 1), sq_nonneg ‖η‖])

/-- Existence of a non-zero element of the analytic Gevrey–Sobolev space
$\mathcal{F}^{1, 1; 1}(\mathbb{T}^2 \times \mathbb{R}^2)$. -/
theorem exists_memGevreySobolev :
    ∃ g : {g : UnitAddTorus (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ // g 0 0 ≠ 0},
      MemGevreySobolev 1 1 1 g.val :=
  ⟨⟨phaseSpaceGaussian 2, Complex.exp_ne_zero _⟩, memGevreySobolev_phaseSpaceGaussian 2⟩

/-- Existence of a function failing `MemGevreySobolev 1 1 1` on
$\mathbb{T}^2 \times \mathbb{R}^2$. -/
theorem exists_not_memGevreySobolev :
    ∃ g : UnitAddTorus (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ, ¬ MemGevreySobolev 1 1 1 g := by
  refine ⟨fun _ _ ↦ 1, fun h ↦ ?_⟩
  have hint : Integrable (fun _ : UnitAddTorus (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ (1 : ℂ))
      (volume.prod volume) := h.integrable_uncurry
  rw [integrable_const_iff] at hint
  rcases hint with hzero | hfin
  · exact one_ne_zero hzero
  · have htop : (volume.prod volume :
        Measure (UnitAddTorus (Fin 2) × EuclideanSpace ℝ (Fin 2))) Set.univ = ⊤ := by
      rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ]; simp
    exact (measure_lt_top (volume.prod volume) Set.univ).ne htop

end Witnesses

end MeasureTheory
