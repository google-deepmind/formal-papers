module

public import PaperLib.Analysis.Fourier.PeriodicStrip.Plancherel
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Differential Operators, Shear Flows, Sobolev Spaces, and Helmholtz Projections

Differential, Lagrangian, Sobolev, and spectral operator infrastructure on
$\mathbb{T}_{2\pi} \times \mathbb{R}$, building on `Basic` and `Plancherel`.

## Main declarations

* `MeasureTheory.stripLift`, `MeasureTheory.periodic_stripLift`, `MeasureTheory.stripDerivX`,
  `MeasureTheory.stripDerivX_coe`, `MeasureTheory.stripDerivY`, `MeasureTheory.stripXAvg`,
  `MeasureTheory.stripXAvg_eq_intervalIntegral`, `MeasureTheory.stripCircleCoeff_deriv`,
  `MeasureTheory.stripCircleCoeff_deriv_zero`, `MeasureTheory.stripFourier_stripDerivX`,
  `MeasureTheory.stripFourier_stripDerivY`: periodic lift, partial derivatives, $x$-average,
  and Fourier differentiation laws.
* `MeasureTheory.stripShear`, `MeasureTheory.measurePreserving_stripShear_haar`,
  `MeasureTheory.measurePreserving_stripShear_volume`, `MeasureTheory.stripShearPullback`,
  `MeasureTheory.stripFourier_stripShearPullback`, `MeasureTheory.eLpNorm_stripShearPullback`:
  Couette shear flow $(x, y) \mapsto (x + ty, y)$ and its frequency-shift and $L^2$ laws.
* `MeasureTheory.stripBracket`, `MeasureTheory.stripBracket₂`, `MeasureTheory.stripBracket_sub_le`,
  `MeasureTheory.stripBracket_le_sqrt_two_mul`, `MeasureTheory.stripBracket_mul_le`,
  `MeasureTheory.stripBracket₂_sq_le_prod`, `MeasureTheory.sq_add_sq_shear_le`:
  Japanese brackets and Peetre / shear frequency estimates.
* `MeasureTheory.StripAnisoSobolev`, `MeasureTheory.StripSobolev`,
  `MeasureTheory.MemStripAnisoSobolev`, `MeasureTheory.MemStripSobolev`,
  `MeasureTheory.StripAnisoSobolev.toLowerCLM`, `MeasureTheory.StripSobolev.toLowerCLM`,
  `MeasureTheory.StripAnisoSobolev.toStripSobolevCLM`,
  `MeasureTheory.StripSobolev.toStripAnisoSobolevCLM`: Hilbert Sobolev spaces and embeddings.
* `MeasureTheory.stripFreqMultiplierCLM`, `MeasureTheory.IsStripZeroXMean`,
  `MeasureTheory.isStripZeroXMean_of_stripXAvg_eq_zero`, `MeasureTheory.stripHelmholtzQ`,
  `MeasureTheory.stripHelmholtzP`, `MeasureTheory.stripHelmholtzQ_add_stripHelmholtzP`,
  `MeasureTheory.inner_stripHelmholtzQ_stripHelmholtzP`, `MeasureTheory.stripHelmholtzQ_eq_div`,
  `MeasureTheory.stripHelmholtzP_eq_curl`, `MeasureTheory.stripScreenedInvNegLaplacian`:
  multipliers, zero-$x$-mean subspace, Helmholtz decomposition, and screened inverse Laplacian.

## References

* Xueke Pu, Wenli Zhou, Dongfen Bian, *Linear stability analysis of the Couette flow for the 2D
  Euler-Poisson system*, arXiv:2401.17102 (2024) (source licensed under CC0 1.0).
-/

public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal NNReal ComplexConjugate FourierTransform InnerProductSpace Topology

namespace MeasureTheory

private theorem twoPiPosFact : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
private theorem norm_addCircle_fourier (k : ℤ) (x : AddCircle (2 * Real.pi)) :
    ‖AddCircle.fourier k x‖ = 1 := by rw [AddCircle.fourier_apply]; exact Circle.norm_coe _
private theorem norm_cexp_neg_mul_I (y ξ : ℝ) :
    ‖Complex.exp (-(y * ξ : ℂ) * Complex.I)‖ = 1 := by
  rw [show -(y * ξ : ℂ) * Complex.I = ((-(y * ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _
private theorem norm_sq_lp_two_eq_integral {α : Type*} {m : MeasurableSpace α}
    (μ : Measure α) (g : Lp ℂ 2 μ) : ‖g‖ ^ 2 = ∫ x : α, ‖g x‖ ^ 2 ∂μ := by
  have hre : ‖g‖ ^ 2 = RCLike.re ⟪g, g⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner g g)]
  exact integral_congr_ae (.of_forall fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (g x))
private theorem aestronglyMeasurable_stripFreq_of_slices {m : PeriodicStripFreq → ℂ}
    (hm : ∀ k : ℤ, Measurable (fun ξ : ℝ ↦ m (k, ξ))) :
    AEStronglyMeasurable m stripFreqMeasure := by
  rw [stripFreqMeasure_eq_sum, aestronglyMeasurable_sum_measure_iff]
  intro k; rw [(measurableEmbedding_prodMk_left k).aestronglyMeasurable_map_iff]
  exact (hm k).aestronglyMeasurable
private theorem ae_ne_zero_freqSq :
    ∀ᵐ q : PeriodicStripFreq ∂stripFreqMeasure, (q.1 : ℝ) ^ 2 + q.2 ^ 2 ≠ 0 := by
  rw [stripFreqMeasure_eq_sum, Measure.ae_sum_iff]
  intro k; rw [(measurableEmbedding_prodMk_left k).ae_map_iff]
  rcases eq_or_ne k 0 with rfl | hk
  · have h0 : ({ξ : ℝ | ¬((0 : ℤ) : ℝ) ^ 2 + ξ ^ 2 ≠ 0} : Set ℝ) = {0} := by ext ξ; simp
    exact ae_iff.mpr (by rw [h0]; exact measure_singleton 0)
  · exact .of_forall fun ξ ↦ by
      have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hk)
      linarith [sq_nonneg ξ]

section PeriodicLiftAndDerivatives

/-- Lift of `f : PeriodicStrip → E` to `ℝ → ℝ → E` via the $2\pi$-periodic quotient map. -/
@[expose] def stripLift {E : Type*} (f : PeriodicStrip → E) (x y : ℝ) : E :=
  f ((x : AddCircle (2 * Real.pi)), y)
theorem stripLift_def {E : Type*} (f : PeriodicStrip → E) :
    stripLift f = fun (x y : ℝ) ↦ f ((x : AddCircle (2 * Real.pi)), y) := rfl
@[simp, grind =] theorem stripLift_apply {E : Type*} (f : PeriodicStrip → E) (x y : ℝ) :
    stripLift f x y = f ((x : AddCircle (2 * Real.pi)), y) := rfl
theorem periodic_stripLift {E : Type*} (f : PeriodicStrip → E) (y : ℝ) :
    Function.Periodic (fun x : ℝ ↦ stripLift f x y) (2 * Real.pi) := fun x ↦ by
  simp only [stripLift_apply]; congr 2; exact AddCircle.coe_add_period (2 * Real.pi) x

/-- Periodic ($x$-direction) partial derivative on `PeriodicStrip`. -/
@[expose] def stripDerivX {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : PeriodicStrip → E) (p : PeriodicStrip) : E :=
  deriv (fun s : ℝ ↦ f (p.1 + (s : AddCircle (2 * Real.pi)), p.2)) 0
theorem stripDerivX_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : PeriodicStrip → E) : stripDerivX f =
      fun p ↦ deriv (fun s : ℝ ↦ f (p.1 + (s : AddCircle (2 * Real.pi)), p.2)) 0 := rfl
@[simp, grind =] theorem stripDerivX_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : PeriodicStrip → E) (p : PeriodicStrip) :
    stripDerivX f p = deriv (fun s : ℝ ↦ f (p.1 + (s : AddCircle (2 * Real.pi)), p.2)) 0 := rfl
theorem stripDerivX_coe {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : PeriodicStrip → E) (x y : ℝ) :
    stripDerivX f ((x : AddCircle (2 * Real.pi)), y) = deriv (fun u : ℝ ↦ stripLift f u y) x := by
  rw [stripDerivX_apply]
  have hfun : (fun s : ℝ ↦ f ((x : AddCircle (2 * Real.pi)) + (s : AddCircle (2 * Real.pi)), y)) =
      fun s ↦ stripLift f (x + s) y := by ext s; simp [stripLift_apply, QuotientAddGroup.mk_add]
  rw [hfun]; simpa using deriv_comp_const_add (fun u : ℝ ↦ stripLift f u y) x 0

/-- Vertical ($y$-direction) partial derivative on `PeriodicStrip`. -/
@[expose] def stripDerivY {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : PeriodicStrip → E) (p : PeriodicStrip) : E := deriv (fun y' : ℝ ↦ f (p.1, y')) p.2
theorem stripDerivY_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : PeriodicStrip → E) : stripDerivY f = fun p ↦ deriv (fun y' : ℝ ↦ f (p.1, y')) p.2 := rfl
@[simp, grind =] theorem stripDerivY_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : PeriodicStrip → E) (p : PeriodicStrip) :
    stripDerivY f p = deriv (fun y' : ℝ ↦ f (p.1, y')) p.2 := rfl

/-- Circle-slice $x$-average of a complex function on `PeriodicStrip`. -/
@[expose] def stripXAvg (f : PeriodicStrip → ℂ) (y : ℝ) : ℂ :=
  stripCircleCoeff (fun x ↦ f (x, y)) 0
theorem stripXAvg_def (f : PeriodicStrip → ℂ) :
    stripXAvg f = fun y ↦ stripCircleCoeff (fun x ↦ f (x, y)) 0 := rfl
@[simp, grind =] theorem stripXAvg_apply (f : PeriodicStrip → ℂ) (y : ℝ) :
    stripXAvg f y = stripCircleCoeff (fun x ↦ f (x, y)) 0 := rfl
theorem stripXAvg_eq_intervalIntegral (f : PeriodicStrip → ℂ) (y : ℝ) :
    stripXAvg f y =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ x in (0 : ℝ)..(2 * Real.pi), stripLift f x y := by
  rw [stripXAvg_apply, stripCircleCoeff_eq_intervalIntegral]
  congr 1; exact intervalIntegral.integral_congr fun x _ ↦ by simp [stripLift_apply]

/-- Fourier differentiation law on `AddCircle (2 * Real.pi)`. -/
theorem stripCircleCoeff_deriv {h : AddCircle (2 * Real.pi) → ℂ}
    (hh : ContDiff ℝ 1 (fun x : ℝ ↦ h (x : AddCircle (2 * Real.pi)))) (k : ℤ) :
    stripCircleCoeff
        (fun x ↦ deriv (fun s : ℝ ↦ h (x + (s : AddCircle (2 * Real.pi)))) 0) k =
      Complex.I * (k : ℂ) * stripCircleCoeff h k := by
  let g : ℝ → ℂ := fun x ↦ h (x : AddCircle (2 * Real.pi))
  let u : ℝ → ℂ := fun x ↦ AddCircle.fourier (-k) (x : AddCircle (2 * Real.pi))
  have hg_deriv : ∀ x : ℝ,
      deriv (fun s : ℝ ↦ h ((x : AddCircle (2 * Real.pi)) + (s : AddCircle (2 * Real.pi)))) 0 =
        deriv g x := fun x ↦ by
    rw [show (fun s : ℝ ↦ h ((x : AddCircle (2 * Real.pi)) + (s : AddCircle (2 * Real.pi)))) =
      fun s ↦ g (x + s) from funext fun s ↦ by simp [g, QuotientAddGroup.mk_add]]
    simpa using deriv_comp_const_add g x 0
  have hu_deriv : ∀ x : ℝ, HasDerivAt u (-Complex.I * (k : ℂ) * u x) x := fun x ↦ by
    have hd := AddCircle.hasDerivAt_fourier_neg (2 * Real.pi) k x
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hcoeff : -2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / ((2 * Real.pi : ℝ) : ℂ) *
        AddCircle.fourier (-k) (x : AddCircle (2 * Real.pi)) = -Complex.I * (k : ℂ) * u x := by
      dsimp only [u]; push_cast; field_simp [hpi]
    rwa [hcoeff] at hd
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ ↦ hu_deriv x) (fun x _ ↦ (hh.differentiable one_ne_zero x).hasDerivAt)
    ((Continuous.mul continuous_const ((AddCircle.fourier (-k)).continuous.comp
      (AddCircle.continuous_mk' _))).intervalIntegrable 0 (2 * Real.pi))
    ((hh.continuous_deriv le_rfl).intervalIntegrable 0 (2 * Real.pi))
  have hbdry : u (2 * Real.pi) * g (2 * Real.pi) - u 0 * g 0 = 0 := by
    have hper : ((2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) = 0 := by simp [AddCircle.coe_period]
    have h0 : ((0 : ℝ) : AddCircle (2 * Real.pi)) = 0 := QuotientAddGroup.mk_zero _
    simp only [u, g, hper, h0, AddCircle.fourier_eval_zero, one_mul, sub_self]
  rw [stripCircleCoeff_eq_intervalIntegral, stripCircleCoeff_eq_intervalIntegral, show
      (∫ x in (0 : ℝ)..(2 * Real.pi), AddCircle.fourier (-k) (x : AddCircle (2 * Real.pi)) *
        deriv (fun s : ℝ ↦ h ((x : AddCircle (2 * Real.pi)) + (s : AddCircle (2 * Real.pi)))) 0) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), u x * deriv g x from
      intervalIntegral.integral_congr fun x _ ↦ by rw [hg_deriv x],
    hibp, hbdry, zero_sub, show (∫ x in (0 : ℝ)..(2 * Real.pi),
      (-Complex.I * (k : ℂ) * u x) * g x) = (-Complex.I * (k : ℂ)) *
        ∫ x in (0 : ℝ)..(2 * Real.pi), u x * g x from by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by ring]
  ring

theorem stripCircleCoeff_deriv_zero {h : AddCircle (2 * Real.pi) → ℂ}
    (hh : ContDiff ℝ 1 (fun x : ℝ ↦ h (x : AddCircle (2 * Real.pi)))) :
    stripCircleCoeff
        (fun x ↦ deriv (fun s : ℝ ↦ h (x + (s : AddCircle (2 * Real.pi)))) 0) 0 = 0 := by
  rw [stripCircleCoeff_deriv hh 0]; simp

/-- Horizontal Fourier differentiation law on `PeriodicStrip`. -/
theorem stripFourier_stripDerivX {f : PeriodicStrip → ℂ} (hf : Integrable f stripVolume)
    (hfx : Integrable (stripDerivX f) stripVolume)
    (hcd : ∀ y : ℝ, ContDiff ℝ 1 (fun x : ℝ ↦ stripLift f x y)) (k : ℤ) (ξ : ℝ) :
    stripFourier (stripDerivX f) k ξ = Complex.I * (k : ℂ) * stripFourier f k ξ := by
  rw [stripFourier_eq_bochnerFourier_stripCircleCoeff hfx k ξ,
    stripFourier_eq_bochnerFourier_stripCircleCoeff hf k ξ,
    show (fun y : ℝ ↦ stripCircleCoeff (fun x ↦ stripDerivX f (x, y)) k) =
      fun y ↦ (Complex.I * (k : ℂ)) * stripCircleCoeff (fun x ↦ f (x, y)) k from
      funext fun y ↦ stripCircleCoeff_deriv (h := fun x ↦ f (x, y)) (hcd y) k,
    bochnerFourier_def, bochnerFourier_def, show
      (∫ y : ℝ, Complex.exp (-(⟪y, ξ⟫_ℝ : ℂ) * Complex.I) •
        ((Complex.I * (k : ℂ)) * stripCircleCoeff (fun x ↦ f (x, y)) k)) = (Complex.I * (k : ℂ)) *
      ∫ y : ℝ, Complex.exp (-(⟪y, ξ⟫_ℝ : ℂ) * Complex.I) •
        stripCircleCoeff (fun x ↦ f (x, y)) k from by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; simp only [smul_eq_mul]; ring),
    Algebra.smul_def, Algebra.smul_def, Complex.coe_algebraMap]; ring

theorem tendsto_zero_atTop_of_contDiff_integrable {g : ℝ → ℂ} (hg : ContDiff ℝ 1 g)
    (hg_int : Integrable g volume) (hg'_int : Integrable (deriv g) volume) :
    Tendsto g atTop (𝓝 0) :=
  tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
    (fun y _ ↦ (hg.differentiable one_ne_zero y).hasDerivAt)
    hg'_int.integrableOn hg_int.integrableOn

theorem tendsto_zero_atBot_of_contDiff_integrable {g : ℝ → ℂ} (hg : ContDiff ℝ 1 g)
    (hg_int : Integrable g volume) (hg'_int : Integrable (deriv g) volume) :
    Tendsto g atBot (𝓝 0) :=
  tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := 0)
    (fun y _ ↦ (hg.differentiable one_ne_zero y).hasDerivAt)
    hg'_int.integrableOn hg_int.integrableOn

/-- 1D Fourier integration by parts on `ℝ`. -/
theorem integral_cexp_neg_mul_I_mul_deriv {g : ℝ → ℂ} (hg : ContDiff ℝ 1 g)
    (hg_int : Integrable g volume) (hg'_int : Integrable (deriv g) volume) (ξ : ℝ) :
    ∫ y : ℝ, Complex.exp (-(y * ξ : ℂ) * Complex.I) * deriv g y =
      Complex.I * (ξ : ℂ) * ∫ y : ℝ, Complex.exp (-(y * ξ : ℂ) * Complex.I) * g y := by
  let u : ℝ → ℂ := fun y ↦ Complex.exp (-(y * ξ : ℂ) * Complex.I)
  let u' : ℝ → ℂ := fun y ↦ -Complex.I * (ξ : ℂ) * u y
  have hu_deriv : ∀ y : ℝ, HasDerivAt u (u' y) y := fun y ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ -(t * (ξ : ℂ)) * Complex.I) (-Complex.I * (ξ : ℂ)) y := by
      have h1 := (((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const (ξ : ℂ)).neg).mul_const
        Complex.I
      simp only [Complex.ofRealCLM_apply] at h1
      convert h1 using 1; simp [Complex.ofReal_one, mul_comm]
    have hd := (Complex.hasDerivAt_exp _).comp y hlin
    rwa [show Complex.exp (-(y * (ξ : ℂ)) * Complex.I) * (-Complex.I * (ξ : ℂ)) = u' y by
      dsimp only [u, u']; ring] at hd
  have htend : ∀ l : Filter ℝ, Tendsto g l (𝓝 0) → Tendsto (u * g) l (𝓝 0) := fun l hl ↦
    tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ by
      rw [Pi.mul_apply, norm_mul, show ‖u y‖ = 1 from norm_cexp_neg_mul_I y ξ, one_mul])
      (tendsto_zero_iff_norm_tendsto_zero.mp hl)
  have hibp := integral_mul_deriv_eq_deriv_mul (fun y _ ↦ hu_deriv y)
    (fun y _ ↦ (hg.differentiable one_ne_zero y).hasDerivAt)
    (hg'_int.bdd_mul (c := 1) (by fun_prop : Continuous u).aestronglyMeasurable
      (.of_forall fun y ↦ by rw [norm_cexp_neg_mul_I]))
    (hg_int.bdd_mul (c := ‖-Complex.I * (ξ : ℂ)‖) (by fun_prop : Continuous u').aestronglyMeasurable
      (.of_forall fun y ↦ by
        rw [show u' y = -Complex.I * (ξ : ℂ) * u y from rfl, norm_mul,
          norm_cexp_neg_mul_I, mul_one]))
    (htend atBot (tendsto_zero_atBot_of_contDiff_integrable hg hg_int hg'_int))
    (htend atTop (tendsto_zero_atTop_of_contDiff_integrable hg hg_int hg'_int))
  change ∫ y : ℝ, u y * deriv g y = _
  rw [hibp, sub_zero, zero_sub, show (∫ y : ℝ, u' y * g y) =
      (-Complex.I * (ξ : ℂ)) * ∫ y : ℝ, u y * g y from by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y ↦ by dsimp only [u']; ring)]
  ring

/-- Vertical Fourier differentiation law on `PeriodicStrip`. -/
theorem stripFourier_stripDerivY {f : PeriodicStrip → ℂ} (hf : Integrable f stripVolume)
    (hfy : Integrable (stripDerivY f) stripVolume)
    (hslice : ∀ x : AddCircle (2 * Real.pi),
      ContDiff ℝ 1 (fun y : ℝ ↦ f (x, y)) ∧ Integrable (fun y : ℝ ↦ f (x, y)) volume ∧
        Integrable (fun y : ℝ ↦ stripDerivY f (x, y)) volume) (k : ℤ) (ξ : ℝ) :
    stripFourier (stripDerivY f) k ξ = Complex.I * (ξ : ℂ) * stripFourier f k ξ := by
  let ker : PeriodicStrip → ℂ := fun p ↦
    AddCircle.fourier (-k) p.1 * Complex.exp (-(p.2 * ξ : ℂ) * Complex.I)
  have hker_cont : Continuous ker :=
    ((AddCircle.fourier (-k)).continuous.comp continuous_fst).mul (by fun_prop)
  have hker_bd : ∀ p : PeriodicStrip, ‖ker p‖ ≤ 1 := fun p ↦ by
    dsimp only [ker]; rw [norm_mul, norm_addCircle_fourier, norm_cexp_neg_mul_I, one_mul]
  rw [stripFourier_def, stripFourier_def]; simp only [smul_eq_mul]
  rw [show (fun p : PeriodicStrip ↦ AddCircle.fourier (-k) p.1 *
      (Complex.exp (-(p.2 * ξ : ℂ) * Complex.I) * stripDerivY f p)) =
      fun p ↦ ker p * stripDerivY f p from funext fun p ↦ by dsimp only [ker]; ring,
    show (fun p : PeriodicStrip ↦ AddCircle.fourier (-k) p.1 *
      (Complex.exp (-(p.2 * ξ : ℂ) * Complex.I) * f p)) =
      fun p ↦ ker p * f p from funext fun p ↦ by dsimp only [ker]; ring,
    integral_stripVolume_prod (hfy.bdd_mul (c := 1) hker_cont.aestronglyMeasurable
      (.of_forall hker_bd)),
    integral_stripVolume_prod (hf.bdd_mul (c := 1) hker_cont.aestronglyMeasurable
      (.of_forall hker_bd))]
  have hinner : ∀ x : AddCircle (2 * Real.pi), (∫ y : ℝ, ker (x, y) * stripDerivY f (x, y)) =
      Complex.I * (ξ : ℂ) * ∫ y : ℝ, ker (x, y) * f (x, y) := fun x ↦ by
    have hx := hslice x
    have hL : (∫ y : ℝ, ker (x, y) * stripDerivY f (x, y)) = AddCircle.fourier (-k) x *
        ∫ y : ℝ, Complex.exp (-(y * ξ : ℂ) * Complex.I) * deriv (fun y' ↦ f (x, y')) y := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun y ↦ by dsimp only [ker, stripDerivY_apply]; ring)
    have hR : (∫ y : ℝ, ker (x, y) * f (x, y)) =
        AddCircle.fourier (-k) x * ∫ y : ℝ, Complex.exp (-(y * ξ : ℂ) * Complex.I) * f (x, y) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun y ↦ by dsimp only [ker]; ring)
    rw [hL, hR, integral_cexp_neg_mul_I_mul_deriv hx.1 hx.2.1 hx.2.2 ξ]; ring
  simp_rw [hinner, integral_const_mul, Complex.real_smul]; ring

end PeriodicLiftAndDerivatives

section ShearFlow

/-- Linear Couette shear flow on `PeriodicStrip`: `(x, y) ↦ (x + t * y, y)`. -/
@[expose] def stripShear (t : ℝ) (p : PeriodicStrip) : PeriodicStrip :=
  (p.1 + ((t * p.2 : ℝ) : AddCircle (2 * Real.pi)), p.2)
theorem stripShear_def (t : ℝ) : stripShear t =
    fun p : PeriodicStrip ↦ (p.1 + ((t * p.2 : ℝ) : AddCircle (2 * Real.pi)), p.2) := rfl
@[simp, grind =] theorem stripShear_apply (t : ℝ) (p : PeriodicStrip) :
    stripShear t p = (p.1 + ((t * p.2 : ℝ) : AddCircle (2 * Real.pi)), p.2) := rfl
theorem stripShear_zero (p : PeriodicStrip) : stripShear 0 p = p := by
  simp [stripShear_apply]
theorem stripShear_add (t₁ t₂ : ℝ) (p : PeriodicStrip) :
    stripShear (t₁ + t₂) p = stripShear t₁ (stripShear t₂ p) := by
  ext
  · simp only [stripShear_apply, add_mul, QuotientAddGroup.mk_add]; abel
  · rfl

/-- Measurable equivalence induced by `stripShear t`. -/
def stripShearEquiv (t : ℝ) : PeriodicStrip ≃ᵐ PeriodicStrip where
  toFun := stripShear t; invFun := stripShear (-t)
  left_inv p := by rw [← stripShear_add, neg_add_cancel, stripShear_zero]
  right_inv p := by rw [← stripShear_add, add_neg_cancel, stripShear_zero]
  measurable_toFun := ((continuous_fst.add ((AddCircle.continuous_mk' _).comp
    (continuous_const.mul continuous_snd))).prodMk continuous_snd).measurable
  measurable_invFun := ((continuous_fst.add ((AddCircle.continuous_mk' _).comp
    (continuous_const.mul continuous_snd))).prodMk continuous_snd).measurable

/-- `stripShear t` preserves `stripHaar`. -/
theorem measurePreserving_stripShear_haar (t : ℝ) :
    MeasurePreserving (stripShear t) stripHaar stripHaar := by
  let _ : Fact (0 < 2 * Real.pi) := twoPiPosFact
  let S : ℝ × AddCircle (2 * Real.pi) → ℝ × AddCircle (2 * Real.pi) :=
    fun q ↦ (q.1, ((t * q.1 : ℝ) : AddCircle (2 * Real.pi)) + q.2)
  have hS_mp : MeasurePreserving S
      ((volume : Measure ℝ).prod (@AddCircle.haarAddCircle (2 * Real.pi) twoPiPosFact))
      ((volume : Measure ℝ).prod (@AddCircle.haarAddCircle (2 * Real.pi) twoPiPosFact)) :=
    (MeasurePreserving.id (volume : Measure ℝ)).skew_product
      (((AddCircle.continuous_mk' _).comp (continuous_const.mul continuous_fst)).add
        continuous_snd).measurable
      (.of_forall fun y ↦ map_add_left_eq_self
        (@AddCircle.haarAddCircle (2 * Real.pi) twoPiPosFact)
        ((t * y : ℝ) : AddCircle (2 * Real.pi)))
  rw [show stripShear t = Prod.swap ∘ S ∘ Prod.swap from by
    ext ⟨x, y⟩ <;> simp [S, stripShear_apply, add_comm], stripHaar_def]
  exact Measure.measurePreserving_swap.comp (hS_mp.comp Measure.measurePreserving_swap)

/-- `stripShear t` preserves `stripVolume`. -/
theorem measurePreserving_stripShear_volume (t : ℝ) :
    MeasurePreserving (stripShear t) stripVolume stripVolume := by
  have h := measurePreserving_stripShear_haar t
  refine ⟨h.measurable, ?_⟩
  rw [stripVolume_def, Measure.map_smul, h.map_eq]
  exact h.measurable.aemeasurable

/-- Lagrangian shear pullback `(stripShearPullback t f) p = f (stripShear t p)`. -/
@[expose] def stripShearPullback {E : Type*} (t : ℝ) (f : PeriodicStrip → E)
    (p : PeriodicStrip) : E := f (stripShear t p)
theorem stripShearPullback_def {E : Type*} (t : ℝ) (f : PeriodicStrip → E) :
    stripShearPullback t f = fun p ↦ f (stripShear t p) := rfl
@[simp, grind =] theorem stripShearPullback_apply {E : Type*} (t : ℝ) (f : PeriodicStrip → E)
    (p : PeriodicStrip) : stripShearPullback t f p = f (stripShear t p) := rfl
@[simp] theorem stripShearPullback_zero {E : Type*} (f : PeriodicStrip → E) :
    stripShearPullback 0 f = f := by ext p; simp [stripShearPullback_apply]
theorem memLp_stripShearPullback {E : Type*} [NormedAddCommGroup E] {f : PeriodicStrip → E}
    {p : ℝ≥0∞} (t : ℝ) (hf : MemLp f p stripVolume) :
    MemLp (stripShearPullback t f) p stripVolume :=
  hf.comp_measurePreserving (measurePreserving_stripShear_volume t)
theorem integrable_stripShearPullback {E : Type*} [NormedAddCommGroup E] {f : PeriodicStrip → E}
    (t : ℝ) (hf : Integrable f stripVolume) : Integrable (stripShearPullback t f) stripVolume :=
  (measurePreserving_stripShear_volume t).integrable_comp_emb
    (stripShearEquiv t).measurableEmbedding |>.mpr hf

private theorem fourier_add_arg (k : ℤ) (a b : AddCircle (2 * Real.pi)) :
    AddCircle.fourier k (a + b) = AddCircle.fourier k a * AddCircle.fourier k b := by
  induction a using QuotientAddGroup.induction_on with | _ x =>
  induction b using QuotientAddGroup.induction_on with | _ y =>
  rw [← QuotientAddGroup.mk_add, AddCircle.fourier_coe_apply, AddCircle.fourier_coe_apply,
    AddCircle.fourier_coe_apply, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Frequency-shearing law for `stripShearPullback`. -/
theorem stripFourier_stripShearPullback {f : PeriodicStrip → ℂ}
    (_hf : Integrable f stripVolume) (t : ℝ) (k : ℤ) (ξ : ℝ) :
    stripFourier (stripShearPullback t f) k ξ = stripFourier f k (ξ - (k : ℝ) * t) := by
  let G : PeriodicStrip → ℂ := fun q ↦
    AddCircle.fourier (-k) q.1 * Complex.exp (-(q.2 * (ξ - (k : ℝ) * t) : ℂ) * Complex.I) • f q
  have hcomp : (fun p : PeriodicStrip ↦ G (stripShear t p)) = fun p : PeriodicStrip ↦
      AddCircle.fourier (-k) p.1 * Complex.exp (-(p.2 * ξ : ℂ) * Complex.I) •
        stripShearPullback t f p := by
    ext p; dsimp only [G, stripShearPullback_apply]; simp only [stripShear_apply, smul_eq_mul]
    rw [fourier_add_arg, show AddCircle.fourier (-k) ((t * p.2 : ℝ) : AddCircle (2 * Real.pi)) =
        Complex.exp (-((k : ℂ) * (t : ℂ) * (p.2 : ℂ)) * Complex.I) from by
      rw [AddCircle.fourier_coe_apply]; congr 1
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp [hpi]]
    rw [show AddCircle.fourier (-k) p.1 *
        Complex.exp (-((k : ℂ) * (t : ℂ) * (p.2 : ℂ)) * Complex.I) *
        (Complex.exp (-(p.2 * (ξ - (k : ℝ) * t) : ℂ) * Complex.I) *
          f (p.1 + ((t * p.2 : ℝ) : AddCircle (2 * Real.pi)), p.2)) =
        AddCircle.fourier (-k) p.1 * ((Complex.exp (-((k : ℂ) * (t : ℂ) * (p.2 : ℂ)) * Complex.I) *
          Complex.exp (-(p.2 * (ξ - (k : ℝ) * t) : ℂ) * Complex.I)) *
          f (p.1 + ((t * p.2 : ℝ) : AddCircle (2 * Real.pi)), p.2)) by ring, ← Complex.exp_add,
      show -((k : ℂ) * (t : ℂ) * (p.2 : ℂ)) * Complex.I +
          -(p.2 * (ξ - (k : ℝ) * t) : ℂ) * Complex.I = -(p.2 * ξ : ℂ) * Complex.I by
        push_cast; ring]
  rw [stripFourier_def, stripFourier_def, ← hcomp,
    (measurePreserving_stripShear_volume t).integral_comp
      (stripShearEquiv t).measurableEmbedding G]
  simp only [G, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_intCast]

/-- Unitary `L²` seminorm invariance under `stripShearPullback`. -/
theorem eLpNorm_stripShearPullback {E : Type*} [NormedAddCommGroup E] {f : PeriodicStrip → E}
    (t : ℝ) (hf : MemLp f 2 stripVolume) :
    eLpNorm (stripShearPullback t f) 2 stripVolume = eLpNorm f 2 stripVolume :=
  eLpNorm_comp_measurePreserving hf.aestronglyMeasurable (measurePreserving_stripShear_volume t)

end ShearFlow

section BracketsAndSobolevSpaces

/-- One-dimensional Japanese bracket `stripBracket a = √(1 + a²)`. -/
@[expose] def stripBracket (a : ℝ) : ℝ := Real.sqrt (1 + a ^ 2)
theorem stripBracket_def (a : ℝ) : stripBracket a = Real.sqrt (1 + a ^ 2) := rfl
@[simp, grind =] theorem stripBracket_apply (a : ℝ) : stripBracket a = Real.sqrt (1 + a ^ 2) := rfl
theorem one_le_stripBracket (a : ℝ) : 1 ≤ stripBracket a := by
  rw [stripBracket_apply, Real.one_le_sqrt]; linarith [sq_nonneg a]
theorem stripBracket_pos (a : ℝ) : 0 < stripBracket a :=
  lt_of_lt_of_le zero_lt_one (one_le_stripBracket a)
theorem stripBracket_neg (a : ℝ) : stripBracket (-a) = stripBracket a := by
  simp [stripBracket_apply]
theorem stripBracket_sq (a : ℝ) : stripBracket a ^ 2 = 1 + a ^ 2 := by
  rw [stripBracket_apply, Real.sq_sqrt (by positivity)]

/-- Two-dimensional Japanese bracket `stripBracket₂ a b = √(1 + a² + b²)`. -/
@[expose] def stripBracket₂ (a b : ℝ) : ℝ := Real.sqrt (1 + a ^ 2 + b ^ 2)
theorem stripBracket₂_def (a b : ℝ) : stripBracket₂ a b = Real.sqrt (1 + a ^ 2 + b ^ 2) := rfl
@[simp, grind =] theorem stripBracket₂_apply (a b : ℝ) :
    stripBracket₂ a b = Real.sqrt (1 + a ^ 2 + b ^ 2) := rfl
theorem one_le_stripBracket₂ (a b : ℝ) : 1 ≤ stripBracket₂ a b := by
  rw [stripBracket₂_apply, Real.one_le_sqrt]; linarith [sq_nonneg a, sq_nonneg b]
theorem stripBracket₂_pos (a b : ℝ) : 0 < stripBracket₂ a b :=
  lt_of_lt_of_le zero_lt_one (one_le_stripBracket₂ a b)
theorem stripBracket₂_sq (a b : ℝ) : stripBracket₂ a b ^ 2 = 1 + a ^ 2 + b ^ 2 := by
  rw [stripBracket₂_apply, Real.sq_sqrt (by positivity)]
theorem stripBracket_le_stripBracket₂_left (a b : ℝ) : stripBracket a ≤ stripBracket₂ a b :=
  Real.sqrt_le_sqrt (by linarith [sq_nonneg b])
theorem stripBracket_le_stripBracket₂_right (a b : ℝ) : stripBracket b ≤ stripBracket₂ a b :=
  Real.sqrt_le_sqrt (by linarith [sq_nonneg a])

/-- Peetre's inequality: `stripBracket (b - a) ≤ √2 * stripBracket a * stripBracket b`. -/
theorem stripBracket_sub_le (a b : ℝ) :
    stripBracket (b - a) ≤ Real.sqrt 2 * stripBracket a * stripBracket b := by
  have hnonneg : 0 ≤ Real.sqrt 2 * stripBracket a * stripBracket b :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (stripBracket_pos _).le) (stripBracket_pos _).le
  rw [← sq_le_sq₀ (stripBracket_pos _).le hnonneg, stripBracket_sq, mul_pow, mul_pow,
    Real.sq_sqrt (by positivity), stripBracket_sq, stripBracket_sq]
  nlinarith [sq_nonneg (a + b), sq_nonneg (a * b)]

theorem stripBracket_le_sqrt_two_mul {k : ℤ} (_hk : k ≠ 0) (t ξ : ℝ) :
    stripBracket t ≤ Real.sqrt 2 * stripBracket (ξ / (k : ℝ) - t) * stripBracket (ξ / (k : ℝ)) := by
  simpa [sub_sub_cancel] using stripBracket_sub_le (ξ / (k : ℝ) - t) (ξ / (k : ℝ))

theorem stripBracket_mul_le {k : ℤ} (_hk : k ≠ 0) (t ξ : ℝ) :
    stripBracket ((k : ℝ) * t) ≤
      Real.sqrt 2 * stripBracket (ξ - (k : ℝ) * t) * stripBracket ξ := by
  simpa [sub_sub_cancel] using stripBracket_sub_le (ξ - (k : ℝ) * t) ξ

theorem stripBracket₂_sq_le_prod (a b : ℝ) :
    stripBracket₂ a b ^ 2 ≤ stripBracket a ^ 2 * stripBracket b ^ 2 := by
  rw [stripBracket₂_sq, stripBracket_sq, stripBracket_sq]; nlinarith [sq_nonneg (a * b)]

theorem sq_add_sq_shear_le (k : ℤ) (t ξ : ℝ) :
    (k : ℝ) ^ 2 + (ξ - (k : ℝ) * t) ^ 2 ≤
      2 * stripBracket t ^ 2 * stripBracket₂ (k : ℝ) ξ ^ 2 := by
  rw [stripBracket_sq, stripBracket₂_sq]; nlinarith [sq_nonneg (ξ + (k : ℝ) * t), sq_nonneg t]

private theorem norm_mul_le_norm_smul (a : ℂ) {C : ℝ} (hC : 0 ≤ C) (ha : ‖a‖ ≤ C) (z : ℂ) :
    ‖a * z‖ ≤ ‖C • z‖ := by
  rw [norm_mul, norm_smul, Real.norm_of_nonneg hC]
  exact mul_le_mul_of_nonneg_right ha (norm_nonneg z)

private theorem memLp_freqMul (m : PeriodicStripFreq → ℂ)
    (hm_meas : AEStronglyMeasurable m stripFreqMeasure)
    {C : ℝ} (hC : 0 ≤ C) (hm_bd : ∀ᵐ q ∂stripFreqMeasure, ‖m q‖ ≤ C)
    (v : Lp ℂ 2 stripFreqMeasure) :
    MemLp (fun q : PeriodicStripFreq ↦ m q * v q) 2 stripFreqMeasure :=
  ((Lp.memLp v).const_smul C).mono (hm_meas.mul (Lp.aestronglyMeasurable v))
    (hm_bd.mono fun q hq ↦ norm_mul_le_norm_smul (m q) hC hq (v q))

private def stripFreqMulLpCLM (m : PeriodicStripFreq → ℂ)
    (hm_meas : AEStronglyMeasurable m stripFreqMeasure)
    {C : ℝ} (hC : 0 ≤ C) (hm_bd : ∀ᵐ q ∂stripFreqMeasure, ‖m q‖ ≤ C) :
    Lp ℂ 2 stripFreqMeasure →L[ℂ] Lp ℂ 2 stripFreqMeasure :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ (memLp_freqMul m hm_meas hC hm_bd v).toLp (fun q ↦ m q * v q)
      map_add' := fun v₁ v₂ ↦ Lp.ext <| by
        filter_upwards [(memLp_freqMul m hm_meas hC hm_bd (v₁ + v₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_freqMul m hm_meas hC hm_bd v₁).toLp _)
            ((memLp_freqMul m hm_meas hC hm_bd v₂).toLp _),
          (memLp_freqMul m hm_meas hC hm_bd v₁).coeFn_toLp,
          (memLp_freqMul m hm_meas hC hm_bd v₂).coeFn_toLp, Lp.coeFn_add v₁ v₂] with
          q h0 h1 h2 h3 h4
        rw [h0, h1, Pi.add_apply, h2, h3, h4, Pi.add_apply, mul_add]
      map_smul' := fun c v ↦ Lp.ext <| by
        filter_upwards [(memLp_freqMul m hm_meas hC hm_bd (c • v)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_freqMul m hm_meas hC hm_bd v).toLp _),
          (memLp_freqMul m hm_meas hC hm_bd v).coeFn_toLp, Lp.coeFn_smul c v] with q h0 h1 h2 h3
        rw [RingHom.id_apply, h0, h1, Pi.smul_apply, smul_eq_mul, h2, h3, Pi.smul_apply,
          smul_eq_mul, mul_left_comm] }
    C fun v ↦ by
      change ‖(memLp_freqMul m hm_meas hC hm_bd v).toLp (fun q ↦ m q * v q)‖ ≤ C * ‖v‖
      rw [Lp.norm_def, Lp.norm_def,
        eLpNorm_congr_ae (memLp_freqMul m hm_meas hC hm_bd v).coeFn_toLp]
      have hsmul : eLpNorm (fun q : PeriodicStripFreq ↦ C • v q) 2 stripFreqMeasure =
          ENNReal.ofReal C * eLpNorm v 2 stripFreqMeasure := by
        rw [show (fun q : PeriodicStripFreq ↦ C • v q) = C • ⇑v from rfl,
          eLpNorm_const_smul, Real.eNorm_eq_ofReal hC]
      have hle' := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top v))
        (hsmul ▸ eLpNorm_mono_ae (hm_meas.mul (Lp.aestronglyMeasurable v))
          (hm_bd.mono fun q hq ↦ norm_mul_le_norm_smul (m q) hC hq (v q)))
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at hle'

private theorem coeFn_stripFreqMulLpCLM (m : PeriodicStripFreq → ℂ)
    (hm_meas : AEStronglyMeasurable m stripFreqMeasure)
    {C : ℝ} (hC : 0 ≤ C) (hm_bd : ∀ᵐ q ∂stripFreqMeasure, ‖m q‖ ≤ C)
    (v : Lp ℂ 2 stripFreqMeasure) :
    (⇑(stripFreqMulLpCLM m hm_meas hC hm_bd v) : PeriodicStripFreq → ℂ) =ᵐ[stripFreqMeasure]
      fun q ↦ m q * v q := (memLp_freqMul m hm_meas hC hm_bd v).coeFn_toLp

private theorem norm_stripFreqMulLpCLM_le (m : PeriodicStripFreq → ℂ)
    (hm_meas : AEStronglyMeasurable m stripFreqMeasure)
    {C : ℝ} (hC : 0 ≤ C) (hm_bd : ∀ᵐ q ∂stripFreqMeasure, ‖m q‖ ≤ C)
    (v : Lp ℂ 2 stripFreqMeasure) : ‖stripFreqMulLpCLM m hm_meas hC hm_bd v‖ ≤ C * ‖v‖ :=
  ((stripFreqMulLpCLM m hm_meas hC hm_bd).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ hC _) (norm_nonneg v))

/-- Anisotropic Fourier weight `⟨k⟩^r ⟨ξ⟩^s` on `PeriodicStripFreq = ℤ × ℝ`. -/
@[expose] def stripAnisoWeight (r s : ℝ) (q : PeriodicStripFreq) : ℝ :=
  stripBracket (q.1 : ℝ) ^ r * stripBracket q.2 ^ s
theorem stripAnisoWeight_def (r s : ℝ) (q : PeriodicStripFreq) :
    stripAnisoWeight r s q = stripBracket (q.1 : ℝ) ^ r * stripBracket q.2 ^ s := rfl
theorem stripAnisoWeight_pos (r s : ℝ) (q : PeriodicStripFreq) : 0 < stripAnisoWeight r s q :=
  mul_pos (Real.rpow_pos_of_pos (stripBracket_pos _) _)
    (Real.rpow_pos_of_pos (stripBracket_pos _) _)
private theorem stripAnisoWeight_sq (r s : ℝ) (q : PeriodicStripFreq) :
    stripAnisoWeight r s q ^ 2 = (1 + (q.1 : ℝ) ^ 2) ^ r * (1 + q.2 ^ 2) ^ s := by
  have hsq : ∀ (a x : ℝ), (Real.sqrt (1 + a ^ 2) ^ x) ^ 2 = (1 + a ^ 2) ^ x := fun a x ↦ by
    have ha : 0 ≤ 1 + a ^ 2 := by positivity
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ha, ← Real.rpow_natCast, ← Real.rpow_mul ha]
    congr 1; ring
  rw [stripAnisoWeight_def, mul_pow, stripBracket_apply, stripBracket_apply, hsq, hsq]

/-- Isotropic Fourier weight `(1 + k² + ξ²)^{s/2}` on `PeriodicStripFreq = ℤ × ℝ`. -/
@[expose] def stripIsoWeight (s : ℝ) (q : PeriodicStripFreq) : ℝ :=
  stripBracket₂ (q.1 : ℝ) q.2 ^ s
theorem stripIsoWeight_def (s : ℝ) (q : PeriodicStripFreq) :
    stripIsoWeight s q = stripBracket₂ (q.1 : ℝ) q.2 ^ s := rfl
theorem stripIsoWeight_pos (s : ℝ) (q : PeriodicStripFreq) : 0 < stripIsoWeight s q :=
  Real.rpow_pos_of_pos (stripBracket₂_pos _ _) _
private theorem stripIsoWeight_sq (s : ℝ) (q : PeriodicStripFreq) :
    stripIsoWeight s q ^ 2 = (1 + (q.1 : ℝ) ^ 2 + q.2 ^ 2) ^ s := by
  have ha : 0 ≤ 1 + (q.1 : ℝ) ^ 2 + q.2 ^ 2 := by positivity
  rw [stripIsoWeight_def, stripBracket₂_apply, Real.sqrt_eq_rpow, ← Real.rpow_mul ha,
    ← Real.rpow_natCast, ← Real.rpow_mul ha]; congr 1; ring

private theorem continuous_stripAnisoWeight_slice (r s : ℝ) (k : ℤ) :
    Continuous (fun ξ : ℝ ↦ stripAnisoWeight r s (k, ξ)) := by
  change Continuous (fun ξ : ℝ ↦ stripBracket (k : ℝ) ^ r * Real.sqrt (1 + ξ ^ 2) ^ s)
  exact continuous_const.mul ((Real.continuous_sqrt.comp (by fun_prop)).rpow_const
    fun ξ ↦ Or.inl (Real.sqrt_pos.mpr (by positivity)).ne')
private theorem continuous_stripIsoWeight_slice (s : ℝ) (k : ℤ) :
    Continuous (fun ξ : ℝ ↦ stripIsoWeight s (k, ξ)) := by
  change Continuous (fun ξ : ℝ ↦ Real.sqrt (1 + (k : ℝ) ^ 2 + ξ ^ 2) ^ s)
  exact (Real.continuous_sqrt.comp (by fun_prop)).rpow_const
    fun ξ ↦ Or.inl (Real.sqrt_pos.mpr (by positivity)).ne'

private theorem aesm_weightRatio {w₁ w₂ : PeriodicStripFreq → ℝ}
    (h1 : ∀ k : ℤ, Continuous (fun ξ : ℝ ↦ w₁ (k, ξ)))
    (h2 : ∀ k : ℤ, Continuous (fun ξ : ℝ ↦ w₂ (k, ξ))) (h2_pos : ∀ q, 0 < w₂ q) :
    AEStronglyMeasurable (fun q : PeriodicStripFreq ↦ ((w₁ q / w₂ q : ℝ) : ℂ)) stripFreqMeasure :=
  aestronglyMeasurable_stripFreq_of_slices fun k ↦
    (Complex.continuous_ofReal.comp ((h1 k).div (h2 k) fun ξ ↦ (h2_pos (k, ξ)).ne')).measurable
private theorem bd_weightRatio {w₁ w₂ : PeriodicStripFreq → ℝ}
    (h1_pos : ∀ q, 0 < w₁ q) (h2_pos : ∀ q, 0 < w₂ q) (hle : ∀ q, w₁ q ≤ w₂ q) :
    ∀ᵐ q ∂stripFreqMeasure, ‖((w₁ q / w₂ q : ℝ) : ℂ)‖ ≤ 1 := .of_forall fun q ↦ by
  rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (h1_pos q).le (h2_pos q).le)]
  exact (div_le_one (h2_pos q)).mpr (hle q)

private def weightedMulLpCLM {w₁ w₂ : PeriodicStripFreq → ℝ}
    (h1 : ∀ k : ℤ, Continuous (fun ξ : ℝ ↦ w₁ (k, ξ)))
    (h2 : ∀ k : ℤ, Continuous (fun ξ : ℝ ↦ w₂ (k, ξ)))
    (h1_pos : ∀ q, 0 < w₁ q) (h2_pos : ∀ q, 0 < w₂ q) (hle : ∀ q, w₁ q ≤ w₂ q) :
    Lp ℂ 2 stripFreqMeasure →L[ℂ] Lp ℂ 2 stripFreqMeasure :=
  stripFreqMulLpCLM _ (aesm_weightRatio h1 h2 h2_pos) zero_le_one
    (bd_weightRatio h1_pos h2_pos hle)

private def weightedSobolevCLM {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (e₁ : E₁ ≃ₗᵢ[ℂ] Lp ℂ 2 stripFreqMeasure) (e₂ : E₂ ≃ₗᵢ[ℂ] Lp ℂ 2 stripFreqMeasure)
    {w₁ w₂ : PeriodicStripFreq → ℝ} (h1 : ∀ k : ℤ, Continuous (fun ξ : ℝ ↦ w₁ (k, ξ)))
    (h2 : ∀ k : ℤ, Continuous (fun ξ : ℝ ↦ w₂ (k, ξ)))
    (h1_pos : ∀ q, 0 < w₁ q) (h2_pos : ∀ q, 0 < w₂ q) (hle : ∀ q, w₁ q ≤ w₂ q) :
    E₁ →L[ℂ] E₂ :=
  e₂.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((weightedMulLpCLM h1 h2 h1_pos h2_pos hle).comp e₁.toLinearIsometry.toContinuousLinearMap)

private theorem norm_weightedSobolevCLM_le {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    {e₁ : E₁ ≃ₗᵢ[ℂ] Lp ℂ 2 stripFreqMeasure} {e₂ : E₂ ≃ₗᵢ[ℂ] Lp ℂ 2 stripFreqMeasure}
    {w₁ w₂ : PeriodicStripFreq → ℝ} {h1 : ∀ k : ℤ, Continuous (fun ξ : ℝ ↦ w₁ (k, ξ))}
    {h2 : ∀ k : ℤ, Continuous (fun ξ : ℝ ↦ w₂ (k, ξ))}
    {h1_pos : ∀ q, 0 < w₁ q} {h2_pos : ∀ q, 0 < w₂ q} {hle : ∀ q, w₁ q ≤ w₂ q} (u : E₁) :
    ‖weightedSobolevCLM e₁ e₂ h1 h2 h1_pos h2_pos hle u‖ ≤ ‖u‖ := by
  change ‖e₂.symm (weightedMulLpCLM h1 h2 h1_pos h2_pos hle (e₁ u))‖ ≤ ‖u‖
  rw [e₂.symm.norm_map, ← e₁.norm_map u]
  exact (norm_stripFreqMulLpCLM_le _ (aesm_weightRatio h1 h2 h2_pos) zero_le_one
    (bd_weightRatio h1_pos h2_pos hle) (e₁ u)).trans_eq (one_mul _)

/-- **Anisotropic periodic-strip Sobolev space** $H^{r, s}(\mathbb{T}_{2\pi} \times \mathbb{R})$. -/
@[ext] structure StripAnisoSobolev (r s : ℝ) where
  /-- Weighted frequency-side `L²` profile `⟨k⟩^r ⟨ξ⟩^s û(k, ξ)`. -/
  weighted : Lp ℂ 2 stripFreqMeasure

namespace StripAnisoSobolev

theorem weighted_injective {r s : ℝ} : Function.Injective
    (StripAnisoSobolev.weighted : StripAnisoSobolev r s → Lp ℂ 2 stripFreqMeasure) :=
  fun _ _ h ↦ StripAnisoSobolev.ext h
instance instZero (r s : ℝ) : Zero (StripAnisoSobolev r s) := ⟨⟨0⟩⟩
instance instAdd (r s : ℝ) : Add (StripAnisoSobolev r s) := ⟨fun u v ↦ ⟨u.weighted + v.weighted⟩⟩
instance instNeg (r s : ℝ) : Neg (StripAnisoSobolev r s) := ⟨fun u ↦ ⟨-u.weighted⟩⟩
instance instSub (r s : ℝ) : Sub (StripAnisoSobolev r s) := ⟨fun u v ↦ ⟨u.weighted - v.weighted⟩⟩
instance instSMulNat (r s : ℝ) : SMul ℕ (StripAnisoSobolev r s) := ⟨fun n u ↦ ⟨n • u.weighted⟩⟩
instance instSMulInt (r s : ℝ) : SMul ℤ (StripAnisoSobolev r s) := ⟨fun n u ↦ ⟨n • u.weighted⟩⟩
instance instSMulComplex (r s : ℝ) : SMul ℂ (StripAnisoSobolev r s) := ⟨fun c u ↦ ⟨c • u.weighted⟩⟩
instance instAddCommGroup (r s : ℝ) : AddCommGroup (StripAnisoSobolev r s) :=
  weighted_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance instModuleComplex (r s : ℝ) : Module ℂ (StripAnisoSobolev r s) :=
  weighted_injective.module ℂ ⟨⟨weighted, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl
/-- Linear equivalence `StripAnisoSobolev r s ≃ₗ[ℂ] Lp ℂ 2 stripFreqMeasure`. -/
@[expose] def toWeightedLinearEquiv (r s : ℝ) :
    StripAnisoSobolev r s ≃ₗ[ℂ] Lp ℂ 2 stripFreqMeasure where
  toFun := weighted; map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun x := ⟨x⟩; left_inv _ := rfl; right_inv _ := rfl
instance instNormedAddCommGroup (r s : ℝ) : NormedAddCommGroup (StripAnisoSobolev r s) :=
  NormedAddCommGroup.induced _ _
    (toWeightedLinearEquiv r s) (toWeightedLinearEquiv r s).injective
instance instInnerProductSpace (r s : ℝ) : InnerProductSpace ℂ (StripAnisoSobolev r s) :=
  InnerProductSpace.induced (toWeightedLinearEquiv r s)
/-- Unitary identification `StripAnisoSobolev r s ≃ₗᵢ[ℂ] Lp ℂ 2 stripFreqMeasure`. -/
@[expose] def toWeighted (r s : ℝ) : StripAnisoSobolev r s ≃ₗᵢ[ℂ] Lp ℂ 2 stripFreqMeasure where
  toLinearEquiv := toWeightedLinearEquiv r s; norm_map' _ := rfl
@[simp] theorem toWeighted_apply {r s : ℝ} (u : StripAnisoSobolev r s) :
    toWeighted r s u = u.weighted := rfl
@[simp] theorem toWeighted_symm_apply {r s : ℝ} (v : Lp ℂ 2 stripFreqMeasure) :
    (toWeighted r s).symm v = ⟨v⟩ := rfl
instance instCompleteSpace (r s : ℝ) : CompleteSpace (StripAnisoSobolev r s) :=
  (toWeighted r s).toIsometryEquiv.completeSpace_iff.2 inferInstance
theorem norm_def {r s : ℝ} (u : StripAnisoSobolev r s) : ‖u‖ = ‖u.weighted‖ := rfl
theorem norm_sq_eq_integral {r s : ℝ} (u : StripAnisoSobolev r s) :
    ‖u‖ ^ 2 = ∫ q : PeriodicStripFreq, ‖u.weighted q‖ ^ 2 ∂stripFreqMeasure :=
  norm_sq_lp_two_eq_integral stripFreqMeasure u.weighted
theorem norm_sq_eq_tsum {r s : ℝ} (u : StripAnisoSobolev r s) :
    ‖u‖ ^ 2 = ∑' k : ℤ, ∫ ξ : ℝ, ‖u.weighted (k, ξ)‖ ^ 2 := by
  rw [norm_sq_eq_integral]
  exact integral_stripFreqMeasure_eq_tsum
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u.weighted)).mp (Lp.memLp _))

/-- Contractive inclusion `StripAnisoSobolev r₂ s₂ →L[ℂ] StripAnisoSobolev r₁ s₁`. -/
def toLowerCLM {r₁ r₂ s₁ s₂ : ℝ} (hr : r₁ ≤ r₂) (hs : s₁ ≤ s₂) :
    StripAnisoSobolev r₂ s₂ →L[ℂ] StripAnisoSobolev r₁ s₁ :=
  weightedSobolevCLM (toWeighted r₂ s₂) (toWeighted r₁ s₁)
    (continuous_stripAnisoWeight_slice r₁ s₁) (continuous_stripAnisoWeight_slice r₂ s₂)
    (stripAnisoWeight_pos r₁ s₁) (stripAnisoWeight_pos r₂ s₂) fun _ ↦ mul_le_mul
      (Real.rpow_le_rpow_of_exponent_le (one_le_stripBracket _) hr)
      (Real.rpow_le_rpow_of_exponent_le (one_le_stripBracket _) hs)
      (Real.rpow_nonneg (stripBracket_pos _).le _) (Real.rpow_nonneg (stripBracket_pos _).le _)

theorem norm_toLowerCLM_le {r₁ r₂ s₁ s₂ : ℝ} (hr : r₁ ≤ r₂) (hs : s₁ ≤ s₂)
    (u : StripAnisoSobolev r₂ s₂) : ‖toLowerCLM hr hs u‖ ≤ ‖u‖ :=
  norm_weightedSobolevCLM_le u

/-- Unitary equivalence `StripAnisoSobolev 0 0 ≃ₗᵢ[ℂ] Lp ℂ 2 stripVolume`. -/
def toL2Equiv : StripAnisoSobolev 0 0 ≃ₗᵢ[ℂ] Lp ℂ 2 stripVolume :=
  (toWeighted 0 0).trans stripPlancherelEquiv.symm

end StripAnisoSobolev

/-- Isotropic periodic-strip Sobolev space $H^s(\mathbb{T}_{2\pi} \times \mathbb{R})$. -/
@[ext] structure StripSobolev (s : ℝ) where
  /-- Weighted frequency-side `L²` profile `(1 + k² + ξ²)^{s/2} û(k, ξ)`. -/
  weighted : Lp ℂ 2 stripFreqMeasure

namespace StripSobolev

theorem weighted_injective {s : ℝ} :
    Function.Injective (StripSobolev.weighted : StripSobolev s → Lp ℂ 2 stripFreqMeasure) :=
  fun _ _ h ↦ StripSobolev.ext h
instance instZero (s : ℝ) : Zero (StripSobolev s) := ⟨⟨0⟩⟩
instance instAdd (s : ℝ) : Add (StripSobolev s) := ⟨fun u v ↦ ⟨u.weighted + v.weighted⟩⟩
instance instNeg (s : ℝ) : Neg (StripSobolev s) := ⟨fun u ↦ ⟨-u.weighted⟩⟩
instance instSub (s : ℝ) : Sub (StripSobolev s) := ⟨fun u v ↦ ⟨u.weighted - v.weighted⟩⟩
instance instSMulNat (s : ℝ) : SMul ℕ (StripSobolev s) := ⟨fun n u ↦ ⟨n • u.weighted⟩⟩
instance instSMulInt (s : ℝ) : SMul ℤ (StripSobolev s) := ⟨fun n u ↦ ⟨n • u.weighted⟩⟩
instance instSMulComplex (s : ℝ) : SMul ℂ (StripSobolev s) := ⟨fun c u ↦ ⟨c • u.weighted⟩⟩
instance instAddCommGroup (s : ℝ) : AddCommGroup (StripSobolev s) :=
  weighted_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance instModuleComplex (s : ℝ) : Module ℂ (StripSobolev s) :=
  weighted_injective.module ℂ ⟨⟨weighted, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl
/-- Linear equivalence `StripSobolev s ≃ₗ[ℂ] Lp ℂ 2 stripFreqMeasure`. -/
@[expose] def toWeightedLinearEquiv (s : ℝ) :
    StripSobolev s ≃ₗ[ℂ] Lp ℂ 2 stripFreqMeasure where
  toFun := weighted; map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun x := ⟨x⟩; left_inv _ := rfl; right_inv _ := rfl
instance instNormedAddCommGroup (s : ℝ) : NormedAddCommGroup (StripSobolev s) :=
  NormedAddCommGroup.induced _ _
    (toWeightedLinearEquiv s) (toWeightedLinearEquiv s).injective
instance instInnerProductSpace (s : ℝ) : InnerProductSpace ℂ (StripSobolev s) :=
  InnerProductSpace.induced (toWeightedLinearEquiv s)
/-- Unitary identification `StripSobolev s ≃ₗᵢ[ℂ] Lp ℂ 2 stripFreqMeasure`. -/
@[expose] def toWeighted (s : ℝ) : StripSobolev s ≃ₗᵢ[ℂ] Lp ℂ 2 stripFreqMeasure where
  toLinearEquiv := toWeightedLinearEquiv s; norm_map' _ := rfl
@[simp] theorem toWeighted_apply {s : ℝ} (u : StripSobolev s) : toWeighted s u = u.weighted := rfl
@[simp] theorem toWeighted_symm_apply {s : ℝ} (v : Lp ℂ 2 stripFreqMeasure) :
    (toWeighted s).symm v = ⟨v⟩ := rfl
instance instCompleteSpace (s : ℝ) : CompleteSpace (StripSobolev s) :=
  (toWeighted s).toIsometryEquiv.completeSpace_iff.2 inferInstance
theorem norm_def {s : ℝ} (u : StripSobolev s) : ‖u‖ = ‖u.weighted‖ := rfl
theorem norm_sq_eq_integral {s : ℝ} (u : StripSobolev s) :
    ‖u‖ ^ 2 = ∫ q : PeriodicStripFreq, ‖u.weighted q‖ ^ 2 ∂stripFreqMeasure :=
  norm_sq_lp_two_eq_integral stripFreqMeasure u.weighted
theorem norm_sq_eq_tsum {s : ℝ} (u : StripSobolev s) :
    ‖u‖ ^ 2 = ∑' k : ℤ, ∫ ξ : ℝ, ‖u.weighted (k, ξ)‖ ^ 2 := by
  rw [norm_sq_eq_integral]
  exact integral_stripFreqMeasure_eq_tsum
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u.weighted)).mp (Lp.memLp _))

/-- Contractive inclusion `StripSobolev s₂ →L[ℂ] StripSobolev s₁` for `s₁ ≤ s₂`. -/
def toLowerCLM {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) : StripSobolev s₂ →L[ℂ] StripSobolev s₁ :=
  weightedSobolevCLM (toWeighted s₂) (toWeighted s₁)
    (continuous_stripIsoWeight_slice s₁) (continuous_stripIsoWeight_slice s₂)
    (stripIsoWeight_pos s₁) (stripIsoWeight_pos s₂)
    fun _ ↦ Real.rpow_le_rpow_of_exponent_le (one_le_stripBracket₂ _ _) hs

theorem norm_toLowerCLM_le {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (u : StripSobolev s₂) :
    ‖toLowerCLM hs u‖ ≤ ‖u‖ := norm_weightedSobolevCLM_le u

/-- Unitary equivalence `StripSobolev 0 ≃ₗᵢ[ℂ] Lp ℂ 2 stripVolume`. -/
def toL2Equiv : StripSobolev 0 ≃ₗᵢ[ℂ] Lp ℂ 2 stripVolume :=
  (toWeighted 0).trans stripPlancherelEquiv.symm

end StripSobolev

private theorem stripIsoWeight_le_anisoWeight {r s s' : ℝ}
    (hr : s' ≤ r) (hs : s' ≤ s) (hrs : s' ≤ r + s) (q : PeriodicStripFreq) :
    stripIsoWeight s' q ≤ stripAnisoWeight r s q := by
  rw [stripIsoWeight_def, stripAnisoWeight_def]
  set A := stripBracket (q.1 : ℝ); set B := stripBracket q.2; set C := stripBracket₂ (q.1 : ℝ) q.2
  have hCAB : C ≤ A * B := by
    rw [← sq_le_sq₀ (stripBracket₂_pos _ _).le
      (mul_nonneg (stripBracket_pos _).le (stripBracket_pos _).le), mul_pow]
    exact stripBracket₂_sq_le_prod _ _
  rcases le_or_gt 0 s' with hs' | hs'
  · exact (Real.rpow_le_rpow (stripBracket₂_pos _ _).le hCAB hs').trans_eq
      (Real.mul_rpow (stripBracket_pos _).le (stripBracket_pos _).le) |>.trans
      (mul_le_mul (Real.rpow_le_rpow_of_exponent_le (one_le_stripBracket _) hr)
        (Real.rpow_le_rpow_of_exponent_le (one_le_stripBracket _) hs)
        (Real.rpow_nonneg (stripBracket_pos _).le _) (Real.rpow_nonneg (stripBracket_pos _).le _))
  · let a : ℝ := min r 0; let b : ℝ := s' - a
    have ha0 : a ≤ 0 := min_le_right _ _; have har : a ≤ r := min_le_left _ _
    have hb0 : b ≤ 0 := by
      dsimp only [b, a]; rcases le_or_gt r 0 with hr0 | hr0 <;>
        [rw [min_eq_left hr0]; rw [min_eq_right hr0.le]] <;> linarith
    have hbs : b ≤ s := by
      dsimp only [b, a]; rcases le_or_gt r 0 with hr0 | hr0 <;>
        [rw [min_eq_left hr0]; rw [min_eq_right hr0.le]] <;> linarith
    rw [show C ^ s' = C ^ a * C ^ b by
      rw [← Real.rpow_add (stripBracket₂_pos _ _)]; congr 1; ring]
    exact (mul_le_mul (Real.rpow_le_rpow_of_nonpos (stripBracket_pos _)
        (stripBracket_le_stripBracket₂_left _ _) ha0) (Real.rpow_le_rpow_of_nonpos
        (stripBracket_pos _) (stripBracket_le_stripBracket₂_right _ _) hb0)
      (Real.rpow_nonneg (stripBracket₂_pos _ _).le _)
      (Real.rpow_nonneg (stripBracket_pos _).le _)).trans (mul_le_mul
        (Real.rpow_le_rpow_of_exponent_le (one_le_stripBracket _) har)
        (Real.rpow_le_rpow_of_exponent_le (one_le_stripBracket _) hbs)
        (Real.rpow_nonneg (stripBracket_pos _).le _) (Real.rpow_nonneg (stripBracket_pos _).le _))

private theorem stripAnisoWeight_le_isoWeight {s' r s : ℝ}
    (hr : r ≤ s') (hs : s ≤ s') (hrs : r + s ≤ s') (q : PeriodicStripFreq) :
    stripAnisoWeight r s q ≤ stripIsoWeight s' q := by
  rw [stripAnisoWeight_def, stripIsoWeight_def]
  set A := stripBracket (q.1 : ℝ); set B := stripBracket q.2; set C := stripBracket₂ (q.1 : ℝ) q.2
  have hCAB : C ≤ A * B := by
    rw [← sq_le_sq₀ (stripBracket₂_pos _ _).le
      (mul_nonneg (stripBracket_pos _).le (stripBracket_pos _).le), mul_pow]
    exact stripBracket₂_sq_le_prod _ _
  rcases le_or_gt 0 r with hr0 | hr0 <;> rcases le_or_gt 0 s with hs0 | hs0
  · exact (mul_le_mul
      (Real.rpow_le_rpow (stripBracket_pos _).le (stripBracket_le_stripBracket₂_left _ _) hr0)
      (Real.rpow_le_rpow (stripBracket_pos _).le (stripBracket_le_stripBracket₂_right _ _) hs0)
      (Real.rpow_nonneg (stripBracket_pos _).le _)
      (Real.rpow_nonneg (stripBracket₂_pos _ _).le _)).trans_eq
      (Real.rpow_add (stripBracket₂_pos _ _) r s).symm |>.trans
      (Real.rpow_le_rpow_of_exponent_le (one_le_stripBracket₂ _ _) hrs)
  · exact (mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos
        (one_le_stripBracket _) hs0.le) (Real.rpow_nonneg (stripBracket_pos _).le _)).trans_eq
      (mul_one _) |>.trans (Real.rpow_le_rpow (stripBracket_pos _).le
        (stripBracket_le_stripBracket₂_left _ _) hr0) |>.trans
      (Real.rpow_le_rpow_of_exponent_le (one_le_stripBracket₂ _ _) hr)
  · exact (mul_le_mul_of_nonneg_right (Real.rpow_le_one_of_one_le_of_nonpos
        (one_le_stripBracket _) hr0.le) (Real.rpow_nonneg (stripBracket_pos _).le _)).trans_eq
      (one_mul _) |>.trans (Real.rpow_le_rpow (stripBracket_pos _).le
        (stripBracket_le_stripBracket₂_right _ _) hs0) |>.trans
      (Real.rpow_le_rpow_of_exponent_le (one_le_stripBracket₂ _ _) hs)
  · rcases le_or_gt 0 s' with hs'0 | hs'0
    · exact (mul_le_mul (Real.rpow_le_one_of_one_le_of_nonpos (one_le_stripBracket _) hr0.le)
        (Real.rpow_le_one_of_one_le_of_nonpos (one_le_stripBracket _) hs0.le)
        (Real.rpow_nonneg (stripBracket_pos _).le _) zero_le_one).trans_eq (mul_one 1) |>.trans
        (Real.one_le_rpow (one_le_stripBracket₂ _ _) hs'0)
    · exact (mul_le_mul (Real.rpow_le_rpow_of_exponent_le (one_le_stripBracket _) hr)
        (Real.rpow_le_rpow_of_exponent_le (one_le_stripBracket _) hs)
        (Real.rpow_nonneg (stripBracket_pos _).le _)
        (Real.rpow_nonneg (stripBracket_pos _).le _)).trans_eq
        (Real.mul_rpow (stripBracket_pos _).le (stripBracket_pos _).le).symm |>.trans
        (Real.rpow_le_rpow_of_nonpos (stripBracket₂_pos _ _) hCAB hs'0.le)

/-- Contractive embedding `StripAnisoSobolev r s →L[ℂ] StripSobolev s'`. -/
def StripAnisoSobolev.toStripSobolevCLM {r s s' : ℝ} (hr : s' ≤ r) (hs : s' ≤ s)
    (hrs : s' ≤ r + s) : StripAnisoSobolev r s →L[ℂ] StripSobolev s' :=
  weightedSobolevCLM (StripAnisoSobolev.toWeighted r s) (StripSobolev.toWeighted s')
    (continuous_stripIsoWeight_slice s') (continuous_stripAnisoWeight_slice r s)
    (stripIsoWeight_pos s') (stripAnisoWeight_pos r s)
    (stripIsoWeight_le_anisoWeight hr hs hrs)

theorem StripAnisoSobolev.norm_toStripSobolevCLM_le {r s s' : ℝ}
    (hr : s' ≤ r) (hs : s' ≤ s) (hrs : s' ≤ r + s) (u : StripAnisoSobolev r s) :
    ‖StripAnisoSobolev.toStripSobolevCLM hr hs hrs u‖ ≤ ‖u‖ := norm_weightedSobolevCLM_le u

/-- Contractive embedding `StripSobolev s' →L[ℂ] StripAnisoSobolev r s`. -/
def StripSobolev.toStripAnisoSobolevCLM {s' r s : ℝ} (hr : r ≤ s') (hs : s ≤ s')
    (hrs : r + s ≤ s') : StripSobolev s' →L[ℂ] StripAnisoSobolev r s :=
  weightedSobolevCLM (StripSobolev.toWeighted s') (StripAnisoSobolev.toWeighted r s)
    (continuous_stripAnisoWeight_slice r s) (continuous_stripIsoWeight_slice s')
    (stripAnisoWeight_pos r s) (stripIsoWeight_pos s')
    (stripAnisoWeight_le_isoWeight hr hs hrs)

theorem StripSobolev.norm_toStripAnisoSobolevCLM_le {s' r s : ℝ}
    (hr : r ≤ s') (hs : s ≤ s') (hrs : r + s ≤ s') (u : StripSobolev s') :
    ‖StripSobolev.toStripAnisoSobolevCLM hr hs hrs u‖ ≤ ‖u‖ := norm_weightedSobolevCLM_le u

/-- Membership predicate for `f : PeriodicStrip → ℂ` in `StripAnisoSobolev r s`. -/
@[expose] def MemStripAnisoSobolev (r s : ℝ) (f : PeriodicStrip → ℂ) : Prop :=
  ∃ hf₂ : MemLp f 2 stripVolume, MemLp (fun q : PeriodicStripFreq ↦
    (stripAnisoWeight r s q : ℂ) * stripPlancherelEquiv (hf₂.toLp f) q) 2 stripFreqMeasure
theorem memStripAnisoSobolev_def (r s : ℝ) (f : PeriodicStrip → ℂ) :
    MemStripAnisoSobolev r s f ↔ ∃ hf₂ : MemLp f 2 stripVolume, MemLp (fun q : PeriodicStripFreq ↦
      (stripAnisoWeight r s q : ℂ) * stripPlancherelEquiv (hf₂.toLp f) q) 2 stripFreqMeasure :=
  Iff.rfl
theorem memStripAnisoSobolev_iff_of_integrable {r s : ℝ} {f : PeriodicStrip → ℂ}
    (hf₁ : Integrable f stripVolume) (hf₂ : MemLp f 2 stripVolume) :
    MemStripAnisoSobolev r s f ↔ MemLp (fun q : PeriodicStripFreq ↦
      (stripAnisoWeight r s q : ℂ) * stripFourier f q.1 q.2) 2 stripFreqMeasure := by
  have hae : (fun q : PeriodicStripFreq ↦
        (stripAnisoWeight r s q : ℂ) * stripPlancherelEquiv (hf₂.toLp f) q) =ᵐ[stripFreqMeasure]
      fun q ↦ (stripAnisoWeight r s q : ℂ) * stripFourier f q.1 q.2 :=
    (hf₁.coeFn_stripPlancherelEquiv_toLp hf₂).mono fun q hq ↦ by dsimp only at hq ⊢; rw [hq]
  exact ⟨fun ⟨_, h⟩ ↦ h.ae_eq hae, fun h ↦ ⟨hf₂, h.ae_eq hae.symm⟩⟩
/-- Element of `StripAnisoSobolev r s` from `MemStripAnisoSobolev r s f`. -/
@[expose] def StripAnisoSobolev.ofFun {r s : ℝ} (f : PeriodicStrip → ℂ)
    (hf : MemStripAnisoSobolev r s f) : StripAnisoSobolev r s := ⟨hf.choose_spec.toLp _⟩
theorem StripAnisoSobolev.norm_sq_ofFun {r s : ℝ} {f : PeriodicStrip → ℂ}
    (hf₂ : MemLp f 2 stripVolume) (hf : MemStripAnisoSobolev r s f) :
    ‖StripAnisoSobolev.ofFun f hf‖ ^ 2 =
      ∫ q : PeriodicStripFreq, (1 + (q.1 : ℝ) ^ 2) ^ r * (1 + q.2 ^ 2) ^ s *
        ‖stripPlancherelEquiv (hf₂.toLp f) q‖ ^ 2 ∂stripFreqMeasure := by
  rw [StripAnisoSobolev.norm_sq_eq_integral]
  exact integral_congr_ae (hf.choose_spec.coeFn_toLp.mono fun q hq ↦ by
    dsimp only at hq ⊢; rw [StripAnisoSobolev.ofFun, hq, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (stripAnisoWeight_pos _ _ _).le, stripAnisoWeight_sq])
theorem StripAnisoSobolev.norm_sq_ofFun_of_integrable {r s : ℝ} {f : PeriodicStrip → ℂ}
    (hf₁ : Integrable f stripVolume) (hf : MemStripAnisoSobolev r s f) :
    ‖StripAnisoSobolev.ofFun f hf‖ ^ 2 =
      ∫ q : PeriodicStripFreq, (1 + (q.1 : ℝ) ^ 2) ^ r * (1 + q.2 ^ 2) ^ s *
        ‖stripFourier f q.1 q.2‖ ^ 2 ∂stripFreqMeasure := by
  rw [StripAnisoSobolev.norm_sq_ofFun hf.choose hf]
  exact integral_congr_ae ((hf₁.coeFn_stripPlancherelEquiv_toLp hf.choose).mono fun q hq ↦ by
    dsimp only at hq ⊢; rw [hq])

/-- Membership predicate for `f : PeriodicStrip → ℂ` in `StripSobolev s`. -/
@[expose] def MemStripSobolev (s : ℝ) (f : PeriodicStrip → ℂ) : Prop :=
  ∃ hf₂ : MemLp f 2 stripVolume, MemLp (fun q : PeriodicStripFreq ↦
    (stripIsoWeight s q : ℂ) * stripPlancherelEquiv (hf₂.toLp f) q) 2 stripFreqMeasure
theorem memStripSobolev_def (s : ℝ) (f : PeriodicStrip → ℂ) :
    MemStripSobolev s f ↔ ∃ hf₂ : MemLp f 2 stripVolume, MemLp (fun q : PeriodicStripFreq ↦
      (stripIsoWeight s q : ℂ) * stripPlancherelEquiv (hf₂.toLp f) q) 2 stripFreqMeasure :=
  Iff.rfl
theorem memStripSobolev_iff_of_integrable {s : ℝ} {f : PeriodicStrip → ℂ}
    (hf₁ : Integrable f stripVolume) (hf₂ : MemLp f 2 stripVolume) :
    MemStripSobolev s f ↔ MemLp (fun q : PeriodicStripFreq ↦
      (stripIsoWeight s q : ℂ) * stripFourier f q.1 q.2) 2 stripFreqMeasure := by
  have hae : (fun q : PeriodicStripFreq ↦
        (stripIsoWeight s q : ℂ) * stripPlancherelEquiv (hf₂.toLp f) q) =ᵐ[stripFreqMeasure]
      fun q ↦ (stripIsoWeight s q : ℂ) * stripFourier f q.1 q.2 :=
    (hf₁.coeFn_stripPlancherelEquiv_toLp hf₂).mono fun q hq ↦ by dsimp only at hq ⊢; rw [hq]
  exact ⟨fun ⟨_, h⟩ ↦ h.ae_eq hae, fun h ↦ ⟨hf₂, h.ae_eq hae.symm⟩⟩
/-- Element of `StripSobolev s` from `MemStripSobolev s f`. -/
@[expose] def StripSobolev.ofFun {s : ℝ} (f : PeriodicStrip → ℂ)
    (hf : MemStripSobolev s f) : StripSobolev s := ⟨hf.choose_spec.toLp _⟩
theorem StripSobolev.norm_sq_ofFun {s : ℝ} {f : PeriodicStrip → ℂ}
    (hf₂ : MemLp f 2 stripVolume) (hf : MemStripSobolev s f) :
    ‖StripSobolev.ofFun f hf‖ ^ 2 =
      ∫ q : PeriodicStripFreq, (1 + (q.1 : ℝ) ^ 2 + q.2 ^ 2) ^ s *
        ‖stripPlancherelEquiv (hf₂.toLp f) q‖ ^ 2 ∂stripFreqMeasure := by
  rw [StripSobolev.norm_sq_eq_integral]
  exact integral_congr_ae (hf.choose_spec.coeFn_toLp.mono fun q hq ↦ by
    dsimp only at hq ⊢; rw [StripSobolev.ofFun, hq, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (stripIsoWeight_pos _ _).le, stripIsoWeight_sq])
theorem StripSobolev.norm_sq_ofFun_of_integrable {s : ℝ} {f : PeriodicStrip → ℂ}
    (hf₁ : Integrable f stripVolume) (hf : MemStripSobolev s f) :
    ‖StripSobolev.ofFun f hf‖ ^ 2 =
      ∫ q : PeriodicStripFreq, (1 + (q.1 : ℝ) ^ 2 + q.2 ^ 2) ^ s *
        ‖stripFourier f q.1 q.2‖ ^ 2 ∂stripFreqMeasure := by
  rw [StripSobolev.norm_sq_ofFun hf.choose hf]
  exact integral_congr_ae ((hf₁.coeFn_stripPlancherelEquiv_toLp hf.choose).mono fun q hq ↦ by
    dsimp only at hq ⊢; rw [hq])

end BracketsAndSobolevSpaces

section MultipliersHelmholtzAndWitness

/-- Bounded $L^2(\mathrm{stripVolume})$ spectral Fourier multiplier operator. -/
def stripFreqMultiplierCLM (m : PeriodicStripFreq → ℂ)
    (hm_meas : AEStronglyMeasurable m stripFreqMeasure)
    {C : ℝ} (hC : 0 ≤ C) (hm_bd : ∀ᵐ q ∂stripFreqMeasure, ‖m q‖ ≤ C) :
    Lp ℂ 2 stripVolume →L[ℂ] Lp ℂ 2 stripVolume :=
  stripPlancherelEquiv.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((stripFreqMulLpCLM m hm_meas hC hm_bd).comp
      stripPlancherelEquiv.toLinearIsometry.toContinuousLinearMap)
theorem stripPlancherelEquiv_stripFreqMultiplierCLM (m : PeriodicStripFreq → ℂ)
    (hm_meas : AEStronglyMeasurable m stripFreqMeasure)
    {C : ℝ} (hC : 0 ≤ C) (hm_bd : ∀ᵐ q ∂stripFreqMeasure, ‖m q‖ ≤ C)
    (u : Lp ℂ 2 stripVolume) :
    (⇑(stripPlancherelEquiv (stripFreqMultiplierCLM m hm_meas hC hm_bd u)) :
        PeriodicStripFreq → ℂ) =ᵐ[stripFreqMeasure] fun q ↦ m q * stripPlancherelEquiv u q := by
  change (⇑(stripPlancherelEquiv (stripPlancherelEquiv.symm
    (stripFreqMulLpCLM m hm_meas hC hm_bd (stripPlancherelEquiv u)))) : _) =ᵐ[_] _
  rw [stripPlancherelEquiv.apply_symm_apply]
  exact coeFn_stripFreqMulLpCLM m hm_meas hC hm_bd (stripPlancherelEquiv u)
theorem norm_stripFreqMultiplierCLM_le (m : PeriodicStripFreq → ℂ)
    (hm_meas : AEStronglyMeasurable m stripFreqMeasure)
    {C : ℝ} (hC : 0 ≤ C) (hm_bd : ∀ᵐ q ∂stripFreqMeasure, ‖m q‖ ≤ C)
    (u : Lp ℂ 2 stripVolume) : ‖stripFreqMultiplierCLM m hm_meas hC hm_bd u‖ ≤ C * ‖u‖ := by
  change ‖stripPlancherelEquiv.symm
    (stripFreqMulLpCLM m hm_meas hC hm_bd (stripPlancherelEquiv u))‖ ≤ _
  rw [stripPlancherelEquiv.symm.norm_map, ← norm_stripPlancherelEquiv u]
  exact norm_stripFreqMulLpCLM_le m hm_meas hC hm_bd (stripPlancherelEquiv u)

/-- Zero-$x$-mean subspace predicate on `Lp ℂ 2 stripVolume`. -/
def IsStripZeroXMean (u : Lp ℂ 2 stripVolume) : Prop :=
  ∀ᵐ ξ : ℝ, stripPlancherelEquiv u (0, ξ) = 0
theorem isStripZeroXMean_def (u : Lp ℂ 2 stripVolume) :
    IsStripZeroXMean u ↔ ∀ᵐ ξ : ℝ, stripPlancherelEquiv u (0, ξ) = 0 := Iff.rfl
theorem isStripZeroXMean_zero : IsStripZeroXMean (0 : Lp ℂ 2 stripVolume) := by
  rw [isStripZeroXMean_def, map_zero]
  exact ae_stripFreqMeasure_iff.mp (Lp.coeFn_zero ℂ 2 stripFreqMeasure) 0
theorem IsStripZeroXMean.add {u v : Lp ℂ 2 stripVolume}
    (hu : IsStripZeroXMean u) (hv : IsStripZeroXMean v) : IsStripZeroXMean (u + v) := by
  rw [isStripZeroXMean_def, map_add]
  filter_upwards [hu, hv, ae_stripFreqMeasure_iff.mp
    (Lp.coeFn_add (stripPlancherelEquiv u) (stripPlancherelEquiv v)) 0] with ξ h1 h2 h3
  rw [h3, Pi.add_apply, h1, h2, add_zero]
theorem IsStripZeroXMean.smul (c : ℂ) {u : Lp ℂ 2 stripVolume} (hu : IsStripZeroXMean u) :
    IsStripZeroXMean (c • u) := by
  rw [isStripZeroXMean_def, map_smul]
  filter_upwards [hu, ae_stripFreqMeasure_iff.mp
    (Lp.coeFn_smul c (stripPlancherelEquiv u)) 0] with ξ h1 h2
  rw [h2, Pi.smul_apply, smul_eq_mul, h1, mul_zero]
theorem isStripZeroXMean_of_stripXAvg_eq_zero {f : PeriodicStrip → ℂ}
    (hf : Integrable f stripVolume) (hf₂ : MemLp f 2 stripVolume)
    (havg : ∀ y : ℝ, stripXAvg f y = 0) : IsStripZeroXMean (hf₂.toLp f) := by
  rw [isStripZeroXMean_def]
  filter_upwards [ae_stripFreqMeasure_iff.mp (hf.coeFn_stripPlancherelEquiv_toLp hf₂) 0] with ξ hξ
  rw [hξ, stripFourier_eq_bochnerFourier_stripCircleCoeff hf 0 ξ,
    show (fun y : ℝ ↦ stripCircleCoeff (fun x ↦ f (x, y)) 0) = 0 from funext havg,
    bochnerFourier_zero, mul_zero]

private def helmholtzQ11 (q : PeriodicStripFreq) : ℂ :=
  (((q.1 : ℝ) * (q.1 : ℝ) / ((q.1 : ℝ) ^ 2 + q.2 ^ 2) : ℝ) : ℂ)
private def helmholtzQ12 (q : PeriodicStripFreq) : ℂ :=
  (((q.1 : ℝ) * q.2 / ((q.1 : ℝ) ^ 2 + q.2 ^ 2) : ℝ) : ℂ)
private def helmholtzQ22 (q : PeriodicStripFreq) : ℂ :=
  ((q.2 * q.2 / ((q.1 : ℝ) ^ 2 + q.2 ^ 2) : ℝ) : ℂ)
private def helmholtzP12 (q : PeriodicStripFreq) : ℂ := -helmholtzQ12 q
private theorem norm_helmholtz_diag_le_one (a b : ℝ) :
    ‖((a * a / (a ^ 2 + b ^ 2) : ℝ) : ℂ)‖ ≤ 1 := by
  have hden : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (mul_self_nonneg a) hden)]
  rcases eq_or_lt_of_le hden with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · rw [div_le_one hpos]; linarith [sq_nonneg b]
private theorem norm_helmholtz_diag_swap_le_one (a b : ℝ) :
    ‖((b * b / (a ^ 2 + b ^ 2) : ℝ) : ℂ)‖ ≤ 1 := by
  rw [add_comm (a ^ 2)]; exact norm_helmholtz_diag_le_one b a
private theorem norm_helmholtz_offdiag_le_one (a b : ℝ) :
    ‖((a * b / (a ^ 2 + b ^ 2) : ℝ) : ℂ)‖ ≤ 1 := by
  have hden : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  rw [Complex.norm_real, Real.norm_eq_abs]
  rcases eq_or_lt_of_le hden with h0 | hpos
  · rw [← h0, div_zero, abs_zero]; exact zero_le_one
  · rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b, abs_mul a b]
private theorem aesm_Q11 : AEStronglyMeasurable helmholtzQ11 stripFreqMeasure :=
  aestronglyMeasurable_stripFreq_of_slices fun _ ↦ by unfold helmholtzQ11; fun_prop
private theorem aesm_Q12 : AEStronglyMeasurable helmholtzQ12 stripFreqMeasure :=
  aestronglyMeasurable_stripFreq_of_slices fun _ ↦ by unfold helmholtzQ12; fun_prop
private theorem aesm_Q22 : AEStronglyMeasurable helmholtzQ22 stripFreqMeasure :=
  aestronglyMeasurable_stripFreq_of_slices fun _ ↦ by unfold helmholtzQ22; fun_prop
private theorem aesm_P12 : AEStronglyMeasurable helmholtzP12 stripFreqMeasure := aesm_Q12.neg

private def stripMatrixCLM (m₁₁ m₁₂ m₂₁ m₂₂ : PeriodicStripFreq → ℂ)
    (h₁₁ : AEStronglyMeasurable m₁₁ stripFreqMeasure)
    (h₁₂ : AEStronglyMeasurable m₁₂ stripFreqMeasure)
    (h₂₁ : AEStronglyMeasurable m₂₁ stripFreqMeasure)
    (h₂₂ : AEStronglyMeasurable m₂₂ stripFreqMeasure)
    (b₁₁ : ∀ᵐ q ∂stripFreqMeasure, ‖m₁₁ q‖ ≤ 1) (b₁₂ : ∀ᵐ q ∂stripFreqMeasure, ‖m₁₂ q‖ ≤ 1)
    (b₂₁ : ∀ᵐ q ∂stripFreqMeasure, ‖m₂₁ q‖ ≤ 1) (b₂₂ : ∀ᵐ q ∂stripFreqMeasure, ‖m₂₂ q‖ ≤ 1) :
    (Lp ℂ 2 stripVolume × Lp ℂ 2 stripVolume) →L[ℂ]
      (Lp ℂ 2 stripVolume × Lp ℂ 2 stripVolume) :=
  ((stripFreqMultiplierCLM m₁₁ h₁₁ zero_le_one b₁₁).comp
      (ContinuousLinearMap.fst ℂ (Lp ℂ 2 stripVolume) (Lp ℂ 2 stripVolume)) +
    (stripFreqMultiplierCLM m₁₂ h₁₂ zero_le_one b₁₂).comp
      (ContinuousLinearMap.snd ℂ (Lp ℂ 2 stripVolume) (Lp ℂ 2 stripVolume))).prod
    ((stripFreqMultiplierCLM m₂₁ h₂₁ zero_le_one b₂₁).comp
        (ContinuousLinearMap.fst ℂ (Lp ℂ 2 stripVolume) (Lp ℂ 2 stripVolume)) +
      (stripFreqMultiplierCLM m₂₂ h₂₂ zero_le_one b₂₂).comp
        (ContinuousLinearMap.snd ℂ (Lp ℂ 2 stripVolume) (Lp ℂ 2 stripVolume)))

private theorem stripPlancherelEquiv_stripMatrixCLM_fst
    (m₁₁ m₁₂ m₂₁ m₂₂ : PeriodicStripFreq → ℂ) (h₁₁ h₁₂ h₂₁ h₂₂ b₁₁ b₁₂ b₂₁ b₂₂)
    (u : Lp ℂ 2 stripVolume × Lp ℂ 2 stripVolume) :
    (⇑(stripPlancherelEquiv (stripMatrixCLM m₁₁ m₁₂ m₂₁ m₂₂ h₁₁ h₁₂ h₂₁ h₂₂
        b₁₁ b₁₂ b₂₁ b₂₂ u).1) : PeriodicStripFreq → ℂ) =ᵐ[stripFreqMeasure]
      fun q ↦ m₁₁ q * stripPlancherelEquiv u.1 q + m₁₂ q * stripPlancherelEquiv u.2 q := by
  let T1 := stripFreqMultiplierCLM m₁₁ h₁₁ zero_le_one b₁₁ u.1
  let T2 := stripFreqMultiplierCLM m₁₂ h₁₂ zero_le_one b₁₂ u.2
  rw [show (stripMatrixCLM m₁₁ m₁₂ m₂₁ m₂₂ h₁₁ h₁₂ h₂₁ h₂₂ b₁₁ b₁₂ b₂₁ b₂₂ u).1 = T1 + T2
    from rfl, map_add]
  filter_upwards [Lp.coeFn_add (stripPlancherelEquiv T1) (stripPlancherelEquiv T2),
    stripPlancherelEquiv_stripFreqMultiplierCLM m₁₁ h₁₁ zero_le_one b₁₁ u.1,
    stripPlancherelEquiv_stripFreqMultiplierCLM m₁₂ h₁₂ zero_le_one b₁₂ u.2] with q ha hq1 hq2
  rw [ha, Pi.add_apply, hq1, hq2]

private theorem stripPlancherelEquiv_stripMatrixCLM_snd
    (m₁₁ m₁₂ m₂₁ m₂₂ : PeriodicStripFreq → ℂ) (h₁₁ h₁₂ h₂₁ h₂₂ b₁₁ b₁₂ b₂₁ b₂₂)
    (u : Lp ℂ 2 stripVolume × Lp ℂ 2 stripVolume) :
    (⇑(stripPlancherelEquiv (stripMatrixCLM m₁₁ m₁₂ m₂₁ m₂₂ h₁₁ h₁₂ h₂₁ h₂₂
        b₁₁ b₁₂ b₂₁ b₂₂ u).2) : PeriodicStripFreq → ℂ) =ᵐ[stripFreqMeasure]
      fun q ↦ m₂₁ q * stripPlancherelEquiv u.1 q + m₂₂ q * stripPlancherelEquiv u.2 q := by
  let T1 := stripFreqMultiplierCLM m₂₁ h₂₁ zero_le_one b₂₁ u.1
  let T2 := stripFreqMultiplierCLM m₂₂ h₂₂ zero_le_one b₂₂ u.2
  rw [show (stripMatrixCLM m₁₁ m₁₂ m₂₁ m₂₂ h₁₁ h₁₂ h₂₁ h₂₂ b₁₁ b₁₂ b₂₁ b₂₂ u).2 = T1 + T2
    from rfl, map_add]
  filter_upwards [Lp.coeFn_add (stripPlancherelEquiv T1) (stripPlancherelEquiv T2),
    stripPlancherelEquiv_stripFreqMultiplierCLM m₂₁ h₂₁ zero_le_one b₂₁ u.1,
    stripPlancherelEquiv_stripFreqMultiplierCLM m₂₂ h₂₂ zero_le_one b₂₂ u.2] with q ha hq1 hq2
  rw [ha, Pi.add_apply, hq1, hq2]

/-- Irrotational (gradient) Helmholtz projection `Q` on `L²(stripVolume) × L²(stripVolume)`. -/
def stripHelmholtzQ :
    (Lp ℂ 2 stripVolume × Lp ℂ 2 stripVolume) →L[ℂ]
      (Lp ℂ 2 stripVolume × Lp ℂ 2 stripVolume) :=
  stripMatrixCLM helmholtzQ11 helmholtzQ12 helmholtzQ12 helmholtzQ22
    aesm_Q11 aesm_Q12 aesm_Q12 aesm_Q22
    (.of_forall fun q ↦ norm_helmholtz_diag_le_one (q.1 : ℝ) q.2)
    (.of_forall fun q ↦ norm_helmholtz_offdiag_le_one (q.1 : ℝ) q.2)
    (.of_forall fun q ↦ norm_helmholtz_offdiag_le_one (q.1 : ℝ) q.2)
    (.of_forall fun q ↦ norm_helmholtz_diag_swap_le_one (q.1 : ℝ) q.2)

/-- Solenoidal (Leray) Helmholtz projection `P` on `L²(stripVolume) × L²(stripVolume)`. -/
def stripHelmholtzP :
    (Lp ℂ 2 stripVolume × Lp ℂ 2 stripVolume) →L[ℂ]
      (Lp ℂ 2 stripVolume × Lp ℂ 2 stripVolume) :=
  stripMatrixCLM helmholtzQ22 helmholtzP12 helmholtzP12 helmholtzQ11
    aesm_Q22 aesm_P12 aesm_P12 aesm_Q11
    (.of_forall fun q ↦ norm_helmholtz_diag_swap_le_one (q.1 : ℝ) q.2)
    (.of_forall fun q ↦ by rw [helmholtzP12, norm_neg]; exact norm_helmholtz_offdiag_le_one _ _)
    (.of_forall fun q ↦ by rw [helmholtzP12, norm_neg]; exact norm_helmholtz_offdiag_le_one _ _)
    (.of_forall fun q ↦ norm_helmholtz_diag_le_one (q.1 : ℝ) q.2)

private theorem stripPlancherelEquiv_Q_fst (u : Lp ℂ 2 stripVolume × Lp ℂ 2 stripVolume) :
    (⇑(stripPlancherelEquiv (stripHelmholtzQ u).1) : PeriodicStripFreq → ℂ) =ᵐ[stripFreqMeasure]
      fun q ↦ (q.1 : ℂ) * ((q.1 : ℂ) * stripPlancherelEquiv u.1 q +
          (q.2 : ℂ) * stripPlancherelEquiv u.2 q) / (((q.1 : ℝ) ^ 2 + q.2 ^ 2 : ℝ) : ℂ) := by
  unfold stripHelmholtzQ; exact (stripPlancherelEquiv_stripMatrixCLM_fst helmholtzQ11 helmholtzQ12
    helmholtzQ12 helmholtzQ22 _ _ _ _ _ _ _ _ u).mono fun q hq ↦ by
      dsimp only at hq ⊢; rw [hq]; dsimp only [helmholtzQ11, helmholtzQ12]; push_cast; ring
private theorem stripPlancherelEquiv_Q_snd (u : Lp ℂ 2 stripVolume × Lp ℂ 2 stripVolume) :
    (⇑(stripPlancherelEquiv (stripHelmholtzQ u).2) : PeriodicStripFreq → ℂ) =ᵐ[stripFreqMeasure]
      fun q ↦ (q.2 : ℂ) * ((q.1 : ℂ) * stripPlancherelEquiv u.1 q +
          (q.2 : ℂ) * stripPlancherelEquiv u.2 q) / (((q.1 : ℝ) ^ 2 + q.2 ^ 2 : ℝ) : ℂ) := by
  unfold stripHelmholtzQ; exact (stripPlancherelEquiv_stripMatrixCLM_snd helmholtzQ11 helmholtzQ12
    helmholtzQ12 helmholtzQ22 _ _ _ _ _ _ _ _ u).mono fun q hq ↦ by
      dsimp only at hq ⊢; rw [hq]; dsimp only [helmholtzQ12, helmholtzQ22]; push_cast; ring
private theorem stripPlancherelEquiv_P_fst (u : Lp ℂ 2 stripVolume × Lp ℂ 2 stripVolume) :
    (⇑(stripPlancherelEquiv (stripHelmholtzP u).1) : PeriodicStripFreq → ℂ) =ᵐ[stripFreqMeasure]
      fun q ↦ (q.2 : ℂ) * ((q.2 : ℂ) * stripPlancherelEquiv u.1 q -
          (q.1 : ℂ) * stripPlancherelEquiv u.2 q) / (((q.1 : ℝ) ^ 2 + q.2 ^ 2 : ℝ) : ℂ) := by
  unfold stripHelmholtzP; exact (stripPlancherelEquiv_stripMatrixCLM_fst helmholtzQ22 helmholtzP12
    helmholtzP12 helmholtzQ11 _ _ _ _ _ _ _ _ u).mono fun q hq ↦ by
      dsimp only at hq ⊢; rw [hq]; dsimp only [helmholtzP12, helmholtzQ12, helmholtzQ22]
      push_cast; ring
private theorem stripPlancherelEquiv_P_snd (u : Lp ℂ 2 stripVolume × Lp ℂ 2 stripVolume) :
    (⇑(stripPlancherelEquiv (stripHelmholtzP u).2) : PeriodicStripFreq → ℂ) =ᵐ[stripFreqMeasure]
      fun q ↦ -(q.1 : ℂ) * ((q.2 : ℂ) * stripPlancherelEquiv u.1 q -
          (q.1 : ℂ) * stripPlancherelEquiv u.2 q) / (((q.1 : ℝ) ^ 2 + q.2 ^ 2 : ℝ) : ℂ) := by
  unfold stripHelmholtzP; exact (stripPlancherelEquiv_stripMatrixCLM_snd helmholtzQ22 helmholtzP12
    helmholtzP12 helmholtzQ11 _ _ _ _ _ _ _ _ u).mono fun q hq ↦ by
      dsimp only at hq ⊢; rw [hq]; dsimp only [helmholtzP12, helmholtzQ11, helmholtzQ12]
      push_cast; ring

/-- Completeness of the Helmholtz decomposition: `stripHelmholtzQ u + stripHelmholtzP u = u`. -/
theorem stripHelmholtzQ_add_stripHelmholtzP
    (u : Lp ℂ 2 stripVolume × Lp ℂ 2 stripVolume) : stripHelmholtzQ u + stripHelmholtzP u = u := by
  ext1
  · apply stripPlancherelEquiv.injective; apply Lp.ext; rw [Prod.fst_add, map_add]
    filter_upwards [Lp.coeFn_add (stripPlancherelEquiv (stripHelmholtzQ u).1)
        (stripPlancherelEquiv (stripHelmholtzP u).1),
      stripPlancherelEquiv_Q_fst u, stripPlancherelEquiv_P_fst u, ae_ne_zero_freqSq] with
      q hadd hQ hP hne
    have hneC : (q.1 : ℂ) ^ 2 + (q.2 : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hne
    rw [hadd, Pi.add_apply, hQ, hP]; push_cast; field_simp [hneC]; ring
  · apply stripPlancherelEquiv.injective; apply Lp.ext; rw [Prod.snd_add, map_add]
    filter_upwards [Lp.coeFn_add (stripPlancherelEquiv (stripHelmholtzQ u).2)
        (stripPlancherelEquiv (stripHelmholtzP u).2),
      stripPlancherelEquiv_Q_snd u, stripPlancherelEquiv_P_snd u, ae_ne_zero_freqSq] with
      q hadd hQ hP hne
    have hneC : (q.1 : ℂ) ^ 2 + (q.2 : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hne
    have hneC' : (q.2 : ℂ) ^ 2 + (q.1 : ℂ) ^ 2 ≠ 0 := by rwa [add_comm]
    rw [hadd, Pi.add_apply, hQ, hP]; push_cast; field_simp [hneC, hneC']; ring

/-- $L^2$-orthogonality of the Helmholtz gradient and solenoidal projections. -/
theorem inner_stripHelmholtzQ_stripHelmholtzP
    (u v : Lp ℂ 2 stripVolume × Lp ℂ 2 stripVolume) :
    ⟪(stripHelmholtzQ u).1, (stripHelmholtzP v).1⟫_ℂ +
      ⟪(stripHelmholtzQ u).2, (stripHelmholtzP v).2⟫_ℂ = 0 := by
  rw [← inner_stripPlancherelEquiv, ← inner_stripPlancherelEquiv,
    L2.inner_def, L2.inner_def, ← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  have hae : (fun q : PeriodicStripFreq ↦
        ⟪stripPlancherelEquiv (stripHelmholtzQ u).1 q,
          stripPlancherelEquiv (stripHelmholtzP v).1 q⟫_ℂ +
        ⟪stripPlancherelEquiv (stripHelmholtzQ u).2 q,
          stripPlancherelEquiv (stripHelmholtzP v).2 q⟫_ℂ) =ᵐ[stripFreqMeasure] 0 := by
    filter_upwards [stripPlancherelEquiv_Q_fst u, stripPlancherelEquiv_Q_snd u,
      stripPlancherelEquiv_P_fst v, stripPlancherelEquiv_P_snd v] with q hQ1 hQ2 hP1 hP2
    rw [Pi.zero_apply, RCLike.inner_apply, RCLike.inner_apply, hQ1, hQ2, hP1, hP2]
    simp only [map_div₀, map_mul, Complex.conj_ofReal, map_intCast, map_add]; ring
  rw [integral_congr_ae hae]; simp

private theorem norm_sq_and_integrable_of_mul_ae {h ψ : Lp ℂ 2 stripVolume}
    {m : PeriodicStripFreq → ℂ} (w : PeriodicStripFreq → ℝ) (hw_eq : ∀ q, ‖m q‖ ^ 2 = w q)
    (hae : (⇑(stripPlancherelEquiv h) : PeriodicStripFreq → ℂ) =ᵐ[stripFreqMeasure]
      fun q ↦ m q * stripPlancherelEquiv ψ q) :
    ‖h‖ ^ 2 =
        ∫ q : PeriodicStripFreq, w q * ‖stripPlancherelEquiv ψ q‖ ^ 2 ∂stripFreqMeasure ∧
      Integrable (fun q : PeriodicStripFreq ↦
        w q * ‖stripPlancherelEquiv ψ q‖ ^ 2) stripFreqMeasure := by
  have hae2 : (fun q : PeriodicStripFreq ↦ ‖stripPlancherelEquiv h q‖ ^ 2) =ᵐ[stripFreqMeasure]
      fun q ↦ w q * ‖stripPlancherelEquiv ψ q‖ ^ 2 := hae.mono fun q hq ↦ by
    dsimp only at hq ⊢; rw [hq, norm_mul, mul_pow, hw_eq q]
  refine ⟨?_, ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable
    (stripPlancherelEquiv h))).mp (Lp.memLp _)).congr hae2⟩
  rw [← norm_stripPlancherelEquiv, norm_sq_lp_two_eq_integral]; exact integral_congr_ae hae2

private theorem sq_div_add_sq_div_eq_inv (a b : ℝ) :
    a ^ 2 / (a ^ 2 + b ^ 2) ^ 2 + b ^ 2 / (a ^ 2 + b ^ 2) ^ 2 = (a ^ 2 + b ^ 2)⁻¹ := by
  rw [← add_div, sq (a ^ 2 + b ^ 2)]
  rcases eq_or_ne (a ^ 2 + b ^ 2) 0 with h0 | hne
  · simp [h0]
  · field_simp [hne]

/-- Divergence multiplier identity for `stripHelmholtzQ`. -/
theorem stripHelmholtzQ_eq_div
    {u : Lp ℂ 2 stripVolume × Lp ℂ 2 stripVolume} {ψ : Lp ℂ 2 stripVolume}
    (hdiv : (⇑(stripPlancherelEquiv ψ) : PeriodicStripFreq → ℂ) =ᵐ[stripFreqMeasure]
      fun q ↦ Complex.I * (q.1 : ℂ) * stripPlancherelEquiv u.1 q +
        Complex.I * (q.2 : ℂ) * stripPlancherelEquiv u.2 q) :
    ‖(stripHelmholtzQ u).1‖ ^ 2 =
        ∫ q : PeriodicStripFreq, ((q.1 : ℝ) ^ 2 / ((q.1 : ℝ) ^ 2 + q.2 ^ 2) ^ 2) *
          ‖stripPlancherelEquiv ψ q‖ ^ 2 ∂stripFreqMeasure ∧
      ‖(stripHelmholtzQ u).2‖ ^ 2 =
        ∫ q : PeriodicStripFreq, (q.2 ^ 2 / ((q.1 : ℝ) ^ 2 + q.2 ^ 2) ^ 2) *
          ‖stripPlancherelEquiv ψ q‖ ^ 2 ∂stripFreqMeasure ∧
      ‖(stripHelmholtzQ u).1‖ ^ 2 + ‖(stripHelmholtzQ u).2‖ ^ 2 =
        ∫ q : PeriodicStripFreq, ((q.1 : ℝ) ^ 2 + q.2 ^ 2)⁻¹ *
          ‖stripPlancherelEquiv ψ q‖ ^ 2 ∂stripFreqMeasure ∧
      ‖stripHelmholtzQ u‖ ^ 2 ≤
        ∫ q : PeriodicStripFreq, ((q.1 : ℝ) ^ 2 + q.2 ^ 2)⁻¹ *
          ‖stripPlancherelEquiv ψ q‖ ^ 2 ∂stripFreqMeasure := by
  have hQ1 : (⇑(stripPlancherelEquiv (stripHelmholtzQ u).1) : PeriodicStripFreq → ℂ)
      =ᵐ[stripFreqMeasure] fun q ↦
        (-Complex.I * (q.1 : ℂ) / (((q.1 : ℝ) ^ 2 + q.2 ^ 2 : ℝ) : ℂ)) *
          stripPlancherelEquiv ψ q := by
    filter_upwards [stripPlancherelEquiv_Q_fst u, hdiv] with q hq hψ
    rw [hq, hψ, div_mul_eq_mul_div]; congr 1; simp only [mul_add, ← mul_assoc]
    rw [show -Complex.I * (q.1 : ℂ) * Complex.I = (q.1 : ℂ) by
      rw [mul_right_comm]; simp [Complex.I_mul_I]]
  have hQ2 : (⇑(stripPlancherelEquiv (stripHelmholtzQ u).2) : PeriodicStripFreq → ℂ)
      =ᵐ[stripFreqMeasure] fun q ↦
        (-Complex.I * (q.2 : ℂ) / (((q.1 : ℝ) ^ 2 + q.2 ^ 2 : ℝ) : ℂ)) *
          stripPlancherelEquiv ψ q := by
    filter_upwards [stripPlancherelEquiv_Q_snd u, hdiv] with q hq hψ
    rw [hq, hψ, div_mul_eq_mul_div]; congr 1; simp only [mul_add, ← mul_assoc]
    rw [show -Complex.I * (q.2 : ℂ) * Complex.I = (q.2 : ℂ) by
      rw [mul_right_comm]; simp [Complex.I_mul_I]]
  obtain ⟨hnorm1, hint1⟩ := norm_sq_and_integrable_of_mul_ae
    (fun q ↦ (q.1 : ℝ) ^ 2 / ((q.1 : ℝ) ^ 2 + q.2 ^ 2) ^ 2) (fun q ↦ by
      simp only [norm_div, Complex.norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]) hQ1
  obtain ⟨hnorm2, hint2⟩ := norm_sq_and_integrable_of_mul_ae
    (fun q ↦ q.2 ^ 2 / ((q.1 : ℝ) ^ 2 + q.2 ^ 2) ^ 2) (fun q ↦ by
      simp only [norm_div, Complex.norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]) hQ2
  have hsum : ‖(stripHelmholtzQ u).1‖ ^ 2 + ‖(stripHelmholtzQ u).2‖ ^ 2 =
      ∫ q : PeriodicStripFreq,
        ((q.1 : ℝ) ^ 2 + q.2 ^ 2)⁻¹ * ‖stripPlancherelEquiv ψ q‖ ^ 2 ∂stripFreqMeasure := by
    rw [hnorm1, hnorm2, ← integral_add hint1 hint2]
    exact integral_congr_ae (.of_forall fun q ↦ by
      dsimp only; rw [← add_mul, sq_div_add_sq_div_eq_inv])
  have hmax : ‖stripHelmholtzQ u‖ ^ 2 ≤
      ‖(stripHelmholtzQ u).1‖ ^ 2 + ‖(stripHelmholtzQ u).2‖ ^ 2 := by
    rw [Prod.norm_def]
    rcases max_cases ‖(stripHelmholtzQ u).1‖ ‖(stripHelmholtzQ u).2‖ with h | h <;>
      [rw [h.1]; rw [h.1]] <;> linarith [sq_nonneg ‖(stripHelmholtzQ u).1‖,
        sq_nonneg ‖(stripHelmholtzQ u).2‖]
  exact ⟨hnorm1, hnorm2, hsum, hmax.trans_eq hsum⟩

/-- Curl / Biot--Savart multiplier identity for `stripHelmholtzP`. -/
theorem stripHelmholtzP_eq_curl
    {u : Lp ℂ 2 stripVolume × Lp ℂ 2 stripVolume} {ω : Lp ℂ 2 stripVolume}
    (hcurl : (⇑(stripPlancherelEquiv ω) : PeriodicStripFreq → ℂ) =ᵐ[stripFreqMeasure]
      fun q ↦ -Complex.I * (q.2 : ℂ) * stripPlancherelEquiv u.1 q +
        Complex.I * (q.1 : ℂ) * stripPlancherelEquiv u.2 q) :
    ‖(stripHelmholtzP u).1‖ ^ 2 =
        ∫ q : PeriodicStripFreq, (q.2 ^ 2 / ((q.1 : ℝ) ^ 2 + q.2 ^ 2) ^ 2) *
          ‖stripPlancherelEquiv ω q‖ ^ 2 ∂stripFreqMeasure ∧
      ‖(stripHelmholtzP u).2‖ ^ 2 =
        ∫ q : PeriodicStripFreq, ((q.1 : ℝ) ^ 2 / ((q.1 : ℝ) ^ 2 + q.2 ^ 2) ^ 2) *
          ‖stripPlancherelEquiv ω q‖ ^ 2 ∂stripFreqMeasure ∧
      ‖(stripHelmholtzP u).1‖ ^ 2 + ‖(stripHelmholtzP u).2‖ ^ 2 =
        ∫ q : PeriodicStripFreq, ((q.1 : ℝ) ^ 2 + q.2 ^ 2)⁻¹ *
          ‖stripPlancherelEquiv ω q‖ ^ 2 ∂stripFreqMeasure := by
  have hP1 : (⇑(stripPlancherelEquiv (stripHelmholtzP u).1) : PeriodicStripFreq → ℂ)
      =ᵐ[stripFreqMeasure] fun q ↦
        (Complex.I * (q.2 : ℂ) / (((q.1 : ℝ) ^ 2 + q.2 ^ 2 : ℝ) : ℂ)) *
          stripPlancherelEquiv ω q := by
    filter_upwards [stripPlancherelEquiv_P_fst u, hcurl] with q hq hω
    rw [hq, hω, div_mul_eq_mul_div]; congr 1; simp only [mul_add, ← mul_assoc]
    rw [show Complex.I * (q.2 : ℂ) * -Complex.I = (q.2 : ℂ) by
        rw [mul_right_comm]; simp [Complex.I_mul_I],
      show Complex.I * (q.2 : ℂ) * Complex.I = -(q.2 : ℂ) by
        rw [mul_right_comm]; simp [Complex.I_mul_I]]; ring
  have hP2 : (⇑(stripPlancherelEquiv (stripHelmholtzP u).2) : PeriodicStripFreq → ℂ)
      =ᵐ[stripFreqMeasure] fun q ↦
        (-Complex.I * (q.1 : ℂ) / (((q.1 : ℝ) ^ 2 + q.2 ^ 2 : ℝ) : ℂ)) *
          stripPlancherelEquiv ω q := by
    filter_upwards [stripPlancherelEquiv_P_snd u, hcurl] with q hq hω
    rw [hq, hω, div_mul_eq_mul_div]; congr 1; simp only [mul_add, ← mul_assoc]
    rw [show -Complex.I * (q.1 : ℂ) * -Complex.I = -(q.1 : ℂ) by
        rw [mul_right_comm]; simp [Complex.I_mul_I],
      show -Complex.I * (q.1 : ℂ) * Complex.I = (q.1 : ℂ) by
        rw [mul_right_comm]; simp [Complex.I_mul_I]]; ring
  obtain ⟨hnorm1, hint1⟩ := norm_sq_and_integrable_of_mul_ae
    (fun q ↦ q.2 ^ 2 / ((q.1 : ℝ) ^ 2 + q.2 ^ 2) ^ 2) (fun q ↦ by
      simp only [norm_div, Complex.norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]) hP1
  obtain ⟨hnorm2, hint2⟩ := norm_sq_and_integrable_of_mul_ae
    (fun q ↦ (q.1 : ℝ) ^ 2 / ((q.1 : ℝ) ^ 2 + q.2 ^ 2) ^ 2) (fun q ↦ by
      simp only [norm_div, Complex.norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]) hP2
  have hsum : ‖(stripHelmholtzP u).1‖ ^ 2 + ‖(stripHelmholtzP u).2‖ ^ 2 =
      ∫ q : PeriodicStripFreq,
        ((q.1 : ℝ) ^ 2 + q.2 ^ 2)⁻¹ * ‖stripPlancherelEquiv ω q‖ ^ 2 ∂stripFreqMeasure := by
    rw [hnorm1, hnorm2, ← integral_add hint1 hint2]
    exact integral_congr_ae (.of_forall fun q ↦ by
      dsimp only; rw [← add_mul, add_comm (q.2 ^ 2 / _), sq_div_add_sq_div_eq_inv])
  exact ⟨hnorm1, hnorm2, hsum⟩

private def screenedSymbol (c : ℝ) (q : PeriodicStripFreq) : ℂ :=
  (((c + (q.1 : ℝ) ^ 2 + q.2 ^ 2)⁻¹ : ℝ) : ℂ)
private theorem aesm_screenedSymbol (c : ℝ) (hc : 0 < c) :
    AEStronglyMeasurable (screenedSymbol c) stripFreqMeasure :=
  aestronglyMeasurable_stripFreq_of_slices fun k ↦
    (Complex.continuous_ofReal.comp (Continuous.inv₀ (by fun_prop) fun ξ ↦
      (by positivity : 0 < c + (k : ℝ) ^ 2 + ξ ^ 2).ne')).measurable
private theorem norm_screenedSymbol_le (c : ℝ) (hc : 0 < c) :
    ∀ᵐ q ∂stripFreqMeasure, ‖screenedSymbol c q‖ ≤ c⁻¹ := .of_forall fun q ↦ by
  have hpos : 0 < c + (q.1 : ℝ) ^ 2 + q.2 ^ 2 := by positivity
  rw [screenedSymbol, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  exact inv_anti₀ hc (by linarith [sq_nonneg (q.1 : ℝ), sq_nonneg q.2])

/-- Screened inverse Laplacian `(c - Δ)⁻¹` on `Lp ℂ 2 stripVolume` for `0 < c`. -/
def stripScreenedInvNegLaplacian (c : ℝ) (hc : 0 < c) :
    Lp ℂ 2 stripVolume →L[ℂ] Lp ℂ 2 stripVolume :=
  stripFreqMultiplierCLM (screenedSymbol c) (aesm_screenedSymbol c hc)
    (inv_nonneg.mpr hc.le) (norm_screenedSymbol_le c hc)
theorem stripPlancherelEquiv_stripScreenedInvNegLaplacian (c : ℝ) (hc : 0 < c)
    (u : Lp ℂ 2 stripVolume) :
    (⇑(stripPlancherelEquiv (stripScreenedInvNegLaplacian c hc u)) :
        PeriodicStripFreq → ℂ) =ᵐ[stripFreqMeasure]
      fun q ↦ (((c + (q.1 : ℝ) ^ 2 + q.2 ^ 2)⁻¹ : ℝ) : ℂ) * stripPlancherelEquiv u q :=
  stripPlancherelEquiv_stripFreqMultiplierCLM (screenedSymbol c) (aesm_screenedSymbol c hc)
    (inv_nonneg.mpr hc.le) (norm_screenedSymbol_le c hc) u
theorem norm_stripScreenedInvNegLaplacian_le (c : ℝ) (hc : 0 < c) (u : Lp ℂ 2 stripVolume) :
    ‖stripScreenedInvNegLaplacian c hc u‖ ≤ c⁻¹ * ‖u‖ :=
  norm_stripFreqMultiplierCLM_le (screenedSymbol c) (aesm_screenedSymbol c hc)
    (inv_nonneg.mpr hc.le) (norm_screenedSymbol_le c hc) u
theorem re_inner_stripScreenedInvNegLaplacian_nonneg (c : ℝ) (hc : 0 < c)
    (u : Lp ℂ 2 stripVolume) : 0 ≤ (⟪stripScreenedInvNegLaplacian c hc u, u⟫_ℂ).re := by
  rw [← inner_stripPlancherelEquiv, L2.inner_def]
  change 0 ≤ RCLike.re (∫ q : PeriodicStripFreq,
    ⟪stripPlancherelEquiv (stripScreenedInvNegLaplacian c hc u) q,
      stripPlancherelEquiv u q⟫_ℂ ∂stripFreqMeasure)
  rw [← integral_re (L2.integrable_inner _ _)]
  refine integral_nonneg_of_ae ?_
  filter_upwards [stripPlancherelEquiv_stripScreenedInvNegLaplacian c hc u] with q hq
  rw [hq, Pi.zero_apply, RCLike.inner_apply, map_mul (starRingEnd ℂ), Complex.conj_ofReal,
    mul_left_comm (stripPlancherelEquiv u q), RCLike.re_to_complex, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_re]
  simp only [Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
  exact mul_nonneg (by positivity) (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))

private theorem integrable_abs_rpow_mul_exp_neg_sq {r : ℝ} (hr : -1 < r) :
    Integrable (fun ξ : ℝ ↦ |ξ| ^ r * Real.exp (-(ξ ^ 2))) volume := by
  have hpos : IntegrableOn (fun ξ : ℝ ↦ |ξ| ^ r * Real.exp (-(ξ ^ 2))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq zero_lt_one hr).congr_fun
      (fun ξ (hξ : 0 < ξ) ↦ by dsimp only; rw [abs_of_pos hξ, neg_one_mul]) measurableSet_Ioi
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, hpos⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simpa [Function.comp_def, neg_preimage, neg_Iio, neg_zero] using hpos

private theorem integrable_one_add_sq_rpow_mul_exp_neg_sq (s : ℝ) :
    Integrable (fun ξ : ℝ ↦ (1 + ξ ^ 2) ^ s * Real.exp (-(ξ ^ 2))) volume := by
  have hmeas : AEStronglyMeasurable (fun ξ : ℝ ↦ (1 + ξ ^ 2) ^ s * Real.exp (-(ξ ^ 2))) volume :=
    (Continuous.aestronglyMeasurable (((by fun_prop : Continuous fun ξ : ℝ ↦ 1 + ξ ^ 2).rpow_const
      (fun ξ ↦ Or.inl (by positivity : (1 + ξ ^ 2) ≠ 0))).mul (by fun_prop)))
  rcases le_or_gt s 0 with hs | hs
  · refine (integrable_exp_neg_mul_sq zero_lt_one).mono' hmeas (.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _))]
    simpa using mul_le_mul_of_nonneg_right
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ξ]) hs) (Real.exp_nonneg _)
  · have hdom : Integrable (fun ξ : ℝ ↦
        (2 : ℝ) ^ s * (Real.exp (-(ξ ^ 2)) + |ξ| ^ (2 * s) * Real.exp (-(ξ ^ 2)))) volume :=
      (((integrable_exp_neg_mul_sq zero_lt_one).congr (.of_forall fun ξ ↦ by
          simp only [neg_one_mul])).add
        (integrable_abs_rpow_mul_exp_neg_sq (r := 2 * s) (by linarith))).const_mul ((2 : ℝ) ^ s)
    refine hdom.mono' hmeas (.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _))]
    have hpow : (1 + ξ ^ 2) ^ s ≤ (2 : ℝ) ^ s * (1 + |ξ| ^ (2 * s)) := by
      rcases le_or_gt |ξ| 1 with hle | hlt
      · have hsq : ξ ^ 2 ≤ 1 := by
          rw [← sq_abs]; simpa using pow_le_pow_left₀ (abs_nonneg ξ) hle 2
        exact (Real.rpow_le_rpow (by positivity) (by linarith) hs.le).trans
          (le_mul_of_one_le_right (by positivity)
            (by linarith [Real.rpow_nonneg (abs_nonneg ξ) (2 * s)]))
      · have hsq : 1 ≤ |ξ| ^ 2 := by simpa using pow_le_pow_left₀ zero_le_one hlt.le 2
        have h2 : 1 + ξ ^ 2 ≤ 2 * |ξ| ^ 2 := by rw [← sq_abs ξ]; linarith
        calc (1 + ξ ^ 2) ^ s ≤ (2 * |ξ| ^ 2) ^ s := Real.rpow_le_rpow (by positivity) h2 hs.le
          _ = (2 : ℝ) ^ s * (|ξ| ^ (2 : ℕ)) ^ s := Real.mul_rpow (by positivity) (by positivity)
          _ = (2 : ℝ) ^ s * |ξ| ^ (2 * s) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; ring_nf
          _ ≤ (2 : ℝ) ^ s * (1 + |ξ| ^ (2 * s)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc (1 + ξ ^ 2) ^ s * Real.exp (-(ξ ^ 2))
        ≤ (2 : ℝ) ^ s * (1 + |ξ| ^ (2 * s)) * Real.exp (-(ξ ^ 2)) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
      _ = (2 : ℝ) ^ s * (Real.exp (-(ξ ^ 2)) + |ξ| ^ (2 * s) * Real.exp (-(ξ ^ 2))) := by ring

/-- `stripGaussianFirstHarmonic` belongs to `MemStripAnisoSobolev r s` for all `r, s : ℝ`. -/
theorem memStripAnisoSobolev_stripGaussianFirstHarmonic (r s : ℝ) :
    MemStripAnisoSobolev r s stripGaussianFirstHarmonic := by
  rw [memStripAnisoSobolev_iff_of_integrable
    integrable_stripGaussianFirstHarmonic memLp_stripGaussianFirstHarmonic]
  have hmeas : AEStronglyMeasurable (fun q : PeriodicStripFreq ↦
      (stripAnisoWeight r s q : ℂ) * stripFourier stripGaussianFirstHarmonic q.1 q.2)
      stripFreqMeasure :=
    aestronglyMeasurable_stripFreq_of_slices fun k ↦ by
      rw [funext fun ξ ↦ congrArg ((stripAnisoWeight r s (k, ξ) : ℂ) * ·)
        (stripFourier_stripGaussianFirstHarmonic k ξ)]
      by_cases hk : k = 1
      · subst hk; simp only [ite_true]
        exact (Complex.continuous_ofReal.comp
          (continuous_stripAnisoWeight_slice r s 1)).measurable.mul
          (measurable_const.mul (by fun_prop : Continuous fun ξ : ℝ ↦
            Complex.exp (-(ξ ^ 2 : ℂ) / 2)).measurable)
      · simp [hk]
  rw [memLp_two_iff_integrable_sq_norm hmeas, integrable_stripFreqMeasure_iff]
  have hint1 : Integrable (fun ξ : ℝ ↦
      (1 + (1 : ℝ) ^ 2) ^ r * (1 + ξ ^ 2) ^ s * (2 * Real.pi * Real.exp (-(ξ ^ 2)))) volume :=
    ((integrable_one_add_sq_rpow_mul_exp_neg_sq s).const_mul
      ((1 + (1 : ℝ) ^ 2) ^ r * (2 * Real.pi))).congr (.of_forall fun ξ ↦ by dsimp only; ring)
  have heq : ∀ k : ℤ,
      (fun ξ : ℝ ↦ ‖(stripAnisoWeight r s (k, ξ) : ℂ) *
        stripFourier stripGaussianFirstHarmonic k ξ‖ ^ 2) =
      if k = 1 then
        fun ξ : ℝ ↦ (1 + (1 : ℝ) ^ 2) ^ r * (1 + ξ ^ 2) ^ s * (2 * Real.pi * Real.exp (-(ξ ^ 2)))
      else 0 := fun k ↦ by
    ext ξ; rw [stripFourier_stripGaussianFirstHarmonic k ξ]
    split_ifs with hk
    · subst hk
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (stripAnisoWeight_pos _ _ _).le,
        stripAnisoWeight_sq, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt Real.two_pi_pos.le,
        show Complex.exp (-(ξ ^ 2 : ℂ) / 2) = (Real.exp (-(ξ ^ 2) / 2) : ℂ) from by
          rw [Complex.ofReal_exp]; congr 1; push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), ← exp_natCast_mul,
        show (2 : ℕ) * (-(ξ ^ 2) / 2) = -(ξ ^ 2) by push_cast; ring]
      simp only [Int.cast_one]
    · simp
  refine ⟨fun k ↦ ?_, ?_⟩
  · rw [heq k]; by_cases hk : k = 1
    · subst hk; simpa using hint1
    · simp [hk]
  · simp_rw [show ∀ k ξ, ‖‖(stripAnisoWeight r s (k, ξ) : ℂ) *
        stripFourier stripGaussianFirstHarmonic k ξ‖ ^ 2‖ =
        ‖(stripAnisoWeight r s (k, ξ) : ℂ) * stripFourier stripGaussianFirstHarmonic k ξ‖ ^ 2
      from fun _ _ ↦ Real.norm_of_nonneg (sq_nonneg _)]
    rw [show (fun k : ℤ ↦ ∫ ξ : ℝ, ‖(stripAnisoWeight r s (k, ξ) : ℂ) *
        stripFourier stripGaussianFirstHarmonic k ξ‖ ^ 2) =
        Pi.single 1 (∫ ξ : ℝ, (1 + (1 : ℝ) ^ 2) ^ r * (1 + ξ ^ 2) ^ s *
          (2 * Real.pi * Real.exp (-(ξ ^ 2)))) from by
      ext k; rw [heq k]; by_cases hk : k = 1 <;> simp [hk]]
    exact summable_of_ne_finset_zero (s := {1}) fun k hk ↦ Pi.single_eq_of_ne (by simpa using hk) _

/-- `stripGaussianFirstHarmonic` belongs to `MemStripSobolev s` for all `s : ℝ`. -/
theorem memStripSobolev_stripGaussianFirstHarmonic (s : ℝ) :
    MemStripSobolev s stripGaussianFirstHarmonic := by
  have ha := memStripAnisoSobolev_stripGaussianFirstHarmonic (max s 0) (max s 0)
  let u : StripAnisoSobolev (max s 0) (max s 0) :=
    StripAnisoSobolev.ofFun stripGaussianFirstHarmonic ha
  let v := StripAnisoSobolev.toStripSobolevCLM
    (le_max_left s 0) (le_max_left s 0) (by linarith [le_max_left s 0, le_max_right s 0]) u
  refine ⟨memLp_stripGaussianFirstHarmonic, (Lp.memLp v.weighted).ae_eq ?_⟩
  have hv_ae : (⇑v.weighted : PeriodicStripFreq → ℂ) =ᵐ[stripFreqMeasure] fun q ↦
      ((stripIsoWeight s q / stripAnisoWeight (max s 0) (max s 0) q : ℝ) : ℂ) * u.weighted q :=
    coeFn_stripFreqMulLpCLM _ (aesm_weightRatio (continuous_stripIsoWeight_slice s)
        (continuous_stripAnisoWeight_slice (max s 0) (max s 0))
        (stripAnisoWeight_pos (max s 0) (max s 0))) zero_le_one
      (bd_weightRatio (stripIsoWeight_pos s) (stripAnisoWeight_pos (max s 0) (max s 0))
        (stripIsoWeight_le_anisoWeight (le_max_left s 0) (le_max_left s 0)
          (by linarith [le_max_left s 0, le_max_right s 0]))) u.weighted
  filter_upwards [hv_ae, ha.choose_spec.coeFn_toLp] with q hq1 hq2
  rw [hq1]; dsimp only [u, StripAnisoSobolev.ofFun]
  rw [hq2, show ha.choose = memLp_stripGaussianFirstHarmonic from rfl]
  have hne : (stripAnisoWeight (max s 0) (max s 0) q : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (stripAnisoWeight_pos _ _ _).ne'
  push_cast; field_simp [hne]

/-- `stripGaussianFirstHarmonic` lies in the zero-$x$-mean subspace. -/
theorem isStripZeroXMean_stripGaussianFirstHarmonic :
    IsStripZeroXMean (memLp_stripGaussianFirstHarmonic.toLp stripGaussianFirstHarmonic) := by
  refine isStripZeroXMean_of_stripXAvg_eq_zero integrable_stripGaussianFirstHarmonic
    memLp_stripGaussianFirstHarmonic fun y ↦ ?_
  rw [stripXAvg_apply]
  have hmul : (fun x : AddCircle (2 * Real.pi) ↦ stripGaussianFirstHarmonic (x, y)) =
      fun x ↦ Complex.exp (-(y ^ 2) / 2) * AddCircle.fourier 1 x := by
    ext x; rw [stripGaussianFirstHarmonic_apply]; ring
  rw [hmul, stripCircleCoeff_const_mul, stripCircleCoeff_fourier]; simp

end MultipliersHelmholtzAndWitness

end MeasureTheory
