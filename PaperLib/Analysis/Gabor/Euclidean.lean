module

public import PaperLib.Analysis.Gabor.ShortTimeFourier
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv

import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
import TauCeti.MeasureTheory.Function.Lp.Multiplication.Commutant
import TauCeti.MeasureTheory.Function.Lp.Multiplication.Eigenspace
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Euclidean Time-Frequency Shifts and Multidimensional Short-Time Fourier Transform

Coordinate-free time-frequency operators and continuous short-time Fourier transform (STFT) on an
arbitrary finite-dimensional real inner product space $E$ of dimension $d = \dim_{\mathbb{R}} E$:
unitary translation, modulation, and time-frequency shift operators on $L^2(E, \mathbb{C})$; Weyl
commutation, Heisenberg--Weyl composition, strong continuity, unitary dilation intertwining, and
Fourier intertwining; the continuous STFT $V_g f(x, \omega) = \langle M_\omega T_x g, f \rangle$;
symplectic Fourier covariance; phase-space Riemann--Lebesgue cocompact decay; and uniform
continuity on $E \times E$.

Moyal's Plancherel and orthogonality identities and continuous STFT inversion are developed in
`PaperLib.Analysis.Gabor.Moyal`; cross-ambiguity functions, Sussman's phase-uniqueness theorem,
canonical multidimensional Gaussian windows, one-dimensional compatibility bridges, and sharpness
witnesses are developed in `PaperLib.Analysis.Gabor.Ambiguity`.

## Main declarations

- Euclidean time-frequency shifts (`Gabor.Euclidean`): `translateFun`, `modulateFun`,
  `timeFreqShiftFun`, `translateFun_modulateFun_comm`, `timeFreqShiftFun_comp`, `translateLp`,
  `modulateLp`, `timeFreqShiftLp`, `translateLp_modulateLp_comm`, `timeFreqShiftLp_comp`,
  `timeFreqShiftLp_symm_apply`, `continuous_translateLp`, `fourier_translateFun`,
  `fourier_modulateFun`, `fourier_timeFreqShiftFun`, `fourierTransform_timeFreqShiftLp`,
  `fourierTransform_translateLp`, `fourierTransform_modulateLp`, `continuous_modulateLp`,
  `continuous_timeFreqShiftLp`, `dilateLinearIsometryEquiv_timeFreqShiftLp`.
- Multidimensional STFT, covariance, and phase-space decay (`Gabor.Euclidean`): `stftFun`, `stft`,
  `stft_eq_integral`, `stft_toLp_eq_stftFun`, `stftFun_eq_fourier`, `norm_stft_le`,
  `norm_stft_of_lpPhaseEquiv`, `stft_swap`, `norm_stft_swap`, `stft_timeFreqShiftLp_right`,
  `stft_timeFreqShiftLp_left`, `stft_fourierTransform`, `norm_stft_fourierTransform`,
  `continuous_stft`, `tendsto_stft_cocompact`, `uniformContinuous_stft`.

## References

* Philipp Grohs, Lukas Liehr, *Phaseless sampling on square-root lattices*, arXiv:2209.11127
  (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate Real SchwartzMap

namespace Gabor.Euclidean

/-! ### Pointwise Euclidean time-frequency shift operators -/

section PointwiseTranslate

variable {E : Type*} [AddCommGroup E]

/-- Pointwise translation `(T_x g)(t) = g(t - x)` on `E → ℂ`. -/
def translateFun (x : E) (g : E → ℂ) : E → ℂ := fun t ↦ g (t - x)

theorem translateFun_def (x : E) (g : E → ℂ) :
    translateFun x g = fun t ↦ g (t - x) := by rfl

@[simp, grind =]
theorem translateFun_apply (x : E) (g : E → ℂ) (t : E) :
    translateFun x g t = g (t - x) := by rfl

/-- Translation by `0` is the identity on `E → ℂ`. -/
@[simp, grind =]
theorem translateFun_zero (g : E → ℂ) : translateFun (0 : E) g = g := by
  funext t; simp [translateFun_apply]

/-- Composition of pointwise translations `T_x (T_y g) = T_{x + y} g`. -/
theorem translateFun_add (x y : E) (g : E → ℂ) :
    translateFun x (translateFun y g) = translateFun (x + y) g := by
  funext t; simp [translateFun_apply, sub_sub]

end PointwiseTranslate

section PointwiseShift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise modulation `(M_ω g)(t) = exp (2π i ⟪t, ω⟫) * g t` on `E → ℂ`. -/
def modulateFun (ω : E) (g : E → ℂ) : E → ℂ :=
  fun t ↦ Complex.exp (2 * Real.pi * Complex.I * (⟪t, ω⟫_ℝ : ℂ)) * g t

theorem modulateFun_def (ω : E) (g : E → ℂ) : modulateFun ω g =
    fun t ↦ Complex.exp (2 * Real.pi * Complex.I * (⟪t, ω⟫_ℝ : ℂ)) * g t := by rfl

@[simp, grind =]
theorem modulateFun_apply (ω : E) (g : E → ℂ) (t : E) : modulateFun ω g t =
    Complex.exp (2 * Real.pi * Complex.I * (⟪t, ω⟫_ℝ : ℂ)) * g t := by rfl

/-- Modulation by `0` is the identity on `E → ℂ`. -/
@[simp, grind =]
theorem modulateFun_zero (g : E → ℂ) : modulateFun (0 : E) g = g := by
  funext t; simp [modulateFun_apply]

/-- Composition of pointwise modulations `M_{ω₁} (M_{ω₂} g) = M_{ω₁ + ω₂} g`. -/
theorem modulateFun_add (ω₁ ω₂ : E) (g : E → ℂ) :
    modulateFun ω₁ (modulateFun ω₂ g) = modulateFun (ω₁ + ω₂) g := by
  funext t
  simp only [modulateFun_apply, inner_add_right, Complex.ofReal_add, ← mul_assoc,
    ← Complex.exp_add]
  congr 2; ring

/-- Pointwise time-frequency shift `(M_ω T_x g)(t) = exp (2π i ⟪t, ω⟫) * g (t - x)`. -/
def timeFreqShiftFun (x ω : E) (g : E → ℂ) : E → ℂ := modulateFun ω (translateFun x g)

theorem timeFreqShiftFun_def (x ω : E) (g : E → ℂ) :
    timeFreqShiftFun x ω g = modulateFun ω (translateFun x g) := by rfl

@[simp, grind =]
theorem timeFreqShiftFun_apply (x ω : E) (g : E → ℂ) (t : E) :
    timeFreqShiftFun x ω g t =
      Complex.exp (2 * Real.pi * Complex.I * (⟪t, ω⟫_ℝ : ℂ)) * g (t - x) := by rfl

/-- Time-frequency shift at `(0, 0)` is the identity on `E → ℂ`. -/
@[simp, grind =]
theorem timeFreqShiftFun_zero_zero (g : E → ℂ) :
    timeFreqShiftFun (0 : E) (0 : E) g = g := by
  funext t; simp [timeFreqShiftFun_apply]

/-- Pointwise Weyl commutation `T_x M_ω g = exp (-2π i ⟪x, ω⟫) • M_ω T_x g`. -/
theorem translateFun_modulateFun_comm (x ω : E) (g : E → ℂ) :
    translateFun x (modulateFun ω g) =
      fun t ↦ Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ)) *
        timeFreqShiftFun x ω g t := by
  funext t
  simp only [translateFun_apply, modulateFun_apply, timeFreqShiftFun_apply, inner_sub_left,
    Complex.ofReal_sub, ← mul_assoc, ← Complex.exp_add]
  congr 2; ring

/-- Pointwise Heisenberg--Weyl composition law
`M_{ω₁} T_{x₁} (M_{ω₂} T_{x₂} g) = exp (-2π i ⟪x₁, ω₂⟫) • M_{ω₁ + ω₂} T_{x₁ + x₂} g`. -/
theorem timeFreqShiftFun_comp (x₁ ω₁ x₂ ω₂ : E) (g : E → ℂ) :
    timeFreqShiftFun x₁ ω₁ (timeFreqShiftFun x₂ ω₂ g) =
      fun t ↦ Complex.exp (-2 * Real.pi * Complex.I * (⟪x₁, ω₂⟫_ℝ : ℂ)) *
        timeFreqShiftFun (x₁ + x₂) (ω₁ + ω₂) g t := by
  funext t
  simp only [timeFreqShiftFun_apply, inner_sub_left, inner_add_right, Complex.ofReal_sub,
    Complex.ofReal_add, sub_sub, ← mul_assoc, ← Complex.exp_add]
  congr 2; ring

private lemma norm_exp_two_pi_I_inner (x ω : E) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ))‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (⟪x, ω⟫_ℝ : ℂ) =
    ((2 * Real.pi * ⟪x, ω⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma norm_exp_neg_two_pi_I_inner (x ω : E) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ))‖ = 1 := by
  rw [show -2 * (Real.pi : ℂ) * Complex.I * (⟪x, ω⟫_ℝ : ℂ) =
    ((-2 * Real.pi * ⟪x, ω⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma star_exp_two_pi_I_inner (x ω : E) :
    star (Complex.exp (2 * Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ))) =
      Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1; simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring

private lemma star_exp_neg_two_pi_I_inner (x ω : E) :
    star (Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ)) := by
  rw [← star_exp_two_pi_I_inner, star_star]

private lemma continuous_exp_two_pi_I_inner_left (ω : E) :
    Continuous fun t : E ↦ Complex.exp (2 * Real.pi * Complex.I * (⟪t, ω⟫_ℝ : ℂ)) :=
  Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))

/-- Pointwise norm invariance of `timeFreqShiftFun`. -/
@[grind =]
theorem norm_timeFreqShiftFun_apply (x ω : E) (g : E → ℂ) (t : E) :
    ‖timeFreqShiftFun x ω g t‖ = ‖g (t - x)‖ := by
  rw [timeFreqShiftFun_apply, norm_mul, norm_exp_two_pi_I_inner, one_mul]

end PointwiseShift

/-! ### Unitary time-frequency shift operators on `L²(E, ℂ)` -/

section LpShift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Unitary translation `T_x : L²(E, ℂ) ≃ₗᵢ[ℂ] L²(E, ℂ)` sending `f(t)` to `f(t - x)`. -/
def translateLp (x : E) : Lp ℂ 2 (volume : Measure E) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure E) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ
    (measurePreserving_sub_right (volume : Measure E) x)
    (measurePreserving_sub_right (volume : Measure E) (-x))
    (.of_eq (funext fun t ↦ by simp))

theorem translateLp_def (x : E) :
    translateLp x =
      Lp.compMeasurePreservingₗᵢEquiv ℂ
        (measurePreserving_sub_right (volume : Measure E) x)
        (measurePreserving_sub_right (volume : Measure E) (-x))
        (.of_eq (funext fun t ↦ by simp)) := by rfl

/-- Almost-everywhere evaluation of `translateLp`. -/
theorem coeFn_translateLp (x : E) (f : Lp ℂ 2 (volume : Measure E)) :
    (⇑(translateLp x f) : E → ℂ) =ᵐ[volume] translateFun x f := by
  simpa only [translateLp, translateFun_def, Function.comp_def] using
    Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ
      (measurePreserving_sub_right (volume : Measure E) x)
      (measurePreserving_sub_right (volume : Measure E) (-x))
      (.of_eq (funext fun t ↦ by simp)) f

/-- Action of `translateLp` on an explicit `MemLp.toLp` representative. -/
theorem coeFn_translateLp_toLp (x : E) {g : E → ℂ} (hg : MemLp g 2 (volume : Measure E)) :
    (⇑(translateLp x (hg.toLp g)) : E → ℂ) =ᵐ[volume] translateFun x g :=
  (coeFn_translateLp x (hg.toLp g)).trans
    ((measurePreserving_sub_right (volume : Measure E) x).quasiMeasurePreserving.ae_eq_comp
      hg.coeFn_toLp)

@[simp, grind =]
theorem translateLp_zero (f : Lp ℂ 2 (volume : Measure E)) : translateLp (0 : E) f = f :=
  Lp.ext ((coeFn_translateLp (0 : E) f).mono fun _ ht ↦ by
    simpa only [translateFun_apply, sub_zero] using ht)

/-- Group homomorphism law `T_{x + y} = T_x ∘ T_y` on `L²(E, ℂ)`. -/
theorem translateLp_add (x y : E) (f : Lp ℂ 2 (volume : Measure E)) :
    translateLp (x + y) f = translateLp x (translateLp y f) := Lp.ext (by
  filter_upwards [coeFn_translateLp (x + y) f, coeFn_translateLp x (translateLp y f),
    (measurePreserving_sub_right (volume : Measure E) x).quasiMeasurePreserving.ae_eq_comp
      (coeFn_translateLp y f)] with t h12 h1 h2
  simp only [Function.comp_apply, translateFun_apply] at h12 h1 h2
  rw [h12, h1, h2, sub_add_eq_sub_sub])

@[simp, grind =]
theorem translateLp_symm (x : E) : (translateLp x).symm = translateLp (-x) :=
  LinearIsometryEquiv.ext fun f ↦ (translateLp x).injective (by
    rw [LinearIsometryEquiv.apply_symm_apply, ← translateLp_add, add_neg_cancel, translateLp_zero])

/-- Strong continuity of `x ↦ translateLp x f` on `L²(E, ℂ)`. -/
theorem continuous_translateLp (f : Lp ℂ 2 (volume : Measure E)) :
    Continuous fun x : E ↦ translateLp x f := by
  have hcont := (Lp.continuous_compMeasurePreserving_add_right (E := E) (mu := volume)
    ENNReal.ofNat_ne_top f).comp continuous_neg
  refine hcont.congr fun x ↦ Lp.ext ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving f
    (measurePreserving_add_right (volume : Measure E) (-x)),
    coeFn_translateLp x f] with t ht₁ ht₂
  dsimp only [Function.comp_apply] at ht₁ ⊢
  simp only [translateFun_apply] at ht₂
  rw [ht₁, ht₂, sub_eq_add_neg]

private lemma memLp_top_exp_mod (ω : E) :
    MemLp (fun t : E ↦ Complex.exp (2 * Real.pi * Complex.I * (⟪t, ω⟫_ℝ : ℂ))) ⊤
      (volume : Measure E) :=
  memLp_top_of_bound (continuous_exp_two_pi_I_inner_left ω).aestronglyMeasurable 1
    (.of_forall fun t ↦ (norm_exp_two_pi_I_inner t ω).le)

private def modSymbol (ω : E) : Lp ℂ ∞ (volume : Measure E) :=
  (memLp_top_exp_mod ω).toLp _

private lemma coeFn_modSymbol (ω : E) :
    (⇑(modSymbol ω) : E → ℂ) =ᵐ[volume]
      fun t ↦ Complex.exp (2 * Real.pi * Complex.I * (⟪t, ω⟫_ℝ : ℂ)) :=
  (memLp_top_exp_mod ω).coeFn_toLp

private lemma modSymbol_comp_cancel (ω₁ ω₂ : E) (h : ω₁ + ω₂ = 0) :
    Lp.multiplicationOperator (E := ℂ) (modSymbol ω₁) ∘L
      Lp.multiplicationOperator (E := ℂ) (modSymbol ω₂) =
      ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure E)) := by
  rw [Lp.multiplicationOperator_comp_multiplicationOperator]
  have hm : (⇑(modSymbol ω₁ * modSymbol ω₂) : E → ℂ) =ᵐ[volume] fun _ : E ↦ (1 : ℂ) := by
    filter_upwards [Lp.coeFn_mul (modSymbol ω₁) (modSymbol ω₂), coeFn_modSymbol ω₁,
      coeFn_modSymbol ω₂] with t hmul h1 h2
    rw [hmul, Pi.mul_apply, h1, h2, ← Complex.exp_add]
    have h0 : ⟪t, ω₁⟫_ℝ + ⟪t, ω₂⟫_ℝ = 0 := by rw [← inner_add_right, h, inner_zero_right]
    have hc : 2 * Real.pi * Complex.I * (⟪t, ω₁⟫_ℝ : ℂ) +
        2 * Real.pi * Complex.I * (⟪t, ω₂⟫_ℝ : ℂ) = 0 := by
      rw [← mul_add, ← Complex.ofReal_add, h0, Complex.ofReal_zero, mul_zero]
    rw [hc, Complex.exp_zero]
  rw [Lp.multiplicationOperator_of_ae_eq_const hm, one_smul]

/-- Unitary modulation `M_ω : L²(E, ℂ) ≃ₗᵢ[ℂ] L²(E, ℂ)` sending `f(t)` to
`exp (2π i ⟪t, ω⟫) * f(t)`. -/
def modulateLp (ω : E) : Lp ℂ 2 (volume : Measure E) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure E) :=
  LinearIsometryEquiv.ofLinearIsometry
    { toLinearMap := (Lp.multiplicationOperator (E := ℂ) (modSymbol ω)).toLinearMap
      norm_map' := Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one
        ((coeFn_modSymbol ω).mono fun t ht ↦ by rw [ht, norm_exp_two_pi_I_inner]) }
    (Lp.multiplicationOperator (E := ℂ) (modSymbol (-ω))).toLinearMap
    (LinearMap.ext fun f ↦ by simpa using congrFun (congrArg DFunLike.coe
      (modSymbol_comp_cancel ω (-ω) (add_neg_cancel ω))) f)
    (LinearMap.ext fun f ↦ by simpa using congrFun (congrArg DFunLike.coe
      (modSymbol_comp_cancel (-ω) ω (neg_add_cancel ω))) f)

/-- Almost-everywhere evaluation of `modulateLp`. -/
theorem coeFn_modulateLp (ω : E) (f : Lp ℂ 2 (volume : Measure E)) :
    (⇑(modulateLp ω f) : E → ℂ) =ᵐ[volume] modulateFun ω f := by
  filter_upwards [Lp.multiplicationOperator_ae (modSymbol ω) f, coeFn_modSymbol ω] with t ht hu
  simpa only [modulateLp, LinearIsometryEquiv.coe_ofLinearIsometry, LinearIsometry.coe_mk,
    LinearMap.coe_mk, ContinuousLinearMap.coe_coe, modulateFun_apply, smul_eq_mul, hu] using ht

/-- Action of `modulateLp` on an explicit `MemLp.toLp` representative. -/
theorem coeFn_modulateLp_toLp (ω : E) {g : E → ℂ} (hg : MemLp g 2 (volume : Measure E)) :
    (⇑(modulateLp ω (hg.toLp g)) : E → ℂ) =ᵐ[volume] modulateFun ω g := by
  filter_upwards [coeFn_modulateLp ω (hg.toLp g), hg.coeFn_toLp] with t ht hg'
  simp only [modulateFun_apply] at ht ⊢; rw [ht, hg']

@[simp, grind =]
theorem modulateLp_zero (f : Lp ℂ 2 (volume : Measure E)) : modulateLp (0 : E) f = f :=
  Lp.ext ((coeFn_modulateLp (0 : E) f).mono fun _ ht ↦ by
    simpa only [modulateFun_apply, inner_zero_right, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, one_mul] using ht)

/-- Group homomorphism law `M_{ω₁ + ω₂} = M_{ω₁} ∘ M_{ω₂}` on `L²(E, ℂ)`. -/
theorem modulateLp_add (ω₁ ω₂ : E) (f : Lp ℂ 2 (volume : Measure E)) :
    modulateLp (ω₁ + ω₂) f = modulateLp ω₁ (modulateLp ω₂ f) := Lp.ext (by
  filter_upwards [coeFn_modulateLp (ω₁ + ω₂) f, coeFn_modulateLp ω₁ (modulateLp ω₂ f),
    coeFn_modulateLp ω₂ f] with t h12 h1 h2
  simp only [modulateFun_apply] at h12 h1 h2
  rw [h12, h1, h2, inner_add_right, Complex.ofReal_add, ← mul_assoc, ← Complex.exp_add]
  congr 2; ring)

@[simp, grind =]
theorem modulateLp_symm (ω : E) : (modulateLp ω).symm = modulateLp (-ω) :=
  LinearIsometryEquiv.ext fun f ↦ (modulateLp ω).injective (by
    rw [LinearIsometryEquiv.apply_symm_apply, ← modulateLp_add, add_neg_cancel, modulateLp_zero])

/-- Unitary time-frequency shift `M_ω T_x : L²(E, ℂ) ≃ₗᵢ[ℂ] L²(E, ℂ)`. -/
def timeFreqShiftLp (x ω : E) : Lp ℂ 2 (volume : Measure E) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure E) :=
  (translateLp x).trans (modulateLp ω)

theorem timeFreqShiftLp_def (x ω : E) :
    timeFreqShiftLp x ω = (translateLp x).trans (modulateLp ω) := by rfl

@[simp, grind =]
theorem timeFreqShiftLp_apply (x ω : E) (f : Lp ℂ 2 (volume : Measure E)) :
    timeFreqShiftLp x ω f = modulateLp ω (translateLp x f) := by rfl

/-- Almost-everywhere evaluation of `timeFreqShiftLp`. -/
theorem coeFn_timeFreqShiftLp (x ω : E) (f : Lp ℂ 2 (volume : Measure E)) :
    (⇑(timeFreqShiftLp x ω f) : E → ℂ) =ᵐ[volume] timeFreqShiftFun x ω f := by
  filter_upwards [coeFn_modulateLp ω (translateLp x f), coeFn_translateLp x f] with t hm ht
  simp only [timeFreqShiftLp_apply, modulateFun_apply, translateFun_apply,
    timeFreqShiftFun_apply] at hm ht ⊢
  rw [hm, ht]

/-- Action of `timeFreqShiftLp` on an explicit `MemLp.toLp` representative. -/
theorem coeFn_timeFreqShiftLp_toLp (x ω : E) {g : E → ℂ}
    (hg : MemLp g 2 (volume : Measure E)) :
    (⇑(timeFreqShiftLp x ω (hg.toLp g)) : E → ℂ) =ᵐ[volume] timeFreqShiftFun x ω g := by
  filter_upwards [coeFn_modulateLp ω (translateLp x (hg.toLp g)),
    coeFn_translateLp_toLp x hg] with t hm ht
  simp only [timeFreqShiftLp_apply, modulateFun_apply, translateFun_apply,
    timeFreqShiftFun_apply] at hm ht ⊢
  rw [hm, ht]

/-- Time-frequency shift at `(0, 0)` is the identity on `L²(E, ℂ)`. -/
@[grind =]
theorem timeFreqShiftLp_zero_zero (f : Lp ℂ 2 (volume : Measure E)) :
    timeFreqShiftLp (0 : E) (0 : E) f = f := by simp [timeFreqShiftLp_apply]

/-- Weyl commutation on `L²(E, ℂ)`:
`T_x (M_ω f) = exp (-2π i ⟪x, ω⟫) • M_ω T_x f`. -/
theorem translateLp_modulateLp_comm (x ω : E) (f : Lp ℂ 2 (volume : Measure E)) :
    translateLp x (modulateLp ω f) =
      Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ)) • timeFreqShiftLp x ω f :=
  Lp.ext (by
    filter_upwards [coeFn_translateLp x (modulateLp ω f),
      (measurePreserving_sub_right (volume : Measure E) x).quasiMeasurePreserving.ae_eq_comp
        (coeFn_modulateLp ω f),
      Lp.coeFn_smul (Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ)))
        (timeFreqShiftLp x ω f),
      coeFn_timeFreqShiftLp x ω f] with t htr hmod hsmul htfs
    simp only [Function.comp_apply, translateFun_apply, modulateFun_apply, Pi.smul_apply,
      smul_eq_mul, timeFreqShiftFun_apply] at htr hmod hsmul htfs
    rw [htr, hmod, hsmul, htfs, inner_sub_left, Complex.ofReal_sub, ← mul_assoc, ← Complex.exp_add]
    congr 2; ring)

/-- Heisenberg--Weyl composition law on `L²(E, ℂ)`:
`M_{ω₁} T_{x₁} (M_{ω₂} T_{x₂} f) = exp (-2π i ⟪x₁, ω₂⟫) • M_{ω₁ + ω₂} T_{x₁ + x₂} f`. -/
theorem timeFreqShiftLp_comp (x₁ ω₁ x₂ ω₂ : E) (f : Lp ℂ 2 (volume : Measure E)) :
    timeFreqShiftLp x₁ ω₁ (timeFreqShiftLp x₂ ω₂ f) =
      Complex.exp (-2 * Real.pi * Complex.I * (⟪x₁, ω₂⟫_ℝ : ℂ)) •
        timeFreqShiftLp (x₁ + x₂) (ω₁ + ω₂) f := by
  simp only [timeFreqShiftLp_apply]
  rw [translateLp_modulateLp_comm, map_smul, timeFreqShiftLp_apply, ← modulateLp_add,
    ← translateLp_add]

/-- Inverse/adjoint formula `(M_ω T_x)⁻¹ f = exp (-2π i ⟪x, ω⟫) • M_{-ω} T_{-x} f`. -/
theorem timeFreqShiftLp_symm_apply (x ω : E) (f : Lp ℂ 2 (volume : Measure E)) :
    (timeFreqShiftLp x ω).symm f =
      Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ)) • timeFreqShiftLp (-x) (-ω) f := by
  have hsymm : (timeFreqShiftLp x ω).symm = (modulateLp (-ω)).trans (translateLp (-x)) := by
    rw [timeFreqShiftLp_def, LinearIsometryEquiv.symm_trans, modulateLp_symm, translateLp_symm]
  rw [hsymm, LinearIsometryEquiv.trans_apply, translateLp_modulateLp_comm, inner_neg_left,
    inner_neg_right, neg_neg]

/-! ### Fourier and unitary dilation intertwining on `E` and `L²(E, ℂ)` -/

/-- Pointwise Fourier transform of a time-frequency shift on `E`:
`𝓕 (M_ω T_x f) ξ = exp (2π i ⟪x, ω⟫) * (M_{-x} T_ω (𝓕 f)) ξ`. -/
theorem fourier_timeFreqShiftFun (x ω : E) (f : E → ℂ) (ξ : E) :
    𝓕 (timeFreqShiftFun x ω f) ξ =
      Complex.exp (2 * Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ)) *
        timeFreqShiftFun ω (-x) (𝓕 f) ξ := by
  simp only [Real.fourier_eq', timeFreqShiftFun_apply, smul_eq_mul]
  rw [← integral_add_right_eq_self (μ := (volume : Measure E)) _ x, ← integral_const_mul,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  simp only [add_sub_cancel_right]
  rw [inner_add_left, inner_add_left, inner_neg_right, inner_sub_right, real_inner_comm x ξ]
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_neg,
    Complex.ofReal_ofNat, ← mul_assoc, ← Complex.exp_add]
  congr 2; ring

/-- Pointwise Fourier transform of a translation on `E`. -/
theorem fourier_translateFun (x : E) (f : E → ℂ) (ξ : E) :
    𝓕 (translateFun x f) ξ = modulateFun (-x) (𝓕 f) ξ := by
  simpa [timeFreqShiftFun_def] using fourier_timeFreqShiftFun x 0 f ξ

/-- Pointwise Fourier transform of a modulation on `E`. -/
theorem fourier_modulateFun (ω : E) (f : E → ℂ) (ξ : E) :
    𝓕 (modulateFun ω f) ξ = translateFun ω (𝓕 f) ξ := by
  simpa [timeFreqShiftFun_def] using fourier_timeFreqShiftFun 0 ω f ξ

/-- Unitary `L²(E, ℂ)` Fourier transform intertwining with time-frequency shifts:
`𝓕 (M_ω T_x f) = exp (2π i ⟪x, ω⟫) • M_{-x} T_ω (𝓕 f)`. -/
theorem fourierTransform_timeFreqShiftLp (x ω : E) (f : Lp ℂ 2 (volume : Measure E)) :
    Lp.fourierTransformₗᵢ E ℂ (timeFreqShiftLp x ω f) =
      Complex.exp (2 * Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ)) •
        timeFreqShiftLp ω (-x) (Lp.fourierTransformₗᵢ E ℂ f) := by
  refine DenseRange.induction_on (p := fun g : Lp ℂ 2 (volume : Measure E) ↦
      Lp.fourierTransformₗᵢ E ℂ (timeFreqShiftLp x ω g) =
        Complex.exp (2 * Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ)) •
          timeFreqShiftLp ω (-x) (Lp.fourierTransformₗᵢ E ℂ g))
    (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (p := 2) (μ := (volume : Measure E))
      ENNReal.ofNat_ne_top) f
    (isClosed_eq (by fun_prop) (by fun_prop))
    fun φ ↦ ?_
  dsimp only [SchwartzMap.toLpCLM_apply]
  have hφ1 : Integrable (φ : E → ℂ) volume := φ.integrable
  have hφ2 : MemLp (φ : E → ℂ) 2 volume := φ.memLp 2 (by simp) volume
  have htr2 : MemLp (translateFun x φ) 2 volume :=
    hφ2.comp_measurePreserving (measurePreserving_sub_right volume x)
  have htfs_int : Integrable (timeFreqShiftFun x ω φ) volume :=
    (hφ1.comp_sub_right x).norm.mono'
      ((memLp_top_exp_mod ω).aestronglyMeasurable.mul
        (hφ1.comp_sub_right x).aestronglyMeasurable)
      (.of_forall fun t ↦ (norm_timeFreqShiftFun_apply x ω φ t).le)
  have htfs_mem : MemLp (timeFreqShiftFun x ω φ) 2 volume :=
    htr2.norm.mono'
      ((memLp_top_exp_mod ω).aestronglyMeasurable.mul htr2.aestronglyMeasurable)
      (.of_forall fun t ↦ (norm_timeFreqShiftFun_apply x ω φ t).le)
  apply Lp.ext
  rw [show φ.toLp 2 volume = hφ2.toLp φ from φ.toLp_of_ne_zero (by simp),
    Lp.ext ((coeFn_timeFreqShiftLp_toLp x ω hφ2).trans htfs_mem.coeFn_toLp.symm),
    show Lp.fourierTransformₗᵢ E ℂ (hφ2.toLp φ) =
      (hφ1.memLp_fourier_two hφ2).toLp (𝓕 (φ : E → ℂ)) from
      Lp.ext ((hφ1.coeFn_fourier_toLp hφ2).trans (hφ1.memLp_fourier_two hφ2).coeFn_toLp.symm)]
  filter_upwards [htfs_int.coeFn_fourier_toLp htfs_mem,
    Lp.coeFn_smul (Complex.exp (2 * Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ)))
      (timeFreqShiftLp ω (-x) ((hφ1.memLp_fourier_two hφ2).toLp (𝓕 (φ : E → ℂ)))),
    coeFn_timeFreqShiftLp_toLp ω (-x) (hφ1.memLp_fourier_two hφ2)] with ξ hξ1 hξ2 hξ3
  simp only [Pi.smul_apply, smul_eq_mul] at hξ2
  change ⇑(𝓕 (htfs_mem.toLp (timeFreqShiftFun x ω φ)) : Lp ℂ 2 (volume : Measure E)) ξ = _
  rw [hξ1, hξ2, hξ3]
  exact fourier_timeFreqShiftFun x ω φ ξ

/-- Unitary `L²(E, ℂ)` Fourier transform of a translation: `𝓕 (T_x f) = M_{-x} (𝓕 f)`. -/
theorem fourierTransform_translateLp (x : E) (f : Lp ℂ 2 (volume : Measure E)) :
    Lp.fourierTransformₗᵢ E ℂ (translateLp x f) =
      modulateLp (-x) (Lp.fourierTransformₗᵢ E ℂ f) := by
  simpa [timeFreqShiftLp_apply] using fourierTransform_timeFreqShiftLp x 0 f

/-- Unitary `L²(E, ℂ)` Fourier transform of a modulation: `𝓕 (M_ω f) = T_ω (𝓕 f)`. -/
theorem fourierTransform_modulateLp (ω : E) (f : Lp ℂ 2 (volume : Measure E)) :
    Lp.fourierTransformₗᵢ E ℂ (modulateLp ω f) =
      translateLp ω (Lp.fourierTransformₗᵢ E ℂ f) := by
  simpa [timeFreqShiftLp_apply] using fourierTransform_timeFreqShiftLp 0 ω f

/-- Strong continuity of `ω ↦ modulateLp ω f` on `L²(E, ℂ)`. -/
theorem continuous_modulateLp (f : Lp ℂ 2 (volume : Measure E)) :
    Continuous fun ω : E ↦ modulateLp ω f := by
  have heq : (fun ω : E ↦ modulateLp ω f) =
      fun ω ↦ (Lp.fourierTransformₗᵢ E ℂ).symm
        (translateLp ω (Lp.fourierTransformₗᵢ E ℂ f)) := by
    funext ω; rw [← fourierTransform_modulateLp, LinearIsometryEquiv.symm_apply_apply]
  rw [heq]
  exact (Lp.fourierTransformₗᵢ E ℂ).symm.continuous.comp (continuous_translateLp _)

/-- Joint strong continuity of `(x, ω) ↦ timeFreqShiftLp x ω f` on `L²(E, ℂ)`. -/
theorem continuous_timeFreqShiftLp (f : Lp ℂ 2 (volume : Measure E)) :
    Continuous fun p : E × E ↦ timeFreqShiftLp p.1 p.2 f := by
  rw [continuous_iff_continuousAt]
  intro p₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuousAt_iff.mp
    (continuous_translateLp f).continuousAt (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuousAt_iff.mp
    (continuous_modulateLp (translateLp p₀.1 f)).continuousAt (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p hp ↦ ?_⟩
  have hp1 : dist p.1 p₀.1 < δ₁ := ((le_max_left _ _).trans_lt hp).trans_le (min_le_left _ _)
  have hp2 : dist p.2 p₀.2 < δ₂ := ((le_max_right _ _).trans_lt hp).trans_le (min_le_right _ _)
  simp only [timeFreqShiftLp_apply]
  calc dist (modulateLp p.2 (translateLp p.1 f)) (modulateLp p₀.2 (translateLp p₀.1 f))
      = ‖modulateLp p.2 (translateLp p.1 f) - modulateLp p₀.2 (translateLp p₀.1 f)‖ :=
        dist_eq_norm _ _
    _ ≤ ‖modulateLp p.2 (translateLp p.1 f) - modulateLp p.2 (translateLp p₀.1 f)‖ +
        ‖modulateLp p.2 (translateLp p₀.1 f) - modulateLp p₀.2 (translateLp p₀.1 f)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = dist (translateLp p.1 f) (translateLp p₀.1 f) +
        dist (modulateLp p.2 (translateLp p₀.1 f)) (modulateLp p₀.2 (translateLp p₀.1 f)) := by
        rw [← map_sub, (modulateLp p.2).norm_map, dist_eq_norm, dist_eq_norm]
    _ < ε / 2 + ε / 2 := add_lt_add (h₁ hp1) (h₂ hp2)
    _ = ε := add_halves ε

/-- Intertwining of `MeasureTheory.Lp.dilateLinearIsometryEquiv` with `timeFreqShiftLp`:
`D_c (M_ω T_x f) = M_{c • ω} T_{c⁻¹ • x} (D_c f)` for `c ≠ 0`. -/
theorem dilateLinearIsometryEquiv_timeFreqShiftLp {c : ℝ} (hc : c ≠ 0) (x ω : E)
    (f : Lp ℂ 2 (volume : Measure E)) :
    Lp.dilateLinearIsometryEquiv E ℂ c hc (timeFreqShiftLp x ω f) =
      timeFreqShiftLp (c⁻¹ • x) (c • ω) (Lp.dilateLinearIsometryEquiv E ℂ c hc f) :=
  Lp.ext (by
    have hqmp_c := Measure.quasiMeasurePreserving_smul (volume : Measure E) hc
    have hqmp_t :=
      (measurePreserving_sub_right (volume : Measure E) (c⁻¹ • x)).quasiMeasurePreserving
    filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv (E := E) (H := ℂ) c hc
        (timeFreqShiftLp x ω f),
      hqmp_c.ae_eq_comp (coeFn_timeFreqShiftLp x ω f),
      coeFn_timeFreqShiftLp (c⁻¹ • x) (c • ω) (Lp.dilateLinearIsometryEquiv E ℂ c hc f),
      hqmp_t.ae_eq_comp (Lp.coeFn_dilateLinearIsometryEquiv (E := E) (H := ℂ) c hc f)]
      with t h1 h2 h3 h4
    simp only [Function.comp_apply, timeFreqShiftFun_apply, Complex.real_smul] at h1 h2 h3 h4
    rw [h1, h2, h3, h4, inner_smul_left, inner_smul_right, RCLike.conj_to_real, smul_sub,
      smul_inv_smul₀ hc]
    ring)

end LpShift

/-! ### Multidimensional short-time Fourier transform, covariance, and decay -/

section STFT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Pointwise short-time Fourier transform
`V_g f(x, ω) = ∫ t : E, f t * star (g (t - x)) * exp (-2π i ⟪t, ω⟫)`. -/
def stftFun (g f : E → ℂ) (x ω : E) : ℂ :=
  ∫ t : E, f t * star (g (t - x)) * Complex.exp (-2 * Real.pi * Complex.I * (⟪t, ω⟫_ℝ : ℂ))

theorem stftFun_def (g f : E → ℂ) (x ω : E) : stftFun g f x ω =
    ∫ t : E, f t * star (g (t - x)) *
      Complex.exp (-2 * Real.pi * Complex.I * (⟪t, ω⟫_ℝ : ℂ)) := by rfl

@[simp, grind =]
theorem stftFun_apply (g f : E → ℂ) (x ω : E) : stftFun g f x ω =
    ∫ t : E, f t * star (g (t - x)) *
      Complex.exp (-2 * Real.pi * Complex.I * (⟪t, ω⟫_ℝ : ℂ)) := by rfl

/-- Frequency-slice representation `V_g f(x, ω) = 𝓕 (t ↦ f t * star (g (t - x))) ω`. -/
theorem stftFun_eq_fourier (g f : E → ℂ) (x ω : E) :
    stftFun g f x ω = 𝓕 (fun t : E ↦ f t * star (g (t - x))) ω := by
  rw [stftFun_apply, Real.fourier_eq']
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [smul_eq_mul, show Complex.exp (↑(-2 * Real.pi * ⟪t, ω⟫_ℝ) * Complex.I) =
    Complex.exp (-2 * Real.pi * Complex.I * (⟪t, ω⟫_ℝ : ℂ)) by congr 1; push_cast; ring, mul_comm]

/-- Hilbert-space short-time Fourier transform `V_g f(x, ω) = ⟪M_ω T_x g, f⟫_ℂ` on `L²(E, ℂ)`. -/
def stft (g f : Lp ℂ 2 (volume : Measure E)) (x ω : E) : ℂ :=
  ⟪timeFreqShiftLp x ω g, f⟫_ℂ

theorem stft_def (g f : Lp ℂ 2 (volume : Measure E)) (x ω : E) :
    stft g f x ω = ⟪timeFreqShiftLp x ω g, f⟫_ℂ := by rfl

@[simp, grind =]
theorem stft_apply (g f : Lp ℂ 2 (volume : Measure E)) (x ω : E) :
    stft g f x ω = ⟪timeFreqShiftLp x ω g, f⟫_ℂ := by rfl

/-- Value of `stft` at the origin `(0, 0)` equals the `L²` inner product `⟪g, f⟫_ℂ`. -/
@[grind =]
theorem stft_zero_zero (g f : Lp ℂ 2 (volume : Measure E)) :
    stft g f 0 0 = ⟪g, f⟫_ℂ := by simp [stft_apply]

/-- Integral representation of `stft` on `L²(E, ℂ)`. -/
theorem stft_eq_integral (g f : Lp ℂ 2 (volume : Measure E)) (x ω : E) :
    stft g f x ω =
      ∫ t : E, (f : E → ℂ) t * star ((g : E → ℂ) (t - x)) *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪t, ω⟫_ℝ : ℂ)) := by
  rw [stft_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_timeFreqShiftLp x ω g] with t ht
  rw [RCLike.inner_apply, ht, timeFreqShiftFun_apply, starRingEnd_apply, star_mul',
    star_exp_two_pi_I_inner]
  ring

/-- Agreement of `stft` on `MemLp.toLp` classes with `stftFun`. -/
theorem stft_toLp_eq_stftFun {g f : E → ℂ} (hg : MemLp g 2 (volume : Measure E))
    (hf : MemLp f 2 (volume : Measure E)) (x ω : E) :
    stft (hg.toLp g) (hf.toLp f) x ω = stftFun g f x ω := by
  rw [stft_eq_integral, stftFun_apply]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp,
    (measurePreserving_sub_right (volume : Measure E) x).quasiMeasurePreserving.ae_eq_comp
      hg.coeFn_toLp] with t hft hgt
  dsimp only [Function.comp_apply] at hgt
  rw [hft, hgt]

/-- Additivity of `stft` in the signal `f`. -/
theorem stft_add_right (g f₁ f₂ : Lp ℂ 2 (volume : Measure E)) (x ω : E) :
    stft g (f₁ + f₂) x ω = stft g f₁ x ω + stft g f₂ x ω := by
  simp only [stft_apply, inner_add_right]

/-- Homogeneity of `stft` in the signal `f`. -/
theorem stft_smul_right (g : Lp ℂ 2 (volume : Measure E)) (c : ℂ)
    (f : Lp ℂ 2 (volume : Measure E)) (x ω : E) :
    stft g (c • f) x ω = c * stft g f x ω := by
  simp only [stft_apply, inner_smul_right]

/-- Evaluation of `stft` at the zero signal. -/
@[grind =]
theorem stft_zero_right (g : Lp ℂ 2 (volume : Measure E)) (x ω : E) :
    stft g 0 x ω = 0 := by simp only [stft_apply, inner_zero_right]

/-- Subtraction linearity of `stft` in the signal `f`. -/
theorem stft_sub_right (g f₁ f₂ : Lp ℂ 2 (volume : Measure E)) (x ω : E) :
    stft g (f₁ - f₂) x ω = stft g f₁ x ω - stft g f₂ x ω := by
  simp only [stft_apply, inner_sub_right]

/-- Additivity of `stft` in the window `g`. -/
theorem stft_add_left (g₁ g₂ f : Lp ℂ 2 (volume : Measure E)) (x ω : E) :
    stft (g₁ + g₂) f x ω = stft g₁ f x ω + stft g₂ f x ω := by
  rw [stft_apply, map_add, inner_add_left, ← stft_apply, ← stft_apply]

/-- Conjugate-homogeneity of `stft` in the window `g`. -/
theorem stft_smul_left (c : ℂ) (g f : Lp ℂ 2 (volume : Measure E)) (x ω : E) :
    stft (c • g) f x ω = star c * stft g f x ω := by
  rw [stft_apply, map_smul, inner_smul_left, starRingEnd_apply, ← stft_apply]

/-- Evaluation of `stft` at the zero window. -/
@[grind =]
theorem stft_zero_left (f : Lp ℂ 2 (volume : Measure E)) (x ω : E) :
    stft 0 f x ω = 0 := by rw [stft_apply, map_zero, inner_zero_left]

/-- Subtraction linearity of `stft` in the window `g`. -/
theorem stft_sub_left (g₁ g₂ f : Lp ℂ 2 (volume : Measure E)) (x ω : E) :
    stft (g₁ - g₂) f x ω = stft g₁ f x ω - stft g₂ f x ω := by
  rw [stft_apply, map_sub, inner_sub_left, ← stft_apply, ← stft_apply]

/-- Uniform Cauchy--Schwarz bound `‖stft g f x ω‖ ≤ ‖g‖ * ‖f‖`. -/
theorem norm_stft_le (g f : Lp ℂ 2 (volume : Measure E)) (x ω : E) :
    ‖stft g f x ω‖ ≤ ‖g‖ * ‖f‖ := by
  calc ‖stft g f x ω‖ ≤ ‖timeFreqShiftLp x ω g‖ * ‖f‖ := by
        rw [stft_apply]; exact norm_inner_le_norm _ _
    _ = ‖g‖ * ‖f‖ := by rw [(timeFreqShiftLp x ω).norm_map]

/-- Global phase invariance of the STFT modulus on `L²(E, ℂ)`. -/
theorem norm_stft_of_lpPhaseEquiv (g : Lp ℂ 2 (volume : Measure E))
    {f h : Lp ℂ 2 (volume : Measure E)} (hfh : Gabor.LpPhaseEquiv f h) (x ω : E) :
    ‖stft g f x ω‖ = ‖stft g h x ω‖ := by
  rw [Gabor.lpPhaseEquiv_iff] at hfh
  obtain ⟨θ, rfl⟩ := hfh
  rw [stft_smul_right, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Conjugate-swap relation `V_g f(x, ω) = exp (-2π i ⟪x, ω⟫) * star (V_f g(-x, -ω))`. -/
theorem stft_swap (g f : Lp ℂ 2 (volume : Measure E)) (x ω : E) :
    stft g f x ω =
      Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ)) * star (stft f g (-x) (-ω)) := by
  have hiso : ⟪timeFreqShiftLp x ω g, f⟫_ℂ = ⟪g, (timeFreqShiftLp x ω).symm f⟫_ℂ := by
    rw [← (timeFreqShiftLp x ω).inner_map_map g ((timeFreqShiftLp x ω).symm f),
      LinearIsometryEquiv.apply_symm_apply]
  rw [stft_apply, hiso, timeFreqShiftLp_symm_apply, inner_smul_right, ← inner_conj_symm g,
    starRingEnd_apply, ← stft_apply]

/-- Modulus reflection symmetry `‖stft f g (-x) (-ω)‖ = ‖stft g f x ω‖`. -/
@[grind =]
theorem norm_stft_swap (g f : Lp ℂ 2 (volume : Measure E)) (x ω : E) :
    ‖stft f g (-x) (-ω)‖ = ‖stft g f x ω‖ := by
  rw [stft_swap g f x ω, norm_mul, norm_exp_neg_two_pi_I_inner, one_mul, norm_star]

/-- Covariance of `stft` under a time-frequency shift of the signal:
`V_g (M_η T_y f)(x, ω) = exp (-2π i ⟪y, ω - η⟫) * V_g f(x - y, ω - η)`. -/
theorem stft_timeFreqShiftLp_right (g f : Lp ℂ 2 (volume : Measure E)) (y η x ω : E) :
    stft g (timeFreqShiftLp y η f) x ω =
      Complex.exp (-2 * Real.pi * Complex.I * (⟪y, ω - η⟫_ℝ : ℂ)) *
        stft g f (x - y) (ω - η) := by
  have hiso : ⟪timeFreqShiftLp x ω g, timeFreqShiftLp y η f⟫_ℂ =
      ⟪(timeFreqShiftLp y η).symm (timeFreqShiftLp x ω g), f⟫_ℂ := by
    rw [← (timeFreqShiftLp y η).inner_map_map
      ((timeFreqShiftLp y η).symm (timeFreqShiftLp x ω g)) f,
      LinearIsometryEquiv.apply_symm_apply]
  rw [stft_apply, hiso, timeFreqShiftLp_symm_apply, timeFreqShiftLp_comp, smul_smul,
    inner_smul_left, starRingEnd_apply, show -y + x = x - y by abel,
    show -η + ω = ω - η by abel, ← stft_apply, ← Complex.exp_add, Complex.star_def,
    ← Complex.exp_conj]
  congr 2
  simp only [inner_neg_left, inner_sub_right, Complex.ofReal_neg, Complex.ofReal_sub, map_add,
    map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- Modulus translation covariance of `stft` under a time-frequency shift of the signal. -/
@[grind =]
theorem norm_stft_timeFreqShiftLp_right (g f : Lp ℂ 2 (volume : Measure E)) (y η x ω : E) :
    ‖stft g (timeFreqShiftLp y η f) x ω‖ = ‖stft g f (x - y) (ω - η)‖ := by
  rw [stft_timeFreqShiftLp_right, norm_mul, norm_exp_neg_two_pi_I_inner, one_mul]

/-- Covariance of `stft` under a time-frequency shift of the window:
`V_{M_η T_y g} f(x, ω) = exp (2π i ⟪x, η⟫) * V_g f(x + y, ω + η)`. -/
theorem stft_timeFreqShiftLp_left (g f : Lp ℂ 2 (volume : Measure E)) (y η x ω : E) :
    stft (timeFreqShiftLp y η g) f x ω =
      Complex.exp (2 * Real.pi * Complex.I * (⟪x, η⟫_ℝ : ℂ)) *
        stft g f (x + y) (ω + η) := by
  rw [stft_apply, timeFreqShiftLp_comp, inner_smul_left, starRingEnd_apply,
    star_exp_neg_two_pi_I_inner, ← stft_apply]

/-- Symplectic Fourier covariance:
`V_{𝓕 g} (𝓕 f)(x, ω) = exp (-2π i ⟪x, ω⟫) * V_g f(-ω, x)`. -/
theorem stft_fourierTransform (g f : Lp ℂ 2 (volume : Measure E)) (x ω : E) :
    stft (Lp.fourierTransformₗᵢ E ℂ g) (Lp.fourierTransformₗᵢ E ℂ f) x ω =
      Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ)) * stft g f (-ω) x := by
  have h := (Lp.fourierTransformₗᵢ E ℂ).inner_map_map (timeFreqShiftLp (-ω) x g) f
  rw [fourierTransform_timeFreqShiftLp, neg_neg, inner_smul_left, starRingEnd_apply,
    star_exp_two_pi_I_inner, inner_neg_left, real_inner_comm x ω] at h
  rw [stft_apply]
  calc ⟪timeFreqShiftLp x ω (Lp.fourierTransformₗᵢ E ℂ g), Lp.fourierTransformₗᵢ E ℂ f⟫_ℂ
      = Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ)) *
          (Complex.exp (2 * Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ)) *
            ⟪timeFreqShiftLp x ω (Lp.fourierTransformₗᵢ E ℂ g),
              Lp.fourierTransformₗᵢ E ℂ f⟫_ℂ) := by
          rw [← mul_assoc, ← Complex.exp_add,
            show -2 * Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ) +
              2 * Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ) = 0 by ring,
            Complex.exp_zero, one_mul]
    _ = Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ)) * stft g f (-ω) x := by
          congr 1; simpa [stft_apply, Complex.ofReal_neg, mul_neg, neg_mul] using h

/-- Symplectic Fourier modulus covariance `‖stft (𝓕 g) (𝓕 f) x ω‖ = ‖stft g f (-ω) x‖`. -/
@[grind =]
theorem norm_stft_fourierTransform (g f : Lp ℂ 2 (volume : Measure E)) (x ω : E) :
    ‖stft (Lp.fourierTransformₗᵢ E ℂ g) (Lp.fourierTransformₗᵢ E ℂ f) x ω‖ =
      ‖stft g f (-ω) x‖ := by
  rw [stft_fourierTransform, norm_mul, norm_exp_neg_two_pi_I_inner, one_mul]

/-- Joint continuity of `(x, ω) ↦ stft g f x ω` on `E × E`. -/
theorem continuous_stft (g f : Lp ℂ 2 (volume : Measure E)) :
    Continuous fun p : E × E ↦ stft g f p.1 p.2 :=
  (continuous_timeFreqShiftLp g).inner continuous_const

private lemma tendsto_integral_schwartz_mul_shift_cocompact (φ ψ : 𝓢(E, ℂ)) :
    Tendsto (fun x : E ↦ ∫ t : E, ‖ψ t‖ * ‖φ (t - x)‖) (cocompact E) (𝓝 0) := by
  let M₀ : ℝ := SchwartzMap.seminorm ℝ 0 0 φ
  let M₁ : ℝ := SchwartzMap.seminorm ℝ 1 0 φ
  have hψ0 : Integrable (fun t : E ↦ ‖ψ t‖) volume := ψ.integrable.norm
  have hψ1 : Integrable (fun t : E ↦ ‖t‖ ^ 1 * ‖ψ t‖) volume := ψ.integrable_pow_mul volume 1
  let B : E → ℝ := fun t ↦ M₀ * (‖t‖ ^ 1 * ‖ψ t‖) + M₁ * ‖ψ t‖
  have hB_int : Integrable B volume := (hψ1.const_mul M₀).add (hψ0.const_mul M₁)
  let K : ℝ := ∫ t : E, B t
  have hK_bound : ∀ x : E, ‖x‖ * (∫ t : E, ‖ψ t‖ * ‖φ (t - x)‖) ≤ K := by
    intro x
    have hf_int : Integrable (fun t : E ↦ ‖ψ t‖ * ‖φ (t - x)‖) volume :=
      (ψ.memLp 2 (by simp) volume).norm.integrable_mul
        ((φ.memLp 2 (by simp) volume).comp_measurePreserving
          (measurePreserving_sub_right volume x)).norm
    rw [← integral_const_mul]
    refine integral_mono (hf_int.const_mul ‖x‖) hB_int fun t ↦ ?_
    dsimp only [B]
    have htri : ‖x‖ ≤ ‖t‖ + ‖t - x‖ := by
      simpa only [add_sub_cancel, norm_sub_rev] using norm_add_le t (x - t)
    have h0 : ‖φ (t - x)‖ ≤ M₀ := by
      simpa [M₀] using SchwartzMap.le_seminorm ℝ 0 0 φ (t - x)
    have h1 : ‖t - x‖ * ‖φ (t - x)‖ ≤ M₁ := by
      simpa [M₁, pow_one] using SchwartzMap.le_seminorm ℝ 1 0 φ (t - x)
    calc ‖x‖ * (‖ψ t‖ * ‖φ (t - x)‖)
        ≤ (‖t‖ + ‖t - x‖) * (‖ψ t‖ * ‖φ (t - x)‖) :=
          mul_le_mul_of_nonneg_right htri (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = ‖φ (t - x)‖ * (‖t‖ ^ 1 * ‖ψ t‖) + ‖ψ t‖ * (‖t - x‖ * ‖φ (t - x)‖) := by ring
      _ ≤ M₀ * (‖t‖ ^ 1 * ‖ψ t‖) + ‖ψ t‖ * M₁ :=
          add_le_add
            (mul_le_mul_of_nonneg_right h0 (mul_nonneg (pow_nonneg (norm_nonneg _) _)
              (norm_nonneg _)))
            (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
      _ = M₀ * (‖t‖ ^ 1 * ‖ψ t‖) + M₁ * ‖ψ t‖ := by ring
  rw [← Metric.cobounded_eq_cocompact, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_cobounded_le_norm (max 1 (K / ε + 1))] with x hx
  have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hx)
  have hI_nonneg : 0 ≤ ∫ t : E, ‖ψ t‖ * ‖φ (t - x)‖ :=
    integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hI_nonneg]
  have hlt : K < ε * ‖x‖ := by
    have h1 : K / ε < ‖x‖ := lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans hx)
    exact ((div_lt_iff₀ hε).mp h1).trans_eq (mul_comm _ _)
  exact ((le_div_iff₀' hx_pos).mpr (hK_bound x)).trans_lt ((div_lt_iff₀ hx_pos).mpr hlt)

private lemma tendsto_stft_schwartz_cocompact (φ ψ : 𝓢(E, ℂ)) :
    Tendsto (fun p : E × E ↦ stft (φ.toLp 2 volume) (ψ.toLp 2 volume) p.1 p.2)
      (cocompact (E × E)) (𝓝 0) := by
  let Fφ : 𝓢(E, ℂ) := SchwartzMap.fourierTransformCLM ℂ φ
  let Fψ : 𝓢(E, ℂ) := SchwartzMap.fourierTransformCLM ℂ ψ
  have hbound_x : ∀ (α β : 𝓢(E, ℂ)) (x ω : E),
      ‖stft (α.toLp 2 volume) (β.toLp 2 volume) x ω‖ ≤ ∫ t : E, ‖β t‖ * ‖α (t - x)‖ := by
    intro α β x ω
    rw [α.toLp_of_ne_zero (by simp), β.toLp_of_ne_zero (by simp),
      stft_toLp_eq_stftFun (α.memLp 2 (by simp) volume) (β.memLp 2 (by simp) volume) x ω,
      stftFun_apply]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (.of_forall fun _ ↦ norm_nonneg _)
      ((β.memLp 2 (by simp) volume).norm.integrable_mul
        ((α.memLp 2 (by simp) volume).comp_measurePreserving
          (measurePreserving_sub_right volume x)).norm)
      (.of_forall fun t ↦ by
        dsimp only
        rw [norm_mul, norm_mul, norm_star, norm_exp_neg_two_pi_I_inner, mul_one, mul_comm]))
  have hF_eq : ∀ η : 𝓢(E, ℂ), Lp.fourierTransformₗᵢ E ℂ (η.toLp 2 volume) =
      (SchwartzMap.fourierTransformCLM ℂ η).toLp 2 volume := fun η ↦ η.toLp_fourier_eq
  have hbound_ω : ∀ x ω : E,
      ‖stft (φ.toLp 2 volume) (ψ.toLp 2 volume) x ω‖ ≤ ∫ t : E, ‖Fψ t‖ * ‖Fφ (t - ω)‖ := by
    intro x ω
    have hcov := norm_stft_fourierTransform (φ.toLp 2 volume) (ψ.toLp 2 volume) ω (-x)
    rw [neg_neg, hF_eq φ, hF_eq ψ] at hcov
    rw [← hcov]; exact hbound_x Fφ Fψ ω (-x)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K₁, hK₁, hAε⟩ := Filter.mem_cocompact.mp
    (Metric.tendsto_nhds.mp (tendsto_integral_schwartz_mul_shift_cocompact φ ψ) ε hε)
  obtain ⟨K₂, hK₂, hBε⟩ := Filter.mem_cocompact.mp
    (Metric.tendsto_nhds.mp (tendsto_integral_schwartz_mul_shift_cocompact Fφ Fψ) ε hε)
  refine Filter.mem_cocompact.mpr ⟨K₁ ×ˢ K₂, hK₁.prod hK₂, ?_⟩
  rintro ⟨x, ω⟩ hp
  rw [Set.mem_compl_iff, Set.mem_prod, not_and_or] at hp
  change dist (stft (φ.toLp 2 volume) (ψ.toLp 2 volume) x ω) 0 < ε
  rw [dist_zero_right]
  rcases hp with hx | hω
  · exact (hbound_x φ ψ x ω).trans_lt (by
      have hx' : dist (∫ t : E, ‖ψ t‖ * ‖φ (t - x)‖) 0 < ε := hAε (Set.mem_compl hx)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg
        (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))] at hx')
  · exact (hbound_ω x ω).trans_lt (by
      have hω' : dist (∫ t : E, ‖Fψ t‖ * ‖Fφ (t - ω)‖) 0 < ε := hBε (Set.mem_compl hω)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg
        (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))] at hω')

/-- Phase-space Riemann--Lebesgue lemma: for `g, f ∈ L²(E, ℂ)`, `stft g f` vanishes at infinity
on `E × E`. -/
theorem tendsto_stft_cocompact (g f : Lp ℂ 2 (volume : Measure E)) :
    Tendsto (fun p : E × E ↦ stft g f p.1 p.2) (cocompact (E × E)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hdense := SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (p := 2)
    (μ := (volume : Measure E)) ENNReal.ofNat_ne_top
  obtain ⟨_, ⟨φ, rfl⟩, hφ⟩ := Metric.mem_closure_iff.mp (hdense g)
    (ε / (3 * (‖f‖ + 1))) (div_pos hε (by positivity))
  let φLp : Lp ℂ 2 (volume : Measure E) := φ.toLp 2 volume
  have hφ_dist : ‖g - φLp‖ < ε / (3 * (‖f‖ + 1)) := by simpa [dist_eq_norm, φLp] using hφ
  obtain ⟨_, ⟨ψ, rfl⟩, hψ⟩ := Metric.mem_closure_iff.mp (hdense f)
    (ε / (3 * (‖φLp‖ + 1))) (div_pos hε (by positivity))
  let ψLp : Lp ℂ 2 (volume : Measure E) := ψ.toLp 2 volume
  have hψ_dist : ‖f - ψLp‖ < ε / (3 * (‖φLp‖ + 1)) := by simpa [dist_eq_norm, ψLp] using hψ
  filter_upwards [Metric.tendsto_nhds.mp (tendsto_stft_schwartz_cocompact φ ψ)
    (ε / 3) (div_pos hε (by norm_num))] with p hp
  rw [dist_zero_right] at hp ⊢
  have h1 : ‖stft (g - φLp) f p.1 p.2‖ < ε / 3 :=
    calc ‖stft (g - φLp) f p.1 p.2‖ ≤ ‖g - φLp‖ * ‖f‖ := norm_stft_le _ _ _ _
      _ ≤ ‖g - φLp‖ * (‖f‖ + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
      _ < ε / (3 * (‖f‖ + 1)) * (‖f‖ + 1) := mul_lt_mul_of_pos_right hφ_dist (by positivity)
      _ = ε / 3 := by field_simp [show ‖f‖ + 1 ≠ 0 by positivity]
  have h2 : ‖stft φLp (f - ψLp) p.1 p.2‖ < ε / 3 :=
    calc ‖stft φLp (f - ψLp) p.1 p.2‖ ≤ ‖φLp‖ * ‖f - ψLp‖ := norm_stft_le _ _ _ _
      _ ≤ (‖φLp‖ + 1) * ‖f - ψLp‖ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
      _ < (‖φLp‖ + 1) * (ε / (3 * (‖φLp‖ + 1))) := mul_lt_mul_of_pos_left hψ_dist (by positivity)
      _ = ε / 3 := by field_simp [show ‖φLp‖ + 1 ≠ 0 by positivity]
  rw [show stft g f p.1 p.2 =
    stft (g - φLp) f p.1 p.2 + stft φLp (f - ψLp) p.1 p.2 + stft φLp ψLp p.1 p.2 by
      rw [stft_sub_left, stft_sub_right]; ring]
  exact norm_add₃_le.trans_lt ((add_lt_add (add_lt_add h1 h2) hp).trans_eq (by ring))

/-- Uniform continuity of `(x, ω) ↦ stft g f x ω` on `E × E` for `g, f ∈ L²(E, ℂ)`. -/
theorem uniformContinuous_stft (g f : Lp ℂ 2 (volume : Measure E)) :
    UniformContinuous fun p : E × E ↦ stft g f p.1 p.2 :=
  (continuous_stft g f).uniformContinuous_of_tendsto_cocompact (tendsto_stft_cocompact g f)

end STFT

end Gabor.Euclidean
