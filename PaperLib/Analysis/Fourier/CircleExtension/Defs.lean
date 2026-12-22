module

public import PaperLib.Analysis.Fourier.HankelTransform
public import Mathlib.Analysis.Fourier.AddCircle

import PaperLib.Analysis.SpecialFunctions.BesselAsymptotics
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Fourier Extension Operator on the Unit Circle and Radial Sextic Bessel Integrals

Harmonic analysis foundations for the Fourier extension operator on $\mathbb{S}^1 \subset
\mathbb{R}^2$, modeled on `AddCircle (2 * Real.pi)` with arc-length Lebesgue measure `volume`
under standard Lean axioms:

1. **Unit-circle parametrization and extension operator**: `unitCirclePoint`, `circleFourierExt`,
   `fourierSpectrum`, interval-integral representation over `[0, 2π]`, linearity, global
   continuity, $L^1 \to L^\infty$ and Cauchy–Schwarz $L^2 \to L^\infty$ bounds, exact Bessel mode
   evaluation, and constant-function evaluation.
2. **Radial integrability of sextic Bessel products**: integrability of
   `r ↦ J_{n₁}(r)⋯J_{n₆}(r) * r` on `(0, ∞)` for integer orders, strict positivity of
   `∫ r in Ioi 0, J_0(r)^6 * r`, and exact $L^6(\mathbb{R}^2)$ evaluation for constant functions.

## Main declarations

* `MeasureTheory.periodic_unitCircleVec`, `MeasureTheory.unitCirclePoint`,
  `MeasureTheory.unitCirclePoint_coe`, `MeasureTheory.norm_unitCirclePoint`,
  `MeasureTheory.inner_polarVec2D_unitCirclePoint`.
* `MeasureTheory.circleFourierExt`, `MeasureTheory.circleFourierExt_eq_intervalIntegral`,
  `MeasureTheory.fourierSpectrum`, `MeasureTheory.circleFourierExt_fourier`,
  `MeasureTheory.circleFourierExt_const`, `MeasureTheory.norm_circleFourierExt_le`,
  `MeasureTheory.integral_norm_sq_const_addCircle`.
* `MeasureTheory.integrableOn_besselJ_sextic_mul`,
  `MeasureTheory.integrableOn_besselJ_zero_pow_six_mul`,
  `MeasureTheory.integral_besselJ_zero_pow_six_mul_pos`,
  `MeasureTheory.integrable_norm_pow_six_circleFourierExt_const`,
  `MeasureTheory.integral_norm_pow_six_circleFourierExt_const`.

## References

* Felipe Gonçalves, João Paulo Ferreira, *On a Sharp Fourier Extension Inequality on the Circle
  with Lacunary Spectrum*, arXiv:2510.20934 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped Real ENNReal InnerProductSpace ComplexConjugate

namespace MeasureTheory

local instance instFactTwoPiPosCircleExtDefs : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

private lemma two_pi_ne_zero_complex : (2 * (π : ℂ)) ≠ 0 :=
  mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

private lemma norm_exp_neg_I_real (t : ℝ) : ‖Complex.exp (-Complex.I * (t : ℂ))‖ = 1 := by
  rw [show -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma fourier_two_pi_coe (n : ℤ) (θ : ℝ) :
    AddCircle.fourier (T := 2 * π) n (θ : AddCircle (2 * π)) =
      Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) := by
  rw [AddCircle.fourier_coe_apply]; congr 1; push_cast; field_simp [two_pi_ne_zero_complex]

/-! ### Section 1: Unit circle parametrization and circle Fourier extension -/

/-- `2π`-periodicity of the unit-circle parametrization `θ ↦ (cos θ, sin θ)`. -/
theorem periodic_unitCircleVec :
    Function.Periodic (fun θ : ℝ ↦ WithLp.toLp 2 ![Real.cos θ, Real.sin θ]) (2 * π) := fun θ ↦ by
  ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Canonical unit-circle point `(cos θ, sin θ) ∈ EuclideanSpace ℝ (Fin 2)` induced from
`AddCircle (2 * π)` via `Function.Periodic.lift`. -/
def unitCirclePoint (w : AddCircle (2 * π)) : EuclideanSpace ℝ (Fin 2) :=
  periodic_unitCircleVec.lift w

/-- Unfolding identity for `unitCirclePoint`. -/
theorem unitCirclePoint_def (w : AddCircle (2 * π)) :
    unitCirclePoint w = periodic_unitCircleVec.lift w := by rw [unitCirclePoint]

@[simp, grind =] theorem unitCirclePoint_coe (θ : ℝ) :
    unitCirclePoint (θ : AddCircle (2 * π)) = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by
  rw [unitCirclePoint_def]; rfl

/-- Compatibility of `unitCirclePoint` with `polarVec2D 1`. -/
theorem unitCirclePoint_coe_eq_polarVec2D (θ : ℝ) :
    unitCirclePoint (θ : AddCircle (2 * π)) = polarVec2D 1 θ := by ext i; fin_cases i <;> simp

/-- Every point `unitCirclePoint w` lies on the Euclidean unit circle in `ℝ²`. -/
@[simp] theorem norm_unitCirclePoint (w : AddCircle (2 * π)) : ‖unitCirclePoint w‖ = 1 := by
  induction w using QuotientAddGroup.induction_on with
  | H θ => rw [unitCirclePoint_coe_eq_polarVec2D, norm_polarVec2D, abs_one]

/-- Inner product `⟪polarVec2D r φ, unitCirclePoint θ⟫_ℝ = r * cos (θ - φ)`. -/
theorem inner_polarVec2D_unitCirclePoint (r φ θ : ℝ) :
    ⟪polarVec2D r φ, unitCirclePoint (θ : AddCircle (2 * π))⟫_ℝ = r * Real.cos (θ - φ) := by
  rw [unitCirclePoint_coe_eq_polarVec2D, inner_polarVec2D, mul_one, ← Real.cos_neg, neg_sub]

/-- Coordinate expansion of `⟪x, unitCirclePoint θ⟫_ℝ`. -/
theorem inner_unitCirclePoint_coe (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    ⟪x, unitCirclePoint (θ : AddCircle (2 * π))⟫_ℝ = x 0 * Real.cos θ + x 1 * Real.sin θ := by
  rw [unitCirclePoint_coe, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, mul_comm]

/-- Continuity of `unitCirclePoint : AddCircle (2 * π) → EuclideanSpace ℝ (Fin 2)`. -/
@[fun_prop] theorem continuous_unitCirclePoint : Continuous unitCirclePoint := by
  refine continuous_coinduced_dom.mpr ?_
  change Continuous (fun θ : ℝ ↦ unitCirclePoint (θ : AddCircle (2 * π)))
  simpa only [unitCirclePoint_coe_eq_polarVec2D] using continuous_polarVec2D_right 1

/-- Measurability of `unitCirclePoint : AddCircle (2 * π) → EuclideanSpace ℝ (Fin 2)`. -/
@[fun_prop] theorem measurable_unitCirclePoint : Measurable unitCirclePoint :=
  continuous_unitCirclePoint.measurable

/-- The **circle Fourier extension operator** on `AddCircle (2 * π)` with arc-length measure:
`circleFourierExt f x = ∫ w, f w * exp (-i ⟪x, unitCirclePoint w⟫_ℝ)`. -/
def circleFourierExt (f : AddCircle (2 * π) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∫ w : AddCircle (2 * π), f w * Complex.exp (-Complex.I * (⟪x, unitCirclePoint w⟫_ℝ : ℂ))

/-- Unfolding identity for `circleFourierExt`. -/
theorem circleFourierExt_def (f : AddCircle (2 * π) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    circleFourierExt f x = ∫ w : AddCircle (2 * π),
      f w * Complex.exp (-Complex.I * (⟪x, unitCirclePoint w⟫_ℝ : ℂ)) := by rw [circleFourierExt]

/-- The **Fourier spectrum** of a function on `AddCircle (2 * π)`. -/
def fourierSpectrum (f : AddCircle (2 * π) → ℂ) : Set ℤ := {k : ℤ | AddCircle.fourierCoeff f k ≠ 0}

/-- Unfolding identity for `fourierSpectrum`. -/
theorem fourierSpectrum_def (f : AddCircle (2 * π) → ℂ) :
    fourierSpectrum f = {k : ℤ | AddCircle.fourierCoeff f k ≠ 0} := by rfl

@[simp, grind =] theorem mem_fourierSpectrum_iff (f : AddCircle (2 * π) → ℂ) (k : ℤ) :
    k ∈ fourierSpectrum f ↔ AddCircle.fourierCoeff f k ≠ 0 := by rfl

/-- Interval-integral formula for `circleFourierExt` over `[0, 2π]`. -/
theorem circleFourierExt_eq_intervalIntegral (f : AddCircle (2 * π) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    circleFourierExt f x = ∫ θ in (0 : ℝ)..(2 * π), f (θ : AddCircle (2 * π)) *
        Complex.exp (-Complex.I * ((x 0 * Real.cos θ + x 1 * Real.sin θ : ℝ) : ℂ)) := by
  rw [circleFourierExt_def]
  have hpre := AddCircle.intervalIntegral_preimage (2 * π) 0
    (fun w : AddCircle (2 * π) ↦ f w * Complex.exp (-Complex.I * (⟪x, unitCirclePoint w⟫_ℝ : ℂ)))
  rw [zero_add] at hpre; rw [← hpre]
  exact intervalIntegral.integral_congr fun θ _ ↦ by rw [inner_unitCirclePoint_coe]

/-- Congruence of `circleFourierExt` for functions agreeing a.e. on `AddCircle (2 * π)`. -/
theorem circleFourierExt_congr_ae {f g : AddCircle (2 * π) → ℂ} (h : f =ᵐ[volume] g)
    (x : EuclideanSpace ℝ (Fin 2)) : circleFourierExt f x = circleFourierExt g x := by
  rw [circleFourierExt_def, circleFourierExt_def]
  exact integral_congr_ae (by filter_upwards [h] with w hw; rw [hw])

@[simp] theorem circleFourierExt_zero (x : EuclideanSpace ℝ (Fin 2)) :
    circleFourierExt 0 x = 0 := by simp [circleFourierExt_def]

/-- Scalar homogeneity of `circleFourierExt`. -/
theorem circleFourierExt_smul (c : ℂ) (f : AddCircle (2 * π) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : circleFourierExt (c • f) x = c * circleFourierExt f x := by
  rw [circleFourierExt_def, circleFourierExt_def, ← integral_const_mul]
  congr 1 with w; simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma integrable_circleFourierExt_integrand {f : AddCircle (2 * π) → ℂ}
    (hf : Integrable f volume) (x : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun w : AddCircle (2 * π) ↦
        f w * Complex.exp (-Complex.I * (⟪x, unitCirclePoint w⟫_ℝ : ℂ))) volume := by
  have hcont : Continuous fun w : AddCircle (2 * π) ↦
      Complex.exp (-Complex.I * (⟪x, unitCirclePoint w⟫_ℝ : ℂ)) := by fun_prop
  exact (Integrable.bdd_mul (c := 1) hf hcont.aestronglyMeasurable
    (ae_of_all _ fun w ↦ by rw [norm_exp_neg_I_real])).congr (ae_of_all _ fun _ ↦ mul_comm _ _)

/-- Additivity of `circleFourierExt` on integrable functions. -/
theorem circleFourierExt_add {f g : AddCircle (2 * π) → ℂ} (hf : Integrable f volume)
    (hg : Integrable g volume) (x : EuclideanSpace ℝ (Fin 2)) :
    circleFourierExt (f + g) x = circleFourierExt f x + circleFourierExt g x := by
  rw [circleFourierExt_def, circleFourierExt_def, circleFourierExt_def,
    ← integral_add (integrable_circleFourierExt_integrand hf x)
      (integrable_circleFourierExt_integrand hg x)]
  congr 1 with w; simp only [Pi.add_apply]; ring

/-- Finite-sum linearity of `circleFourierExt`. -/
theorem circleFourierExt_sum {ι : Type*} (s : Finset ι) (f : ι → AddCircle (2 * π) → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i) volume) (x : EuclideanSpace ℝ (Fin 2)) :
    circleFourierExt (fun w ↦ ∑ i ∈ s, f i w) x = ∑ i ∈ s, circleFourierExt (f i) x := by
  rw [circleFourierExt_def]
  have hsum : (fun w : AddCircle (2 * π) ↦
        (∑ i ∈ s, f i w) * Complex.exp (-Complex.I * (⟪x, unitCirclePoint w⟫_ℝ : ℂ))) =
      fun w ↦ ∑ i ∈ s, f i w * Complex.exp (-Complex.I * (⟪x, unitCirclePoint w⟫_ℝ : ℂ)) :=
    funext fun w ↦ Finset.sum_mul ..
  rw [hsum, integral_finsetSum s fun i hi ↦ integrable_circleFourierExt_integrand (hf i hi) x]; rfl

/-- Global continuity of `circleFourierExt f` for every `f ∈ L¹(AddCircle (2 * π))`. -/
theorem continuous_circleFourierExt {f : AddCircle (2 * π) → ℂ} (hf : Integrable f volume) :
    Continuous (circleFourierExt f) :=
  continuous_of_dominated (bound := fun w ↦ ‖f w‖)
    (fun x ↦ (integrable_circleFourierExt_integrand hf x).aestronglyMeasurable)
    (fun _ ↦ ae_of_all _ fun w ↦ by rw [norm_mul, norm_exp_neg_I_real, mul_one])
    hf.norm (ae_of_all _ fun _ ↦ by fun_prop)

/-- **Uniform $L^1 \to L^\infty$ bound** for `circleFourierExt`. -/
theorem norm_circleFourierExt_le_integral_norm (f : AddCircle (2 * π) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖circleFourierExt f x‖ ≤ ∫ w : AddCircle (2 * π), ‖f w‖ := by
  rw [circleFourierExt_def]
  exact (norm_integral_le_integral_norm _).trans_eq <|
    congrArg (integral volume) (funext fun w ↦ by rw [norm_mul, norm_exp_neg_I_real, mul_one])

/-- **Cauchy–Schwarz $L^2 \to L^\infty$ bound** for `circleFourierExt`:
`‖circleFourierExt f x‖ ≤ √(2 * π) * √(∫ w, ‖f w‖ ^ 2)`. -/
theorem norm_circleFourierExt_le {f : AddCircle (2 * π) → ℂ} (hf : MemLp f 2 volume)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖circleFourierExt f x‖ ≤ √(2 * π) * √(∫ w : AddCircle (2 * π), ‖f w‖ ^ 2) := by
  have hf_norm : MemLp (fun w : AddCircle (2 * π) ↦ ‖f w‖) (ENNReal.ofReal 2) volume := by
    simpa only [ENNReal.ofReal_ofNat] using hf.norm
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f := fun _ : AddCircle (2 * π) ↦ (1 : ℝ)) (g := fun w ↦ ‖f w‖)
    (ae_of_all _ fun _ ↦ zero_le_one) (ae_of_all _ fun _ ↦ norm_nonneg _)
    (memLp_const (1 : ℝ)) hf_norm
  simp only [one_mul, one_pow, integral_const, Measure.real, AddCircle.measure_univ,
    smul_eq_mul, mul_one, Real.rpow_two, ENNReal.toReal_ofReal Real.two_pi_pos.le] at hcs
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  exact (norm_circleFourierExt_le_integral_norm f x).trans hcs

/-- **Exact mode evaluation** of the circle Fourier extension operator:
`circleFourierExt (fourier n) (polarVec2D r φ) = 2π (-i)^n exp (i n φ) J_n(r)`. -/
theorem circleFourierExt_fourier (n : ℤ) (r φ : ℝ) :
    circleFourierExt (AddCircle.fourier (T := 2 * π) n) (polarVec2D r φ) =
      2 * (π : ℂ) * (-Complex.I) ^ n * Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ)) *
        (Real.besselJ (n : ℝ) r : ℂ) := by
  rw [circleFourierExt_def]
  have hpre := AddCircle.intervalIntegral_preimage (2 * π) 0
    (fun w : AddCircle (2 * π) ↦ AddCircle.fourier (T := 2 * π) n w *
      Complex.exp (-Complex.I * (⟪polarVec2D r φ, unitCirclePoint w⟫_ℝ : ℂ)))
  rw [zero_add] at hpre; rw [← hpre]
  have hcongr : (∫ θ in (0 : ℝ)..(2 * π), AddCircle.fourier (T := 2 * π) n (θ : AddCircle (2 * π)) *
        Complex.exp (-Complex.I *
          (⟪polarVec2D r φ, unitCirclePoint (θ : AddCircle (2 * π))⟫_ℝ : ℂ))) =
      ∫ θ in (0 : ℝ)..(2 * π),
        Complex.exp (Complex.I * ((n : ℂ) * (θ : ℂ) - (r : ℂ) * Real.cos (θ - φ))) :=
    intervalIntegral.integral_congr fun θ _ ↦ by
      rw [fourier_two_pi_coe, inner_polarVec2D_unitCirclePoint, ← Complex.exp_add]
      congr 1; push_cast; ring
  rw [hcongr, Complex.integral_exp_angular_sub_besselJ_zero_two_pi, ← Real.ofReal_besselJ_intCast]

/-- Exact evaluation of `circleFourierExt` on a constant function in polar coordinates. -/
theorem circleFourierExt_const_polar (c : ℂ) (r φ : ℝ) :
    circleFourierExt (fun _ : AddCircle (2 * π) ↦ c) (polarVec2D r φ) =
      2 * (π : ℂ) * c * (Real.besselJ 0 r : ℂ) := by
  rw [show (fun _ : AddCircle (2 * π) ↦ c) =
      c • (AddCircle.fourier (T := 2 * π) 0 : AddCircle (2 * π) → ℂ) by ext w; simp,
    circleFourierExt_smul, circleFourierExt_fourier]
  simp only [zpow_zero, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]; ring

/-- Exact evaluation of `circleFourierExt` on a constant function at any point `x ∈ ℝ²`. -/
theorem circleFourierExt_const (c : ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    circleFourierExt (fun _ : AddCircle (2 * π) ↦ c) x =
      2 * (π : ℂ) * c * (Real.besselJ 0 ‖x‖ : ℂ) := by
  let r : ℝ := ‖x‖; let φ : ℝ := Complex.arg ((x 0 : ℂ) + Complex.I * (x 1 : ℂ))
  have hx : x = polarVec2D r φ := by
    have hnorm : ‖(x 0 : ℂ) + Complex.I * (x 1 : ℂ)‖ = r := by
      dsimp only [r]
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.norm_def, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.add_im,
        Complex.mul_im, one_mul, zero_add, Real.norm_eq_abs, sq_abs]; ring_nf
    ext i; fin_cases i
    · simpa [hnorm, φ] using (Complex.norm_mul_cos_arg ((x 0 : ℂ) + Complex.I * (x 1 : ℂ))).symm
    · simpa [hnorm, φ] using (Complex.norm_mul_sin_arg ((x 0 : ℂ) + Complex.I * (x 1 : ℂ))).symm
  rw [hx, circleFourierExt_const_polar, norm_polarVec2D_of_nonneg (norm_nonneg x)]

/-- Exact $L^2(\mathbb{S}^1)$ norm squared of a constant function on `AddCircle (2 * π)`. -/
theorem integral_norm_sq_const_addCircle (c : ℂ) :
    ∫ _w : AddCircle (2 * π), ‖c‖ ^ 2 = 2 * π * ‖c‖ ^ 2 := by
  rw [integral_const, Measure.real, AddCircle.measure_univ,
    ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul]

/-! ### Section 2: Radial integrability of sextic Bessel products -/

/-- Every integer-order Bessel function satisfies `|J_n(r)| ≤ C / √r` for `r ≥ 1`, hence
the sextic product `r ↦ J_{n₁}(r)⋯J_{n₆}(r) * r` is integrable on `(0, ∞)`. -/
theorem integrableOn_besselJ_sextic_mul (n₁ n₂ n₃ n₄ n₅ n₆ : ℤ) :
    IntegrableOn
      (fun r : ℝ ↦
        Real.besselJ (n₁ : ℝ) r * Real.besselJ (n₂ : ℝ) r * Real.besselJ (n₃ : ℝ) r *
          Real.besselJ (n₄ : ℝ) r * Real.besselJ (n₅ : ℝ) r * Real.besselJ (n₆ : ℝ) r * r)
      (Ioi (0 : ℝ)) volume := by
  obtain ⟨C₁, hC₁, hB₁⟩ := PaperLib.Real.exists_abs_besselJ_le_rpow_neg_half_all (n₁ : ℝ)
  obtain ⟨C₂, hC₂, hB₂⟩ := PaperLib.Real.exists_abs_besselJ_le_rpow_neg_half_all (n₂ : ℝ)
  obtain ⟨C₃, hC₃, hB₃⟩ := PaperLib.Real.exists_abs_besselJ_le_rpow_neg_half_all (n₃ : ℝ)
  obtain ⟨C₄, hC₄, hB₄⟩ := PaperLib.Real.exists_abs_besselJ_le_rpow_neg_half_all (n₄ : ℝ)
  obtain ⟨C₅, hC₅, hB₅⟩ := PaperLib.Real.exists_abs_besselJ_le_rpow_neg_half_all (n₅ : ℝ)
  obtain ⟨C₆, hC₆, hB₆⟩ := PaperLib.Real.exists_abs_besselJ_le_rpow_neg_half_all (n₆ : ℝ)
  have hcont : Continuous fun r : ℝ ↦
      Real.besselJ (n₁ : ℝ) r * Real.besselJ (n₂ : ℝ) r * Real.besselJ (n₃ : ℝ) r *
        Real.besselJ (n₄ : ℝ) r * Real.besselJ (n₅ : ℝ) r * Real.besselJ (n₆ : ℝ) r * r :=
    ((((((Real.continuous_besselJ_int n₁).mul (Real.continuous_besselJ_int n₂)).mul
      (Real.continuous_besselJ_int n₃)).mul (Real.continuous_besselJ_int n₄)).mul
      (Real.continuous_besselJ_int n₅)).mul (Real.continuous_besselJ_int n₆)).mul continuous_id
  rw [(Ioc_union_Ioi_eq_Ioi zero_le_one).symm, integrableOn_union]
  refine ⟨(hcont.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self, ?_⟩
  let M : ℝ := C₁ * C₂ * C₃ * C₄ * C₅ * C₆
  refine Integrable.mono'
    ((integrableOn_Ioi_rpow_of_lt (a := -2) (c := 1) (by norm_num) zero_lt_one).const_mul M)
    hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 1 < r)
  have hr0 : 0 < r := zero_lt_one.trans hr
  rw [Real.norm_eq_abs]; simp only [abs_mul, abs_of_pos hr0]
  have h1 := hB₁ r hr.le; have h2 := hB₂ r hr.le; have h3 := hB₃ r hr.le
  have h4 := hB₄ r hr.le; have h5 := hB₅ r hr.le; have h6 := hB₆ r hr.le
  have hrpow : (r ^ (-(1 / 2 : ℝ))) ^ 6 * r = r ^ (-2 : ℝ) := by
    calc (r ^ (-(1 / 2 : ℝ))) ^ 6 * r = r ^ (-(1 / 2 : ℝ) * (6 : ℕ)) * r ^ (1 : ℝ) := by
          rw [← Real.rpow_natCast (r ^ (-(1 / 2 : ℝ))) 6, ← Real.rpow_mul hr0.le, Real.rpow_one]
      _ = r ^ (-(1 / 2 : ℝ) * (6 : ℕ) + 1) := (Real.rpow_add hr0 _ _).symm
      _ = r ^ (-2 : ℝ) := by norm_num
  calc |Real.besselJ (n₁ : ℝ) r| * |Real.besselJ (n₂ : ℝ) r| * |Real.besselJ (n₃ : ℝ) r| *
        |Real.besselJ (n₄ : ℝ) r| * |Real.besselJ (n₅ : ℝ) r| * |Real.besselJ (n₆ : ℝ) r| * r
      ≤ (C₁ * r ^ (-(1 / 2 : ℝ))) * (C₂ * r ^ (-(1 / 2 : ℝ))) * (C₃ * r ^ (-(1 / 2 : ℝ))) *
          (C₄ * r ^ (-(1 / 2 : ℝ))) * (C₅ * r ^ (-(1 / 2 : ℝ))) *
          (C₆ * r ^ (-(1 / 2 : ℝ))) * r := by gcongr
    _ = M * ((r ^ (-(1 / 2 : ℝ))) ^ 6 * r) := by dsimp only [M]; ring
    _ = M * r ^ (-2 : ℝ) := by rw [hrpow]

/-- Integrability of `r ↦ J_0(r)^6 * r` on `(0, ∞)`. -/
theorem integrableOn_besselJ_zero_pow_six_mul :
    IntegrableOn (fun r : ℝ ↦ Real.besselJ 0 r ^ 6 * r) (Ioi (0 : ℝ)) volume :=
  (integrableOn_besselJ_sextic_mul 0 0 0 0 0 0).congr_fun
    (fun _ _ ↦ by simp only [Int.cast_zero]; ring) measurableSet_Ioi

/-- Strictly positive sextic radial Bessel integral `∫ r in Ioi 0, J_0(r)^6 * r > 0`. -/
theorem integral_besselJ_zero_pow_six_mul_pos :
    0 < ∫ r in Ioi (0 : ℝ), Real.besselJ 0 r ^ 6 * r := by
  have hcont0 : ContinuousAt (Real.besselJ 0) 0 := by
    simpa only [Int.cast_zero] using (Real.continuous_besselJ_int 0).continuousAt (x := 0)
  have h0 : Real.besselJ 0 0 = 1 := by simp [Real.besselJ_zero]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp <|
    hcont0.eventually (by rw [h0]; exact Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hsub : Ioo (δ / 2) δ ⊆ Ioi (0 : ℝ) := fun _ hr ↦ lt_trans (by positivity) hr.1
  have hmono := setIntegral_mono_on
    (integrableOn_const (C := (1 / 2 : ℝ) ^ 6 * (δ / 2)) (hs := measure_Ioo_lt_top.ne))
    (integrableOn_besselJ_zero_pow_six_mul.mono_set hsub) measurableSet_Ioo (fun r hr ↦ by
      have hJ : (1 / 2 : ℝ) < Real.besselJ 0 r := hδ (by
        rw [Real.dist_eq, sub_zero, abs_of_pos (lt_trans (by positivity) hr.1)]; exact hr.2)
      have hJ6 : (1 / 2 : ℝ) ^ 6 ≤ Real.besselJ 0 r ^ 6 := by gcongr
      have hr' : δ / 2 ≤ r := hr.1.le; gcongr)
  rw [setIntegral_const, Measure.real, Real.volume_Ioo, show δ - δ / 2 = δ / 2 by ring,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at hmono
  refine (lt_of_lt_of_le (by positivity) hmono).trans_le
    (setIntegral_mono_set integrableOn_besselJ_zero_pow_six_mul ?_ hsub.eventuallySubset)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  exact mul_nonneg (by positivity) hr.le

private lemma abs_pow_six_eq (a : ℝ) : |a| ^ 6 = a ^ 6 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, pow_mul, sq_abs]

private lemma integrableOn_polar_radial {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi (0 : ℝ)) volume) :
    IntegrableOn (fun p : ℝ × ℝ ↦ g p.1 * (1 : ℝ)) (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) volume := by
  change Integrable (fun p : ℝ × ℝ ↦ g p.1 * (1 : ℝ)) _
  rw [show (volume : Measure (ℝ × ℝ)).restrict (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) =
      (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-π) π)) by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]]
  exact hg.mul_prod (integrableOn_const (hs := measure_Ioo_lt_top.ne))

/-- Integrability of `x ↦ ‖circleFourierExt (fun _ ↦ c) x‖ ^ 6` on `ℝ²`. -/
theorem integrable_norm_pow_six_circleFourierExt_const (c : ℂ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ‖circleFourierExt (fun _ : AddCircle (2 * π) ↦ c) x‖ ^ 6) volume := by
  rw [integrable_polar_euclideanFinTwo_iff]
  refine (integrableOn_polar_radial (integrableOn_besselJ_zero_pow_six_mul.const_mul
    ((2 * π) ^ 6 * ‖c‖ ^ 6))).congr_fun (fun p _ ↦ ?_) (measurableSet_Ioi.prod measurableSet_Ioo)
  rw [circleFourierExt_const_polar, smul_eq_mul]
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, mul_pow, abs_pow_six_eq]; ring

/-- Exact $L^6(\mathbb{R}^2)$ norm identity for the circle Fourier extension of a constant:
`∫ x, ‖circleFourierExt (fun _ ↦ c) x‖ ^ 6 = (2π)^7 * ‖c‖^6 * ∫ r in Ioi 0, J_0(r)^6 * r`. -/
theorem integral_norm_pow_six_circleFourierExt_const (c : ℂ) :
    ∫ x : EuclideanSpace ℝ (Fin 2), ‖circleFourierExt (fun _ : AddCircle (2 * π) ↦ c) x‖ ^ 6 =
      (2 * π) ^ 7 * ‖c‖ ^ 6 * ∫ r in Ioi (0 : ℝ), Real.besselJ 0 r ^ 6 * r := by
  rw [integral_eq_polar_euclideanFinTwo_zero_two_pi
    (integrable_norm_pow_six_circleFourierExt_const c)]
  have hcongr : (∫ r in Ioi (0 : ℝ), r • ∫ θ in (0 : ℝ)..(2 * π),
        ‖circleFourierExt (fun _ : AddCircle (2 * π) ↦ c) (polarVec2D r θ)‖ ^ 6) =
      ∫ r in Ioi (0 : ℝ), ((2 * π) ^ 7 * ‖c‖ ^ 6) * (Real.besselJ 0 r ^ 6 * r) :=
    setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by
      simp_rw [circleFourierExt_const_polar]
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, smul_eq_mul]
      simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, mul_pow, abs_pow_six_eq]; ring
  rw [hcongr, integral_const_mul]

end MeasureTheory
