module

public import PaperLib.Analysis.CylinderFunction.Hankel
public import PaperLib.Analysis.SpecialFunctions.ComplexBesselK
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.CylinderFunction.OrderAsymptotics
import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.KelvinBridge
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Fourier Cosine Integrals of Macdonald Functions and Limiting Absorption

Fourier cosine transforms of the relativistic Yukawa kernel
`p ↦ exp (-α * √(p² + β²))` and `p ↦ exp (-α * √(p² + β²)) / √(p² + β²)`
in terms of Macdonald's modified Bessel functions `K₀` and `K₁`, their analytic continuation
to the open right half-plane `{α : ℂ | 0 < α.re}`, negative-real-axis Hankel reflection
`H₁^{(1)}(-y) = H₁^{(2)}(y)`, and limiting absorption asymptotics as `α = ε + i t → i t`
(`ε → 0⁺`) in both the spacelike (`t² < x²`) and timelike (`x² < t²`) regimes.

## Main declarations

* `Real.integrableOn_exp_neg_mul_sqrt_sq_add_sq_div_sqrt`,
  `Real.integrableOn_exp_neg_mul_sqrt_sq_add_sq_div_sqrt_mul_cos`,
  `Real.integrableOn_exp_neg_mul_sqrt_sq_add_sq_mul_cos`: integrability on `(0, ∞)`.
* `Real.integral_exp_neg_mul_sqrt_sq_add_sq_div_sqrt_mul_cos`,
  `Real.integral_exp_neg_mul_sqrt_sq_add_sq_mul_cos`: closed-form Fourier cosine transforms
  yielding `K₀(β √(α² + γ²))` and `(α β / √(α² + γ²)) K₁(β √(α² + γ²))`.
* `Complex.sq_add_ofReal_sq_mem_slitPlane`, `Complex.re_cpow_half_pos_of_mem_slitPlane`,
  `Complex.integrableOn_cexp_neg_mul_sqrt_sq_add_sq_mul_cos`,
  `Complex.integral_cexp_neg_mul_sqrt_sq_add_sq_mul_cos`: slit-plane regularity and analytic
  continuation of the cosine integral to `{α : ℂ | 0 < α.re}`.
* `Complex.hankelH1_one_neg_ofReal`, `Complex.tendsto_besselK_add_I_mul_nhdsGT_zero`,
  `Complex.tendsto_integral_cexp_neg_mul_sqrt_sq_add_sq_mul_cos_outer`,
  `Complex.tendsto_integral_cexp_neg_mul_sqrt_sq_add_sq_mul_cos_inner`: negative-real-axis
  reflection `H₁^{(1)}(-y) = H₁^{(2)}(y)` and limiting absorption boundary limits as
  `ε → 0⁺`.
* `Real.integral_exp_neg_sqrt_sq_add_one_div_sqrt`,
  `Real.integral_exp_neg_sqrt_sq_add_one_div_sqrt_pos`,
  `Real.integral_exp_neg_sqrt_sq_add_one`, `Real.integral_exp_neg_sqrt_sq_add_one_pos`:
  non-vacuity witnesses at `α = 1`, `β = 1`, `γ = 0`.

## References

* Fernando Alonso-Marroquin, Yaoyue Tang, Fatemeh Gharari, M. N. Najafi, *Closed-form solutions
  for the Salpeter equation*, arXiv:2407.00096 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Real

namespace Real

/-! ### Integrability on `(0, ∞)` and Real Fourier Cosine Transforms -/

private lemma le_sqrt_sq_add_sq_of_nonneg {p : ℝ} (hp : 0 ≤ p) (β : ℝ) :
    p ≤ √(p ^ 2 + β ^ 2) := by
  calc
    p = √(p ^ 2) := (sqrt_sq hp).symm
    _ ≤ √(p ^ 2 + β ^ 2) := sqrt_le_sqrt (by linarith [sq_nonneg β])

private lemma pos_le_sqrt_sq_add_sq {β : ℝ} (hβ : 0 < β) (p : ℝ) :
    β ≤ √(p ^ 2 + β ^ 2) := by
  calc
    β = √(β ^ 2) := (sqrt_sq hβ.le).symm
    _ ≤ √(p ^ 2 + β ^ 2) := sqrt_le_sqrt (by linarith [sq_nonneg p])

/-- For `0 < α` and `0 < β`, `p ↦ exp (-α * √(p² + β²)) / √(p² + β²)` is integrable on
`(0, ∞)`. -/
theorem integrableOn_exp_neg_mul_sqrt_sq_add_sq_div_sqrt {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    IntegrableOn
      (fun p : ℝ ↦ Real.exp (-α * Real.sqrt (p ^ 2 + β ^ 2)) / Real.sqrt (p ^ 2 + β ^ 2))
      (Ioi 0) := by
  have hdom : IntegrableOn (fun p : ℝ ↦ β⁻¹ * Real.exp (-α * p)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).const_mul β⁻¹
  have hcont : Continuous
      (fun p : ℝ ↦ Real.exp (-α * Real.sqrt (p ^ 2 + β ^ 2)) / Real.sqrt (p ^ 2 + β ^ 2)) :=
    (continuous_exp.comp (continuous_const.mul ((continuous_pow 2).add continuous_const).sqrt)).div
      ((continuous_pow 2).add continuous_const).sqrt
      fun p ↦ (lt_of_lt_of_le hβ (pos_le_sqrt_sq_add_sq hβ p)).ne'
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with p (hp : 0 < p)
  have hsq_pos : 0 < √(p ^ 2 + β ^ 2) := lt_of_lt_of_le hβ (pos_le_sqrt_sq_add_sq hβ p)
  rw [norm_eq_abs, abs_of_pos (div_pos (exp_pos _) hsq_pos), div_eq_inv_mul]
  exact mul_le_mul (inv_anti₀ hβ (pos_le_sqrt_sq_add_sq hβ p))
    (exp_le_exp.mpr (by nlinarith [le_sqrt_sq_add_sq_of_nonneg hp.le β]))
    (exp_pos _).le (inv_nonneg.mpr hβ.le)

/-- For `0 < α`, `0 < β`, and `γ : ℝ`,
`p ↦ exp (-α * √(p² + β²)) / √(p² + β²) * cos (γ * p)` is integrable on `(0, ∞)`. -/
theorem integrableOn_exp_neg_mul_sqrt_sq_add_sq_div_sqrt_mul_cos {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (γ : ℝ) :
    IntegrableOn
      (fun p : ℝ ↦
        Real.exp (-α * Real.sqrt (p ^ 2 + β ^ 2)) / Real.sqrt (p ^ 2 + β ^ 2) *
          Real.cos (γ * p))
      (Ioi 0) := by
  have hcont : Continuous
      (fun p : ℝ ↦
        Real.exp (-α * Real.sqrt (p ^ 2 + β ^ 2)) / Real.sqrt (p ^ 2 + β ^ 2) *
          Real.cos (γ * p)) :=
    ((continuous_exp.comp
      (continuous_const.mul ((continuous_pow 2).add continuous_const).sqrt)).div
      ((continuous_pow 2).add continuous_const).sqrt
      fun p ↦ (lt_of_lt_of_le hβ (pos_le_sqrt_sq_add_sq hβ p)).ne').mul
      (continuous_cos.comp (continuous_const.mul continuous_id))
  refine (integrableOn_exp_neg_mul_sqrt_sq_add_sq_div_sqrt hα hβ).mono'
    hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with p _
  have hsq_pos : 0 < √(p ^ 2 + β ^ 2) := lt_of_lt_of_le hβ (pos_le_sqrt_sq_add_sq hβ p)
  rw [norm_mul, norm_eq_abs, norm_eq_abs,
    abs_of_pos (div_pos (exp_pos _) hsq_pos)]
  exact mul_le_of_le_one_right (div_pos (exp_pos _) hsq_pos).le (abs_cos_le_one _)

/-- For `0 < α` and `β, γ : ℝ`, `p ↦ exp (-α * √(p² + β²)) * cos (γ * p)` is integrable on
`(0, ∞)`. -/
theorem integrableOn_exp_neg_mul_sqrt_sq_add_sq_mul_cos {α : ℝ}
    (hα : 0 < α) (β γ : ℝ) :
    IntegrableOn
      (fun p : ℝ ↦ Real.exp (-α * Real.sqrt (p ^ 2 + β ^ 2)) * Real.cos (γ * p))
      (Ioi 0) := by
  have hdom : IntegrableOn (fun p : ℝ ↦ Real.exp (-α * p)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0
  refine hdom.mono' (by fun_prop : Continuous _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with p (hp : 0 < p)
  rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos (exp_pos _)]
  calc
    exp (-α * √(p ^ 2 + β ^ 2)) * |cos (γ * p)|
        ≤ exp (-α * √(p ^ 2 + β ^ 2)) * 1 :=
          mul_le_mul_of_nonneg_left (abs_cos_le_one _) (exp_pos _).le
    _ = exp (-α * √(p ^ 2 + β ^ 2)) := mul_one _
    _ ≤ exp (-α * p) := exp_le_exp.mpr (by nlinarith [le_sqrt_sq_add_sq_of_nonneg hp.le β])

private lemma abs_le_two_mul_cosh (u : ℝ) : |u| ≤ 2 * cosh u := by
  have h1 : |u| + 1 ≤ exp |u| := by linarith [add_one_le_exp |u|]
  have h2 : exp |u| ≤ 2 * cosh u := by
    rw [cosh_eq]
    rcases le_or_gt 0 u with hu | hu
    · rw [abs_of_nonneg hu]; linarith [exp_pos (-u)]
    · rw [abs_of_neg hu]; linarith [exp_pos u]
  linarith

private lemma integrable_exp_neg_mul_cosh {c : ℝ} (hc : 0 < c) :
    Integrable (fun u : ℝ ↦ exp (-c * cosh u)) := by
  have hpos : IntegrableOn (fun u : ℝ ↦ exp (-(c / 2) * |u|)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hc)) 0).congr_fun
      (fun u (hu : 0 < u) ↦ by rw [abs_of_pos hu]) measurableSet_Ioi
  have hIic : IntegrableOn (fun u : ℝ ↦ exp (-(c / 2) * |u|)) (Iic 0) := by
    have hIci : IntegrableOn (fun u : ℝ ↦ exp (-(c / 2) * |u|)) (Ici 0) :=
      hpos.congr_set_ae Ioi_ae_eq_Ici.symm
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ), ← Homeomorph.coe_neg,
      (Homeomorph.neg ℝ).measurableEmbedding.integrableOn_map_iff]
    simpa [Function.comp_def, abs_neg] using hIci
  have hdom : Integrable (fun u : ℝ ↦ exp (-(c / 2) * |u|)) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hIic.union hpos
  refine hdom.mono' (by fun_prop : Continuous _).aestronglyMeasurable ?_
  refine Eventually.of_forall fun u ↦ ?_
  rw [norm_eq_abs, abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr (by nlinarith [abs_le_two_mul_cosh u])

private lemma integral_univ_exp_neg_mul_cosh (c : ℝ) :
    ∫ u : ℝ, exp (-c * cosh u) = 2 * besselK 0 c := by
  have habs := integral_comp_abs (f := fun u : ℝ ↦ exp (-c * cosh u))
  have hcongr : (fun u : ℝ ↦ exp (-c * cosh |u|)) = fun u : ℝ ↦ exp (-c * cosh u) := by
    ext u
    rcases le_or_gt 0 u with hu | hu
    · rw [abs_of_nonneg hu]
    · rw [abs_of_neg hu, cosh_neg]
  rw [hcongr] at habs
  simpa [besselK_def] using habs

private lemma integral_exp_neg_mul_sqrt_sq_add_sq_div_sqrt_eq_sinh {α β : ℝ}
    (hβ : 0 < β) (γ : ℝ) :
    ∫ p in Ioi (0 : ℝ),
        exp (-α * √(p ^ 2 + β ^ 2)) / √(p ^ 2 + β ^ 2) * cos (γ * p) =
      (1 / 2 : ℝ) * ∫ u : ℝ, exp (-α * β * cosh u) * cos (β * γ * sinh u) := by
  have himg : (fun u : ℝ ↦ β * sinh u) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext p
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact mul_pos hβ (sinh_strictMono.lt_iff_lt.mpr hu |> fun h ↦ by simpa using h)
    · intro hp
      refine ⟨arsinh (p / β), ?_, ?_⟩
      · by_contra hle
        rw [not_lt] at hle
        have h1 : sinh (arsinh (p / β)) ≤ sinh 0 := sinh_strictMono.monotone hle
        rw [sinh_arsinh, sinh_zero] at h1
        linarith [div_pos hp hβ]
      · rw [sinh_arsinh]; field_simp [hβ.ne']
  have hcov := integral_image_eq_integral_abs_deriv_smul (measurableSet_Ioi (a := (0 : ℝ)))
    (fun u _ ↦ ((hasDerivAt_sinh u).const_mul β).hasDerivWithinAt)
    (fun u _ v _ huv ↦ sinh_injective (mul_left_cancel₀ hβ.ne' huv))
    (fun p : ℝ ↦ exp (-α * √(p ^ 2 + β ^ 2)) / √(p ^ 2 + β ^ 2) * cos (γ * p))
  rw [himg] at hcov
  have hcongr :
      (∫ u in Ioi (0 : ℝ),
        |β * cosh u| •
          (exp (-α * √((β * sinh u) ^ 2 + β ^ 2)) / √((β * sinh u) ^ 2 + β ^ 2) *
            cos (γ * (β * sinh u)))) =
      ∫ u in Ioi (0 : ℝ), exp (-α * β * cosh u) * cos (β * γ * sinh u) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    have hbc : 0 < β * cosh u := mul_pos hβ (cosh_pos u)
    have hsq : √((β * sinh u) ^ 2 + β ^ 2) = β * cosh u := by
      have h1 : (β * sinh u) ^ 2 + β ^ 2 = (β * cosh u) ^ 2 := by
        linear_combination -β ^ 2 * cosh_sq_sub_sinh_sq u
      rw [h1, sqrt_sq hbc.le]
    rw [smul_eq_mul, abs_of_pos hbc, hsq]
    have hne : β * cosh u ≠ 0 := hbc.ne'
    have hsimpl :
        (β * cosh u) * (exp (-α * (β * cosh u)) / (β * cosh u) * cos (γ * (β * sinh u))) =
          exp (-α * (β * cosh u)) * cos (γ * (β * sinh u)) := by
      field_simp [hne]
    rw [hsimpl, show -α * (β * cosh u) = -α * β * cosh u by ring,
      show γ * (β * sinh u) = β * γ * sinh u by ring]
  rw [hcongr] at hcov
  have habs := integral_comp_abs (f := fun u : ℝ ↦ exp (-α * β * cosh u) * cos (β * γ * sinh u))
  have hcongr_abs :
      (fun u : ℝ ↦ exp (-α * β * cosh |u|) * cos (β * γ * sinh |u|)) =
        fun u : ℝ ↦ exp (-α * β * cosh u) * cos (β * γ * sinh u) := by
    ext u
    rcases le_or_gt 0 u with hu | hu
    · rw [abs_of_nonneg hu]
    · rw [abs_of_neg hu, cosh_neg, sinh_neg, mul_neg, cos_neg]
  rw [hcongr_abs] at habs
  linarith [hcov, habs]

/-- **Fourier cosine transform of the order-`0` Yukawa kernel**: for `0 < α`, `0 < β`, and `γ : ℝ`,
`∫ p in Ioi 0, exp (-α * √(p² + β²)) / √(p² + β²) * cos (γ * p) = K₀(β √(α² + γ²))`. -/
theorem integral_exp_neg_mul_sqrt_sq_add_sq_div_sqrt_mul_cos {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (γ : ℝ) :
    ∫ p in Ioi (0 : ℝ),
        Real.exp (-α * Real.sqrt (p ^ 2 + β ^ 2)) / Real.sqrt (p ^ 2 + β ^ 2) *
          Real.cos (γ * p) =
      Real.besselK 0 (β * Real.sqrt (α ^ 2 + γ ^ 2)) := by
  set r : ℝ := √(α ^ 2 + γ ^ 2)
  have hr : 0 < r := sqrt_pos.mpr (by positivity)
  set θ : ℝ := arctan (γ / α)
  have hsqrt_rat : √(1 + (γ / α) ^ 2) = r / α := by
    have h1 : 1 + (γ / α) ^ 2 = (α ^ 2 + γ ^ 2) / α ^ 2 := by
      field_simp [hα.ne']
    rw [h1, sqrt_div (by positivity), sqrt_sq hα.le]
  have hcos_θ : r * cos θ = α := by
    rw [cos_arctan, hsqrt_rat]
    field_simp [hα.ne', hr.ne']
  have hsin_θ : r * sin θ = γ := by
    rw [sin_arctan, hsqrt_rat]
    field_simp [hα.ne', hr.ne']
  have hθ_lt : |θ| < π / 2 := abs_lt.mpr ⟨neg_pi_div_two_lt_arctan _, arctan_lt_pi_div_two _⟩
  let f : ℂ → ℂ := fun w ↦ Complex.exp (-(β : ℂ) * (r : ℂ) * Complex.cosh w)
  have hf_diff : Differentiable ℂ f := by
    refine Complex.differentiable_exp.comp
      ((differentiable_const _).mul Complex.differentiable_cosh)
  have hrect : ∀ R : ℝ,
      (∫ u : ℝ in (-R)..R, f ((u : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I)) -
        (∫ u : ℝ in (-R)..R, f ((u : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) +
        Complex.I • (∫ y : ℝ in (-θ)..0, f ((R : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I • (∫ y : ℝ in (-θ)..0, f ((-R : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
    intro R
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
      ((-R : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I) ((R : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)
      (hf_diff.differentiableOn)
    simpa using h
  have hf_shift : ∀ u : ℝ,
      f ((u : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-(α * β * cosh u : ℂ) + Complex.I * (β * γ * sinh u : ℂ)) := by
    intro u
    dsimp only [f]
    have hcosh : Complex.cosh ((u : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I) =
        (cosh u : ℂ) * (cos θ : ℂ) - Complex.I * ((sinh u : ℂ) * (sin θ : ℂ)) := by
      rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
      have hcu : Complex.cosh (u : ℂ) = (cosh u : ℂ) := (Complex.ofReal_cosh u).symm
      have hsu : Complex.sinh (u : ℂ) = (sinh u : ℂ) := (Complex.ofReal_sinh u).symm
      have hct : Complex.cos ((-θ : ℝ) : ℂ) = (cos θ : ℂ) := by
        rw [← Complex.ofReal_cos, cos_neg]
      have hst : Complex.sin ((-θ : ℝ) : ℂ) = -(sin θ : ℂ) := by
        rw [← Complex.ofReal_sin, sin_neg, Complex.ofReal_neg]
      rw [hcu, hsu, hct, hst]
      ring
    rw [hcosh]
    congr 1
    have hca : (r : ℂ) * (cos θ : ℂ) = (α : ℂ) := by exact_mod_cast hcos_θ
    have hsg : (r : ℂ) * (sin θ : ℂ) = (γ : ℂ) := by exact_mod_cast hsin_θ
    linear_combination -(β : ℂ) * (cosh u : ℂ) * hca +
      Complex.I * (β : ℂ) * (sinh u : ℂ) * hsg
  have hf_shift_int :
      Integrable (fun u : ℝ ↦ f ((u : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I)) := by
    refine (integrable_exp_neg_mul_cosh (mul_pos hα hβ)).mono' ?_ ?_
    · exact (hf_diff.continuous.comp
        (Complex.continuous_ofReal.add continuous_const)).aestronglyMeasurable
    · refine Eventually.of_forall fun u ↦ ?_
      rw [hf_shift u, Complex.norm_exp]
      have hre : (-(α * β * cosh u : ℂ) + Complex.I * (β * γ * sinh u : ℂ)).re =
          -(α * β) * cosh u := by
        simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      rw [hre]
  have hf_real_int :
      Integrable (fun u : ℝ ↦ f ((u : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) := by
    refine (integrable_exp_neg_mul_cosh (mul_pos hβ hr)).mono' ?_ ?_
    · exact (hf_diff.continuous.comp
        (Complex.continuous_ofReal.add continuous_const)).aestronglyMeasurable
    · refine Eventually.of_forall fun u ↦ ?_
      dsimp only [f]
      simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_exp]
      rw [show (-(β : ℂ) * (r : ℂ) * Complex.cosh (u : ℂ)).re = -(β * r) * cosh u by
        rw [← Complex.ofReal_cosh]; simp]
  have hlim_bot :
      Tendsto (fun R : ℝ ↦ ∫ u : ℝ in (-R)..R, f ((u : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I))
        atTop (𝓝 (∫ u : ℝ, f ((u : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral hf_shift_int tendsto_neg_atTop_atBot tendsto_id
  have hlim_top :
      Tendsto (fun R : ℝ ↦ ∫ u : ℝ in (-R)..R, f ((u : ℂ) + ((0 : ℝ) : ℂ) * Complex.I))
        atTop (𝓝 (∫ u : ℝ, f ((u : ℂ) + ((0 : ℝ) : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral hf_real_int tendsto_neg_atTop_atBot tendsto_id
  have hvert_bound : ∀ (s R : ℝ), 0 ≤ R → (s = R ∨ s = -R) →
      ‖∫ y : ℝ in (-θ)..0, f ((s : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        |θ| * exp (-(α * β / 2) * R) := by
    intro s R hR hs
    have hnorm_y : ∀ y ∈ uIcc (-θ) 0,
        ‖f ((s : ℂ) + (y : ℂ) * Complex.I)‖ ≤ exp (-(α * β / 2) * R) := by
      intro y hy
      have hy_abs : |y| ≤ |θ| := by
        rcases mem_uIcc.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rw [abs_le] <;> constructor <;> linarith [neg_abs_le θ, le_abs_self θ]
      have hcos_le : α / r ≤ cos y := by
        have hcos_theta : cos θ = α / r := by
          field_simp [hr.ne'] at hcos_θ ⊢
          linarith
        rw [← hcos_theta, ← cos_abs θ, ← cos_abs y]
        exact strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, hy_abs.trans hθ_lt.le |>.trans
          (by linarith [pi_pos])⟩ ⟨abs_nonneg _, hθ_lt.le.trans (by linarith [pi_pos])⟩ hy_abs
      have hre : (-(β : ℂ) * (r : ℂ) * Complex.cosh ((s : ℂ) + (y : ℂ) * Complex.I)).re =
          -(β * r * cosh s * cos y) := by
        rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cosh,
          ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re,
          Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      dsimp only [f]
      rw [Complex.norm_exp, hre]
      have hcosh_s : cosh s = cosh R := by
        rcases hs with rfl | rfl
        · rfl
        · exact cosh_neg R
      rw [hcosh_s]
      have hR_le : R ≤ 2 * cosh R := by
        have := abs_le_two_mul_cosh R
        rwa [abs_of_nonneg hR] at this
      have hprod : α * β / 2 * R ≤ β * r * cosh R * cos y := by
        have h1 : α / r * (β * r) ≤ cos y * (β * r) :=
          mul_le_mul_of_nonneg_right hcos_le (mul_pos hβ hr).le
        have h2 : α * β ≤ β * r * cos y := by
          have : α / r * (β * r) = α * β := by field_simp [hr.ne']
          linarith
        have h3 : (α * β / 2) * R ≤ (α * β) * cosh R := by
          nlinarith [mul_pos hα hβ]
        have h4 : α * β * cosh R ≤ (β * r * cos y) * cosh R :=
          mul_le_mul_of_nonneg_right h2 (cosh_pos R).le
        linarith
      exact exp_le_exp.mpr (by linarith)
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
      (fun y hy ↦ hnorm_y y (uIoc_subset_uIcc hy))
    simpa [sub_zero, abs_neg, mul_comm |θ|] using hbound
  have hlim_zero : Tendsto (fun R : ℝ ↦ |θ| * exp (-(α * β / 2) * R)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ ↦ -(α * β / 2) * R) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (half_pos (mul_pos hα hβ))) tendsto_id
    simpa using (tendsto_exp_atBot.comp h1).const_mul |θ|
  have hlim_vert_pos :
      Tendsto (fun R : ℝ ↦ Complex.I • ∫ y : ℝ in (-θ)..0, f ((R : ℂ) + (y : ℂ) * Complex.I))
        atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_zero
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [norm_smul, Complex.norm_I, one_mul]
    exact hvert_bound R R hR (Or.inl rfl)
  have hlim_vert_neg :
      Tendsto (fun R : ℝ ↦ Complex.I • ∫ y : ℝ in (-θ)..0, f ((-R : ℂ) + (y : ℂ) * Complex.I))
        atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_zero
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [norm_smul, Complex.norm_I, one_mul]
    simpa [Complex.ofReal_neg] using hvert_bound (-R) R hR (Or.inr rfl)
  have hlim_comb :
      Tendsto
        (fun R : ℝ ↦
          (∫ u : ℝ in (-R)..R, f ((u : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I)) -
            (∫ u : ℝ in (-R)..R, f ((u : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) +
            Complex.I • (∫ y : ℝ in (-θ)..0, f ((R : ℂ) + (y : ℂ) * Complex.I)) -
            Complex.I • (∫ y : ℝ in (-θ)..0, f ((-R : ℂ) + (y : ℂ) * Complex.I)))
        atTop
        (𝓝 ((∫ u : ℝ, f ((u : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I)) -
          (∫ u : ℝ, f ((u : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) + 0 - 0)) :=
    (((hlim_bot.sub hlim_top).add hlim_vert_pos).sub hlim_vert_neg)
  have hzero_lim :
      (∫ u : ℝ, f ((u : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I)) -
        (∫ u : ℝ, f ((u : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) = 0 := by
    have h0 := tendsto_const_nhds (x := (0 : ℂ)) (f := atTop (α := ℝ))
    have heq := tendsto_nhds_unique (hlim_comb.congr (fun R ↦ hrect R)) h0
    simpa using heq
  have heq_C :
      (∫ u : ℝ, f ((u : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I)) =
        ∫ u : ℝ, f ((u : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) :=
    sub_eq_zero.mp hzero_lim
  have hre_eq := congrArg Complex.re heq_C
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hf_shift_int,
    ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hf_real_int] at hre_eq
  have hlhs_re :
      (∫ u : ℝ, Complex.reCLM (f ((u : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I))) =
        ∫ u : ℝ, exp (-α * β * cosh u) * cos (β * γ * sinh u) := by
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [Complex.reCLM_apply, hf_shift u, Complex.exp_re]
    simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      zero_mul, sub_zero, mul_zero, add_zero, one_mul, neg_zero]
    rw [zero_add, zero_add, show -(α * β * cosh u) = -α * β * cosh u by ring]
  have hrhs_re :
      (∫ u : ℝ, Complex.reCLM (f ((u : ℂ) + ((0 : ℝ) : ℂ) * Complex.I))) =
        ∫ u : ℝ, exp (-(β * r) * cosh u) := by
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only [f]
    rw [Complex.reCLM_apply, Complex.ofReal_zero, zero_mul, add_zero, ← Complex.ofReal_cosh]
    have hexp : Complex.exp (-(β : ℂ) * (r : ℂ) * (cosh u : ℂ)) =
        (exp (-(β * r) * cosh u) : ℂ) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
      congr 2; ring
    rw [hexp, Complex.ofReal_re]
  rw [hlhs_re, hrhs_re, integral_univ_exp_neg_mul_cosh (β * r)] at hre_eq
  rw [integral_exp_neg_mul_sqrt_sq_add_sq_div_sqrt_eq_sinh hβ γ, hre_eq]
  ring

/-- **Fourier cosine transform of the relativistic Yukawa kernel**: for `0 < α`, `0 < β`,
and `γ : ℝ`,
`∫ p in Ioi 0, exp (-α * √(p² + β²)) * cos (γ * p) = α * β / √(α² + γ²) * K₁(β √(α² + γ²))`.
-/
theorem integral_exp_neg_mul_sqrt_sq_add_sq_mul_cos {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (γ : ℝ) :
    ∫ p in Ioi (0 : ℝ), Real.exp (-α * Real.sqrt (p ^ 2 + β ^ 2)) * Real.cos (γ * p) =
      α * β / Real.sqrt (α ^ 2 + γ ^ 2) *
        Real.besselK 1 (β * Real.sqrt (α ^ 2 + γ ^ 2)) := by
  have hα2 : 0 < α / 2 := half_pos hα
  let F : ℝ → ℝ → ℝ := fun a p ↦ exp (-a * √(p ^ 2 + β ^ 2)) / √(p ^ 2 + β ^ 2) * cos (γ * p)
  let F' : ℝ → ℝ → ℝ := fun a p ↦ -(exp (-a * √(p ^ 2 + β ^ 2)) * cos (γ * p))
  let bound : ℝ → ℝ := fun p ↦ exp (-(α / 2) * p)
  have hb_int : IntegrableOn bound (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα2) 0
  have hF_meas : ∀ a : ℝ, Continuous (F a) := fun a ↦
    ((continuous_exp.comp
      (continuous_const.mul ((continuous_pow 2).add continuous_const).sqrt)).div
      ((continuous_pow 2).add continuous_const).sqrt
      fun p ↦ (lt_of_lt_of_le hβ (pos_le_sqrt_sq_add_sq hβ p)).ne').mul
      (continuous_cos.comp (continuous_const.mul continuous_id))
  have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (s := Ioi (α / 2)) (F := F) (F' := F')
    (bound := bound)
    (Ioi_mem_nhds (half_lt_self hα))
    (Eventually.of_forall fun a ↦ (hF_meas a).aestronglyMeasurable)
    (integrableOn_exp_neg_mul_sqrt_sq_add_sq_div_sqrt_mul_cos hα hβ γ)
    (by fun_prop : Continuous (F' α)).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with p (hp : 0 < p) a (ha : α / 2 < a)
      dsimp only [F', bound]
      rw [norm_eq_abs, abs_neg, abs_mul, abs_of_pos (exp_pos _)]
      calc
        exp (-a * √(p ^ 2 + β ^ 2)) * |cos (γ * p)|
            ≤ exp (-a * √(p ^ 2 + β ^ 2)) * 1 :=
              mul_le_mul_of_nonneg_left (abs_cos_le_one _) (exp_pos _).le
        _ = exp (-a * √(p ^ 2 + β ^ 2)) := mul_one _
        _ ≤ exp (-(α / 2) * p) := by
          refine exp_le_exp.mpr ?_
          have hp_le := le_sqrt_sq_add_sq_of_nonneg hp.le β
          nlinarith)
    hb_int
    (Eventually.of_forall fun p a _ ↦ by
      dsimp only [F, F']
      have hsq_pos : 0 < √(p ^ 2 + β ^ 2) := lt_of_lt_of_le hβ (pos_le_sqrt_sq_add_sq hβ p)
      have hlin : HasDerivAt (fun u : ℝ ↦ -u * √(p ^ 2 + β ^ 2)) (-√(p ^ 2 + β ^ 2)) a :=
        ((hasDerivAt_id a).neg.mul_const _).congr_deriv (by ring)
      refine ((hlin.exp.div_const _).mul_const _).congr_deriv ?_
      field_simp [hsq_pos.ne'])).2
  let G : ℝ → ℝ := fun a ↦ besselK 0 (β * √(a ^ 2 + γ ^ 2))
  have heq : (fun a : ℝ ↦ ∫ p in Ioi (0 : ℝ), F a p) =ᶠ[𝓝 α] G := by
    filter_upwards [eventually_gt_nhds (half_lt_self hα)] with a ha
    exact integral_exp_neg_mul_sqrt_sq_add_sq_div_sqrt_mul_cos (hα2.trans ha) hβ γ
  have hd_G : HasDerivAt G
      (-(α * β / √(α ^ 2 + γ ^ 2) * besselK 1 (β * √(α ^ 2 + γ ^ 2)))) α := by
    have hpos_sq : 0 < α ^ 2 + γ ^ 2 := by positivity
    have harg_pos : 0 < β * √(α ^ 2 + γ ^ 2) := mul_pos hβ (sqrt_pos.mpr hpos_sq)
    have hK : HasDerivAt (besselK 0) (-besselK 1 (β * √(α ^ 2 + γ ^ 2)))
        (β * √(α ^ 2 + γ ^ 2)) := by
      have hk0 := hasDerivAt_besselK 0 harg_pos
      simpa [besselK_neg_left, two_mul] using hk0
    have hinner : HasDerivAt (fun a : ℝ ↦ β * √(a ^ 2 + γ ^ 2))
        (α * β / √(α ^ 2 + γ ^ 2)) α := by
      have hsq_deriv : HasDerivAt (fun a : ℝ ↦ a ^ 2 + γ ^ 2) (2 * α) α := by
        simpa using (hasDerivAt_pow 2 α).add_const (γ ^ 2)
      have hrt := (hsq_deriv.sqrt hpos_sq.ne').const_mul β
      refine hrt.congr_deriv ?_
      have hs : √(α ^ 2 + γ ^ 2) ≠ 0 := (sqrt_pos.mpr hpos_sq).ne'
      field_simp [hs]
    exact (hK.comp α hinner).congr_deriv (by ring)
  have hderiv_eq : (∫ p in Ioi (0 : ℝ), F' α p) =
      -(α * β / √(α ^ 2 + γ ^ 2) * besselK 1 (β * √(α ^ 2 + γ ^ 2))) :=
    (hd_int.congr_of_eventuallyEq heq.symm).unique hd_G
  have hneg : (∫ p in Ioi (0 : ℝ), F' α p) =
      -∫ p in Ioi (0 : ℝ), exp (-α * √(p ^ 2 + β ^ 2)) * cos (γ * p) := by
    simp only [F', integral_neg]
  linarith

end Real

namespace Complex

/-! ### Slit-Plane Analytic Continuation to `{α : ℂ | 0 < α.re}` -/

/-- For `α : ℂ` with `0 < α.re` and `γ : ℝ`, `α² + γ²` lies in `Complex.slitPlane`. -/
theorem sq_add_ofReal_sq_mem_slitPlane {α : ℂ} (hα : 0 < α.re) (γ : ℝ) :
    α ^ 2 + (γ : ℂ) ^ 2 ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  have him : (α ^ 2 + (γ : ℂ) ^ 2).im = 2 * α.re * α.im := by
    rw [add_im, sq, mul_im, ← ofReal_pow, ofReal_im, add_zero]
    ring
  by_cases him0 : α.im = 0
  · left
    have hre : (α ^ 2 + (γ : ℂ) ^ 2).re = α.re ^ 2 - α.im ^ 2 + γ ^ 2 := by
      rw [add_re, sq, mul_re, ← ofReal_pow, ofReal_re]
      ring
    rw [hre, him0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    positivity
  · right
    rw [him]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hα.ne') him0

/-- Every `z ∈ Complex.slitPlane` has principal square root `z ^ (1 / 2 : ℂ)` in the open right
half-plane `{w : ℂ | 0 < w.re}`. -/
theorem re_cpow_half_pos_of_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlane) :
    0 < (z ^ (1 / 2 : ℂ)).re := by
  rw [one_div, cpow_inv_two_re]
  refine Real.sqrt_pos.mpr (div_pos ?_ zero_lt_two)
  rcases mem_slitPlane_iff.mp hz with hre | him
  · linarith [norm_nonneg z]
  · have hlt : |z.re| < ‖z‖ := by
      rw [← Real.sqrt_sq_eq_abs, norm_def]
      refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
      rw [normSq_apply]
      nlinarith [mul_self_pos.mpr him]
    linarith [neg_abs_le z.re]

/-- For `α : ℂ` with `0 < α.re` and `β, γ : ℝ`,
`p ↦ Complex.exp (-α * √(p² + β²)) * Real.cos (γ * p)` is integrable on `(0, ∞)`. -/
theorem integrableOn_cexp_neg_mul_sqrt_sq_add_sq_mul_cos {α : ℂ} (hα : 0 < α.re)
    (β γ : ℝ) :
    IntegrableOn
      (fun p : ℝ ↦ exp (-α * (Real.sqrt (p ^ 2 + β ^ 2) : ℂ)) * (Real.cos (γ * p) : ℂ))
      (Ioi 0) := by
  have hdom : IntegrableOn (fun p : ℝ ↦ Real.exp (-α.re * p)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0
  refine hdom.mono' (by fun_prop : Continuous _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with p (hp : 0 < p)
  rw [norm_mul, Complex.norm_exp, norm_real, Real.norm_eq_abs]
  have hre : (-α * (Real.sqrt (p ^ 2 + β ^ 2) : ℂ)).re =
      -α.re * Real.sqrt (p ^ 2 + β ^ 2) := by
    simp
  rw [hre]
  have hp_le : p ≤ Real.sqrt (p ^ 2 + β ^ 2) := by
    calc
      p = Real.sqrt (p ^ 2) := (Real.sqrt_sq hp.le).symm
      _ ≤ Real.sqrt (p ^ 2 + β ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg β])
  calc
    Real.exp (-α.re * Real.sqrt (p ^ 2 + β ^ 2)) * |Real.cos (γ * p)|
        ≤ Real.exp (-α.re * Real.sqrt (p ^ 2 + β ^ 2)) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
    _ = Real.exp (-α.re * Real.sqrt (p ^ 2 + β ^ 2)) := mul_one _
    _ ≤ Real.exp (-α.re * p) := Real.exp_le_exp.mpr (by nlinarith)

/-- **Complex Fourier cosine transform of the relativistic Yukawa kernel**: for `α : ℂ` with
`0 < α.re`, `0 < β`, and `γ : ℝ`,
`∫ p in Ioi 0, exp (-α * √(p² + β²)) * cos (γ * p)` equals
`α * β / (α² + γ²)^{1/2} * K₁(β (α² + γ²)^{1/2})`. -/
theorem integral_cexp_neg_mul_sqrt_sq_add_sq_mul_cos {α : ℂ} (hα : 0 < α.re)
    {β : ℝ} (hβ : 0 < β) (γ : ℝ) :
    ∫ p in Ioi (0 : ℝ),
        exp (-α * (Real.sqrt (p ^ 2 + β ^ 2) : ℂ)) * (Real.cos (γ * p) : ℂ) =
      α * (β : ℂ) / (α ^ 2 + (γ : ℂ) ^ 2) ^ (1 / 2 : ℂ) *
        besselK 1 ((β : ℂ) * (α ^ 2 + (γ : ℂ) ^ 2) ^ (1 / 2 : ℂ)) := by
  let Ω : Set ℂ := {w : ℂ | 0 < w.re}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const continuous_re
  have hΩ_pre : IsPreconnected Ω := (convex_halfSpace_re_gt 0).isPreconnected
  let L : ℂ → ℂ := fun w ↦
    ∫ p in Ioi (0 : ℝ),
      exp (-w * (Real.sqrt (p ^ 2 + β ^ 2) : ℂ)) * (Real.cos (γ * p) : ℂ)
  let R : ℂ → ℂ := fun w ↦
    w * (β : ℂ) / (w ^ 2 + (γ : ℂ) ^ 2) ^ (1 / 2 : ℂ) *
      besselK 1 ((β : ℂ) * (w ^ 2 + (γ : ℂ) ^ 2) ^ (1 / 2 : ℂ))
  have hL_diff : DifferentiableOn ℂ L Ω := by
    intro w₀ (hw₀ : 0 < w₀.re)
    let F : ℂ → ℝ → ℂ := fun w p ↦
      exp (-w * (Real.sqrt (p ^ 2 + β ^ 2) : ℂ)) * (Real.cos (γ * p) : ℂ)
    let F' : ℂ → ℝ → ℂ := fun w p ↦
      -(exp (-w * (Real.sqrt (p ^ 2 + β ^ 2) : ℂ)) * (Real.sqrt (p ^ 2 + β ^ 2) : ℂ) *
        (Real.cos (γ * p) : ℂ))
    let bound : ℝ → ℝ := fun p ↦ (4 / w₀.re) * Real.exp (-(w₀.re / 4) * p)
    have hb_int : IntegrableOn bound (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (by linarith : 0 < w₀.re / 4)) 0).const_mul _
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioi (0 : ℝ))) (s := {w : ℂ | w₀.re / 2 < w.re})
      (F := F) (F' := F') (bound := bound)
      ((isOpen_lt continuous_const continuous_re).mem_nhds (half_lt_self hw₀))
      (Eventually.of_forall fun w ↦ (by fun_prop : Continuous (F w)).aestronglyMeasurable)
      (integrableOn_cexp_neg_mul_sqrt_sq_add_sq_mul_cos hw₀ β γ)
      (by fun_prop : Continuous (F' w₀)).aestronglyMeasurable
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with p (hp : 0 < p)
          w (hw : w₀.re / 2 < w.re)
        dsimp only [F', bound]
        rw [norm_neg, norm_mul, norm_mul, Complex.norm_exp, norm_real, norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs,
          show (-w * (Real.sqrt (p ^ 2 + β ^ 2) : ℂ)).re = -w.re * Real.sqrt (p ^ 2 + β ^ 2) by
            simp]
        set s : ℝ := Real.sqrt (p ^ 2 + β ^ 2)
        have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
        have h1 : Real.exp (-w.re * s) ≤ Real.exp (-(w₀.re / 2) * s) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have h2 : (w₀.re / 4) * s ≤ Real.exp ((w₀.re / 4) * s) := by
          linarith [Real.add_one_le_exp ((w₀.re / 4) * s)]
        have h3 : s * Real.exp (-(w₀.re / 2) * s) ≤ (4 / w₀.re) * Real.exp (-(w₀.re / 4) * s) := by
          have h3a : ((w₀.re / 4) * s) * Real.exp (-(w₀.re / 4) * s) ≤ 1 := by
            rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
            exact h2
          have h3b : Real.exp (-(w₀.re / 2) * s) =
              Real.exp (-(w₀.re / 4) * s) * Real.exp (-(w₀.re / 4) * s) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [h3b]
          have hmul := mul_le_mul_of_nonneg_right h3a (Real.exp_pos (-(w₀.re / 4) * s)).le
          have hrew : (4 / w₀.re) * (((w₀.re / 4) * s) * Real.exp (-(w₀.re / 4) * s) *
              Real.exp (-(w₀.re / 4) * s)) =
              s * (Real.exp (-(w₀.re / 4) * s) * Real.exp (-(w₀.re / 4) * s)) := by
            field_simp [hw₀.ne']
          have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 4 / w₀.re)
          linarith
        have h4 : Real.exp (-(w₀.re / 4) * s) ≤ Real.exp (-(w₀.re / 4) * p) := by
          refine Real.exp_le_exp.mpr ?_
          have hp_le : p ≤ s := by
            calc
              p = Real.sqrt (p ^ 2) := (Real.sqrt_sq hp.le).symm
              _ ≤ Real.sqrt (p ^ 2 + β ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg β])
          nlinarith
        calc
          Real.exp (-w.re * s) * |s| * |Real.cos (γ * p)|
              ≤ Real.exp (-(w₀.re / 2) * s) * s * 1 := by
                rw [abs_of_nonneg hs_nonneg]
                exact mul_le_mul (mul_le_mul_of_nonneg_right h1 hs_nonneg)
                  (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
          _ = s * Real.exp (-(w₀.re / 2) * s) := by ring
          _ ≤ (4 / w₀.re) * Real.exp (-(w₀.re / 4) * s) := h3
          _ ≤ (4 / w₀.re) * Real.exp (-(w₀.re / 4) * p) :=
            mul_le_mul_of_nonneg_left h4 (by positivity))
      hb_int
      (Eventually.of_forall fun p w _ ↦ by
        dsimp only [F, F']
        have h1 : HasDerivAt (fun u : ℂ ↦ -u * (Real.sqrt (p ^ 2 + β ^ 2) : ℂ))
            (-(Real.sqrt (p ^ 2 + β ^ 2) : ℂ)) w :=
          ((hasDerivAt_id w).neg.mul_const _).congr_deriv (by ring)
        exact (h1.cexp.mul_const _).congr_deriv (by ring))).2
    exact hd.differentiableAt.differentiableWithinAt
  have hL_an : AnalyticOnNhd ℂ L Ω := hL_diff.analyticOnNhd hΩ_open
  have hR_diff : DifferentiableOn ℂ R Ω := by
    intro w (hw : 0 < w.re)
    have hsp : w ^ 2 + (γ : ℂ) ^ 2 ∈ slitPlane := sq_add_ofReal_sq_mem_slitPlane hw γ
    have hhalf : DifferentiableAt ℂ (fun u : ℂ ↦ (u ^ 2 + (γ : ℂ) ^ 2) ^ (1 / 2 : ℂ)) w :=
      ((differentiableAt_pow 2).add_const ((γ : ℂ) ^ 2)).cpow_const hsp
    have hhalf_ne : (w ^ 2 + (γ : ℂ) ^ 2) ^ (1 / 2 : ℂ) ≠ 0 :=
      cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num) |>.mpr (slitPlane_ne_zero hsp)
    have hre_pos : 0 < ((β : ℂ) * (w ^ 2 + (γ : ℂ) ^ 2) ^ (1 / 2 : ℂ)).re := by
      have h1 := re_cpow_half_pos_of_mem_slitPlane hsp
      simpa [ofReal_mul] using mul_pos hβ h1
    have hK : DifferentiableAt ℂ
        (fun u : ℂ ↦ besselK 1 ((β : ℂ) * (u ^ 2 + (γ : ℂ) ^ 2) ^ (1 / 2 : ℂ))) w :=
      (differentiableAt_besselK 1 hre_pos).comp w (hhalf.const_mul (β : ℂ))
    exact (((differentiableAt_id.mul_const (β : ℂ)).div
      hhalf hhalf_ne).mul hK).differentiableWithinAt
  have hR_an : AnalyticOnNhd ℂ R Ω := hR_diff.analyticOnNhd hΩ_open
  have hev1 : L =ᶠ[𝓝 (1 : ℂ)] R := by
    have hpos : ∀ a : ℝ, 0 < a → L (a : ℂ) = R (a : ℂ) := by
      intro a ha
      dsimp only [L, R]
      have hreal := Real.integral_exp_neg_mul_sqrt_sq_add_sq_mul_cos ha hβ γ
      have hL_eq :
          (∫ p in Ioi (0 : ℝ),
              exp (-(a : ℂ) * (Real.sqrt (p ^ 2 + β ^ 2) : ℂ)) * (Real.cos (γ * p) : ℂ)) =
            ((∫ p in Ioi (0 : ℝ),
              Real.exp (-a * Real.sqrt (p ^ 2 + β ^ 2)) * Real.cos (γ * p) : ℝ) : ℂ) := by
        have hc : (fun p : ℝ ↦
              exp (-(a : ℂ) * (Real.sqrt (p ^ 2 + β ^ 2) : ℂ)) * (Real.cos (γ * p) : ℂ)) =
            fun p : ℝ ↦
              ((Real.exp (-a * Real.sqrt (p ^ 2 + β ^ 2)) * Real.cos (γ * p) : ℝ) : ℂ) := by
          ext p
          rw [ofReal_mul, ofReal_exp]
          congr 1; congr 1; push_cast; ring
        rw [hc]
        exact integral_ofReal
      have hsq_eq :
          ((a : ℂ) ^ 2 + (γ : ℂ) ^ 2) ^ (1 / 2 : ℂ) =
            (Real.sqrt (a ^ 2 + γ ^ 2) : ℂ) := by
        have hnonneg : 0 ≤ a ^ 2 + γ ^ 2 := by positivity
        rw [show (a : ℂ) ^ 2 + (γ : ℂ) ^ 2 = ((a ^ 2 + γ ^ 2 : ℝ) : ℂ) by push_cast; ring,
          show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
          ← ofReal_cpow hnonneg, ← Real.sqrt_eq_rpow]
      have harg : (β : ℂ) * (Real.sqrt (a ^ 2 + γ ^ 2) : ℂ) =
          ((β * Real.sqrt (a ^ 2 + γ ^ 2) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hL_eq, hreal, hsq_eq, harg, besselK_ofReal]
      push_cast; rfl
    have hre_seq : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
    have htend :
        Tendsto (fun n : ℕ ↦ ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (1 : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_ofReal.tendsto 1).comp hre_seq) (Eventually.of_forall fun n heq ↦ by
          have hre := congrArg Complex.re heq; simp only [ofReal_re, one_re] at hre
          linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
    have heqOn := hL_an.eqOn_of_preconnected_of_frequently_eq hR_an hΩ_pre
      (by simp [Ω] : (1 : ℂ) ∈ Ω)
      (htend.frequently (Frequently.of_forall fun n ↦ hpos _ (by positivity)))
    exact heqOn.eventuallyEq_of_mem (hΩ_open.mem_nhds (by simp [Ω] : (1 : ℂ) ∈ Ω))
  exact hL_an.eqOn_of_preconnected_of_eventuallyEq hR_an hΩ_pre
    (by simp [Ω] : (1 : ℂ) ∈ Ω) hev1 hα

/-! ### Negative-Real-Axis Hankel Reflection and Limiting Absorption -/

private lemma log_neg_ofReal_div_two {y : ℝ} (hy : 0 < y) :
    log (-(y : ℂ) / 2) = log ((y : ℂ) / 2) + (Real.pi : ℂ) * I := by
  have hy2 : 0 < y / 2 := half_pos hy
  have h1 : -(y : ℂ) / 2 = ((-(y / 2) : ℝ) : ℂ) := by push_cast; ring
  have h2 : (y : ℂ) / 2 = ((y / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h1, h2]
  apply Complex.ext
  · rw [log_re, add_re, log_re, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
    have h0 : ((Real.pi : ℂ) * I).re = 0 := by simp
    rw [h0, add_zero]
  · rw [log_im, add_im, log_im, arg_ofReal_of_neg (neg_lt_zero.mpr hy2),
      arg_ofReal_of_nonneg hy2.le]
    have hpi : ((Real.pi : ℂ) * I).im = Real.pi := by simp
    rw [hpi, zero_add]

private lemma besselY_one_neg_ofReal {y : ℝ} (hy : 0 < y) :
    besselY 1 (-y : ℂ) = -besselY 1 (y : ℂ) - 2 * I * besselJ 1 (y : ℂ) := by
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  have hny0 : (-y : ℂ) ≠ 0 := neg_ne_zero.mpr hy0
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hJ1 : HasSum
      (fun j : ℕ ↦ (-1 : ℂ) ^ j * ((y : ℂ) / 2) ^ (2 * j + 1) /
        ((j.factorial : ℂ) * (j + 1).factorial))
      (besselJ 1 (y : ℂ)) := by
    simpa using hasSum_besselJ_natCast 1 (y : ℂ)
  have hpos_ny : HasSum
      (fun j : ℕ ↦ (-1 : ℂ) ^ j * ((-y : ℂ) / 2) ^ (2 * j + 1) /
        ((j.factorial : ℂ) * (j + 1).factorial) *
        (log ((-y : ℂ) / 2) + (Real.eulerMascheroniConstant : ℂ) - harmonic (j + 1)))
      (deriv (fun κ : ℂ ↦ besselJ κ (-y : ℂ)) 1) := by
    simpa using hasSum_deriv_order_besselJ_natCast hny0 1
  have hpos_y : HasSum
      (fun j : ℕ ↦ (-1 : ℂ) ^ j * ((y : ℂ) / 2) ^ (2 * j + 1) /
        ((j.factorial : ℂ) * (j + 1).factorial) *
        (log ((y : ℂ) / 2) + (Real.eulerMascheroniConstant : ℂ) - harmonic (j + 1)))
      (deriv (fun κ : ℂ ↦ besselJ κ (y : ℂ)) 1) := by
    simpa using hasSum_deriv_order_besselJ_natCast hy0 1
  have hneg_ny := hasSum_deriv_order_besselJ_neg_natCast hny0 1
  have hneg_y := hasSum_deriv_order_besselJ_neg_natCast hy0 1
  have hpow_neg : ∀ j : ℕ,
      ((-y : ℂ) / 2) ^ (2 * j + 1) = -(((y : ℂ) / 2) ^ (2 * j + 1)) := by
    intro j
    rw [show (-y : ℂ) / 2 = -((y : ℂ) / 2) by ring, Odd.neg_pow ⟨j, rfl⟩]
  have hd1_eq : deriv (fun κ : ℂ ↦ besselJ κ (-y : ℂ)) 1 =
      -deriv (fun κ : ℂ ↦ besselJ κ (y : ℂ)) 1 - (Real.pi : ℂ) * I * besselJ 1 (y : ℂ) := by
    have hsum_rhs := (hpos_y.neg).sub (hJ1.mul_left ((Real.pi : ℂ) * I))
    refine hpos_ny.unique (hsum_rhs.congr_fun fun j ↦ ?_)
    rw [hpow_neg j, log_neg_ofReal_div_two hy]
    ring
  have hd_neg1_eq : (-1 : ℂ) * deriv (fun κ : ℂ ↦ besselJ κ (-y : ℂ)) (-1) =
      deriv (fun κ : ℂ ↦ besselJ κ (y : ℂ)) (-1) - (Real.pi : ℂ) * I * besselJ 1 (y : ℂ) := by
    have hsum_rhs := (hneg_y.neg).sub (hJ1.mul_left ((Real.pi : ℂ) * I))
    have heq := hneg_ny.unique (hsum_rhs.congr_fun fun m ↦ ?_)
    · simp only [Finset.sum_range_one, Nat.sub_self, Nat.factorial_zero,
        Nat.cast_one, div_self one_ne_zero, one_mul, Nat.cast_zero, mul_zero, zero_sub,
        pow_one, zpow_neg_one] at heq
      have hny_inv : ((-y : ℂ) / 2)⁻¹ = -(((y : ℂ) / 2)⁻¹) := by
        rw [show (-y : ℂ) / 2 = -((y : ℂ) / 2) by ring, inv_neg]
      rw [hny_inv] at heq
      linear_combination heq
    · rw [hpow_neg m, log_neg_ofReal_div_two hy]
      ring
  have hY_ny : besselY 1 (-y : ℂ) = (1 / (Real.pi : ℂ)) *
      (deriv (fun κ : ℂ ↦ besselJ κ (-y : ℂ)) 1 +
        (-1 : ℂ) * deriv (fun κ : ℂ ↦ besselJ κ (-y : ℂ)) (-1)) := by
    simpa using besselY_intCast 1 hny0
  have hY_y : besselY 1 (y : ℂ) = (1 / (Real.pi : ℂ)) *
      (deriv (fun κ : ℂ ↦ besselJ κ (y : ℂ)) 1 +
        (-1 : ℂ) * deriv (fun κ : ℂ ↦ besselJ κ (y : ℂ)) (-1)) := by
    simpa using besselY_intCast 1 hy0
  rw [hY_ny, hY_y, hd1_eq, hd_neg1_eq]
  field_simp [hpi]
  ring

/-- **Negative-real-axis Hankel reflection at order `1`**: for `0 < y`,
`Complex.hankelH1 1 (-y : ℂ) = Complex.hankelH2 1 (y : ℂ)`. -/
theorem hankelH1_one_neg_ofReal {y : ℝ} (hy : 0 < y) :
    hankelH1 1 (-y : ℂ) = hankelH2 1 (y : ℂ) := by
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  have hny0 : (-y : ℂ) ≠ 0 := by simp [hy.ne']
  rw [hankelH1_eq _ hny0, hankelH2_eq _ hy0]
  have hJ : besselJ 1 (-y : ℂ) = -besselJ 1 (y : ℂ) := by
    simpa using besselJ_int_neg 1 (y : ℂ)
  rw [hJ, besselY_one_neg_ofReal hy]
  linear_combination -2 * besselJ 1 (y : ℂ) * I_sq

private lemma besselKSlit_one_I_mul {y : ℝ} (hy : 0 < y) :
    besselKSlit 1 (I * (y : ℂ)) = -(Real.pi / 2 : ℂ) * hankelH1 1 (-y : ℂ) := by
  have h1 := besselKSlit_eq_hankelH2_of_im_pos 1 (by simp [hy] : 0 < (I * (y : ℂ)).im)
  have hexp : exp (-I * (Real.pi : ℂ) * ((1 : ℝ) : ℂ) / 2) = -I := by
    rw [ofReal_one, show -I * (Real.pi : ℂ) * 1 / 2 = -((Real.pi : ℂ) / 2 * I) by ring,
      exp_neg, exp_pi_div_two_mul_I, inv_I]
  have harg : -I * (I * (y : ℂ)) = (y : ℂ) := by
    calc
      -I * (I * (y : ℂ)) = -(I * I) * (y : ℂ) := by ring
      _ = (y : ℂ) := by rw [I_mul_I]; ring
  rw [h1, hexp, harg, ofReal_one, ← hankelH1_one_neg_ofReal hy]
  calc
    -(I * (Real.pi : ℂ) / 2) * -I * hankelH1 1 (-y : ℂ)
        = (I * I) * ((Real.pi : ℂ) / 2) * hankelH1 1 (-y : ℂ) := by ring
    _ = -((Real.pi : ℂ) / 2) * hankelH1 1 (-y : ℂ) := by rw [I_mul_I]; ring

/-- **Upper imaginary-axis limiting absorption for `K₁`**: for `0 < y`,
`Complex.besselK 1 (ε + i y) → -(π / 2) * H₁^{(1)}(-y)` as `ε → 0⁺`. -/
theorem tendsto_besselK_add_I_mul_nhdsGT_zero {y : ℝ} (hy : 0 < y) :
    Tendsto (fun ε : ℝ ↦ besselK 1 ((ε : ℂ) + I * (y : ℂ))) (𝓝[>] 0)
      (𝓝 (-(Real.pi / 2 : ℂ) * hankelH1 1 (-y : ℂ))) := by
  have hmem : I * (y : ℂ) ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr (by simp [hy.ne']))
  have hcont : ContinuousAt (besselKSlit 1) (I * (y : ℂ)) :=
    (analyticOnNhd_besselKSlit 1 _ hmem).continuousAt
  have hpath : Tendsto (fun ε : ℝ ↦ (ε : ℂ) + I * (y : ℂ)) (𝓝[>] 0) (𝓝 (I * (y : ℂ))) := by
    have hc : Continuous fun ε : ℝ ↦ (ε : ℂ) + I * (y : ℂ) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [← besselKSlit_one_I_mul hy]
  refine (hcont.tendsto.comp hpath).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact besselKSlit_of_re_pos 1 (by simp [hε])

/-- **Limiting absorption in the spacelike regime (`t² < x²`)**: for `0 < m` and `t² < x²`,
`∫ p in Ioi 0, exp (-(ε + i t) √(p² + m²)) * cos (x * p)` converges as `ε → 0⁺` to
`(i m t / √(x² - t²)) * K₁(m √(x² - t²))`. -/
theorem tendsto_integral_cexp_neg_mul_sqrt_sq_add_sq_mul_cos_outer {m t x : ℝ}
    (hm : 0 < m) (hxt : t ^ 2 < x ^ 2) :
    Tendsto
      (fun ε : ℝ ↦
        ∫ p in Ioi (0 : ℝ),
          exp (-(((ε : ℂ) + I * (t : ℂ)) * (Real.sqrt (p ^ 2 + m ^ 2) : ℂ))) *
            (Real.cos (x * p) : ℂ))
      (𝓝[>] 0)
      (𝓝 ((I * (m : ℂ) * (t : ℂ) / (Real.sqrt (x ^ 2 - t ^ 2) : ℂ)) *
        (Real.besselK 1 (m * Real.sqrt (x ^ 2 - t ^ 2)) : ℂ))) := by
  have hdiff_pos : 0 < x ^ 2 - t ^ 2 := sub_pos.mpr hxt
  let w : ℝ → ℂ := fun ε ↦ ((ε : ℂ) + I * (t : ℂ)) ^ 2 + (x : ℂ) ^ 2
  have hw_lim : Tendsto w (𝓝[>] 0) (𝓝 ((x ^ 2 - t ^ 2 : ℝ) : ℂ)) := by
    have hc : Continuous w := by fun_prop
    have h0 : w 0 = ((x ^ 2 - t ^ 2 : ℝ) : ℂ) := by
      dsimp only [w]
      rw [ofReal_zero, zero_add, mul_pow, I_sq]
      push_cast; ring
    rw [← h0]
    exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hcpow_cont : ContinuousAt (fun z : ℂ ↦ z ^ (1 / 2 : ℂ)) ((x ^ 2 - t ^ 2 : ℝ) : ℂ) :=
    continuousAt_cpow_const (Or.inl (by rw [ofReal_re]; exact hdiff_pos))
  have hsqrt_val : (((x ^ 2 - t ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) = (Real.sqrt (x ^ 2 - t ^ 2) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow hdiff_pos.le, ← Real.sqrt_eq_rpow]
  have hrt_lim : Tendsto (fun ε : ℝ ↦ (w ε) ^ (1 / 2 : ℂ)) (𝓝[>] 0)
      (𝓝 (Real.sqrt (x ^ 2 - t ^ 2) : ℂ)) := by
    rw [← hsqrt_val]
    exact hcpow_cont.tendsto.comp hw_lim
  have harg_re : 0 < ((m : ℂ) * (Real.sqrt (x ^ 2 - t ^ 2) : ℂ)).re := by
    simpa [ofReal_mul] using mul_pos hm (Real.sqrt_pos.mpr hdiff_pos)
  have hK_cont : ContinuousAt (besselK 1) ((m : ℂ) * (Real.sqrt (x ^ 2 - t ^ 2) : ℂ)) :=
    (analyticOnNhd_besselK 1 _ harg_re).continuousAt
  have hK_lim : Tendsto (fun ε : ℝ ↦ besselK 1 ((m : ℂ) * (w ε) ^ (1 / 2 : ℂ))) (𝓝[>] 0)
      (𝓝 (Real.besselK 1 (m * Real.sqrt (x ^ 2 - t ^ 2)) : ℂ)) := by
    have harg : (m : ℂ) * (Real.sqrt (x ^ 2 - t ^ 2) : ℂ) =
        ((m * Real.sqrt (x ^ 2 - t ^ 2) : ℝ) : ℂ) := by
      push_cast; rfl
    have h0 := hK_cont.tendsto.comp (tendsto_const_nhds.mul hrt_lim)
    rwa [harg, besselK_ofReal] at h0
  have hα_lim : Tendsto (fun ε : ℝ ↦ (ε : ℂ) + I * (t : ℂ)) (𝓝[>] 0) (𝓝 (I * (t : ℂ))) := by
    have hc : Continuous (fun ε : ℝ ↦ (ε : ℂ) + I * (t : ℂ)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hpre_lim :
      Tendsto (fun ε : ℝ ↦ ((ε : ℂ) + I * (t : ℂ)) * (m : ℂ) / (w ε) ^ (1 / 2 : ℂ)) (𝓝[>] 0)
        (𝓝 (I * (m : ℂ) * (t : ℂ) / (Real.sqrt (x ^ 2 - t ^ 2) : ℂ))) := by
    have hne : (Real.sqrt (x ^ 2 - t ^ 2) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hdiff_pos).ne'
    have h0 := (hα_lim.mul (tendsto_const_nhds (x := (m : ℂ)))).div hrt_lim hne
    have hlim_eq : I * (t : ℂ) * (m : ℂ) / (Real.sqrt (x ^ 2 - t ^ 2) : ℂ) =
        I * (m : ℂ) * (t : ℂ) / (Real.sqrt (x ^ 2 - t ^ 2) : ℂ) := by ring
    rwa [hlim_eq] at h0
  refine (hpre_lim.mul hK_lim).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hre_eps : 0 < ((ε : ℂ) + I * (t : ℂ)).re := by simp [hε]
  simp_rw [← neg_mul]
  exact (integral_cexp_neg_mul_sqrt_sq_add_sq_mul_cos hre_eps hm x).symm

/-- **Limiting absorption in the timelike regime (`x² < t²`)**: for `0 < m`, `0 < t`, and
`x² < t²`,
`∫ p in Ioi 0, exp (-(ε + i t) √(p² + m²)) * cos (x * p)` converges as `ε → 0⁺` to
`-(π m t / (2 √(t² - x²))) * H₁^{(1)}(-m √(t² - x²))`. -/
theorem tendsto_integral_cexp_neg_mul_sqrt_sq_add_sq_mul_cos_inner {m t x : ℝ}
    (hm : 0 < m) (ht : 0 < t) (hxt : x ^ 2 < t ^ 2) :
    Tendsto
      (fun ε : ℝ ↦
        ∫ p in Ioi (0 : ℝ),
          exp (-(((ε : ℂ) + I * (t : ℂ)) * (Real.sqrt (p ^ 2 + m ^ 2) : ℂ))) *
            (Real.cos (x * p) : ℂ))
      (𝓝[>] 0)
      (𝓝 (-((Real.pi : ℂ) * (m : ℂ) * (t : ℂ) / (2 * (Real.sqrt (t ^ 2 - x ^ 2) : ℂ))) *
        hankelH1 1 (-(m * Real.sqrt (t ^ 2 - x ^ 2) : ℝ) : ℂ))) := by
  have hdiff_pos : 0 < t ^ 2 - x ^ 2 := sub_pos.mpr hxt
  let w : ℝ → ℂ := fun ε ↦ ((ε : ℂ) + I * (t : ℂ)) ^ 2 + (x : ℂ) ^ 2
  have hw_lim : Tendsto w (𝓝[>] 0) (𝓝 ((-(t ^ 2 - x ^ 2) : ℝ) : ℂ)) := by
    have hc : Continuous w := by fun_prop
    have h0 : w 0 = ((-(t ^ 2 - x ^ 2) : ℝ) : ℂ) := by
      dsimp only [w]
      rw [ofReal_zero, zero_add, mul_pow, I_sq]
      push_cast; ring
    rw [← h0]
    exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hnorm_val : ‖((-(t ^ 2 - x ^ 2) : ℝ) : ℂ)‖ = t ^ 2 - x ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hdiff_pos]
  have hnorm : Tendsto (fun ε : ℝ ↦ ‖w ε‖) (𝓝[>] 0) (𝓝 (t ^ 2 - x ^ 2)) := by
    rw [← hnorm_val]
    exact hw_lim.norm
  have hre_val : (((-(t ^ 2 - x ^ 2) : ℝ) : ℂ)).re = -(t ^ 2 - x ^ 2) := by rw [ofReal_re]
  have hre : Tendsto (fun ε : ℝ ↦ (w ε).re) (𝓝[>] 0) (𝓝 (-(t ^ 2 - x ^ 2))) := by
    rw [← hre_val]
    exact continuous_re.continuousAt.tendsto.comp hw_lim
  have hrt_lim : Tendsto (fun ε : ℝ ↦ (w ε) ^ (1 / 2 : ℂ)) (𝓝[>] 0)
      (𝓝 (I * (Real.sqrt (t ^ 2 - x ^ 2) : ℂ))) := by
    have hre_lim : Tendsto (fun ε : ℝ ↦ ((w ε) ^ (1 / 2 : ℂ)).re) (𝓝[>] 0) (𝓝 0) := by
      have h1 : (fun ε : ℝ ↦ ((w ε) ^ (1 / 2 : ℂ)).re) =
          fun ε ↦ Real.sqrt ((‖w ε‖ + (w ε).re) / 2) := by
        ext ε; rw [one_div, cpow_inv_two_re]
      rw [h1]
      have hadd_val : ((t ^ 2 - x ^ 2) + -(t ^ 2 - x ^ 2)) / 2 = 0 := by ring
      have hadd : Tendsto (fun ε : ℝ ↦ (‖w ε‖ + (w ε).re) / 2) (𝓝[>] 0) (𝓝 0) := by
        have h0 := (hnorm.add hre).div_const 2
        rwa [hadd_val] at h0
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hadd
      rwa [Real.sqrt_zero] at hsqrt
    have him_lim : Tendsto (fun ε : ℝ ↦ ((w ε) ^ (1 / 2 : ℂ)).im) (𝓝[>] 0)
        (𝓝 (Real.sqrt (t ^ 2 - x ^ 2))) := by
      have hsqrt_lim :
          Tendsto (fun ε : ℝ ↦ Real.sqrt ((‖w ε‖ - (w ε).re) / 2)) (𝓝[>] 0)
            (𝓝 (Real.sqrt (t ^ 2 - x ^ 2))) := by
        have hsub_val : ((t ^ 2 - x ^ 2) - -(t ^ 2 - x ^ 2)) / 2 = t ^ 2 - x ^ 2 := by ring
        have hsub : Tendsto (fun ε : ℝ ↦ (‖w ε‖ - (w ε).re) / 2) (𝓝[>] 0)
            (𝓝 (t ^ 2 - x ^ 2)) := by
          rw [← hsub_val]
          exact (hnorm.sub hre).div_const 2
        exact hsub.sqrt
      refine hsqrt_lim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hw_im : 0 ≤ (w ε).im := by
        dsimp only [w]
        rw [add_im, sq, mul_im, ← ofReal_pow, ofReal_im, add_zero]
        simp only [add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_zero,
          add_zero, add_im, mul_im, one_mul, zero_add]
        nlinarith
      rw [one_div, cpow_inv_two_im_eq_sqrt hw_im]
    have hcomp : Tendsto
        (fun ε : ℝ ↦ (((w ε) ^ (1 / 2 : ℂ)).re : ℂ) +
          (((w ε) ^ (1 / 2 : ℂ)).im : ℂ) * I)
        (𝓝[>] 0) (𝓝 ((0 : ℂ) + (Real.sqrt (t ^ 2 - x ^ 2) : ℂ) * I)) :=
      (continuous_ofReal.continuousAt.tendsto.comp hre_lim).add
        ((continuous_ofReal.continuousAt.tendsto.comp him_lim).mul (tendsto_const_nhds (x := I)))
    have hid : (fun ε : ℝ ↦ (((w ε) ^ (1 / 2 : ℂ)).re : ℂ) +
        (((w ε) ^ (1 / 2 : ℂ)).im : ℂ) * I) = fun ε ↦ (w ε) ^ (1 / 2 : ℂ) := by
      ext ε; exact Complex.re_add_im _
    rw [hid, zero_add, mul_comm] at hcomp
    exact hcomp
  let y : ℝ := m * Real.sqrt (t ^ 2 - x ^ 2)
  have hy : 0 < y := mul_pos hm (Real.sqrt_pos.mpr hdiff_pos)
  have hmem : I * (y : ℂ) ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr (by simp [hy.ne']))
  have hK_cont : ContinuousAt (besselKSlit 1) (I * (y : ℂ)) :=
    (analyticOnNhd_besselKSlit 1 _ hmem).continuousAt
  have hK_lim : Tendsto (fun ε : ℝ ↦ besselK 1 ((m : ℂ) * (w ε) ^ (1 / 2 : ℂ))) (𝓝[>] 0)
      (𝓝 (-(Real.pi / 2 : ℂ) * hankelH1 1 (-y : ℂ))) := by
    have harg_lim : Tendsto (fun ε : ℝ ↦ (m : ℂ) * (w ε) ^ (1 / 2 : ℂ)) (𝓝[>] 0)
        (𝓝 (I * (y : ℂ))) := by
      have h0 := (tendsto_const_nhds (x := (m : ℂ))).mul hrt_lim
      simpa [y, ofReal_mul, mul_left_comm, mul_comm] using h0
    rw [← besselKSlit_one_I_mul hy]
    refine (hK_cont.tendsto.comp harg_lim).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hre_pos : 0 < ((m : ℂ) * (w ε) ^ (1 / 2 : ℂ)).re := by
      have hsp := sq_add_ofReal_sq_mem_slitPlane (by simp [hε] : 0 < ((ε : ℂ) + I * (t : ℂ)).re) x
      simpa [w, ofReal_mul] using mul_pos hm (re_cpow_half_pos_of_mem_slitPlane hsp)
    exact besselKSlit_of_re_pos 1 hre_pos
  have hα_lim : Tendsto (fun ε : ℝ ↦ (ε : ℂ) + I * (t : ℂ)) (𝓝[>] 0) (𝓝 (I * (t : ℂ))) := by
    have hc : Continuous (fun ε : ℝ ↦ (ε : ℂ) + I * (t : ℂ)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hpre_lim :
      Tendsto (fun ε : ℝ ↦ ((ε : ℂ) + I * (t : ℂ)) * (m : ℂ) / (w ε) ^ (1 / 2 : ℂ)) (𝓝[>] 0)
        (𝓝 ((m : ℂ) * (t : ℂ) / (Real.sqrt (t ^ 2 - x ^ 2) : ℂ))) := by
    have hne : I * (Real.sqrt (t ^ 2 - x ^ 2) : ℂ) ≠ 0 :=
      mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hdiff_pos).ne')
    have h0 := (hα_lim.mul (tendsto_const_nhds (x := (m : ℂ)))).div hrt_lim hne
    have hlim_eq : I * (t : ℂ) * (m : ℂ) / (I * (Real.sqrt (t ^ 2 - x ^ 2) : ℂ)) =
        (m : ℂ) * (t : ℂ) / (Real.sqrt (t ^ 2 - x ^ 2) : ℂ) := by
      field_simp [I_ne_zero]
    rwa [hlim_eq] at h0
  have hprod := hpre_lim.mul hK_lim
  have htarget_eq :
      (m : ℂ) * (t : ℂ) / (Real.sqrt (t ^ 2 - x ^ 2) : ℂ) *
          (-(Real.pi / 2 : ℂ) * hankelH1 1 (-y : ℂ)) =
        -((Real.pi : ℂ) * (m : ℂ) * (t : ℂ) / (2 * (Real.sqrt (t ^ 2 - x ^ 2) : ℂ))) *
          hankelH1 1 (-(m * Real.sqrt (t ^ 2 - x ^ 2) : ℝ) : ℂ) := by
    dsimp only [y]
    ring
  rw [htarget_eq] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hre_eps : 0 < ((ε : ℂ) + I * (t : ℂ)).re := by simp [hε]
  simp_rw [← neg_mul]
  exact (integral_cexp_neg_mul_sqrt_sq_add_sq_mul_cos hre_eps hm x).symm

end Complex

namespace Real

/-! ### Non-Vacuity Witnesses (`α = 1`, `β = 1`, `γ = 0`) -/

/-- Exact evaluation witness at `α = 1`, `β = 1`, `γ = 0`:
`∫ p in Ioi 0, exp (-√(p² + 1)) / √(p² + 1) = K₀(1)`. -/
theorem integral_exp_neg_sqrt_sq_add_one_div_sqrt :
    ∫ p in Ioi (0 : ℝ), Real.exp (-Real.sqrt (p ^ 2 + 1)) / Real.sqrt (p ^ 2 + 1) =
      Real.besselK 0 1 := by
  simpa using integral_exp_neg_mul_sqrt_sq_add_sq_div_sqrt_mul_cos zero_lt_one zero_lt_one 0

/-- Strict positivity non-vacuity witness for the order-`0` Fourier cosine integral:
`0 < ∫ p in Ioi 0, exp (-√(p² + 1)) / √(p² + 1)`. -/
theorem integral_exp_neg_sqrt_sq_add_one_div_sqrt_pos :
    0 < ∫ p in Ioi (0 : ℝ), Real.exp (-Real.sqrt (p ^ 2 + 1)) / Real.sqrt (p ^ 2 + 1) := by
  rw [integral_exp_neg_sqrt_sq_add_one_div_sqrt]
  exact besselK_pos 0 zero_lt_one

/-- Exact evaluation witness at `α = 1`, `β = 1`, `γ = 0`:
`∫ p in Ioi 0, exp (-√(p² + 1)) = K₁(1)`. -/
theorem integral_exp_neg_sqrt_sq_add_one :
    ∫ p in Ioi (0 : ℝ), Real.exp (-Real.sqrt (p ^ 2 + 1)) = Real.besselK 1 1 := by
  simpa using integral_exp_neg_mul_sqrt_sq_add_sq_mul_cos zero_lt_one zero_lt_one 0

/-- Strict positivity non-vacuity witness for the order-`1` Fourier cosine integral:
`0 < ∫ p in Ioi 0, exp (-√(p² + 1))`. -/
theorem integral_exp_neg_sqrt_sq_add_one_pos :
    0 < ∫ p in Ioi (0 : ℝ), Real.exp (-Real.sqrt (p ^ 2 + 1)) := by
  rw [integral_exp_neg_sqrt_sq_add_one]
  exact besselK_pos 1 zero_lt_one

end Real

end
