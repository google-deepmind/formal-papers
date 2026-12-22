module

public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic
public import TauCeti.Probability.Distributions.Gaussian.Mehler

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.Hermite.Parseval
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Mehler Kernels, Komatsu Error Bounds, and Fresnel Integrals

This module develops Mehler's Ornstein–Uhlenbeck semigroup and Hermite bilinear kernel alongside
Komatsu's sharp two-sided complementary error bounds, the entire complex error function, and the
Euler–Fresnel cosine and sine integrals on top of `TauCeti`'s Gaussian, Hermite, and real
error-function theories.

## Main declarations

- `TauCeti.Probability.integrable_mehler_section_of_integrable`,
  `TauCeti.Probability.mehler_mehler`, `TauCeti.Probability.mehler_mehler_of_bounded`,
  `TauCeti.Probability.mehler_exp_sub_half_sq`, `TauCeti.Probability.mehler_aeval_hermite`:
  Chapman–Kolmogorov semigroup law, exponential generating profile, and Hermite eigenfunctions.
- `Real.mehlerKernel`, `Real.hasSum_hermite_bilinear`, `Real.hasSum_hermiteFunction_bilinear`,
  `Real.integrable_mehlerKernel_diag`, `Real.integral_mehlerKernel_diag`: Mehler's Hermite
  bilinear kernel, bilinear generating series, and spectral trace `(1 - w)⁻¹`.
- `TauCeti.Real.lt_erfc_komatsu`, `TauCeti.Real.le_erfc_komatsu`, `TauCeti.Real.erfc_le_komatsu`:
  Komatsu's strict lower bound and sharp upper bound for `TauCeti.Real.erfc` on `[0, ∞)`.
- `Complex.erf`, `Complex.hasDerivAt_erf`, `Complex.analyticOnNhd_erf`, `Complex.erf_ofReal`:
  entire Maclaurin continuation of the error function to `ℂ` and agreement with `TauCeti.Real.erf`.
- `Real.fresnelC`, `Real.fresnelS`, `Real.contDiff_fresnelC`, `Real.contDiff_fresnelS`,
  `Real.fresnelC_add_im_fresnelS_eq_erf`, `Real.tendsto_fresnelC_atTop`,
  `Real.tendsto_fresnelS_atTop`, `Real.tendsto_fresnelC_atBot`, `Real.tendsto_fresnelS_atBot`:
  Fresnel integrals, complex error-function bridge, and Euler–Fresnel limits `±1 / 2` at `±∞`.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial ProbabilityTheory Set
open scoped ContDiff Nat NNReal Topology

namespace TauCeti.Probability

/-- If `f` is integrable under the standard Gaussian measure `gaussianReal 0 1`, then for every
`t ≥ 0` and `x : ℝ` its Mehler section `y ↦ f (exp (-t) * x + √(1 - exp (-2 * t)) * y)` is also
integrable under `gaussianReal 0 1`. -/
theorem integrable_mehler_section_of_integrable {t : ℝ} (ht : 0 ≤ t) (x : ℝ) {f : ℝ → ℝ}
    (hf : Integrable f (gaussianReal 0 1)) :
    Integrable (fun y ↦ f (Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-2 * t)) * y))
      (gaussianReal 0 1) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos; · simp
  set a : ℝ := Real.exp (-t); set σ : ℝ := Real.sqrt (1 - Real.exp (-2 * t))
  have h1 : 0 < 1 - Real.exp (-2 * t) := by
    linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * t < 0)]
  have hσ : 0 < σ := Real.sqrt_pos.mpr h1
  have ha2 : a ^ 2 = Real.exp (-2 * t) := by dsimp only [a]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hab : a ^ 2 + σ ^ 2 = 1 := by linarith [Real.sq_sqrt h1.le]
  set v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (pow_ne_zero 2 hσ.ne')
  have hf0 : Integrable (fun z ↦ gaussianPDFReal 0 1 z • f z) volume :=
    (integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero).mp hf
  let ratio : ℝ → ℝ := fun z ↦ gaussianPDFReal (a * x) v z / gaussianPDFReal 0 1 z
  have hpdf0_pos : ∀ z, 0 < gaussianPDFReal 0 1 z := fun z ↦ gaussianPDFReal_pos 0 1 z one_ne_zero
  have hratio_cont : Continuous ratio := by
    refine Continuous.div ?_ ?_ (fun z ↦ (hpdf0_pos z).ne')
    · exact Differentiable.continuous fun z ↦
        (hasDerivAt_gaussianPDFReal (a * x) v z).differentiableAt
    · exact Differentiable.continuous fun z ↦ (hasDerivAt_gaussianPDFReal 0 1 z).differentiableAt
  have hratio_le : ∀ z, ‖ratio z‖ ≤ σ⁻¹ * Real.exp (x ^ 2 / 2) := by
    intro z
    rw [Real.norm_of_nonneg (div_nonneg (gaussianPDFReal_nonneg (a * x) v z) (hpdf0_pos z).le),
      gaussianPDFReal_def, gaussianPDFReal_zero_one]
    have hsqrt : Real.sqrt (2 * Real.pi * (v : ℝ)) = Real.sqrt (2 * Real.pi) * σ := by
      rw [show (v : ℝ) = σ ^ 2 from rfl, Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
    have hexp_le : -(z - a * x) ^ 2 / (2 * (v : ℝ)) + z ^ 2 / 2 ≤ x ^ 2 / 2 := by
      rw [show (v : ℝ) = σ ^ 2 from rfl]
      have hident : x ^ 2 / 2 - -(z - a * x) ^ 2 / (2 * σ ^ 2) - z ^ 2 / 2 =
          ((a * z - x) ^ 2 + (1 - (a ^ 2 + σ ^ 2)) * (z ^ 2 - x ^ 2)) / (2 * σ ^ 2) := by
        field_simp [hσ.ne']; ring
      have hnn : 0 ≤ ((a * z - x) ^ 2 + (1 - (a ^ 2 + σ ^ 2)) * (z ^ 2 - x ^ 2)) / (2 * σ ^ 2) := by
        rw [hab, sub_self, zero_mul, add_zero]; positivity
      linarith
    have hrew : (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
        Real.exp (-(z - a * x) ^ 2 / (2 * (v : ℝ))) /
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2))) =
        σ⁻¹ * Real.exp (-(z - a * x) ^ 2 / (2 * (v : ℝ)) + z ^ 2 / 2) := by
      rw [hsqrt, mul_inv, Real.exp_add, Real.exp_neg]
      field_simp [(Real.sqrt_pos.mpr (by positivity) : 0 < Real.sqrt (2 * Real.pi)).ne',
        hσ.ne', (Real.exp_pos (z ^ 2 / 2)).ne']
    rw [hrew]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (inv_nonneg.mpr hσ.le)
  have hsmul_eq : ∀ z, gaussianPDFReal (a * x) v z • f z =
      ratio z • (gaussianPDFReal 0 1 z • f z) := by
    intro z; dsimp only [ratio, smul_eq_mul]; field_simp [(hpdf0_pos z).ne']
  have hfv : Integrable (fun z ↦ gaussianPDFReal (a * x) v z • f z) volume := by
    have hm : AEStronglyMeasurable (fun z ↦ gaussianPDFReal (a * x) v z • f z) volume := by
      rw [funext hsmul_eq]; exact hratio_cont.aestronglyMeasurable.smul hf0.aestronglyMeasurable
    refine (hf0.norm.const_mul (σ⁻¹ * Real.exp (x ^ 2 / 2))).mono' hm
      (Eventually.of_forall fun z ↦ ?_)
    rw [hsmul_eq z, norm_smul]
    exact mul_le_mul_of_nonneg_right (hratio_le z) (norm_nonneg _)
  have hmap : (gaussianReal 0 1).map (fun y ↦ a * x + σ * y) = gaussianReal (a * x) v := by simp [v]
  exact (hmap ▸ (integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv).mpr
    hfv).comp_measurable (by fun_prop)

/-- **Chapman–Kolmogorov semigroup law for the Ornstein–Uhlenbeck Mehler operator**: for `s, t ≥ 0`
and `f` integrable under `gaussianReal 0 1`, `mehler s (mehler t f) x = mehler (s + t) f x`. -/
theorem mehler_mehler {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {f : ℝ → ℝ}
    (hf : Integrable f (gaussianReal 0 1)) (x : ℝ) :
    mehler s (mehler t f) x = mehler (s + t) f x := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos; · simp
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [show mehler 0 f = f from funext (mehler_zero f)]
  set a₁ : ℝ := Real.exp (-s); set b₁ : ℝ := Real.sqrt (1 - Real.exp (-2 * s))
  set a₂ : ℝ := Real.exp (-t); set b₂ : ℝ := Real.sqrt (1 - Real.exp (-2 * t))
  set c : ℝ := Real.sqrt (1 - Real.exp (-2 * (s + t)))
  have hs1 : 0 ≤ 1 - Real.exp (-2 * s) := by
    linarith [Real.exp_le_one_iff.mpr (by linarith : -2 * s ≤ 0)]
  have ht1 : 0 ≤ 1 - Real.exp (-2 * t) := by
    linarith [Real.exp_le_one_iff.mpr (by linarith : -2 * t ≤ 0)]
  have hst1 : 0 < 1 - Real.exp (-2 * (s + t)) := by
    linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * (s + t) < 0)]
  have hc_ne : c ≠ 0 := (Real.sqrt_pos.mpr hst1).ne'
  set α : ℝ := a₂ * b₁ / c; set β : ℝ := b₂ / c
  have hαβ : α ^ 2 + β ^ 2 = 1 := by
    dsimp only [α, β]; rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hc_ne)]
    have ha₂ : a₂ ^ 2 = Real.exp (-2 * t) := by
      dsimp only [a₂]; rw [sq, ← Real.exp_add]; congr 1; ring
    have hexp : Real.exp (-2 * t) * Real.exp (-2 * s) = Real.exp (-2 * (s + t)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [mul_pow, ha₂, Real.sq_sqrt hs1, Real.sq_sqrt ht1, Real.sq_sqrt hst1.le]
    linear_combination -hexp
  let L : ℝ × ℝ → ℝ := fun p ↦ α * p.1 + β * p.2
  have hL : Measurable L := by fun_prop
  have hmap : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map L = gaussianReal 0 1 :=
    gaussianReal_map_linear_combination α β hαβ
  let g : ℝ → ℝ := fun y ↦ f (Real.exp (-(s + t)) * x + c * y)
  have hg_map : Integrable g (((gaussianReal 0 1).prod (gaussianReal 0 1)).map L) :=
    hmap.symm ▸ integrable_mehler_section_of_integrable (by positivity) x hf
  have hpoint : ∀ u v : ℝ, g (L (u, v)) = f (a₂ * (a₁ * x + b₁ * u) + b₂ * v) := fun u v ↦ by
    dsimp only [g, L, α, β]; congr 1
    have ha₁₂ : Real.exp (-(s + t)) = a₂ * a₁ := by
      dsimp only [a₁, a₂]; rw [← Real.exp_add]; congr 1; ring
    rw [ha₁₂]; field_simp [hc_ne]; ring
  dsimp only [a₁, b₁, a₂, b₂] at hpoint
  calc
    mehler s (mehler t f) x
        = ∫ u, (∫ v, g (L (u, v)) ∂(gaussianReal 0 1)) ∂(gaussianReal 0 1) := by
          simp_rw [mehler_def, hpoint]
    _ = ∫ p, (g ∘ L) p ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
          (integral_prod (g ∘ L) (hg_map.comp_measurable hL)).symm
    _ = ∫ y, g y ∂(((gaussianReal 0 1).prod (gaussianReal 0 1)).map L) :=
          (integral_map hL.aemeasurable hg_map.aestronglyMeasurable).symm
    _ = mehler (s + t) f x := by rw [hmap, mehler_def]

/-- Bounded Borel-measurable specialization of the Chapman–Kolmogorov semigroup law
`mehler s (mehler t f) x = mehler (s + t) f x` for `s, t ≥ 0`. -/
theorem mehler_mehler_of_bounded {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {f : ℝ → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C) (x : ℝ) :
    mehler s (mehler t f) x = mehler (s + t) f x :=
  mehler_mehler hs ht
    ((integrable_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall hC)) x

/-- Action of the Mehler operator on the exponential generating profile
`y ↦ exp (u * y - u ^ 2 / 2)` for `t ≥ 0`. -/
theorem mehler_exp_sub_half_sq {t : ℝ} (ht : 0 ≤ t) (u x : ℝ) :
    mehler t (fun y ↦ Real.exp (u * y - u ^ 2 / 2)) x =
      Real.exp ((Real.exp (-t) * u) * x - (Real.exp (-t) * u) ^ 2 / 2) := by
  have ht1 : 0 ≤ 1 - Real.exp (-2 * t) := by
    linarith [Real.exp_le_one_iff.mpr (by linarith : -2 * t ≤ 0)]
  rw [mehler_def]
  have hrew : (fun y : ℝ ↦ Real.exp
        (u * (Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-2 * t)) * y) - u ^ 2 / 2)) =
      fun y : ℝ ↦ Real.exp (u * Real.exp (-t) * x - u ^ 2 / 2) *
        Real.exp ((u * Real.sqrt (1 - Real.exp (-2 * t))) * y) := by
    funext y; rw [← Real.exp_add]; congr 1; ring
  rw [hrew, integral_const_mul, integral_exp_mul_gaussianReal, ← Real.exp_add]
  congr 1
  have hexp : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [mul_pow, Real.sq_sqrt ht1, mul_pow, hexp]
  simp only [zero_mul, zero_add, NNReal.coe_one, one_mul]
  ring

private lemma mehler_aeval_hermite_pair (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∀ x : ℝ, mehler t (fun y ↦ aeval y (hermite n)) x =
        Real.exp (-(n : ℝ) * t) * aeval x (hermite n)) ∧
      (∀ x : ℝ, mehler t (fun y ↦ aeval y (hermite (n + 1))) x =
        Real.exp (-((n + 1 : ℕ) : ℝ) * t) * aeval x (hermite (n + 1))) := by
  induction n with
  | zero =>
    refine ⟨fun x ↦ by simp, fun x ↦ ?_⟩
    rw [show (fun y : ℝ ↦ aeval y (hermite (0 + 1))) = id from funext fun y ↦ by simp, mehler_id]
    simp
  | succ n ih =>
    refine ⟨ih.2, fun x ↦ ?_⟩
    set a : ℝ := Real.exp (-t); set b : ℝ := Real.sqrt (1 - Real.exp (-2 * t))
    have ht1 : 0 ≤ 1 - Real.exp (-2 * t) := by
      linarith [Real.exp_le_one_iff.mpr (by linarith : -2 * t ≤ 0)]
    have hab : a ^ 2 + b ^ 2 = 1 := by
      have ha2 : a ^ 2 = Real.exp (-2 * t) := by
        dsimp only [a]; rw [sq, ← Real.exp_add]; congr 1; ring
      linarith [Real.sq_sqrt ht1]
    have hint_poly : ∀ m : ℕ, Integrable (fun z : ℝ ↦ aeval z (hermite m)) (gaussianReal 0 1) := by
      intro m; simpa only [TauCeti.eval_hermiteℝ] using integrable_eval_of_forall_integrable_pow
        (fun k ↦ TauCeti.integrable_pow_gaussianReal 0 1 k) (TauCeti.hermiteℝ m)
    let q : ℝ → ℝ := fun y ↦ aeval (a * x + b * y) (hermite (n + 1))
    have hq_int : Integrable q (gaussianReal 0 1) :=
      integrable_mehler_section_of_integrable ht x (hint_poly (n + 1))
    have hqn_int : Integrable (fun y ↦ aeval (a * x + b * y) (hermite n)) (gaussianReal 0 1) :=
      integrable_mehler_section_of_integrable ht x (hint_poly n)
    have hyq_int : Integrable (fun y ↦ y * q y) (gaussianReal 0 1) := by
      let P : ℝ[X] := Polynomial.X *
        (TauCeti.hermiteℝ (n + 1)).comp (Polynomial.C (a * x) + Polynomial.C b * Polynomial.X)
      exact (integrable_eval_of_forall_integrable_pow
        (fun k ↦ TauCeti.integrable_pow_gaussianReal 0 1 k) P).congr
        (Eventually.of_forall fun y ↦ by simp [P, q, TauCeti.eval_hermiteℝ])
    have hq_deriv : ∀ y : ℝ, HasDerivAt q
        (((n + 1 : ℕ) : ℝ) * b * aeval (a * x + b * y) (hermite n)) y := fun y ↦ by
      have haff : HasDerivAt (fun y : ℝ ↦ a * x + b * y) b y := by
        simpa using ((hasDerivAt_id y).const_mul b).const_add (a * x)
      refine (((hermite (n + 1)).hasDerivAt_aeval (a * x + b * y)).comp y haff).congr_deriv ?_
      rw [Polynomial.derivative_hermite_add_one]
      simp only [Nat.cast_add, Nat.cast_one, map_add, map_mul, map_natCast, map_one]
      ring
    have hderiv_eq : deriv q = fun y ↦ ((n + 1 : ℕ) : ℝ) * b * aeval (a * x + b * y) (hermite n) :=
      funext fun y ↦ (hq_deriv y).deriv
    have hibp : ∫ y, y * q y ∂(gaussianReal 0 1) =
        ((n + 1 : ℕ) : ℝ) * b * mehler t (fun z ↦ aeval z (hermite n)) x := by
      rw [integral_mul_eq_integral_deriv_gaussianReal q (fun y ↦ (hq_deriv y).differentiableAt)
        hyq_int (by rw [hderiv_eq]; exact hqn_int.const_mul _),
        hderiv_eq, integral_const_mul, mehler_def]
    have hrec_fn : (fun y ↦ aeval (a * x + b * y) (hermite (n + 1 + 1))) = fun y ↦
        (a * x) * q y + b * (y * q y) - ((n + 1 : ℕ) : ℝ) * aeval (a * x + b * y) (hermite n) :=
      funext fun y ↦ by
        rw [show n + 1 + 1 = n + 2 from rfl, Polynomial.hermite_add_two]
        simp only [q, map_sub, map_add, map_mul, map_one, map_natCast, aeval_X]
        push_cast; ring
    have h12 : Integrable (fun y ↦ (a * x) * q y + b * (y * q y)) (gaussianReal 0 1) :=
      (hq_int.const_mul (a * x)).add (hyq_int.const_mul b)
    rw [mehler_def, hrec_fn, integral_sub h12
      (hqn_int.const_mul _), integral_add (hq_int.const_mul (a * x)) (hyq_int.const_mul b),
      integral_const_mul, integral_const_mul, integral_const_mul, hibp,
      show ∫ y, q y ∂(gaussianReal 0 1) = mehler t (fun z ↦ aeval z (hermite (n + 1))) x by
        dsimp only [q, a, b]; rw [mehler_def],
      show ∫ y, aeval (a * x + b * y) (hermite n) ∂(gaussianReal 0 1) =
        mehler t (fun z ↦ aeval z (hermite n)) x by dsimp only [a, b]; rw [mehler_def],
      ih.2 x, ih.1 x]
    have hexp1 : Real.exp (-((n + 1 + 1 : ℕ) : ℝ) * t) = a * Real.exp (-((n + 1 : ℕ) : ℝ) * t) := by
      dsimp only [a]; rw [← Real.exp_add]; congr 1; push_cast; ring
    have hexp2 : Real.exp (-((n + 1 + 1 : ℕ) : ℝ) * t) = a ^ 2 * Real.exp (-(n : ℝ) * t) := by
      dsimp only [a]; rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
    have hb2 : b ^ 2 - 1 = -a ^ 2 := by linarith
    have hx_rec : aeval x (hermite (n + 1 + 1)) =
        x * aeval x (hermite (n + 1)) - ((n + 1 : ℕ) : ℝ) * aeval x (hermite n) := by
      rw [show n + 1 + 1 = n + 2 from rfl, Polynomial.hermite_add_two]
      simp only [map_sub, map_add, map_mul, map_one, map_natCast, aeval_X]
      push_cast; ring
    rw [hx_rec]
    calc
      a * x * (Real.exp (-((n + 1 : ℕ) : ℝ) * t) * aeval x (hermite (n + 1))) +
          b * (((n + 1 : ℕ) : ℝ) * b * (Real.exp (-(n : ℝ) * t) * aeval x (hermite n))) -
          ((n + 1 : ℕ) : ℝ) * (Real.exp (-(n : ℝ) * t) * aeval x (hermite n))
          = (a * Real.exp (-((n + 1 : ℕ) : ℝ) * t)) * (x * aeval x (hermite (n + 1))) +
              (b ^ 2 - 1) * Real.exp (-(n : ℝ) * t) *
                (((n + 1 : ℕ) : ℝ) * aeval x (hermite n)) := by ring
      _ = Real.exp (-((n + 1 + 1 : ℕ) : ℝ) * t) *
            (x * aeval x (hermite (n + 1)) - ((n + 1 : ℕ) : ℝ) * aeval x (hermite n)) := by
          rw [← hexp1, hb2,
            show -a ^ 2 * Real.exp (-(n : ℝ) * t) = -(a ^ 2 * Real.exp (-(n : ℝ) * t)) by ring,
            ← hexp2]
          ring

/-- **Hermite polynomial eigenfunctions of the Mehler semigroup**: for every `n : ℕ`, `t ≥ 0`,
and `x : ℝ`, `mehler t (fun y ↦ aeval y (hermite n)) x = exp (-n * t) * aeval x (hermite n)`. -/
theorem mehler_aeval_hermite (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    mehler t (fun y ↦ aeval y (hermite n)) x =
      Real.exp (-(n : ℝ) * t) * aeval x (hermite n) :=
  (mehler_aeval_hermite_pair n ht).1 x

end TauCeti.Probability

namespace Real

open TauCeti.Probability

/-- Mehler's Hermite bilinear kernel `K_w(x, y)` on `|w| < 1`. -/
def mehlerKernel (w x y : ℝ) : ℝ :=
  1 / Real.sqrt (Real.pi * (1 - w ^ 2)) *
    Real.exp (-(((1 + w ^ 2) * (x ^ 2 + y ^ 2) - 4 * w * x * y) / (2 * (1 - w ^ 2))))

/-- Defining formula for `Real.mehlerKernel`. -/
theorem mehlerKernel_def (w x y : ℝ) : mehlerKernel w x y = 1 / Real.sqrt (Real.pi * (1 - w ^ 2)) *
    Real.exp (-(((1 + w ^ 2) * (x ^ 2 + y ^ 2) - 4 * w * x * y) / (2 * (1 - w ^ 2)))) := (rfl)

/-- `Real.mehlerKernel w` is symmetric in `x` and `y`. -/
theorem mehlerKernel_comm (w x y : ℝ) : mehlerKernel w x y = mehlerKernel w y x := by
  simp only [mehlerKernel_def]; ring_nf

/-- Value of Mehler's kernel at `w = 0`. -/
@[simp, grind =]
theorem mehlerKernel_zero (x y : ℝ) :
    mehlerKernel 0 x y = (Real.sqrt Real.pi)⁻¹ * Real.exp (-((x ^ 2 + y ^ 2) / 2)) := by
  simp [mehlerKernel_def]

/-- At `w = 0`, Mehler's kernel factors as `ψ_0(x) * ψ_0(y)`. -/
theorem mehlerKernel_zero_eq_hermiteFunction_zero_mul (x y : ℝ) :
    mehlerKernel 0 x y = TauCeti.hermiteFunction 0 x * TauCeti.hermiteFunction 0 y := by
  rw [mehlerKernel_zero, TauCeti.hermiteFunction_zero, TauCeti.hermiteFunction_zero]
  have hsqrt : Real.sqrt (Real.sqrt Real.pi) * Real.sqrt (Real.sqrt Real.pi) = Real.sqrt Real.pi :=
    Real.mul_self_sqrt (Real.sqrt_nonneg Real.pi)
  have hne : Real.sqrt (Real.sqrt Real.pi) ≠ 0 :=
    (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)).ne'
  rw [div_mul_div_comm, hsqrt, ← Real.exp_add]
  field_simp [hne]; congr 1; ring

/-- `Real.mehlerKernel w x y` is strictly positive whenever `|w| < 1`. -/
theorem mehlerKernel_pos {w : ℝ} (hw : |w| < 1) (x y : ℝ) : 0 < mehlerKernel w x y := by
  have hw2 : w ^ 2 < 1 := by simpa [sq_abs] using pow_lt_one₀ (abs_nonneg w) hw two_ne_zero
  have h1w : 0 < 1 - w ^ 2 := sub_pos.mpr hw2
  rw [mehlerKernel_def]
  exact mul_pos (one_div_pos.mpr (Real.sqrt_pos.mpr (mul_pos Real.pi_pos h1w))) (Real.exp_pos _)

private lemma hasSum_hermite_bilinear_of_pos {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (x y : ℝ) :
    HasSum (fun n : ℕ ↦ w ^ n / (n ! : ℝ) * aeval x (hermite n) * aeval y (hermite n))
      (1 / Real.sqrt (1 - w ^ 2) *
        Real.exp (-((w ^ 2 * (x ^ 2 + y ^ 2) - 2 * w * x * y) / (2 * (1 - w ^ 2))))) := by
  set r : ℝ := Real.sqrt w
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hw0
  have hr2 : r ^ 2 = w := Real.sq_sqrt hw0.le
  have hr1 : r < 1 := by nlinarith [Real.sqrt_nonneg w, hr2]
  have h1w : 0 < 1 - w := sub_pos.mpr hw1
  have h1w_add : 0 < 1 + w := by linarith
  set t : ℝ := -Real.log r
  have ht : 0 ≤ t := by dsimp only [t]; linarith [Real.log_neg hr_pos hr1]
  have hexp_t : Real.exp (-t) = r := by dsimp only [t]; rw [neg_neg, Real.exp_log hr_pos]
  have hexp_2t : 1 - Real.exp (-2 * t) = 1 - w := by
    have h2 : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [h2, hexp_t, hr2]
  let m : ℝ → ℝ → ℝ := fun z u ↦
    (Real.sqrt (1 - w))⁻¹ * Real.exp (-((w * (z ^ 2 + u ^ 2) - 2 * r * z * u) / (2 * (1 - w))))
  set α : ℝ := (1 + w) / (2 * (1 - w))
  have hα : 0 < α := div_pos h1w_add (by positivity)
  have hprod : ∀ z₁ z₂ u : ℝ,
      m z₁ u * m z₂ u * gaussianPDFReal 0 1 u =
        ((1 - w)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-((w ^ 2 * (z₁ ^ 2 + z₂ ^ 2) - 2 * w * z₁ * z₂) / (2 * (1 - w ^ 2))))) *
          Real.exp (-α * (u - r * (z₁ + z₂) / (1 + w)) ^ 2) := by
    intro z₁ z₂ u; dsimp only [m, α]; rw [gaussianPDFReal_zero_one]
    have hsqrt_sq : (Real.sqrt (1 - w))⁻¹ * (Real.sqrt (1 - w))⁻¹ = (1 - w)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt h1w.le]
    have hexp_eq : -((w * (z₁ ^ 2 + u ^ 2) - 2 * r * z₁ * u) / (2 * (1 - w))) +
          -((w * (z₂ ^ 2 + u ^ 2) - 2 * r * z₂ * u) / (2 * (1 - w))) + -(u ^ 2 / 2) =
        -((w ^ 2 * (z₁ ^ 2 + z₂ ^ 2) - 2 * w * z₁ * z₂) / (2 * (1 - w ^ 2))) +
          -((1 + w) / (2 * (1 - w))) * (u - r * (z₁ + z₂) / (1 + w)) ^ 2 := by
      rw [show 1 - w ^ 2 = (1 - w) * (1 + w) by ring]
      field_simp [h1w.ne', h1w_add.ne']; rw [← hr2]; ring
    rw [show (Real.sqrt (1 - w))⁻¹ *
          Real.exp (-((w * (z₁ ^ 2 + u ^ 2) - 2 * r * z₁ * u) / (2 * (1 - w)))) *
        ((Real.sqrt (1 - w))⁻¹ *
          Real.exp (-((w * (z₂ ^ 2 + u ^ 2) - 2 * r * z₂ * u) / (2 * (1 - w))))) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2))) =
      ((Real.sqrt (1 - w))⁻¹ * (Real.sqrt (1 - w))⁻¹) * (Real.sqrt (2 * Real.pi))⁻¹ *
        (Real.exp (-((w * (z₁ ^ 2 + u ^ 2) - 2 * r * z₁ * u) / (2 * (1 - w)))) *
          Real.exp (-((w * (z₂ ^ 2 + u ^ 2) - 2 * r * z₂ * u) / (2 * (1 - w)))) *
          Real.exp (-(u ^ 2 / 2))) by ring,
      hsqrt_sq, ← Real.exp_add, ← Real.exp_add, hexp_eq, Real.exp_add]
    ring
  have hm_lp : ∀ z : ℝ, MemLp (m z) 2 (gaussianReal 0 1) := by
    intro z
    have hcont : Continuous (m z) := by dsimp only [m]; fun_prop
    rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable,
      TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero]
    have heq : (fun u : ℝ ↦ gaussianPDFReal 0 1 u • m z u ^ 2) =
        fun u : ℝ ↦ ((1 - w)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-((w ^ 2 * (z ^ 2 + z ^ 2) - 2 * w * z * z) / (2 * (1 - w ^ 2))))) *
          Real.exp (-α * (u - r * (z + z) / (1 + w)) ^ 2) := by
      funext u; rw [smul_eq_mul, sq (m z u), mul_comm (gaussianPDFReal 0 1 u)]
      exact hprod z z u
    rw [heq]
    exact ((integrable_exp_neg_mul_sq hα).comp_sub_right (r * (z + z) / (1 + w))).const_mul _
  let Fx : Lp ℝ 2 (gaussianReal 0 1) := (hm_lp x).toLp (m x)
  let Fy : Lp ℝ 2 (gaussianReal 0 1) := (hm_lp y).toLp (m y)
  have hcoord : ∀ (z : ℝ) (n : ℕ),
      inner ℝ (TauCeti.gaussianHermiteHilbertBasis ℝ n) ((hm_lp z).toLp (m z)) =
        r ^ n * aeval z (hermite n) / Real.sqrt (n ! : ℝ) := by
    intro z n
    rw [← HilbertBasis.repr_apply_apply, TauCeti.gaussianHermiteHilbertBasis_repr_apply]
    have hcongr : ∫ u : ℝ, (algebraMap ℝ ℝ) (aeval u (hermite n) / Real.sqrt (n ! : ℝ)) *
          ((hm_lp z).toLp (m z)) u ∂(gaussianReal 0 1) =
        (Real.sqrt (n ! : ℝ))⁻¹ * ∫ u : ℝ, aeval u (hermite n) * m z u ∂(gaussianReal 0 1) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [(hm_lp z).coeFn_toLp] with u hu
      rw [hu]; simp only [Algebra.algebraMap_self, RingHom.id_apply]; ring
    rw [hcongr]
    set v : ℝ≥0 := NNReal.mk (1 - w) h1w.le
    have hv : v ≠ 0 := NNReal.coe_ne_zero.mp h1w.ne'
    have hkern : ∀ u : ℝ, gaussianPDFReal 0 1 u * m z u = gaussianPDFReal (r * z) v u := fun u ↦ by
      dsimp only [m, v]; rw [gaussianPDFReal_zero_one, gaussianPDFReal_def]
      have hexp_v : -(u ^ 2 / 2) + -((w * (z ^ 2 + u ^ 2) - 2 * r * z * u) / (2 * (1 - w))) =
          -(u - r * z) ^ 2 / (2 * (1 - w)) := by field_simp [h1w.ne']; rw [← hr2]; ring
      simp only [NNReal.coe_mk]
      rw [Real.sqrt_mul (by positivity) (1 - w), mul_inv, ← hexp_v, Real.exp_add]; ring
    have hint_eq : (∫ u : ℝ, aeval u (hermite n) * m z u ∂(gaussianReal 0 1)) =
        TauCeti.Probability.mehler t (fun u ↦ aeval u (hermite n)) z := by
      rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
        show (∫ u : ℝ, gaussianPDFReal 0 1 u • (aeval u (hermite n) * m z u)) =
          ∫ u : ℝ, gaussianPDFReal (r * z) v u • aeval u (hermite n) from
          integral_congr_ae (Eventually.of_forall fun u ↦ by
            simp only [smul_eq_mul, ← hkern u]; ring),
        ← integral_gaussianReal_eq_integral_smul hv]
      have hmap : (gaussianReal 0 1).map (fun u ↦ r * z + Real.sqrt (1 - w) * u) =
          gaussianReal (r * z) v := by simp [v, Real.sq_sqrt h1w.le]
      have hint_h : Integrable (fun u : ℝ ↦ aeval u (hermite n)) (gaussianReal (r * z) v) := by
        simpa only [TauCeti.eval_hermiteℝ] using TauCeti.integrable_eval_of_forall_integrable_pow
          (fun k ↦ TauCeti.integrable_pow_gaussianReal (r * z) v k) (TauCeti.hermiteℝ n)
      rw [← hmap, integral_map (by fun_prop) (hmap ▸ hint_h).aestronglyMeasurable]
      simp only [TauCeti.Probability.mehler_def, hexp_t, hexp_2t]
    rw [hint_eq, TauCeti.Probability.mehler_aeval_hermite n ht z]
    have hrn : Real.exp (-(n : ℝ) * t) = r ^ n := by
      rw [show -(n : ℝ) * t = (n : ℕ) * (-t) by ring, exp_natCast_mul, hexp_t]
    rw [hrn]; ring
  have hinner : inner ℝ Fx Fy =
      1 / Real.sqrt (1 - w ^ 2) *
        Real.exp (-((w ^ 2 * (x ^ 2 + y ^ 2) - 2 * w * x * y) / (2 * (1 - w ^ 2)))) := by
    rw [MeasureTheory.L2.inner_def]
    rw [show (∫ u : ℝ, inner ℝ (Fx u) (Fy u) ∂(gaussianReal 0 1)) =
        ∫ u : ℝ, m x u * m y u ∂(gaussianReal 0 1) from by
      refine integral_congr_ae ?_
      filter_upwards [(hm_lp x).coeFn_toLp, (hm_lp y).coeFn_toLp] with u hux huy
      rw [hux, huy]; simp [mul_comm],
      integral_gaussianReal_eq_integral_smul one_ne_zero]
    have hrew : (fun u : ℝ ↦ gaussianPDFReal 0 1 u • (m x u * m y u)) =
        fun u : ℝ ↦ ((1 - w)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-((w ^ 2 * (x ^ 2 + y ^ 2) - 2 * w * x * y) / (2 * (1 - w ^ 2))))) *
          Real.exp (-α * (u - r * (x + y) / (1 + w)) ^ 2) := by
      funext u; simp only [smul_eq_mul, mul_comm (gaussianPDFReal 0 1 u)]
      exact hprod x y u
    rw [hrew, integral_const_mul,
      integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-α * u ^ 2)) (r * (x + y) / (1 + w)),
      integral_gaussian α]
    rw [show Real.pi / α = 2 * Real.pi * (1 - w) / (1 + w) by
      dsimp only [α]; field_simp [h1w.ne', h1w_add.ne']]
    have hpref : (1 - w)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.sqrt (2 * Real.pi * (1 - w) / (1 + w)) = 1 / Real.sqrt (1 - w ^ 2) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        show 1 - w ^ 2 = (1 - w) * (1 + w) by ring, Real.sqrt_mul h1w.le]
      field_simp [h1w.ne', (Real.sqrt_pos.mpr (by positivity) : 0 < Real.sqrt (2 * Real.pi)).ne',
        (Real.sqrt_pos.mpr h1w).ne', (Real.sqrt_pos.mpr h1w_add).ne']
      exact Real.sq_sqrt h1w.le
    rw [← hpref]; ring
  have hparseval := (TauCeti.gaussianHermiteHilbertBasis ℝ).hasSum_inner_mul_inner Fx Fy
  rw [hinner] at hparseval
  refine hparseval.congr_fun fun n ↦ ?_
  rw [real_inner_comm (TauCeti.gaussianHermiteHilbertBasis ℝ n) Fx, hcoord x n, hcoord y n]
  have hfac_pos : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr n.factorial_pos
  rw [div_mul_div_comm, Real.mul_self_sqrt hfac_pos.le]
  have hr2n : r ^ n * r ^ n = w ^ n := by rw [← mul_pow, ← sq, hr2]
  linear_combination -aeval x (hermite n) * aeval y (hermite n) / (n ! : ℝ) * hr2n

/-- **Mehler's bilinear generating series for probabilists' Hermite polynomials**: for `|w| < 1`
and `x, y : ℝ`,
`∑' n, w ^ n / n! * H_n(x) * H_n(y) =`
`1 / √(1 - w ^ 2) * exp (-((w ^ 2 * (x ^ 2 + y ^ 2) - 2 * w * x * y) / (2 * (1 - w ^ 2))))`. -/
theorem hasSum_hermite_bilinear {w : ℝ} (hw : |w| < 1) (x y : ℝ) :
    HasSum (fun n : ℕ ↦ w ^ n / (n ! : ℝ) * aeval x (hermite n) * aeval y (hermite n))
      (1 / Real.sqrt (1 - w ^ 2) *
        Real.exp (-((w ^ 2 * (x ^ 2 + y ^ 2) - 2 * w * x * y) / (2 * (1 - w ^ 2))))) := by
  rcases lt_trichotomy w 0 with hw_neg | rfl | hw_pos
  · have h := hasSum_hermite_bilinear_of_pos (neg_pos.mpr hw_neg)
      (by linarith [(abs_lt.mp hw).1]) x (-y)
    rw [show 1 / Real.sqrt (1 - (-w) ^ 2) *
        Real.exp (-(((-w) ^ 2 * (x ^ 2 + (-y) ^ 2) - 2 * (-w) * x * (-y)) /
          (2 * (1 - (-w) ^ 2)))) =
      1 / Real.sqrt (1 - w ^ 2) *
        Real.exp (-((w ^ 2 * (x ^ 2 + y ^ 2) - 2 * w * x * y) / (2 * (1 - w ^ 2)))) by ring_nf] at h
    refine h.congr_fun fun n ↦ ?_
    rw [Polynomial.hermite_aeval_neg]
    have hwn : (-w) ^ n * (-1 : ℝ) ^ n = w ^ n := by rw [← mul_pow]; ring_nf
    linear_combination -aeval x (hermite n) * aeval y (hermite n) / (n ! : ℝ) * hwn
  · rw [show 1 / Real.sqrt (1 - (0 : ℝ) ^ 2) *
        Real.exp (-(((0 : ℝ) ^ 2 * (x ^ 2 + y ^ 2) - 2 * 0 * x * y) / (2 * (1 - (0 : ℝ) ^ 2)))) =
      1 by norm_num]
    refine (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).congr_fun fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn <;> simp [*]
  · exact hasSum_hermite_bilinear_of_pos hw_pos (abs_lt.mp hw).2 x y

/-- **Mehler's formula for the orthonormal Hermite functions**: for `|w| < 1` and `x, y : ℝ`,
`∑' n, w ^ n * ψ_n(x) * ψ_n(y) = Real.mehlerKernel w x y`. -/
theorem hasSum_hermiteFunction_bilinear {w : ℝ} (hw : |w| < 1) (x y : ℝ) :
    HasSum (fun n : ℕ ↦ w ^ n * TauCeti.hermiteFunction n x * TauCeti.hermiteFunction n y)
      (mehlerKernel w x y) := by
  have hw2 : w ^ 2 < 1 := by simpa [sq_abs] using pow_lt_one₀ (abs_nonneg w) hw two_ne_zero
  have h1w2 : 0 < 1 - w ^ 2 := sub_pos.mpr hw2
  have hbase := (hasSum_hermite_bilinear hw (x * Real.sqrt 2) (y * Real.sqrt 2)).mul_left
    ((Real.sqrt Real.pi)⁻¹ * Real.exp (-((x ^ 2 + y ^ 2) / 2)))
  have hrhs : (Real.sqrt Real.pi)⁻¹ * Real.exp (-((x ^ 2 + y ^ 2) / 2)) *
      (1 / Real.sqrt (1 - w ^ 2) *
        Real.exp (-((w ^ 2 * ((x * Real.sqrt 2) ^ 2 + (y * Real.sqrt 2) ^ 2) -
          2 * w * (x * Real.sqrt 2) * (y * Real.sqrt 2)) / (2 * (1 - w ^ 2))))) =
      mehlerKernel w x y := by
    rw [mehlerKernel_def, Real.sqrt_mul Real.pi_pos.le, mul_pow, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      show 2 * w * (x * Real.sqrt 2) * (y * Real.sqrt 2) =
        2 * w * x * y * (Real.sqrt 2 * Real.sqrt 2) by ring,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      show (Real.sqrt Real.pi)⁻¹ * Real.exp (-((x ^ 2 + y ^ 2) / 2)) *
          (1 / Real.sqrt (1 - w ^ 2) *
            Real.exp (-((w ^ 2 * (x ^ 2 * 2 + y ^ 2 * 2) - 2 * w * x * y * 2) /
              (2 * (1 - w ^ 2))))) =
        1 / (Real.sqrt Real.pi * Real.sqrt (1 - w ^ 2)) *
          (Real.exp (-((x ^ 2 + y ^ 2) / 2)) *
            Real.exp (-((w ^ 2 * (x ^ 2 * 2 + y ^ 2 * 2) - 2 * w * x * y * 2) /
              (2 * (1 - w ^ 2))))) by ring,
      ← Real.exp_add]
    congr 2; field_simp [h1w2.ne']; ring
  rw [hrhs] at hbase
  refine hbase.congr_fun fun n ↦ ?_
  have hnorm_sq : Real.sqrt ((n ! : ℝ) * Real.sqrt Real.pi) ^ 2 =
      (n ! : ℝ) * Real.sqrt Real.pi := Real.sq_sqrt (by positivity)
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hfac_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hexp_xy : Real.exp (-(x ^ 2 / 2)) * Real.exp (-(y ^ 2 / 2)) =
      Real.exp (-((x ^ 2 + y ^ 2) / 2)) := by rw [← Real.exp_add]; congr 1; ring
  exact (calc
    (Real.sqrt Real.pi)⁻¹ * Real.exp (-((x ^ 2 + y ^ 2) / 2)) *
        (w ^ n / (n ! : ℝ) * aeval (x * Real.sqrt 2) (hermite n) *
          aeval (y * Real.sqrt 2) (hermite n))
        = w ^ n * aeval (x * Real.sqrt 2) (hermite n) * aeval (y * Real.sqrt 2) (hermite n) *
            (Real.exp (-(x ^ 2 / 2)) * Real.exp (-(y ^ 2 / 2))) /
            ((n ! : ℝ) * Real.sqrt Real.pi) := by
          rw [hexp_xy]; field_simp [hpi_ne, hfac_ne]
    _ = w ^ n * TauCeti.hermiteFunction n x * TauCeti.hermiteFunction n y := by
          rw [TauCeti.hermiteFunction_def, TauCeti.hermiteFunction_def]
          conv_rhs => rw [mul_assoc (w ^ n), div_mul_div_comm,
            ← sq (Real.sqrt ((n ! : ℝ) * Real.sqrt Real.pi)), hnorm_sq]
          ring).symm

private lemma mehlerKernel_diag_eq {w : ℝ} (hw : |w| < 1) (x : ℝ) :
    mehlerKernel w x x =
      1 / Real.sqrt (Real.pi * (1 - w ^ 2)) * Real.exp (-((1 - w) / (1 + w)) * x ^ 2) := by
  have h1w : 1 - w ≠ 0 := (sub_pos.mpr (abs_lt.mp hw).2).ne'
  have h1wa : 1 + w ≠ 0 := (by linarith [(abs_lt.mp hw).1] : 0 < 1 + w).ne'
  rw [mehlerKernel_def]; congr 2; rw [show 1 - w ^ 2 = (1 - w) * (1 + w) by ring]
  field_simp [h1w, h1wa]; ring

/-- The diagonal `x ↦ Real.mehlerKernel w x x` is Lebesgue-integrable on `ℝ` for `|w| < 1`. -/
theorem integrable_mehlerKernel_diag {w : ℝ} (hw : |w| < 1) :
    Integrable (fun x : ℝ ↦ mehlerKernel w x x) := by
  have hb : 0 < (1 - w) / (1 + w) :=
    div_pos (sub_pos.mpr (abs_lt.mp hw).2) (by linarith [(abs_lt.mp hw).1])
  rw [funext (mehlerKernel_diag_eq hw)]
  exact (integrable_exp_neg_mul_sq hb).const_mul _

/-- **Spectral trace of Mehler's kernel**: for `|w| < 1`,
`∫ x : ℝ, Real.mehlerKernel w x x = (1 - w)⁻¹`. -/
theorem integral_mehlerKernel_diag {w : ℝ} (hw : |w| < 1) :
    (∫ x : ℝ, mehlerKernel w x x) = (1 - w)⁻¹ := by
  have h1w : 0 < 1 - w := sub_pos.mpr (abs_lt.mp hw).2
  have h1wa : 0 < 1 + w := by linarith [(abs_lt.mp hw).1]
  rw [funext (mehlerKernel_diag_eq hw), integral_const_mul, integral_gaussian ((1 - w) / (1 + w)),
    show Real.pi / ((1 - w) / (1 + w)) = Real.pi * (1 + w) / (1 - w) by
      field_simp [h1w.ne', h1wa.ne'],
    show 1 - w ^ 2 = (1 - w) * (1 + w) by ring, Real.sqrt_div (by positivity),
    Real.sqrt_mul Real.pi_pos.le, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_mul h1w.le]
  field_simp [h1w.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
    (Real.sqrt_pos.mpr h1w).ne', (Real.sqrt_pos.mpr h1wa).ne']
  exact (Real.sq_sqrt h1w.le).symm

end Real

namespace TauCeti.Real

private lemma hasDerivAt_komatsu_aux {c : ℝ} (hc : 0 < c) (x : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (-t ^ 2) / (t + Real.sqrt (t ^ 2 + c)) -
        Real.sqrt Real.pi / 2 * erfc t)
      ((x ^ 2 + c - 1 - x * Real.sqrt (x ^ 2 + c)) /
        (Real.sqrt (x ^ 2 + c) * (x + Real.sqrt (x ^ 2 + c))) * Real.exp (-x ^ 2)) x := by
  have hxc : 0 < x ^ 2 + c := by positivity
  have hs_pos : 0 < Real.sqrt (x ^ 2 + c) := Real.sqrt_pos.mpr hxc
  have hxs_pos : 0 < x + Real.sqrt (x ^ 2 + c) :=
    neg_lt_iff_pos_add'.mp (Real.lt_sqrt_of_sq_lt (by rw [neg_sq]; linarith))
  have hs_deriv : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 + c))
      (x / Real.sqrt (x ^ 2 + c)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + c) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const c
    exact (h1.sqrt hxc.ne').congr_deriv (by field_simp [hs_pos.ne'])
  have hden_deriv : HasDerivAt (fun t : ℝ ↦ t + Real.sqrt (t ^ 2 + c))
      (1 + x / Real.sqrt (x ^ 2 + c)) x := (hasDerivAt_id x).add hs_deriv
  have hnum_deriv : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2)) (-2 * x * Real.exp (-x ^ 2)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2) (-(2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).fun_neg
    exact h1.exp.congr_deriv (by ring)
  have hquot := hnum_deriv.fun_div hden_deriv hxs_pos.ne'
  have herfc : HasDerivAt (fun t : ℝ ↦ Real.sqrt Real.pi / 2 * erfc t) (-Real.exp (-x ^ 2)) x := by
    refine ((hasDerivAt_erfc x).const_mul (Real.sqrt Real.pi / 2)).congr_deriv ?_
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hpi]
  refine (hquot.sub herfc).congr_deriv ?_
  set s : ℝ := Real.sqrt (x ^ 2 + c)
  have hs_sq : s ^ 2 = x ^ 2 + c := Real.sq_sqrt hxc.le
  field_simp [hs_pos.ne', hxs_pos.ne']
  linear_combination (x + s) * hs_sq

private lemma tendsto_komatsu_aux_atTop (c : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.exp (-t ^ 2) / (t + Real.sqrt (t ^ 2 + c)) -
        Real.sqrt Real.pi / 2 * erfc t) atTop (𝓝 0) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-t ^ 2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num)))
  have hden : Tendsto (fun t : ℝ ↦ t + Real.sqrt (t ^ 2 + c)) atTop atTop :=
    tendsto_atTop_mono (fun t ↦ le_add_of_nonneg_right (Real.sqrt_nonneg (t ^ 2 + c))) tendsto_id
  have h2 : Tendsto (fun t : ℝ ↦ Real.sqrt Real.pi / 2 * erfc t) atTop (𝓝 0) := by
    simpa using tendsto_erfc_atTop.const_mul (Real.sqrt Real.pi / 2)
  simpa using (hexp.div_atTop hden).sub h2

/-- **Komatsu's strict lower bound for the complementary error function**: for every `x ≥ 0`,
`2 / (√π * (x + √(x ^ 2 + 2))) * exp (-x ^ 2) < erfc x`. -/
theorem lt_erfc_komatsu {x : ℝ} (hx : 0 ≤ x) :
    2 / (Real.sqrt Real.pi * (x + Real.sqrt (x ^ 2 + 2))) * Real.exp (-x ^ 2) < erfc x := by
  let H : ℝ → ℝ := fun t ↦
    Real.exp (-t ^ 2) / (t + Real.sqrt (t ^ 2 + 2)) - Real.sqrt Real.pi / 2 * erfc t
  have hderiv : ∀ t : ℝ, HasDerivAt H ((t ^ 2 + 1 - t * Real.sqrt (t ^ 2 + 2)) /
      (Real.sqrt (t ^ 2 + 2) * (t + Real.sqrt (t ^ 2 + 2))) * Real.exp (-t ^ 2)) t := fun t ↦
    (hasDerivAt_komatsu_aux (c := 2) two_pos t).congr_deriv (by ring)
  have hmono : StrictMonoOn H (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t _ ↦ (hderiv t).differentiableAt.continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht; rw [(hderiv t).deriv]
    have hs_pos : 0 < Real.sqrt (t ^ 2 + 2) := Real.sqrt_pos.mpr (by positivity)
    have hts_pos : 0 < t + Real.sqrt (t ^ 2 + 2) :=
      neg_lt_iff_pos_add'.mp (Real.lt_sqrt_of_sq_lt (by rw [neg_sq]; linarith))
    have hsq : (t * Real.sqrt (t ^ 2 + 2)) ^ 2 < (t ^ 2 + 1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
    have hnum_pos : 0 < t ^ 2 + 1 - t * Real.sqrt (t ^ 2 + 2) := by
      nlinarith [mul_nonneg ht.le hs_pos.le]
    positivity
  have hx1 : (x + 1 : ℝ) ∈ Ici 0 := mem_Ici.mpr (by linarith)
  have hle_zero : H (x + 1) ≤ 0 := ge_of_tendsto (tendsto_komatsu_aux_atTop 2)
    (eventually_atTop.mpr ⟨x + 1, fun y hy ↦
      hmono.monotoneOn hx1 (mem_Ici.mpr (by linarith)) hy⟩)
  have hHx : H x < 0 := (hmono hx hx1 (lt_add_one x)).trans_le hle_zero
  dsimp only [H] at hHx
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hxs_pos : 0 < x + Real.sqrt (x ^ 2 + 2) :=
    neg_lt_iff_pos_add'.mp (Real.lt_sqrt_of_sq_lt (by rw [neg_sq]; linarith))
  have hmul : 2 / Real.sqrt Real.pi * (Real.exp (-x ^ 2) / (x + Real.sqrt (x ^ 2 + 2))) <
      2 / Real.sqrt Real.pi * (Real.sqrt Real.pi / 2 * erfc x) :=
    mul_lt_mul_of_pos_left (sub_neg.mp hHx) (by positivity)
  exact lt_of_eq_of_lt (by field_simp [hpi_pos.ne', hxs_pos.ne'])
    (lt_of_lt_of_eq hmul (by field_simp [hpi_pos.ne']))

/-- **Komatsu's lower bound for the complementary error function**: for every `x ≥ 0`,
`2 / (√π * (x + √(x ^ 2 + 2))) * exp (-x ^ 2) ≤ erfc x`. -/
theorem le_erfc_komatsu {x : ℝ} (hx : 0 ≤ x) :
    2 / (Real.sqrt Real.pi * (x + Real.sqrt (x ^ 2 + 2))) * Real.exp (-x ^ 2) ≤ erfc x :=
  (lt_erfc_komatsu hx).le

/-- **Komatsu's sharp upper bound for the complementary error function**: for every `x ≥ 0`,
`erfc x ≤ 2 / (√π * (x + √(x ^ 2 + 4 / π))) * exp (-x ^ 2)`. -/
theorem erfc_le_komatsu {x : ℝ} (hx : 0 ≤ x) :
    erfc x ≤ 2 / (Real.sqrt Real.pi * (x + Real.sqrt (x ^ 2 + 4 / Real.pi))) *
      Real.exp (-x ^ 2) := by
  set c : ℝ := 4 / Real.pi
  have hc_pos : 0 < c := by positivity
  have hc_gt1 : 1 < c := (one_lt_div Real.pi_pos).mpr Real.pi_lt_four
  have hc_lt2 : c < 2 := (div_lt_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
  set x₀ : ℝ := (c - 1) / Real.sqrt (2 - c)
  have hx₀_pos : 0 < x₀ := div_pos (sub_pos.mpr hc_gt1) (Real.sqrt_pos.mpr (sub_pos.mpr hc_lt2))
  let H : ℝ → ℝ := fun t ↦
    Real.exp (-t ^ 2) / (t + Real.sqrt (t ^ 2 + c)) - Real.sqrt Real.pi / 2 * erfc t
  have hderiv := hasDerivAt_komatsu_aux (c := c) hc_pos
  have hH_diff : Differentiable ℝ H := fun t ↦ (hderiv t).differentiableAt
  have hH0 : H 0 = 0 := by
    dsimp only [H, c]
    rw [zero_pow two_ne_zero, neg_zero, Real.exp_zero, zero_add, zero_add, erfc_zero, mul_one,
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']; ring
  have hsq_diff : ∀ t : ℝ,
      (t ^ 2 + c - 1) ^ 2 - (t * Real.sqrt (t ^ 2 + c)) ^ 2 = (2 - c) * (x₀ ^ 2 - t ^ 2) := by
    intro t; have h2c : 0 < 2 - c := sub_pos.mpr hc_lt2; dsimp only [x₀]
    rw [mul_pow, Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt h2c.le]
    field_simp [h2c.ne']; ring
  have hmono_left : MonotoneOn H (Icc 0 x₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x₀) hH_diff.continuous.continuousOn
      hH_diff.differentiableOn fun t ht ↦ ?_
    rw [interior_Icc] at ht; rw [(hderiv t).deriv]
    have hs_pos : 0 < Real.sqrt (t ^ 2 + c) := Real.sqrt_pos.mpr (by positivity)
    have hts_pos : 0 < t + Real.sqrt (t ^ 2 + c) :=
      neg_lt_iff_pos_add'.mp (Real.lt_sqrt_of_sq_lt (by rw [neg_sq]; linarith))
    have ht2 : t ^ 2 ≤ x₀ ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos ht.1, abs_of_pos hx₀_pos]; exact ht.2.le)
    have h1 : (t * Real.sqrt (t ^ 2 + c)) ^ 2 ≤ (t ^ 2 + c - 1) ^ 2 := by
      linarith [hsq_diff t, mul_nonneg (sub_nonneg.mpr hc_lt2.le) (sub_nonneg.mpr ht2)]
    have hnum_nn : 0 ≤ t ^ 2 + c - 1 - t * Real.sqrt (t ^ 2 + c) := by
      nlinarith [(by linarith [sq_nonneg t] : 0 ≤ t ^ 2 + c - 1), mul_nonneg ht.1.le hs_pos.le]
    positivity
  have hanti_right : AntitoneOn H (Ici x₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici x₀) hH_diff.continuous.continuousOn
      hH_diff.differentiableOn fun t ht ↦ ?_
    rw [interior_Ici] at ht; rw [(hderiv t).deriv]
    have hs_pos : 0 < Real.sqrt (t ^ 2 + c) := Real.sqrt_pos.mpr (by positivity)
    have hts_pos : 0 < t + Real.sqrt (t ^ 2 + c) :=
      neg_lt_iff_pos_add'.mp (Real.lt_sqrt_of_sq_lt (by rw [neg_sq]; linarith))
    have ht2 : x₀ ^ 2 ≤ t ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos hx₀_pos, abs_of_pos (hx₀_pos.trans ht)]; exact ht.le)
    have h1 : (t ^ 2 + c - 1) ^ 2 ≤ (t * Real.sqrt (t ^ 2 + c)) ^ 2 := by
      linarith [hsq_diff t,
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hc_lt2.le) (sub_nonpos.mpr ht2)]
    have hnum_np : t ^ 2 + c - 1 - t * Real.sqrt (t ^ 2 + c) ≤ 0 := by
      nlinarith [(by linarith [sq_nonneg t] : 0 ≤ t ^ 2 + c - 1),
        mul_nonneg (hx₀_pos.trans ht).le hs_pos.le]
    exact mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg hnum_np (by positivity)) (Real.exp_pos _).le
  have hHx : 0 ≤ H x := by
    rcases le_total x x₀ with hxx₀ | hx₀x
    · rw [← hH0]; exact hmono_left ⟨le_refl 0, hx₀_pos.le⟩ ⟨hx, hxx₀⟩ hx
    · exact le_of_tendsto (tendsto_komatsu_aux_atTop c)
        (eventually_atTop.mpr ⟨x, fun y hy ↦ hanti_right hx₀x (hx₀x.trans hy) hy⟩)
  dsimp only [H] at hHx
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hxs_pos : 0 < x + Real.sqrt (x ^ 2 + c) :=
    neg_lt_iff_pos_add'.mp (Real.lt_sqrt_of_sq_lt (by rw [neg_sq]; linarith))
  have hmul : 2 / Real.sqrt Real.pi * (Real.sqrt Real.pi / 2 * erfc x) ≤
      2 / Real.sqrt Real.pi * (Real.exp (-x ^ 2) / (x + Real.sqrt (x ^ 2 + c))) :=
    mul_le_mul_of_nonneg_left (sub_nonneg.mp hHx) (by positivity)
  exact le_trans (le_of_eq (by field_simp [hsqrt_pos.ne']))
    (le_trans hmul (le_of_eq (by field_simp [hsqrt_pos.ne', hxs_pos.ne'])))

end TauCeti.Real

namespace Complex

/-- The complex Gauss error function
`erf z = (2 / √π) * ∑' n : ℕ, (-1)^n * z^(2n + 1) / (n! * (2n + 1))`. -/
def erf (z : ℂ) : ℂ :=
  (2 / Real.sqrt Real.pi : ℂ) *
    ∑' n : ℕ, (-1 : ℂ) ^ n * z ^ (2 * n + 1) / ((n ! : ℂ) * (2 * n + 1 : ℂ))

/-- Defining Maclaurin series formula for `Complex.erf`. -/
theorem erf_def (z : ℂ) : erf z = (2 / Real.sqrt Real.pi : ℂ) *
    ∑' n : ℕ, (-1 : ℂ) ^ n * z ^ (2 * n + 1) / ((n ! : ℂ) * (2 * n + 1 : ℂ)) := (rfl)

/-- `Complex.erf` vanishes at the origin. -/
@[simp, grind =]
theorem erf_zero : erf 0 = 0 := by rw [erf_def, tsum_eq_single 0] <;> simp

/-- `Complex.erf` is odd on `ℂ`. -/
@[simp, grind =]
theorem erf_neg (z : ℂ) : erf (-z) = -erf z := by
  rw [erf_def, erf_def, ← mul_neg, ← tsum_neg]
  congr 1; refine tsum_congr fun n ↦ ?_
  have hpow : (-z) ^ (2 * n + 1) = -(z ^ (2 * n + 1)) := by
    rw [pow_succ, pow_mul, neg_sq, mul_neg, ← pow_mul, ← pow_succ]
  rw [hpow]; ring

/-- The Maclaurin series of `Complex.erf z` converges absolutely for every `z : ℂ`. -/
theorem summable_norm_erf_series (z : ℂ) :
    Summable (fun n : ℕ ↦ ‖(-1 : ℂ) ^ n * z ^ (2 * n + 1) / ((n ! : ℂ) * (2 * n + 1 : ℂ))‖) := by
  have hsum : Summable (fun n : ℕ ↦ ‖z‖ * (‖z‖ ^ 2) ^ n / (n ! : ℝ)) := by
    simpa [mul_div_assoc] using (Real.summable_pow_div_factorial (‖z‖ ^ 2)).mul_left ‖z‖
  refine hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
    norm_mul, Complex.norm_natCast, pow_succ', pow_mul]
  have h2n1 : (1 : ℝ) ≤ ‖(2 * (n : ℂ) + 1 : ℂ)‖ := by
    rw [show (2 * (n : ℂ) + 1 : ℂ) = ((2 * n + 1 : ℕ) : ℂ) by push_cast; ring,
      Complex.norm_natCast]
    exact_mod_cast Nat.succ_pos (2 * n)
  exact div_le_div_of_nonneg_left (by positivity)
    (Nat.cast_pos.mpr n.factorial_pos) (le_mul_of_one_le_right (by positivity) h2n1)

/-- Power-series representation of `Complex.erf z` for every `z : ℂ`. -/
theorem hasSum_erf (z : ℂ) :
    HasSum (fun n : ℕ ↦ (2 / Real.sqrt Real.pi : ℂ) *
      ((-1 : ℂ) ^ n * z ^ (2 * n + 1) / ((n ! : ℂ) * (2 * n + 1 : ℂ)))) (erf z) := by
  rw [erf_def]; exact (summable_norm_erf_series z).of_norm.hasSum.mul_left _

/-- Complex derivative of `Complex.erf`: `(d/dz) erf z = (2 / √π) * exp (-z ^ 2)`. -/
theorem hasDerivAt_erf (z : ℂ) :
    HasDerivAt erf ((2 / Real.sqrt Real.pi : ℂ) * Complex.exp (-z ^ 2)) z := by
  set R : ℝ := ‖z‖ + 1
  have hR : 0 < R := by positivity
  let g : ℕ → ℂ → ℂ := fun n w ↦ (-1 : ℂ) ^ n * w ^ (2 * n + 1) / ((n ! : ℂ) * (2 * n + 1 : ℂ))
  let g' : ℕ → ℂ → ℂ := fun n w ↦ (-w ^ 2) ^ n / (n ! : ℂ)
  have hg_deriv : ∀ (n : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) R → HasDerivAt (g n) (g' n w) w := by
    intro n w _; dsimp only [g, g']
    refine (((hasDerivAt_pow (2 * n + 1) w).const_mul ((-1 : ℂ) ^ n)).div_const
      ((n ! : ℂ) * (2 * n + 1 : ℂ))).congr_deriv ?_
    have hfac : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have h2n1 : (2 * (n : ℂ) + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * n)
    rw [show (-w ^ 2) ^ n = (-1 : ℂ) ^ n * w ^ (2 * n) by
      rw [show -w ^ 2 = (-1 : ℂ) * w ^ 2 by ring, mul_pow, ← pow_mul],
      show 2 * n + 1 - 1 = 2 * n from rfl]
    push_cast; field_simp [hfac, h2n1]
  have hg'_bound : ∀ (n : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) R →
      ‖g' n w‖ ≤ (R ^ 2) ^ n / (n ! : ℝ) := by
    intro n w hw; have hw_le : ‖w‖ ≤ R := (mem_ball_zero_iff.mp hw).le
    dsimp only [g']; rw [norm_div, norm_pow, norm_neg, norm_pow, Complex.norm_natCast]; gcongr
  have htsum := hasDerivAt_tsum_of_isPreconnected (Real.summable_pow_div_factorial (R ^ 2))
    Metric.isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected hg_deriv hg'_bound
    (Metric.mem_ball_self hR) (summable_norm_erf_series 0).of_norm (y := z) (by simp [R])
  have hexp : (∑' n : ℕ, g' n z) = Complex.exp (-z ^ 2) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  rw [hexp] at htsum; rw [funext erf_def]
  exact htsum.const_mul (2 / Real.sqrt Real.pi : ℂ)

/-- `deriv` form of the complex derivative of `Complex.erf`. -/
@[simp]
theorem deriv_erf : deriv erf = fun z : ℂ ↦ (2 / Real.sqrt Real.pi : ℂ) * Complex.exp (-z ^ 2) :=
  funext fun z ↦ (hasDerivAt_erf z).deriv

/-- `Complex.erf` is complex-differentiable on all of `ℂ`. -/
theorem differentiable_erf : Differentiable ℂ erf := fun z ↦ (hasDerivAt_erf z).differentiableAt

/-- `Complex.erf` is analytic at every point `z : ℂ`. -/
theorem analyticAt_erf (z : ℂ) : AnalyticAt ℂ erf z := differentiable_erf.analyticAt z

/-- `Complex.erf` is entire (`AnalyticOnNhd ℂ erf univ`). -/
theorem analyticOnNhd_erf : AnalyticOnNhd ℂ erf univ := fun z _ ↦ analyticAt_erf z

/-- On the real axis, `Complex.erf` agrees with `TauCeti.Real.erf`. -/
@[simp, grind =]
theorem erf_ofReal (x : ℝ) : erf (x : ℂ) = (TauCeti.Real.erf x : ℂ) := by
  let D : ℝ → ℂ := fun t ↦ erf (t : ℂ) - (TauCeti.Real.erf t : ℂ)
  have hD_deriv : ∀ t : ℝ, HasDerivAt D 0 t := fun t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ erf (u : ℂ))
        ((2 / Real.sqrt Real.pi * Real.exp (-t ^ 2) : ℝ) : ℂ) t :=
      (hasDerivAt_erf (t : ℂ)).comp_ofReal.congr_deriv (by
        rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_exp,
          Complex.ofReal_neg, Complex.ofReal_pow])
    simpa [D] using h1.fun_sub (TauCeti.Real.hasDerivAt_erf t).ofReal_comp
  have hD_eq := is_const_of_deriv_eq_zero (fun t ↦ (hD_deriv t).differentiableAt)
    (fun t ↦ (hD_deriv t).deriv) x 0
  rw [show D 0 = 0 by simp [D]] at hD_eq
  exact sub_eq_zero.mp hD_eq

private lemma norm_erf_sub_erf_of_pos {A : ℝ} (hA : 0 < A) :
    ‖erf ((A : ℂ) - Complex.I * (A : ℂ)) - erf (A : ℂ)‖ ≤ 2 / (Real.sqrt Real.pi * A) := by
  let γ : ℝ → ℂ := fun u ↦ (A : ℂ) - Complex.I * (u : ℂ)
  let f : ℝ → ℂ := fun u ↦ erf (γ u)
  let f' : ℝ → ℂ := fun u ↦ -Complex.I * (2 / Real.sqrt Real.pi : ℂ) * Complex.exp (-γ u ^ 2)
  have hf_deriv : ∀ u ∈ uIcc (0 : ℝ) A, HasDerivAt f (f' u) u := fun u _ ↦ by
    have hγ : HasDerivAt γ (-Complex.I) u := by
      simpa [γ] using
        ((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul Complex.I).const_sub (A : ℂ)
    exact ((hasDerivAt_erf (γ u)).comp u hγ).congr_deriv (by dsimp only [f']; ring)
  have hf'_cont : Continuous f' := by dsimp only [f', γ]; fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hf_deriv
    (hf'_cont.intervalIntegrable (μ := volume) 0 A)
  have hMaj_cont : Continuous (fun u : ℝ ↦ 2 / Real.sqrt Real.pi * Real.exp (-A ^ 2 + A * u)) := by
    fun_prop
  have hbound : ∀ u ∈ Ioc (0 : ℝ) A,
      ‖f' u‖ ≤ 2 / Real.sqrt Real.pi * Real.exp (-A ^ 2 + A * u) := by
    intro u hu; dsimp only [f', γ]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
      show (2 / Real.sqrt Real.pi : ℂ) = ((2 / Real.sqrt Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg (by positivity), Complex.norm_exp]
    have hsq : -((A : ℂ) - Complex.I * (u : ℂ)) ^ 2 =
        ((u ^ 2 - A ^ 2 : ℝ) : ℂ) + ((2 * A * u : ℝ) : ℂ) * Complex.I := by
      push_cast; rw [show Complex.I * (u : ℂ) = (u : ℂ) * Complex.I by ring]
      linear_combination (-(u : ℂ) ^ 2) * Complex.I_sq
    rw [hsq, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
      neg_zero, add_zero]
    have huA : u ^ 2 ≤ A * u := by nlinarith [hu.1, hu.2]
    gcongr; linarith
  have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hA.le
    (Eventually.of_forall hbound) (hMaj_cont.intervalIntegrable (μ := volume) 0 A)
  have hMaj_deriv : ∀ u ∈ uIcc (0 : ℝ) A,
      HasDerivAt (fun t : ℝ ↦ 2 / (Real.sqrt Real.pi * A) * Real.exp (-A ^ 2 + A * t))
        (2 / Real.sqrt Real.pi * Real.exp (-A ^ 2 + A * u)) u := fun u _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -A ^ 2 + A * t) A u := by
      simpa using ((hasDerivAt_id u).const_mul A).const_add (-A ^ 2)
    exact (h1.exp.const_mul (2 / (Real.sqrt Real.pi * A))).congr_deriv (by field_simp [hA.ne'])
  have hMaj_eval := intervalIntegral.integral_eq_sub_of_hasDerivAt hMaj_deriv
    (hMaj_cont.intervalIntegrable (μ := volume) 0 A)
  rw [show -A ^ 2 + A * A = 0 by ring, show -A ^ 2 + A * 0 = -A ^ 2 by ring,
    Real.exp_zero, mul_one] at hMaj_eval
  rw [hftc, show f A - f 0 = erf ((A : ℂ) - Complex.I * (A : ℂ)) - erf (A : ℂ) by simp [f, γ],
    hMaj_eval] at hnorm_int
  exact hnorm_int.trans
    (sub_le_self _ (by positivity : 0 ≤ 2 / (Real.sqrt Real.pi * A) * Real.exp (-A ^ 2)))

end Complex

namespace Real

/-- The Fresnel cosine integral `C(x) = ∫ t in 0..x, cos (π / 2 * t ^ 2)`. -/
def fresnelC (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, Real.cos (Real.pi / 2 * t ^ 2)

/-- The Fresnel sine integral `S(x) = ∫ t in 0..x, sin (π / 2 * t ^ 2)`. -/
def fresnelS (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, Real.sin (Real.pi / 2 * t ^ 2)

/-- Defining integral formula for `Real.fresnelC`. -/
theorem fresnelC_def (x : ℝ) :
    fresnelC x = ∫ t in (0 : ℝ)..x, Real.cos (Real.pi / 2 * t ^ 2) := (rfl)

/-- Defining integral formula for `Real.fresnelS`. -/
theorem fresnelS_def (x : ℝ) :
    fresnelS x = ∫ t in (0 : ℝ)..x, Real.sin (Real.pi / 2 * t ^ 2) := (rfl)

/-- `Real.fresnelC` vanishes at `0`. -/
@[simp, grind =] theorem fresnelC_zero : fresnelC 0 = 0 := by simp [fresnelC_def]

/-- `Real.fresnelS` vanishes at `0`. -/
@[simp, grind =] theorem fresnelS_zero : fresnelS 0 = 0 := by simp [fresnelS_def]

/-- `Real.fresnelC` is odd on `ℝ`. -/
@[simp, grind =]
theorem fresnelC_neg (x : ℝ) : fresnelC (-x) = -fresnelC x := by
  have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x)
    fun t : ℝ ↦ Real.cos (Real.pi / 2 * t ^ 2)
  simp only [neg_sq, neg_zero] at h
  rw [fresnelC_def, fresnelC_def, h, intervalIntegral.integral_symm]

/-- `Real.fresnelS` is odd on `ℝ`. -/
@[simp, grind =]
theorem fresnelS_neg (x : ℝ) : fresnelS (-x) = -fresnelS x := by
  have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x)
    fun t : ℝ ↦ Real.sin (Real.pi / 2 * t ^ 2)
  simp only [neg_sq, neg_zero] at h
  rw [fresnelS_def, fresnelS_def, h, intervalIntegral.integral_symm]

/-- Derivative of the Fresnel cosine integral: `C'(x) = cos (π / 2 * x ^ 2)`. -/
theorem hasDerivAt_fresnelC (x : ℝ) :
    HasDerivAt fresnelC (Real.cos (Real.pi / 2 * x ^ 2)) x :=
  ((by fun_prop : Continuous fun t : ℝ ↦ Real.cos (Real.pi / 2 * t ^ 2)).integral_hasStrictDerivAt
    0 x).hasDerivAt

/-- Derivative of the Fresnel sine integral: `S'(x) = sin (π / 2 * x ^ 2)`. -/
theorem hasDerivAt_fresnelS (x : ℝ) :
    HasDerivAt fresnelS (Real.sin (Real.pi / 2 * x ^ 2)) x :=
  ((by fun_prop : Continuous fun t : ℝ ↦ Real.sin (Real.pi / 2 * t ^ 2)).integral_hasStrictDerivAt
    0 x).hasDerivAt

/-- `deriv` form of the derivative of `Real.fresnelC`. -/
@[simp]
theorem deriv_fresnelC : deriv fresnelC = fun x : ℝ ↦ Real.cos (Real.pi / 2 * x ^ 2) :=
  funext fun x ↦ (hasDerivAt_fresnelC x).deriv

/-- `deriv` form of the derivative of `Real.fresnelS`. -/
@[simp]
theorem deriv_fresnelS : deriv fresnelS = fun x : ℝ ↦ Real.sin (Real.pi / 2 * x ^ 2) :=
  funext fun x ↦ (hasDerivAt_fresnelS x).deriv

/-- `Real.fresnelC` is differentiable on `ℝ`. -/
theorem differentiable_fresnelC : Differentiable ℝ fresnelC := fun x ↦
  (hasDerivAt_fresnelC x).differentiableAt

/-- `Real.fresnelS` is differentiable on `ℝ`. -/
theorem differentiable_fresnelS : Differentiable ℝ fresnelS := fun x ↦
  (hasDerivAt_fresnelS x).differentiableAt

/-- `Real.fresnelC` is continuous on `ℝ`. -/
@[fun_prop] theorem continuous_fresnelC : Continuous fresnelC := differentiable_fresnelC.continuous

/-- `Real.fresnelS` is continuous on `ℝ`. -/
@[fun_prop] theorem continuous_fresnelS : Continuous fresnelS := differentiable_fresnelS.continuous

/-- `Real.fresnelC` is infinitely differentiable (`C^∞`) on `ℝ`. -/
theorem contDiff_fresnelC : ContDiff ℝ ∞ fresnelC := by
  rw [contDiff_infty_iff_deriv]; exact ⟨differentiable_fresnelC, by rw [deriv_fresnelC]; fun_prop⟩

/-- `Real.fresnelS` is infinitely differentiable (`C^∞`) on `ℝ`. -/
theorem contDiff_fresnelS : ContDiff ℝ ∞ fresnelS := by
  rw [contDiff_infty_iff_deriv]; exact ⟨differentiable_fresnelS, by rw [deriv_fresnelS]; fun_prop⟩

/-- **Complex error-function representation of the Fresnel integrals**: for every `x : ℝ`,
`C(x) + i * S(x) = (1 + i) / 2 * Complex.erf (√π / 2 * (1 - i) * x)`. -/
theorem fresnelC_add_im_fresnelS_eq_erf (x : ℝ) :
    (fresnelC x : ℂ) + Complex.I * (fresnelS x : ℂ) =
      (1 + Complex.I) / 2 *
        Complex.erf ((Real.sqrt Real.pi / 2 : ℂ) * (1 - Complex.I) * (x : ℂ)) := by
  set w : ℂ := (Real.sqrt Real.pi / 2 : ℂ) * (1 - Complex.I)
  have hw_sq : -w ^ 2 = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    dsimp only [w]
    have hsq : ((Real.sqrt Real.pi : ℝ) : ℂ) ^ 2 = (Real.pi : ℂ) := by
      exact_mod_cast Real.sq_sqrt Real.pi_pos.le
    rw [mul_pow, div_pow, hsq, sub_sq, one_pow, mul_one, Complex.I_sq]; push_cast; ring
  have hw_coeff : (1 + Complex.I) / 2 * (2 / Real.sqrt Real.pi : ℂ) * w = 1 := by
    dsimp only [w]
    have hpi_ne : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    rw [show (1 + Complex.I) / 2 * (2 / Real.sqrt Real.pi : ℂ) *
          ((Real.sqrt Real.pi / 2 : ℂ) * (1 - Complex.I)) =
        ((Real.sqrt Real.pi : ℝ) : ℂ) / ((Real.sqrt Real.pi : ℝ) : ℂ) *
          ((1 - Complex.I ^ 2) / 2) by ring, div_self hpi_ne, Complex.I_sq]
    ring
  let D : ℝ → ℂ := fun t ↦ ((fresnelC t : ℂ) + Complex.I * (fresnelS t : ℂ)) -
    (1 + Complex.I) / 2 * Complex.erf (w * (t : ℂ))
  have hD_deriv : ∀ t : ℝ, HasDerivAt D 0 t := fun t ↦ by
    have hL : HasDerivAt (fun u : ℝ ↦ (fresnelC u : ℂ) + Complex.I * (fresnelS u : ℂ))
        (Complex.exp (((Real.pi / 2 * t ^ 2 : ℝ) : ℂ) * Complex.I)) t :=
      ((hasDerivAt_fresnelC t).ofReal_comp.fun_add
        (((hasDerivAt_fresnelS t).ofReal_comp).const_mul Complex.I)).congr_deriv (by
          rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin, mul_comm Complex.I])
    have hlin : HasDerivAt (fun u : ℝ ↦ w * (u : ℂ)) w t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul w
    have hR : HasDerivAt (fun u : ℝ ↦ (1 + Complex.I) / 2 * Complex.erf (w * (u : ℂ)))
        (Complex.exp (((Real.pi / 2 * t ^ 2 : ℝ) : ℂ) * Complex.I)) t := by
      refine (((Complex.hasDerivAt_erf (w * (t : ℂ))).comp t hlin).const_mul
        ((1 + Complex.I) / 2)).congr_deriv ?_
      rw [show -(w * (t : ℂ)) ^ 2 = ((Real.pi / 2 * t ^ 2 : ℝ) : ℂ) * Complex.I by
        rw [show -(w * (t : ℂ)) ^ 2 = (-w ^ 2) * (t : ℂ) ^ 2 by ring, hw_sq]; push_cast; ring]
      linear_combination Complex.exp (((Real.pi / 2 * t ^ 2 : ℝ) : ℂ) * Complex.I) * hw_coeff
    simpa [D] using hL.fun_sub hR
  have hD_eq := is_const_of_deriv_eq_zero (fun t ↦ (hD_deriv t).differentiableAt)
    (fun t ↦ (hD_deriv t).deriv) x 0
  rw [show D 0 = 0 by simp [D]] at hD_eq
  exact sub_eq_zero.mp hD_eq

private lemma tendsto_fresnelC_add_im_fresnelS_atTop :
    Tendsto (fun x : ℝ ↦ (fresnelC x : ℂ) + Complex.I * (fresnelS x : ℂ))
      atTop (𝓝 ((1 + Complex.I) / 2)) := by
  have hpi_pos : 0 < Real.sqrt Real.pi / 2 := by positivity
  have hA_top : Tendsto (fun x : ℝ ↦ Real.sqrt Real.pi / 2 * x) atTop atTop :=
    tendsto_id.const_mul_atTop hpi_pos
  have hmaj_zero : Tendsto (fun x : ℝ ↦ 4 / (Real.pi * x)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (4 : ℝ))).div_atTop (tendsto_id.const_mul_atTop Real.pi_pos)
  have hdiff_zero : Tendsto (fun x : ℝ ↦
      Complex.erf ((Real.sqrt Real.pi / 2 : ℂ) * (1 - Complex.I) * (x : ℂ)) -
        Complex.erf ((Real.sqrt Real.pi / 2 * x : ℝ) : ℂ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hmaj_zero
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    set A : ℝ := Real.sqrt Real.pi / 2 * x
    have hA : 0 < A := mul_pos hpi_pos hx
    rw [show (Real.sqrt Real.pi / 2 : ℂ) * (1 - Complex.I) * (x : ℂ) =
      (A : ℂ) - Complex.I * (A : ℂ) by dsimp only [A]; push_cast; ring]
    refine (Complex.norm_erf_sub_erf_of_pos hA).trans_eq ?_
    dsimp only [A]
    have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne', hx.ne']
    linear_combination -4 * hsq
  have hreal_one : Tendsto (fun x : ℝ ↦ Complex.erf ((Real.sqrt Real.pi / 2 * x : ℝ) : ℂ))
      atTop (𝓝 1) := by
    simp_rw [Complex.erf_ofReal]
    exact (Complex.continuous_ofReal.tendsto 1).comp
      (TauCeti.Real.tendsto_erf_atTop.comp hA_top)
  have herf_one : Tendsto (fun x : ℝ ↦
      Complex.erf ((Real.sqrt Real.pi / 2 : ℂ) * (1 - Complex.I) * (x : ℂ))) atTop (𝓝 1) := by
    have h := hdiff_zero.add hreal_one; rw [zero_add] at h
    exact h.congr fun x ↦ sub_add_cancel _ _
  have hmul := herf_one.const_mul ((1 + Complex.I) / 2); rw [mul_one] at hmul
  exact hmul.congr fun x ↦ (fresnelC_add_im_fresnelS_eq_erf x).symm

/-- **Euler–Fresnel cosine integral limit at `+∞`**: `lim_{x → +∞} C(x) = 1 / 2`. -/
theorem tendsto_fresnelC_atTop : Tendsto fresnelC atTop (𝓝 (1 / 2)) := by
  have h := (Complex.continuous_re.tendsto _).comp tendsto_fresnelC_add_im_fresnelS_atTop
  rw [show ((1 + Complex.I) / 2).re = 1 / 2 by norm_num] at h; exact h.congr fun x ↦ by simp

/-- **Euler–Fresnel sine integral limit at `+∞`**: `lim_{x → +∞} S(x) = 1 / 2`. -/
theorem tendsto_fresnelS_atTop : Tendsto fresnelS atTop (𝓝 (1 / 2)) := by
  have h := (Complex.continuous_im.tendsto _).comp tendsto_fresnelC_add_im_fresnelS_atTop
  rw [show ((1 + Complex.I) / 2).im = 1 / 2 by norm_num] at h; exact h.congr fun x ↦ by simp

/-- **Euler–Fresnel cosine integral limit at `-∞`**: `lim_{x → -∞} C(x) = -1 / 2`. -/
theorem tendsto_fresnelC_atBot : Tendsto fresnelC atBot (𝓝 (-1 / 2)) := by
  have h := (tendsto_fresnelC_atTop.comp tendsto_neg_atBot_atTop).neg; rw [neg_div'] at h
  exact h.congr fun x ↦ by simp [Function.comp_apply, fresnelC_neg]

/-- **Euler–Fresnel sine integral limit at `-∞`**: `lim_{x → -∞} S(x) = -1 / 2`. -/
theorem tendsto_fresnelS_atBot : Tendsto fresnelS atBot (𝓝 (-1 / 2)) := by
  have h := (tendsto_fresnelS_atTop.comp tendsto_neg_atBot_atTop).neg; rw [neg_div'] at h
  exact h.congr fun x ↦ by simp [Function.comp_apply, fresnelS_neg]

end Real
