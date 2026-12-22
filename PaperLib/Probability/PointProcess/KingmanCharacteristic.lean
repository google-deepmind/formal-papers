module

public import TauCeti.Probability.PointProcess.Poisson.Basic

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.PointProcess.Poisson.Laplace

/-!
# Kingman's Integrability Criterion and Complex Characteristic Functionals

Develops right-half-plane exponential Taylor remainder bounds, proves Kingman's sharp almost-sure
integrability characterization `(∀ᵐ ω ∂P, Integrable f (N ω)) ↔ Integrable (min ‖f ·‖ 1) Λ` for
Poisson random measures with arbitrary intensity `Λ` alongside a heavy-tailed witness separating it
from `L¹(Λ)`, and establishes right-half-plane Laplace–Fourier and Lévy–Khintchine characteristic
functionals for Poisson linear functionals and finite set-count linear combinations.

## Main declarations

- `Complex.norm_one_sub_exp_neg_le_min`, `Complex.norm_exp_neg_sub_one_add_le_min`,
  `Real.min_le_two_mul_one_sub_exp_neg`: right-half-plane exponential Taylor remainder bounds.
- `TauCeti.Probability.IsPoissonRandomMeasure.ae_integrable_norm_iff`,
  `TauCeti.Probability.exists_ae_integrable_and_not_integrable_intensity_real`: Kingman's
  almost-sure integrability criterion without `[SigmaFinite Λ]` and heavy-tail separation witness.
- `TauCeti.Probability.IsPoissonRandomMeasure.complex_laplace_eq`,
  `TauCeti.Probability.IsPoissonRandomMeasure.charFun_integral_eq`,
  `TauCeti.Probability.IsPoissonRandomMeasure.compensated_charFun_integral_eq`,
  `TauCeti.Probability.IsPoissonRandomMeasure.complex_campbell_finset_indicator_eq`:
  Laplace–Fourier, Lévy–Khintchine characteristic, and finite set-count Campbell formulas.

## References

* Mohammad Taha Shah, Gourab Ghatak, Shobha Sundar Ram, *Fine Grained Analysis and Optimization
  of Large Scale Automotive Radar Networks*, arXiv:2412.00441 (2024) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Right-half-plane complex and real exponential Taylor bounds -/

namespace Complex

/-- For every complex number `z` in the closed right half-plane `0 ≤ z.re`, `‖exp (-z)‖ ≤ 1`. -/
theorem norm_exp_neg_le_one {z : ℂ} (hz : 0 ≤ z.re) : ‖Complex.exp (-z)‖ ≤ 1 := by
  rw [Complex.norm_exp, neg_re, Real.exp_le_one_iff]; linarith

/-- For every `z : ℂ` with `0 ≤ z.re`, `‖1 - exp (-z)‖ ≤ 2`. -/
theorem norm_one_sub_exp_neg_le_two {z : ℂ} (hz : 0 ≤ z.re) : ‖1 - Complex.exp (-z)‖ ≤ 2 :=
  (norm_sub_le _ _).trans <| by rw [norm_one]; linarith [norm_exp_neg_le_one hz]

private lemma hasDerivAt_cexp_neg_ofReal_mul (z : ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Complex.exp (-(u : ℂ) * z)) (-z * Complex.exp (-(t : ℂ) * z)) t := by
  have hlin : HasDerivAt (fun u : ℝ ↦ -(u : ℂ) * z) (-z) t := by
    simpa using (ofRealCLM.hasDerivAt (x := t)).neg.mul_const z
  simpa [mul_comm] using hlin.cexp

/-- First-order Taylor bound on the closed right half-plane: `‖1 - exp (-z)‖ ≤ ‖z‖`. -/
theorem norm_one_sub_exp_neg_le_norm {z : ℂ} (hz : 0 ≤ z.re) : ‖1 - Complex.exp (-z)‖ ≤ ‖z‖ := by
  let φ : ℝ → ℂ := fun t ↦ 1 - Complex.exp (-(t : ℂ) * z)
  let φ' : ℝ → ℂ := fun t ↦ z * Complex.exp (-(t : ℂ) * z)
  have hφ_deriv (t : ℝ) : HasDerivAt φ (φ' t) t :=
    ((hasDerivAt_const t (1 : ℂ)).sub (hasDerivAt_cexp_neg_ofReal_mul z t)).congr_deriv
      (by simp only [φ']; ring)
  have hφ_cont : ContinuousOn φ (Icc 0 1) :=
    fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt
  have hB_deriv (t : ℝ) : HasDerivAt (fun u : ℝ ↦ ‖z‖ * u) ‖z‖ t := by
    simpa using (hasDerivAt_id t).const_mul ‖z‖
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖φ' t‖ ≤ ‖z‖ := fun t ht ↦ by
    simp only [φ', norm_mul]
    have htre : 0 ≤ ((t : ℂ) * z).re := by rw [re_ofReal_mul]; exact mul_nonneg ht.1 hz
    exact mul_le_of_le_one_right (norm_nonneg z) (neg_mul (t : ℂ) z ▸ norm_exp_neg_le_one htre)
  simpa [φ] using image_norm_le_of_norm_deriv_right_le_deriv_boundary hφ_cont
    (fun t _ ↦ (hφ_deriv t).hasDerivWithinAt) (by simp [φ]) hB_deriv hbound
    (right_mem_Icc.mpr zero_le_one)

/-- Combined first-order bound: `‖1 - exp (-z)‖ ≤ min ‖z‖ 2` for `0 ≤ z.re`. -/
theorem norm_one_sub_exp_neg_le_min {z : ℂ} (hz : 0 ≤ z.re) : ‖1 - Complex.exp (-z)‖ ≤ min ‖z‖ 2 :=
  le_min (norm_one_sub_exp_neg_le_norm hz) (norm_one_sub_exp_neg_le_two hz)

/-- Symmetric first-order bound: `‖exp (-z) - 1‖ ≤ min ‖z‖ 2` for `0 ≤ z.re`. -/
theorem norm_exp_neg_sub_one_le_min {z : ℂ} (hz : 0 ≤ z.re) : ‖Complex.exp (-z) - 1‖ ≤ min ‖z‖ 2 :=
  neg_sub (1 : ℂ) (Complex.exp (-z)) ▸ norm_neg (1 - Complex.exp (-z)) ▸
    norm_one_sub_exp_neg_le_min hz

/-- Quadratic Taylor remainder bound: `‖exp (-z) - 1 + z‖ ≤ ‖z‖ ^ 2 / 2` for `0 ≤ z.re`. -/
theorem norm_exp_neg_sub_one_add_le_half_norm_sq {z : ℂ} (hz : 0 ≤ z.re) :
    ‖Complex.exp (-z) - 1 + z‖ ≤ ‖z‖ ^ 2 / 2 := by
  let ψ : ℝ → ℂ := fun t ↦ Complex.exp (-(t : ℂ) * z) - 1 + (t : ℂ) * z
  let ψ' : ℝ → ℂ := fun t ↦ z * (1 - Complex.exp (-(t : ℂ) * z))
  have hψ_deriv (t : ℝ) : HasDerivAt ψ (ψ' t) t := by
    have hlin : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * z) z t := by
      simpa using (ofRealCLM.hasDerivAt (x := t)).mul_const z
    exact (((hasDerivAt_cexp_neg_ofReal_mul z t).sub_const 1).add hlin).congr_deriv
      (by simp only [ψ']; ring)
  have hψ_cont : ContinuousOn ψ (Icc 0 1) :=
    fun t _ ↦ (hψ_deriv t).continuousAt.continuousWithinAt
  have hB_deriv (t : ℝ) : HasDerivAt (fun u : ℝ ↦ (‖z‖ ^ 2 / 2) * u ^ 2) (‖z‖ ^ 2 * t) t :=
    ((hasDerivAt_pow 2 t).const_mul (‖z‖ ^ 2 / 2)).congr_deriv (by ring)
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖ψ' t‖ ≤ ‖z‖ ^ 2 * t := fun t ht ↦ by
    simp only [ψ', norm_mul]
    have htre : 0 ≤ ((t : ℂ) * z).re := by rw [re_ofReal_mul]; exact mul_nonneg ht.1 hz
    have hsub : ‖1 - Complex.exp (-(t : ℂ) * z)‖ ≤ ‖(t : ℂ) * z‖ :=
      neg_mul (t : ℂ) z ▸ norm_one_sub_exp_neg_le_norm htre
    calc ‖z‖ * ‖1 - Complex.exp (-(t : ℂ) * z)‖ ≤ ‖z‖ * ‖(t : ℂ) * z‖ := by gcongr
      _ = ‖z‖ ^ 2 * t := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]; ring
  simpa [ψ] using image_norm_le_of_norm_deriv_right_le_deriv_boundary hψ_cont
    (fun t _ ↦ (hψ_deriv t).hasDerivWithinAt) (by simp [ψ]) hB_deriv hbound
    (right_mem_Icc.mpr zero_le_one)

/-- Linear remainder bound: `‖exp (-z) - 1 + z‖ ≤ 2 * ‖z‖` for `0 ≤ z.re`. -/
theorem norm_exp_neg_sub_one_add_le_two_mul_norm {z : ℂ} (hz : 0 ≤ z.re) :
    ‖Complex.exp (-z) - 1 + z‖ ≤ 2 * ‖z‖ :=
  (norm_add_le _ _).trans <| by
    have h1 : ‖Complex.exp (-z) - 1‖ ≤ ‖z‖ := by
      rw [← norm_neg, neg_sub]; exact norm_one_sub_exp_neg_le_norm hz
    linarith

/-- Combined second-order bound: `‖exp (-z) - 1 + z‖ ≤ min (‖z‖ ^ 2 / 2) (2 * ‖z‖)`. -/
theorem norm_exp_neg_sub_one_add_le_min {z : ℂ} (hz : 0 ≤ z.re) :
    ‖Complex.exp (-z) - 1 + z‖ ≤ min (‖z‖ ^ 2 / 2) (2 * ‖z‖) :=
  le_min (norm_exp_neg_sub_one_add_le_half_norm_sq hz)
    (norm_exp_neg_sub_one_add_le_two_mul_norm hz)

end Complex

namespace Real

/-- For every `x ≥ 0`, `0 ≤ 1 - exp (-x)`. -/
theorem one_sub_exp_neg_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ 1 - Real.exp (-x) := by
  rw [sub_nonneg, exp_le_one_iff]; linarith

/-- For every `x : ℝ`, `1 - exp (-x) ≤ x`. -/
theorem one_sub_exp_neg_le_self (x : ℝ) : 1 - Real.exp (-x) ≤ x := by linarith [add_one_le_exp (-x)]

/-- For every `x : ℝ`, `1 - exp (-x) ≤ 1`. -/
theorem one_sub_exp_neg_le_one (x : ℝ) : 1 - Real.exp (-x) ≤ 1 := by linarith [exp_pos (-x)]

/-- For every `x : ℝ`, `1 - exp (-x) ≤ min x 1`. -/
theorem one_sub_exp_neg_le_min (x : ℝ) : 1 - Real.exp (-x) ≤ min x 1 :=
  le_min (one_sub_exp_neg_le_self x) (one_sub_exp_neg_le_one x)

/-- Lower comparison: `min x 1 ≤ 2 * (1 - exp (-x))` for every `x ≥ 0`. -/
theorem min_le_two_mul_one_sub_exp_neg {x : ℝ} (hx : 0 ≤ x) :
    min x 1 ≤ 2 * (1 - Real.exp (-x)) := by
  have hinv : Real.exp (-x) * (1 + x) ≤ 1 := by
    rw [Real.exp_neg]; exact (inv_mul_le_iff₀ (Real.exp_pos x)).mpr (by linarith [add_one_le_exp x])
  by_cases hx1 : x ≤ 1
  · exact (min_le_left x 1).trans (by nlinarith [Real.exp_pos (-x)])
  · exact (min_le_right x 1).trans (by nlinarith [Real.exp_pos (-x)])

end Real

/-! ### Truncated-norm and Lévy–Khintchine integrability lemmas -/

namespace MeasureTheory

section TruncatedIntegrability

variable {X : Type*} [MeasurableSpace X] {Λ : Measure X}

/-- `min ‖g x‖ 1 ∈ L¹(Λ)` iff both `min |(g x).re| 1 ∈ L¹(Λ)` and `min |(g x).im| 1 ∈ L¹(Λ)`. -/
theorem integrable_min_norm_complex_iff {g : X → ℂ} (hg : Measurable g) :
    Integrable (fun x ↦ min ‖g x‖ 1) Λ ↔
      Integrable (fun x ↦ min |(g x).re| 1) Λ ∧ Integrable (fun x ↦ min |(g x).im| 1) Λ := by
  refine ⟨fun h ↦ ⟨h.mono' (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (le_min (abs_nonneg _) zero_le_one)]
      exact min_le_min_right 1 (Complex.abs_re_le_norm (g x))),
    h.mono' (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (le_min (abs_nonneg _) zero_le_one)]
      exact min_le_min_right 1 (Complex.abs_im_le_norm (g x)))⟩, ?_⟩
  · rintro ⟨hre, him⟩
    refine (hre.add him).mono' (hg.norm.min measurable_const).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (le_min (norm_nonneg _) zero_le_one)]
    have hnorm := Complex.norm_le_abs_re_add_abs_im (g x)
    rcases le_total |(g x).re| 1 with h1 | h1 <;> rcases le_total |(g x).im| 1 with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2]; exact (min_le_left _ _).trans hnorm
    · rw [min_eq_left h1, min_eq_right h2]; linarith [min_le_right ‖g x‖ 1, abs_nonneg (g x).re]
    · rw [min_eq_right h1, min_eq_left h2]; linarith [min_le_right ‖g x‖ 1, abs_nonneg (g x).im]
    · rw [min_eq_right h1, min_eq_right h2]; linarith [min_le_right ‖g x‖ 1]

/-- If `0 ≤ (g x).re` and `min ‖g x‖ 1 ∈ L¹(Λ)`, then `1 - exp (-g ·) ∈ L¹(Λ)`. -/
theorem integrable_one_sub_cexp_neg_of_integrable_min {g : X → ℂ} (hg : Measurable g)
    (hg_re : ∀ x, 0 ≤ (g x).re) (hg_int : Integrable (fun x ↦ min ‖g x‖ 1) Λ) :
    Integrable (fun x ↦ 1 - Complex.exp (-g x)) Λ := by
  refine (hg_int.const_mul 2).mono' (measurable_const.sub hg.neg.cexp).aestronglyMeasurable
    (ae_of_all _ fun x ↦ (Complex.norm_one_sub_exp_neg_le_min (hg_re x)).trans ?_)
  rcases le_total ‖g x‖ 1 with hle | hge
  · rw [min_eq_left hle]; exact (min_le_left _ _).trans (by linarith [norm_nonneg (g x)])
  · rw [min_eq_right hge]; exact (min_le_right _ _).trans (by norm_num)

/-- If `0 ≤ (g x).re` and `min ‖g x‖ 1 ∈ L¹(Λ)`, then `exp (-g ·) - 1 ∈ L¹(Λ)`. -/
theorem integrable_cexp_neg_sub_one_of_integrable_min {g : X → ℂ} (hg : Measurable g)
    (hg_re : ∀ x, 0 ≤ (g x).re) (hg_int : Integrable (fun x ↦ min ‖g x‖ 1) Λ) :
    Integrable (fun x ↦ Complex.exp (-g x) - 1) Λ :=
  (integrable_one_sub_cexp_neg_of_integrable_min hg hg_re hg_int).neg.congr
    (ae_of_all _ fun x ↦ by dsimp only [Pi.neg_apply]; ring)

/-- If `0 ≤ f x` and `min |f x| 1 ∈ L¹(Λ)`, then `1 - exp (-f ·) ∈ L¹(Λ)`. -/
theorem integrable_one_sub_exp_neg_of_integrable_min {f : X → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf_int : Integrable (fun x ↦ min |f x| 1) Λ) :
    Integrable (fun x ↦ 1 - Real.exp (-f x)) Λ :=
  hf_int.mono' (measurable_const.sub hf.neg.exp).aestronglyMeasurable (ae_of_all _ fun x ↦ by
    rw [Real.norm_of_nonneg (Real.one_sub_exp_neg_nonneg (hf0 x)), abs_of_nonneg (hf0 x)]
    exact Real.one_sub_exp_neg_le_min (f x))

/-- If `min (f x ^ 2) |f x| ∈ L¹(Λ)`, then `exp (I * f ·) - 1 - I * f · ∈ L¹(Λ)`. -/
theorem integrable_cexp_I_sub_one_sub_I_of_integrable_min_sq {f : X → ℝ} (hf : Measurable f)
    (hf_int : Integrable (fun x ↦ min (f x ^ 2) |f x|) Λ) :
    Integrable (fun x ↦ Complex.exp (Complex.I * (f x : ℂ)) - 1 - Complex.I * (f x : ℂ)) Λ := by
  refine (hf_int.const_mul 2).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  have hz_re : 0 ≤ (-Complex.I * (f x : ℂ)).re := by simp
  have hz_norm : ‖-Complex.I * (f x : ℂ)‖ = |f x| := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hrem := Complex.norm_exp_neg_sub_one_add_le_min hz_re
  have heq : Complex.exp (-(-Complex.I * (f x : ℂ))) - 1 + (-Complex.I * (f x : ℂ)) =
      Complex.exp (Complex.I * (f x : ℂ)) - 1 - Complex.I * (f x : ℂ) := by ring_nf
  rw [heq, hz_norm, sq_abs] at hrem
  refine hrem.trans ?_
  rcases le_total (f x ^ 2) |f x| with hle | hge
  · rw [min_eq_left hle]; exact (min_le_left _ _).trans (by linarith [sq_nonneg (f x)])
  · rw [min_eq_right hge]; exact min_le_right _ _

private lemma integrable_min_norm_finset_sum {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) {F : ι → X → E} (hF_meas : ∀ i ∈ s, StronglyMeasurable (F i))
    (hF_int : ∀ i ∈ s, Integrable (fun x ↦ min ‖F i x‖ 1) Λ) :
    Integrable (fun x ↦ min ‖∑ i ∈ s, F i x‖ 1) Λ := by
  refine (integrable_finsetSum s hF_int).mono'
    ((Finset.stronglyMeasurable_fun_sum s hF_meas).norm.measurable.min
      measurable_const).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (le_min (norm_nonneg _) zero_le_one)]
  by_cases h1 : ∀ i ∈ s, ‖F i x‖ ≤ 1
  · exact (min_le_left _ _).trans ((norm_sum_le s fun i ↦ F i x).trans_eq
      (Finset.sum_congr rfl fun i hi ↦ (min_eq_left (h1 i hi)).symm))
  · push Not at h1
    obtain ⟨i₀, hi₀, hgt⟩ := h1
    exact (min_le_right _ _).trans ((min_eq_right hgt.le).symm.trans_le
      (Finset.single_le_sum (f := fun i ↦ min ‖F i x‖ 1)
        (fun i _ ↦ le_min (norm_nonneg _) zero_le_one) hi₀))

end TruncatedIntegrability

end MeasureTheory

/-! ### Kingman's almost-sure integrability characterization -/

namespace TauCeti.Probability

section KingmanIntegrability

variable {Ω X E : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [NormedAddCommGroup E]
  {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}

private lemma one_sub_expNeg_ofReal {y : ℝ} (hy : 0 ≤ y) :
    1 - (ENNReal.expNeg (ENNReal.ofReal y) : ℝ≥0∞) = ENNReal.ofReal (1 - Real.exp (-y)) := by
  have hcoe : ENNReal.ofReal y = (Real.toNNReal y : ℝ≥0∞) := rfl
  rw [hcoe, ENNReal.expNeg_coe, ENNReal.ofReal_sub _ (Real.exp_nonneg _), ENNReal.ofReal_one]
  simp [Real.coe_toNNReal y hy, ENNReal.ofReal]

/-- **Kingman's almost-sure integrability characterization** (without `[SigmaFinite Λ]`): for any
strongly measurable `f : X → E`, `(∀ᵐ ω ∂P, Integrable f (N ω)) ↔ Integrable (min ‖f ·‖ 1) Λ`. -/
theorem IsPoissonRandomMeasure.ae_integrable_norm_iff
    (h : IsPoissonRandomMeasure P N Λ) {f : X → E} (hf : StronglyMeasurable f) :
    (∀ᵐ ω ∂P, Integrable f (N ω)) ↔ Integrable (fun x ↦ min ‖f x‖ 1) Λ := by
  let := h.isProbabilityMeasure
  have hnorm : Measurable fun x ↦ ‖f x‖ := hf.norm.measurable
  constructor
  · intro hae
    have hl := h.laplaceFunctional_eq_expNeg hnorm.ennreal_ofReal
    rw [Measure.laplaceFunctional_def] at hl
    have hae_pos : ∀ᵐ ω ∂P, 0 < (ENNReal.expNeg (∫⁻ x, ENNReal.ofReal ‖f x‖ ∂N ω) : ℝ≥0∞) := by
      filter_upwards [hae] with ω hω
      have hlt : ∫⁻ x, ENNReal.ofReal ‖f x‖ ∂N ω < ∞ :=
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ norm_nonneg _)).mp
          hω.norm.hasFiniteIntegral
      exact pos_iff_ne_zero.mpr
        (ENNReal.coe_ne_zero.mpr (ENNReal.expNeg_eq_zero_iff.not.mpr hlt.ne))
    have hlhs_pos : 0 < ∫⁻ ω, (ENNReal.expNeg (∫⁻ x, ENNReal.ofReal ‖f x‖ ∂N ω) : ℝ≥0∞) ∂P := by
      rw [lintegral_pos_iff_support (Measure.measurable_expNeg_lintegral h.measurable
        hnorm.ennreal_ofReal)]
      exact ((measure_congr (ae_eq_univ.mpr (hae_pos.mono fun _ hω ↦ hω.ne'))).trans
        measure_univ) ▸ one_pos
    rw [hl] at hlhs_pos
    have hlt_top : (∫⁻ x, 1 - (ENNReal.expNeg (ENNReal.ofReal ‖f x‖) : ℝ≥0∞) ∂Λ) < ∞ := by
      by_contra hge
      rw [top_unique (not_lt.mp hge), ENNReal.expNeg_top, ENNReal.coe_zero] at hlhs_pos
      exact lt_irrefl 0 hlhs_pos
    simp_rw [one_sub_expNeg_ofReal (norm_nonneg _)] at hlt_top
    have hint_exp : Integrable (fun x ↦ 1 - Real.exp (-‖f x‖)) Λ :=
      ⟨(measurable_const.sub hnorm.neg.exp).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦
          Real.one_sub_exp_neg_nonneg (norm_nonneg _))).mpr hlt_top⟩
    refine (hint_exp.const_mul 2).mono' (hnorm.min measurable_const).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (le_min (norm_nonneg _) zero_le_one)]
    exact Real.min_le_two_mul_one_sub_exp_neg (norm_nonneg _)
  · intro hint
    let Eset : Set Ω := {ω | ∫⁻ x, ENNReal.ofReal ‖f x‖ ∂N ω = ∞}
    have hE_meas : MeasurableSet Eset :=
      measurableSet_eq_fun ((Measure.measurable_lintegral hnorm.ennreal_ofReal).comp h.measurable)
        measurable_const
    have hle_compl (k : ℕ) :
        (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg
          (ENNReal.ofReal (((k : ℝ) + 1)⁻¹ * ‖f x‖)) : ℝ≥0∞) ∂Λ) : ℝ≥0∞) ≤ P Esetᶜ := by
      have hc_pos : 0 < ((k : ℝ) + 1)⁻¹ := by positivity
      rw [← h.laplaceFunctional_eq_expNeg ((hnorm.const_mul _).ennreal_ofReal),
        Measure.laplaceFunctional_def, ← lintegral_indicator_one hE_meas.compl]
      refine lintegral_mono fun ω ↦ ?_
      by_cases hω : ω ∈ Eset
      · have htop : ∫⁻ x, ENNReal.ofReal ‖f x‖ ∂N ω = ∞ := hω
        simp_rw [ENNReal.ofReal_mul hc_pos.le]
        rw [lintegral_const_mul _ hnorm.ennreal_ofReal, htop,
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne', ENNReal.expNeg_top]
        simp [hω]
      · simp only [mem_compl_iff, hω, not_false_eq_true, indicator_of_mem, Pi.one_apply]
        exact ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)
    have htend : Tendsto (fun k : ℕ ↦
        (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg
          (ENNReal.ofReal (((k : ℝ) + 1)⁻¹ * ‖f x‖)) : ℝ≥0∞) ∂Λ) : ℝ≥0∞)) atTop (𝓝 1) := by
      have hdom (k : ℕ) (x : X) :
          1 - (ENNReal.expNeg (ENNReal.ofReal (((k : ℝ) + 1)⁻¹ * ‖f x‖)) : ℝ≥0∞) ≤
            ENNReal.ofReal (min ‖f x‖ 1) := by
        rw [one_sub_expNeg_ofReal (by positivity)]
        exact ENNReal.ofReal_le_ofReal ((Real.one_sub_exp_neg_le_min _).trans
          (min_le_min_right 1 (mul_le_of_le_one_left (norm_nonneg _)
            (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])))))
      have hdom_lt : ∫⁻ x, ENNReal.ofReal (min ‖f x‖ 1) ∂Λ < ∞ :=
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦
          le_min (norm_nonneg _) zero_le_one)).mp hint.hasFiniteIntegral
      have hlin_tend : Tendsto (fun k : ℕ ↦
          ∫⁻ x, 1 - (ENNReal.expNeg (ENNReal.ofReal (((k : ℝ) + 1)⁻¹ * ‖f x‖)) : ℝ≥0∞) ∂Λ)
          atTop (𝓝 (∫⁻ _ : X, (0 : ℝ≥0∞) ∂Λ)) := by
        refine tendsto_lintegral_of_dominated_convergence (fun x ↦ ENNReal.ofReal (min ‖f x‖ 1))
          (fun k ↦ by have hm := (hnorm.const_mul ((k : ℝ) + 1)⁻¹).ennreal_ofReal; fun_prop)
          (fun k ↦ ae_of_all _ (hdom k)) hdom_lt.ne (ae_of_all _ fun x ↦ ?_)
        have hlim0 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (((k : ℝ) + 1)⁻¹ * ‖f x‖)) atTop (𝓝 0) :=
          ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp
            (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const ‖f x‖)
        have hcont : Continuous fun t : ℝ≥0∞ ↦ 1 - (ENNReal.expNeg t : ℝ≥0∞) :=
          (ENNReal.continuous_sub_left (by simp)).comp
            (ENNReal.continuous_coe.comp ENNReal.continuous_expNeg)
        simpa [Function.comp_def] using hcont.continuousAt.tendsto.comp hlim0
      simpa [Function.comp_def] using
        (ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).continuousAt.tendsto.comp hlin_tend
    have hPE_zero : P Eset = 0 :=
      (prob_compl_eq_one_iff hE_meas).mp
        (le_antisymm prob_le_one (le_of_tendsto htend (Eventually.of_forall hle_compl)))
    rw [ae_iff]
    refine measure_mono_null (fun ω hω ↦ by_contra fun hne ↦ hω ?_) hPE_zero
    rw [← integrable_norm_iff hf.aestronglyMeasurable]
    exact ⟨hnorm.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ norm_nonneg _)).mpr
        (lt_top_iff_ne_top.mpr hne)⟩

/-- **Kingman's almost-sure integrability characterization for real observables.** -/
theorem IsPoissonRandomMeasure.ae_integrable_iff
    (h : IsPoissonRandomMeasure P N Λ) {f : X → ℝ} (hf : Measurable f) :
    (∀ᵐ ω ∂P, Integrable f (N ω)) ↔ Integrable (fun x ↦ min |f x| 1) Λ := by
  simpa only [Real.norm_eq_abs] using h.ae_integrable_norm_iff hf.stronglyMeasurable

/-- Sufficiency direction of `IsPoissonRandomMeasure.ae_integrable_iff`. -/
theorem IsPoissonRandomMeasure.ae_integrable_of_integrable_min
    (h : IsPoissonRandomMeasure P N Λ) {f : X → ℝ} (hf : Measurable f)
    (hint : Integrable (fun x ↦ min |f x| 1) Λ) : ∀ᵐ ω ∂P, Integrable f (N ω) :=
  (h.ae_integrable_iff hf).mpr hint

/-- **Kingman's almost-sure integrability characterization for complex observables.** -/
theorem IsPoissonRandomMeasure.ae_integrable_complex_iff
    (h : IsPoissonRandomMeasure P N Λ) {g : X → ℂ} (hg : Measurable g) :
    (∀ᵐ ω ∂P, Integrable g (N ω)) ↔ Integrable (fun x ↦ min ‖g x‖ 1) Λ :=
  h.ae_integrable_norm_iff hg.stronglyMeasurable

/-- Sufficiency direction of `IsPoissonRandomMeasure.ae_integrable_complex_iff`. -/
theorem IsPoissonRandomMeasure.ae_integrable_complex
    (h : IsPoissonRandomMeasure P N Λ) {g : X → ℂ} (hg : Measurable g)
    (hint : Integrable (fun x ↦ min ‖g x‖ 1) Λ) : ∀ᵐ ω ∂P, Integrable g (N ω) :=
  (h.ae_integrable_complex_iff hg).mpr hint

/-- **Heavy-tail separation witness on `ℝ`**: `f(x) = x` under `Λ(dx) = 1_{(0,∞)}(x)(1+x²)⁻¹ dx`
has `min(|f|, 1) ∈ L¹(Λ)` and `f ∈ L¹(N ω)` a.s., yet `¬ Integrable f Λ`. -/
theorem exists_ae_integrable_and_not_integrable_intensity_real :
    ∃ (P : Measure (Measure ℝ)) (Λ : Measure ℝ) (f : ℝ → ℝ),
      IsFiniteMeasure Λ ∧ Measurable f ∧ IsPoissonRandomMeasure P id Λ ∧
      (∀ᵐ ω ∂P, Integrable f ω) ∧ Integrable (fun x ↦ min |f x| 1) Λ ∧ ¬ Integrable f Λ := by
  let ρ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let w : ℝ → ℝ := fun x ↦ (1 + x ^ 2)⁻¹
  let Λ : Measure ℝ := ρ.withDensity (fun x ↦ ENNReal.ofReal (w x))
  have hw_meas : Measurable w := by fun_prop
  let : IsFiniteMeasure Λ :=
    isFiniteMeasure_withDensity_ofReal integrable_inv_one_add_sq.integrableOn.hasFiniteIntegral
  have hmin_int : Integrable (fun x : ℝ ↦ min |x| 1) Λ :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (le_min (abs_nonneg _) zero_le_one)]; exact min_le_right _ _)
  have hf_not_int : ¬ Integrable (fun x : ℝ ↦ x) Λ := fun hf_int ↦ by
    have h1 : Integrable (fun x : ℝ ↦ x * (ENNReal.ofReal (w x)).toReal) ρ :=
      (integrable_withDensity_iff hw_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp hf_int
    have h1_Ioi : IntegrableOn (fun x : ℝ ↦ x * (1 + x ^ 2)⁻¹) (Ioi (1 : ℝ)) volume :=
      IntegrableOn.congr_fun
        (h1.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi zero_le_one) le_rfl))
        (fun x _ ↦ by simp [w, ENNReal.toReal_ofReal (by positivity : 0 ≤ w x)]) measurableSet_Ioi
    have hrpow_int : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Ioi (1 : ℝ)) volume := by
      refine (h1_Ioi.const_mul 2).mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
      have hx0 : 0 < x := zero_lt_one.trans hx
      rw [Real.rpow_neg_one, Real.norm_of_nonneg (inv_nonneg.mpr hx0.le)]
      calc x⁻¹ = (2 * x ^ 2)⁻¹ * (2 * x) := by field_simp
        _ ≤ (1 + x ^ 2)⁻¹ * (2 * x) :=
            mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (by nlinarith)) (by positivity)
        _ = 2 * (x * (1 + x ^ 2)⁻¹) := by ring
    exact not_integrableOn_Ioi_rpow_of_neg_one_le (a := 1) le_rfl hrpow_int
  have hpois : IsPoissonRandomMeasure Λ.poissonLaw id Λ := isPoissonRandomMeasure_poissonLaw Λ
  exact ⟨Λ.poissonLaw, Λ, fun x ↦ x, inferInstance, measurable_id, hpois,
    hpois.ae_integrable_of_integrable_min measurable_id hmin_int, hmin_int, hf_not_int⟩

end KingmanIntegrability

/-! ### Complex right-half-plane Campbell and Lévy–Khintchine characteristic functionals -/

section ComplexCampbell

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}

private lemma integral_exp_neg_sum_mul_natCast_pi_poissonMeasure {d : ℕ}
    (r : Fin d → ℝ≥0) (c : Fin d → ℂ) :
    ∫ y : Fin d → ℕ, Complex.exp (- ∑ i, c i * (y i : ℂ))
      ∂(Measure.pi fun i ↦ poissonMeasure (r i)) =
      Complex.exp (∑ i, (r i : ℂ) * (Complex.exp (-c i) - 1)) := by
  have heq (y : Fin d → ℕ) :
      Complex.exp (- ∑ i, c i * (y i : ℂ)) = ∏ i, (Complex.exp (-c i)) ^ y i := by
    rw [← Finset.sum_neg_distrib, Complex.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [← Complex.exp_natCast_mul]; congr 1; ring
  simp_rw [heq]
  rw [integral_fintype_prod_eq_prod (fun i (k : ℕ) ↦ (Complex.exp (-c i)) ^ k), Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [integral_poissonMeasure]
  have h1 := (NormedSpace.expSeries_div_hasSum_exp ((r i : ℂ) * Complex.exp (-c i))).mul_left
    (Complex.exp (-(r i : ℂ)))
  have h2 : Complex.exp (-(r i : ℂ)) * NormedSpace.exp ((r i : ℂ) * Complex.exp (-c i)) =
      Complex.exp ((r i : ℂ) * (Complex.exp (-c i) - 1)) := by
    rw [← Complex.exp_eq_exp_ℂ, ← Complex.exp_add]; congr 1; ring
  rw [h2] at h1
  simpa [RCLike.real_smul_eq_coe_mul] using (h1.congr_fun fun n ↦ by rw [mul_pow]; ring).tsum_eq

private lemma integral_exp_neg_sum_measureReal_disjoint_finset {ι : Type*}
    (h : IsPoissonRandomMeasure P N Λ) (s : Finset ι) {A : ι → Set X} {c : ι → ℂ}
    (hA : ∀ i ∈ s, MeasurableSet (A i)) (hfin : ∀ i ∈ s, Λ (A i) < ∞)
    (hd : (s : Set ι).PairwiseDisjoint A) :
    ∫ ω, Complex.exp (- ∑ i ∈ s, c i * ((N ω).real (A i) : ℂ)) ∂P =
      Complex.exp (∑ i ∈ s, (Λ.real (A i) : ℂ) * (Complex.exp (-c i) - 1)) := by
  let := h.isProbabilityMeasure
  let e : Fin s.card ≃ ↥s := s.equivFin.symm
  let Y : Ω → Fin s.card → ℕ := fun ω j ↦ ⌊(N ω (A (e j).val)).toNNReal⌋₊
  have hpi : HasLaw Y (Measure.pi fun j ↦ poissonMeasure (Λ (A (e j).val)).toNNReal) P :=
    ((h.iIndepFun (fun j ↦ hA _ (e j).property) (fun j ↦ hfin _ (e j).property)
      (fun _ _ hne ↦
        hd (e _).property (e _).property (Subtype.val_injective.ne (e.injective.ne hne)))).comp
      (fun _ x ↦ ⌊x.toNNReal⌋₊) (fun _ ↦ by fun_prop)).hasLaw_pi
      fun j ↦ h.hasLaw_natFloor (hA _ (e j).property) (hfin _ (e j).property)
  have hae : ∀ᵐ ω ∂P, ∀ j, (N ω).real (A (e j).val) = (Y ω j : ℝ) :=
    ae_all_iff.mpr fun j ↦
      (h.ae_natCast_natFloor_eq (hA _ (e j).property) (hfin _ (e j).property)).mono
      fun _ hω ↦ by rw [measureReal_def, ← hω, ENNReal.toReal_natCast]
  have hsum_lhs (ω : Ω) : (∑ i ∈ s, c i * ((N ω).real (A i) : ℂ)) =
      ∑ j : Fin s.card, c (e j).val * ((N ω).real (A (e j).val) : ℂ) :=
    (s.sum_attach _).symm.trans (Equiv.sum_comp e _).symm
  have hsum_rhs : (∑ i ∈ s, (Λ.real (A i) : ℂ) * (Complex.exp (-c i) - 1)) =
      ∑ j : Fin s.card, (Λ.real (A (e j).val) : ℂ) * (Complex.exp (-c (e j).val) - 1) :=
    (s.sum_attach _).symm.trans (Equiv.sum_comp e _).symm
  have hlhs : ∫ ω, Complex.exp (- ∑ j : Fin s.card,
    c (e j).val * ((N ω).real (A (e j).val) : ℂ)) ∂P =
      ∫ ω, Complex.exp (- ∑ j : Fin s.card, c (e j).val * (Y ω j : ℂ)) ∂P :=
    integral_congr_ae (hae.mono fun ω hω ↦ by simp [hω])
  simp_rw [hsum_lhs, hsum_rhs]
  rw [hlhs, ← integral_map
    (f := fun y : Fin s.card → ℕ ↦ Complex.exp (- ∑ j, c (e j).val * (y j : ℂ)))
    hpi.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
    hpi.map_eq, integral_exp_neg_sum_mul_natCast_pi_poissonMeasure]
  rfl

private lemma simpleFunc_comp_eq_sum_erase_zero {α β : Type*} [Zero α] [AddCommMonoid β]
    [DecidableEq α] (Φ : SimpleFunc X α) {φ : α → β} (hφ0 : φ 0 = 0) (x : X) :
    φ (Φ x) = ∑ v ∈ Φ.range.erase 0, (Φ ⁻¹' {v}).indicator (fun _ ↦ φ v) x := by
  by_cases hx0 : Φ x = 0
  · rw [hx0, hφ0, Finset.sum_eq_zero fun v hv ↦ indicator_of_notMem
      (fun hm : Φ x = v ↦ Finset.ne_of_mem_erase hv (hm.symm.trans hx0)) _]
  · refine ((Finset.sum_eq_single (Φ x) (fun v _ hne ↦ ?_) (fun hnot ↦ ?_)).trans
      (indicator_of_mem (s := Φ ⁻¹' {Φ x}) rfl _)).symm
    · exact indicator_of_notMem (fun hm : Φ x = v ↦ hne hm.symm) _
    · exact False.elim (hnot (Finset.mem_erase.mpr ⟨hx0, Φ.mem_range_self x⟩))

private lemma complex_campbell_simpleFunc_eq
    (h : IsPoissonRandomMeasure P N Λ) (Ψ : SimpleFunc X ℂ)
    (hΨ_fin : ∀ v ∈ Ψ.range.erase 0, Λ (Ψ ⁻¹' {v}) < ∞) :
    ∫ ω, Complex.exp (- ∫ x, Ψ x ∂N ω) ∂P =
      Complex.exp (∫ x, (Complex.exp (-Ψ x) - 1) ∂Λ) := by
  classical
  let s : Finset ℂ := Ψ.range.erase 0
  have hae_fin : ∀ᵐ ω ∂P, ∀ v ∈ s, N ω (Ψ ⁻¹' {v}) < ∞ :=
    (eventually_all_finset s).mpr fun v hv ↦ h.ae_lt_top (Ψ.measurableSet_fiber v) (hΨ_fin v hv)
  have hae_int : ∀ᵐ ω ∂P, Integrable (⇑Ψ) (N ω) := by
    filter_upwards [hae_fin] with ω hω
    rw [show (⇑Ψ) = fun x ↦ ∑ v ∈ s, (Ψ ⁻¹' {v}).indicator (fun _ ↦ v) x from
      funext (simpleFunc_comp_eq_sum_erase_zero Ψ (φ := id) rfl)]
    exact integrable_finsetSum s fun v hv ↦
      (integrable_indicator_iff (Ψ.measurableSet_fiber v)).mpr (integrableOn_const (hω v hv).ne)
  have hlhs : ∫ ω, Complex.exp (- ∫ x, Ψ x ∂N ω) ∂P =
      ∫ ω, Complex.exp (- ∑ v ∈ s, v * ((N ω).real (Ψ ⁻¹' {v}) : ℂ)) ∂P := by
    refine integral_congr_ae (hae_int.mono fun ω hω ↦ ?_)
    dsimp only
    rw [Ψ.integral_eq_sum hω, ← Finset.sum_subset (Finset.erase_subset 0 Ψ.range) fun v hv hv0 ↦ by
      have hv_eq : v = 0 := by_contra fun hne ↦ hv0 (Finset.mem_erase.mpr ⟨hne, hv⟩)
      simp [hv_eq]]
    congr 2
    exact Finset.sum_congr rfl fun v _ ↦ by rw [Complex.real_smul, mul_comm]
  have hdisj : (s : Set ℂ).PairwiseDisjoint (fun v ↦ Ψ ⁻¹' {v}) :=
    fun _ _ _ _ hne ↦ disjoint_left.mpr fun _ ha hb ↦ hne (ha.symm.trans hb)
  have h_pt : (fun x ↦ Complex.exp (-Ψ x) - 1) =
      fun x ↦ ∑ v ∈ s, (Ψ ⁻¹' {v}).indicator (fun _ ↦ Complex.exp (-v) - 1) x :=
    funext (simpleFunc_comp_eq_sum_erase_zero Ψ (φ := fun v ↦ Complex.exp (-v) - 1) (by simp))
  rw [hlhs, integral_exp_neg_sum_measureReal_disjoint_finset h s
    (fun v _ ↦ Ψ.measurableSet_fiber v) hΨ_fin hdisj, h_pt,
    integral_finsetSum s fun v hv ↦
      (integrable_indicator_iff (Ψ.measurableSet_fiber v)).mpr
        (integrableOn_const (hΨ_fin v hv).ne)]
  congr 1
  exact Finset.sum_congr rfl fun v _ ↦ by
    rw [integral_indicator_const _ (Ψ.measurableSet_fiber v), Complex.real_smul]

private lemma exists_simpleFunc_approx_nonneg_levelSets {u : X → ℝ}
    (hu : Measurable u) (hu0 : ∀ x, 0 ≤ u x) :
    ∃ ψ : ℕ → SimpleFunc X ℝ, Monotone ψ ∧ (∀ n x, 0 ≤ ψ n x ∧ ψ n x ≤ u x) ∧
      (∀ (n : ℕ) (x : X), x ∉ {y | ((n : ℝ) + 1)⁻¹ ≤ u y} → ψ n x = 0) ∧
      (∀ x, Tendsto (fun n ↦ ψ n x) atTop (𝓝 (u x))) := by
  let A (n : ℕ) : Set X := {x | ((n : ℝ) + 1)⁻¹ ≤ u x}
  have hA_meas (n : ℕ) : MeasurableSet (A n) := measurableSet_le measurable_const hu
  have hA_mono : Monotone A := fun m n hmn x hx ↦
    (inv_anti₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)
      (by exact_mod_cast Nat.add_le_add_right hmn 1)).trans hx
  let Φ (n : ℕ) : SimpleFunc X ℝ≥0∞ :=
    SimpleFunc.piecewise (A n) (hA_meas n)
      (SimpleFunc.eapprox (fun x ↦ ENNReal.ofReal (u x)) n) 0
  have hΦ_le (n : ℕ) (x : X) : Φ n x ≤ ENNReal.ofReal (u x) := by
    simp only [Φ, SimpleFunc.piecewise_apply]
    split_ifs
    · exact ge_of_tendsto (SimpleFunc.tendsto_eapprox hu.ennreal_ofReal x)
        ((eventually_ge_atTop n).mono fun m hm ↦ SimpleFunc.monotone_eapprox _ hm x)
    · exact bot_le
  have hΦ_mono : Monotone Φ := fun m n hmn x ↦ by
    simp only [Φ, SimpleFunc.piecewise_apply]
    by_cases hxm : x ∈ A m
    · simp only [hxm, hA_mono hmn hxm, ↓reduceIte]; exact SimpleFunc.monotone_eapprox _ hmn x
    · simp [hxm]
  refine ⟨fun n ↦ (Φ n).map ENNReal.toReal, fun m n hmn x ↦ ENNReal.toReal_mono
    ((hΦ_le n x).trans_lt ENNReal.ofReal_lt_top).ne (hΦ_mono hmn x),
    fun n x ↦ ⟨ENNReal.toReal_nonneg, ?_⟩, fun n x hx ↦ by simp [Φ, A, hx], fun x ↦ ?_⟩
  · simpa [ENNReal.toReal_ofReal (hu0 x)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hΦ_le n x)
  · by_cases hux : u x = 0
    · have h0 (n : ℕ) : x ∉ A n := by simp only [A, mem_ofPred_eq, hux, not_le]; positivity
      simp [Φ, h0, hux]
    · have hpos : 0 < u x := lt_of_le_of_ne (hu0 x) (Ne.symm hux)
      obtain ⟨n₀, hn₀⟩ := exists_nat_gt (u x)⁻¹
      have hmem0 : x ∈ A n₀ := by
        simp only [A, mem_ofPred_eq]
        exact (inv_le_comm₀ (by positivity : (0 : ℝ) < (n₀ : ℝ) + 1) hpos).mpr
          (hn₀.le.trans (by linarith))
      have ht0 := (ENNReal.tendsto_toReal (a := ENNReal.ofReal (u x)) ENNReal.ofReal_ne_top).comp
        (SimpleFunc.tendsto_eapprox hu.ennreal_ofReal x)
      rw [ENNReal.toReal_ofReal (hu0 x)] at ht0
      exact ht0.congr' ((eventually_ge_atTop n₀).mono fun n hn ↦ by simp [Φ, hA_mono hn hmem0])

private lemma levelSet_lt_top_of_integrable_min {u : X → ℝ} (hu : Measurable u)
    (hint : Integrable (fun x ↦ min |u x| 1) Λ) {c : ℝ} (hc : 0 < c) :
    Λ {x | c ≤ u x} < ∞ := by
  have hS : MeasurableSet {x | c ≤ u x} := measurableSet_le measurable_const hu
  have hpos : 0 < min c 1 := lt_min hc zero_lt_one
  have hconst_int : Integrable ({x | c ≤ u x}.indicator fun _ : X ↦ min c 1) Λ :=
    hint.mono' (measurable_const.indicator hS).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      by_cases hx : c ≤ u x
      · simp only [mem_ofPred_eq, hx, indicator_of_mem, Real.norm_of_nonneg hpos.le]
        exact min_le_min_right 1 (hx.trans (le_abs_self _))
      · simp [hx])
  have hlt : min c 1 = 0 ∨ Λ {x | c ≤ u x} < ∞ := by
    simpa [eNorm_eq_zero] using (integrableOn_const_iff).mp
      ((integrable_indicator_iff hS).mp hconst_int)
  exact hlt.resolve_left hpos.ne'

private lemma exists_simpleFunc_approx_re_nonneg {g : X → ℂ} (hg : Measurable g)
    (hg_re : ∀ x, 0 ≤ (g x).re) (hg_int : Integrable (fun x ↦ min ‖g x‖ 1) Λ) :
    ∃ Ψ : ℕ → SimpleFunc X ℂ, (∀ n x, 0 ≤ (Ψ n x).re) ∧ (∀ n x, ‖Ψ n x‖ ≤ 2 * ‖g x‖) ∧
      (∀ n, ∀ v ∈ (Ψ n).range.erase 0, Λ (Ψ n ⁻¹' {v}) < ∞) ∧
      (∀ x, Tendsto (fun n ↦ Ψ n x) atTop (𝓝 (g x))) := by
  obtain ⟨hre_int, him_int⟩ := (integrable_min_norm_complex_iff hg).mp hg_int
  have hu_meas : Measurable fun x ↦ (g x).re := Complex.measurable_re.comp hg
  have hvp_meas : Measurable fun x ↦ max (g x).im 0 := by fun_prop
  have hvm_meas : Measurable fun x ↦ max (-(g x).im) 0 := by fun_prop
  have hvp_int : Integrable (fun x ↦ min |max (g x).im 0| 1) Λ :=
    him_int.mono' (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (le_min (abs_nonneg _) zero_le_one), abs_of_nonneg (le_max_right _ _)]
      exact min_le_min_right 1 (max_le (le_abs_self _) (abs_nonneg _)))
  have hvm_int : Integrable (fun x ↦ min |max (-(g x).im) 0| 1) Λ :=
    him_int.mono' (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (le_min (abs_nonneg _) zero_le_one), abs_of_nonneg (le_max_right _ _)]
      exact min_le_min_right 1 (max_le (neg_le_abs _) (abs_nonneg _)))
  obtain ⟨u, _, hu_bd, hu_supp, hu_tend⟩ := exists_simpleFunc_approx_nonneg_levelSets hu_meas hg_re
  obtain ⟨vp, _, hvp_bd, hvp_supp, hvp_tend⟩ :=
    exists_simpleFunc_approx_nonneg_levelSets hvp_meas fun _ ↦ le_max_right _ _
  obtain ⟨vm, _, hvm_bd, hvm_supp, hvm_tend⟩ :=
    exists_simpleFunc_approx_nonneg_levelSets hvm_meas fun _ ↦ le_max_right _ _
  let Ψ : ℕ → SimpleFunc X ℂ := fun n ↦
    (u n).map Complex.ofReal + (vp n - vm n).map (fun t : ℝ ↦ Complex.I * (t : ℂ))
  refine ⟨Ψ, fun n x ↦ by simpa [Ψ] using (hu_bd n x).1, fun n x ↦ ?_, fun n v hv ↦ ?_, fun x ↦ ?_⟩
  · simp only [Ψ, FunLike.coe_add, FunLike.coe_sub, SimpleFunc.coe_map,
      Pi.add_apply, Pi.sub_apply, Function.comp_apply]
    have hre_le : ‖(u n x : ℂ)‖ ≤ ‖g x‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (hu_bd n x).1]
      exact (hu_bd n x).2.trans (Complex.re_le_norm (g x))
    have him_le : ‖Complex.I * ((vp n x - vm n x : ℝ) : ℂ)‖ ≤ ‖g x‖ := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      refine (?_ : |vp n x - vm n x| ≤ |(g x).im|).trans (Complex.abs_im_le_norm (g x))
      by_cases him : 0 ≤ (g x).im
      · rw [le_antisymm ((hvm_bd n x).2.trans (by simp [him])) (hvm_bd n x).1, sub_zero,
          abs_of_nonneg (hvp_bd n x).1, abs_of_nonneg him]
        exact (hvp_bd n x).2.trans (by simp [him])
      · push Not at him
        rw [le_antisymm ((hvp_bd n x).2.trans (by simp [him.le])) (hvp_bd n x).1, zero_sub,
          abs_neg, abs_of_nonneg (hvm_bd n x).1, abs_of_neg him]
        exact (hvm_bd n x).2.trans (by simp [him.le])
    linarith [norm_add_le (u n x : ℂ) (Complex.I * ((vp n x - vm n x : ℝ) : ℂ))]
  · have hc_pos : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    have hsub : Ψ n ⁻¹' {v} ⊆ {x | ((n : ℝ) + 1)⁻¹ ≤ (g x).re} ∪
        {x | ((n : ℝ) + 1)⁻¹ ≤ max (g x).im 0} ∪
        {x | ((n : ℝ) + 1)⁻¹ ≤ max (-(g x).im) 0} := fun x hx ↦ by_contra fun hnot ↦
      Finset.ne_of_mem_erase hv (hx.symm.trans (by
        simp [Ψ, hu_supp n x fun h ↦ hnot (Or.inl (Or.inl h)),
          hvp_supp n x fun h ↦ hnot (Or.inl (Or.inr h)),
          hvm_supp n x fun h ↦ hnot (Or.inr h)]))
    exact (measure_mono hsub).trans_lt ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr
      ⟨(measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr
        ⟨levelSet_lt_top_of_integrable_min hu_meas hre_int hc_pos,
         levelSet_lt_top_of_integrable_min hvp_meas hvp_int hc_pos⟩),
       levelSet_lt_top_of_integrable_min hvm_meas hvm_int hc_pos⟩))
  · rw [show g x = ((g x).re : ℂ) + Complex.I * ((max (g x).im 0 - max (-(g x).im) 0 : ℝ) : ℂ)
        by rw [max_zero_sub_max_neg_zero_eq_self, mul_comm Complex.I, Complex.re_add_im]]
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (hu_tend x)).add
      ((continuous_const.mul Complex.continuous_ofReal).continuousAt.tendsto.comp
        ((hvp_tend x).sub (hvm_tend x)))

/-- **Right-half-plane complex Campbell formula** (without `[SigmaFinite Λ]`): for measurable
`g : X → ℂ` with `0 ≤ (g x).re` and `Integrable (fun x ↦ min ‖g x‖ 1) Λ`,
`∫ ω, exp (-∫ g ∂N ω) ∂P = exp (∫ (exp (-g x) - 1) ∂Λ)`. -/
theorem IsPoissonRandomMeasure.complex_campbell_eq
    (h : IsPoissonRandomMeasure P N Λ) {g : X → ℂ} (hg : Measurable g)
    (hg_re : ∀ x, 0 ≤ (g x).re) (hg_int : Integrable (fun x ↦ min ‖g x‖ 1) Λ) :
    ∫ ω, Complex.exp (- ∫ x, g x ∂N ω) ∂P =
      Complex.exp (∫ x, (Complex.exp (- g x) - 1) ∂Λ) := by
  let := h.isProbabilityMeasure
  obtain ⟨Ψ, hΨ_re, hΨ_norm, hΨ_fin, hΨ_tend⟩ :=
    exists_simpleFunc_approx_re_nonneg (Λ := Λ) hg hg_re hg_int
  have hΨ_step (n : ℕ) :
      ∫ ω, Complex.exp (- ∫ x, Ψ n x ∂N ω) ∂P =
        Complex.exp (∫ x, (Complex.exp (-Ψ n x) - 1) ∂Λ) :=
    complex_campbell_simpleFunc_eq h (Ψ n) (hΨ_fin n)
  have hae_norm : ∀ᵐ ω ∂P, Integrable (fun x ↦ 2 * ‖g x‖) (N ω) :=
    (h.ae_integrable_of_integrable_min hg.norm (by simpa using hg_int)).mono fun _ hω ↦
      hω.const_mul 2
  have hlhs_tend : Tendsto (fun n ↦ ∫ ω, Complex.exp (- ∫ x, Ψ n x ∂N ω) ∂P) atTop
      (𝓝 (∫ ω, Complex.exp (- ∫ x, g x ∂N ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (((Ψ n).measurable.stronglyMeasurable.integral_kernel
        (κ := ⟨N, h.measurable⟩)).measurable.neg.cexp).aestronglyMeasurable)
      (integrable_const 1) (fun n ↦ ?_) ?_
    · filter_upwards [hae_norm] with ω hω
      have hint_n := hω.mono' (Ψ n).measurable.aestronglyMeasurable (ae_of_all _ (hΨ_norm n))
      refine Complex.norm_exp_neg_le_one ?_
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_n]
      exact integral_nonneg (hΨ_re n)
    · filter_upwards [hae_norm] with ω hω
      exact (Complex.continuous_exp.comp continuous_neg).continuousAt.tendsto.comp
        (tendsto_integral_of_dominated_convergence (fun x ↦ 2 * ‖g x‖)
          (fun n ↦ (Ψ n).measurable.aestronglyMeasurable) hω
          (fun n ↦ ae_of_all _ (hΨ_norm n)) (ae_of_all _ hΨ_tend))
  have hrhs_tend : Tendsto (fun n ↦ Complex.exp (∫ x, (Complex.exp (-Ψ n x) - 1) ∂Λ)) atTop
      (𝓝 (Complex.exp (∫ x, (Complex.exp (- g x) - 1) ∂Λ))) :=
    Complex.continuous_exp.continuousAt.tendsto.comp <|
      tendsto_integral_of_dominated_convergence (fun x ↦ 4 * min ‖g x‖ 1)
        (fun n ↦ ((Ψ n).measurable.neg.cexp.sub measurable_const).aestronglyMeasurable)
        (hg_int.const_mul 4) (fun n ↦ ae_of_all _ fun x ↦ by
          refine (Complex.norm_exp_neg_sub_one_le_min (hΨ_re n x)).trans
            ((min_le_min_right 2 (hΨ_norm n x)).trans ?_)
          rcases le_total ‖g x‖ 1 with h1 | h1
          · rw [min_eq_left h1]; exact (min_le_left _ _).trans (by linarith [norm_nonneg (g x)])
          · rw [min_eq_right h1]; exact (min_le_right _ _).trans (by norm_num))
        (ae_of_all _ fun x ↦ ((Complex.continuous_exp.comp continuous_neg).sub
          continuous_const).continuousAt.tendsto.comp (hΨ_tend x))
  exact tendsto_nhds_unique (hlhs_tend.congr hΨ_step) hrhs_tend

/-- **Right-half-plane Laplace–Fourier functional**: for measurable `g : X → ℂ` with `0 ≤ (g x).re`
and `Integrable (fun x ↦ min ‖g x‖ 1) Λ`, `g` is a.s. `N ω`-integrable and
`∫ ω, exp (-∫ g ∂N ω) ∂P = exp (-∫ (1 - exp (-g x)) ∂Λ)`. -/
theorem IsPoissonRandomMeasure.complex_laplace_eq
    (h : IsPoissonRandomMeasure P N Λ) {g : X → ℂ} (hg : Measurable g)
    (hg_re : ∀ x, 0 ≤ (g x).re) (hg_int : Integrable (fun x ↦ min ‖g x‖ 1) Λ) :
    (∀ᵐ ω ∂P, Integrable g (N ω)) ∧
      ∫ ω, Complex.exp (- ∫ x, g x ∂N ω) ∂P =
        Complex.exp (- ∫ x, (1 - Complex.exp (- g x)) ∂Λ) := by
  refine ⟨h.ae_integrable_complex hg hg_int, ?_⟩
  rw [h.complex_campbell_eq hg hg_re hg_int, ← integral_neg]
  exact congrArg Complex.exp (integral_congr_ae (ae_of_all _ fun _ ↦ by ring))

/-- **Real Bochner Laplace functional** for `0 ≤ f x` and `min |f| 1 ∈ L¹(Λ)`. -/
theorem IsPoissonRandomMeasure.laplace_eq_neg
    (h : IsPoissonRandomMeasure P N Λ) {f : X → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf_int : Integrable (fun x ↦ min |f x| 1) Λ) :
    ∫ ω, Real.exp (- ∫ x, f x ∂N ω) ∂P = Real.exp (- ∫ x, (1 - Real.exp (- f x)) ∂Λ) := by
  apply Complex.ofReal_injective
  have hc := (h.complex_laplace_eq hf.complex_ofReal (fun x ↦ by simpa using hf0 x)
    (by simpa [Complex.norm_real, Real.norm_eq_abs] using hf_int)).2
  have hlhs : (∫ ω, Complex.exp (- ∫ x, (f x : ℂ) ∂N ω) ∂P) =
      ((∫ ω, Real.exp (- ∫ x, f x ∂N ω) ∂P : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by
      dsimp only; rw [integral_complex_ofReal, ← Complex.ofReal_neg, Complex.ofReal_exp])
  have hrhs : Complex.exp (- ∫ x, (1 - Complex.exp (- (f x : ℂ))) ∂Λ) =
      ((Real.exp (- ∫ x, (1 - Real.exp (-f x)) ∂Λ) : ℝ) : ℂ) := by
    rw [show (fun x ↦ 1 - Complex.exp (- (f x : ℂ))) =
        fun x ↦ ((1 - Real.exp (-f x) : ℝ) : ℂ) by ext x; simp,
      integral_complex_ofReal, Complex.ofReal_exp, Complex.ofReal_neg]
  exact hlhs.symm.trans (hc.trans hrhs)

/-- **Separated real-imaginary Campbell formula** under `0 ≤ f x` and
`min |f| 1, min |g| 1 ∈ L¹(Λ)`. -/
theorem IsPoissonRandomMeasure.real_im_campbell_eq
    (h : IsPoissonRandomMeasure P N Λ) {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ x, 0 ≤ f x) (hf_int : Integrable (fun x ↦ min |f x| 1) Λ)
    (hg_int : Integrable (fun x ↦ min |g x| 1) Λ) :
    ∫ ω, Complex.exp (-((∫ x, f x ∂N ω : ℝ) : ℂ) + Complex.I * ((∫ x, g x ∂N ω : ℝ) : ℂ)) ∂P =
      Complex.exp (∫ x, (Complex.exp (-((f x : ℝ) : ℂ) + Complex.I * (g x : ℂ)) - 1) ∂Λ) := by
  let F : X → ℂ := fun x ↦ (f x : ℂ) - Complex.I * (g x : ℂ)
  have hF_meas : Measurable F := hf.complex_ofReal.sub (measurable_const.mul hg.complex_ofReal)
  have hF_int : Integrable (fun x ↦ min ‖F x‖ 1) Λ :=
    (integrable_min_norm_complex_iff hF_meas).mpr
      ⟨by simpa [F] using hf_int, by simpa [F] using hg_int⟩
  have hcamp := h.complex_campbell_eq hF_meas (fun x ↦ by simpa [F] using hf0 x) hF_int
  have hlhs :
      ∫ ω, Complex.exp (-((∫ x, f x ∂N ω : ℝ) : ℂ) + Complex.I * ((∫ x, g x ∂N ω : ℝ) : ℂ)) ∂P =
        ∫ ω, Complex.exp (- ∫ x, F x ∂N ω) ∂P := by
    refine integral_congr_ae ((h.ae_integrable_of_integrable_min hf hf_int).and
      (h.ae_integrable_of_integrable_min hg hg_int) |>.mono fun ω ⟨hωf, hωg⟩ ↦ ?_)
    dsimp only
    have hsub : ∫ x, F x ∂N ω =
        ((∫ x, f x ∂N ω : ℝ) : ℂ) - Complex.I * ((∫ x, g x ∂N ω : ℝ) : ℂ) :=
      (integral_sub hωf.ofReal (hωg.ofReal.const_mul Complex.I)).trans (by
        simp [integral_complex_ofReal, integral_const_mul])
    rw [hsub]; congr 1; ring
  have hrhs : (fun x ↦ Complex.exp (-((f x : ℝ) : ℂ) + Complex.I * (g x : ℂ)) - 1) =
      fun x ↦ Complex.exp (-F x) - 1 := by ext x; dsimp [F]; congr 2; ring
  rw [hlhs, hcamp, hrhs]

/-- **Characteristic functional of a real Poisson linear functional**: for measurable `f : X → ℝ`
with `Integrable (fun x ↦ min |f x| 1) Λ` and any `t : ℝ`,
`∫ ω, exp (I * t * ∫ f ∂N ω) ∂P = exp (∫ (exp (I * t * f x) - 1) ∂Λ)`. -/
theorem IsPoissonRandomMeasure.charFun_integral_eq
    (h : IsPoissonRandomMeasure P N Λ) {f : X → ℝ} (hf : Measurable f)
    (hf_int : Integrable (fun x ↦ min |f x| 1) Λ) (t : ℝ) :
    ∫ ω, Complex.exp (Complex.I * (t : ℂ) * ((∫ x, f x ∂N ω : ℝ) : ℂ)) ∂P =
      Complex.exp (∫ x, (Complex.exp (Complex.I * (t : ℂ) * (f x : ℂ)) - 1) ∂Λ) := by
  let g : X → ℂ := fun x ↦ -Complex.I * (t : ℂ) * (f x : ℂ)
  have hg_meas : Measurable g := measurable_const.mul hf.complex_ofReal
  have hg_int : Integrable (fun x ↦ min ‖g x‖ 1) Λ := by
    refine (hf_int.const_mul (max |t| 1)).mono'
      (hg_meas.norm.min measurable_const).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (le_min (norm_nonneg _) zero_le_one),
      show ‖g x‖ = |t| * |f x| by simp [g, Complex.norm_real, Real.norm_eq_abs]]
    rcases le_total |f x| 1 with hfx | hfx
    · rw [min_eq_left hfx]
      exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right (le_max_left |t| 1) (abs_nonneg _))
    · rw [min_eq_right hfx, mul_one]; exact (min_le_right _ _).trans (le_max_right |t| 1)
  have hcamp := h.complex_campbell_eq hg_meas (fun x ↦ by simp [g]) hg_int
  have hlhs : (fun ω ↦ Complex.exp (Complex.I * (t : ℂ) * ((∫ x, f x ∂N ω : ℝ) : ℂ))) =
      fun ω ↦ Complex.exp (- ∫ x, g x ∂N ω) := by
    ext ω; dsimp [g]; rw [integral_const_mul, integral_complex_ofReal]; congr 1; ring
  have hrhs : (fun x ↦ Complex.exp (Complex.I * (t : ℂ) * (f x : ℂ)) - 1) =
      fun x ↦ Complex.exp (-g x) - 1 := by ext x; dsimp [g]; congr 2; ring
  rw [hlhs, hrhs, hcamp]

/-- Unit-frequency specialization (`t = 1`) of `IsPoissonRandomMeasure.charFun_integral_eq`. -/
theorem IsPoissonRandomMeasure.real_campbell_eq
    (h : IsPoissonRandomMeasure P N Λ) {f : X → ℝ} (hf : Measurable f)
    (hf_int : Integrable (fun x ↦ min |f x| 1) Λ) :
    ∫ ω, Complex.exp (Complex.I * ((∫ x, f x ∂N ω : ℝ) : ℂ)) ∂P =
      Complex.exp (∫ x, (Complex.exp (Complex.I * (f x : ℂ)) - 1) ∂Λ) := by
  simpa using h.charFun_integral_eq hf hf_int 1

/-- **Compensated Lévy–Khintchine characteristic functional** under `Integrable f Λ` (ensuring
`∫ x, f x ∂Λ` is genuinely convergent rather than totalized to zero):
`∫ ω, exp (I * (∫ f ∂N ω - ∫ f ∂Λ)) ∂P = exp (∫ (exp (I * f x) - 1 - I * f x) ∂Λ)`. -/
theorem IsPoissonRandomMeasure.compensated_charFun_integral_eq
    (h : IsPoissonRandomMeasure P N Λ) {f : X → ℝ} (hf : Measurable f)
    (hf_int : Integrable f Λ) :
    ∫ ω, Complex.exp (Complex.I * (((∫ x, f x ∂N ω) - ∫ x, f x ∂Λ : ℝ) : ℂ)) ∂P =
      Complex.exp (∫ x, (Complex.exp (Complex.I * (f x : ℂ)) - 1 - Complex.I * (f x : ℂ)) ∂Λ) := by
  have hmin_int : Integrable (fun x ↦ min |f x| 1) Λ :=
    hf_int.norm.mono' (((continuous_abs.measurable.comp hf).min
      measurable_const).aestronglyMeasurable) (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (le_min (abs_nonneg _) zero_le_one), Real.norm_eq_abs]
      exact min_le_left _ _)
  have hexp_int : Integrable (fun x ↦ Complex.exp (Complex.I * (f x : ℂ)) - 1) Λ :=
    (integrable_cexp_neg_sub_one_of_integrable_min (g := fun x ↦ -Complex.I * (f x : ℂ))
      (measurable_const.mul hf.complex_ofReal) (fun x ↦ by simp)
      (by simpa [Complex.norm_real, Real.norm_eq_abs] using hmin_int)).congr
      (ae_of_all _ fun x ↦ by simp [neg_mul])
  have hIf_int : Integrable (fun x ↦ Complex.I * (f x : ℂ)) Λ := hf_int.ofReal.const_mul Complex.I
  have hlhs : (fun ω ↦ Complex.exp (Complex.I * (((∫ x, f x ∂N ω) - ∫ x, f x ∂Λ : ℝ) : ℂ))) =
      fun ω ↦ Complex.exp (-Complex.I * ((∫ x, f x ∂Λ : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((∫ x, f x ∂N ω : ℝ) : ℂ)) := by
    ext ω; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hlhs, integral_const_mul, h.real_campbell_eq hf hmin_int, ← Complex.exp_add]
  congr 1
  rw [integral_sub hexp_int hIf_int, integral_const_mul, integral_complex_ofReal]
  ring

/-- **Complex Campbell formula for a finite sum of functions** under `0 ≤ (∑ i ∈ s, F i x).re` and
componentwise `Integrable (fun x ↦ min ‖F i x‖ 1) Λ`. -/
theorem IsPoissonRandomMeasure.complex_campbell_finset_sum_eq {ι : Type*}
    (h : IsPoissonRandomMeasure P N Λ) (s : Finset ι) {F : ι → X → ℂ}
    (hF_meas : ∀ i ∈ s, Measurable (F i)) (hF_re : ∀ x, 0 ≤ (∑ i ∈ s, F i x).re)
    (hF_int : ∀ i ∈ s, Integrable (fun x ↦ min ‖F i x‖ 1) Λ) :
    ∫ ω, Complex.exp (- ∫ x, (∑ i ∈ s, F i x) ∂N ω) ∂P =
      Complex.exp (∫ x, (Complex.exp (- ∑ i ∈ s, F i x) - 1) ∂Λ) :=
  h.complex_campbell_eq (Finset.measurable_sum s hF_meas) hF_re
    (integrable_min_norm_finset_sum s (fun i hi ↦ (hF_meas i hi).stronglyMeasurable) hF_int)

/-- **Complex Campbell formula for a finite linear combination of set counts** (allowing
overlapping sets) when `Λ (B j) < ∞` and `0 ≤ (∑ j ∈ s, c j * (B j).indicator 1 x).re`. -/
theorem IsPoissonRandomMeasure.complex_campbell_finset_indicator_eq {ι : Type*}
    (h : IsPoissonRandomMeasure P N Λ) (s : Finset ι) {B : ι → Set X}
    (hB_meas : ∀ j ∈ s, MeasurableSet (B j)) (hB_fin : ∀ j ∈ s, Λ (B j) < ∞)
    {c : ι → ℂ} (hc_re : ∀ x, 0 ≤ (∑ j ∈ s, c j * (B j).indicator 1 x).re) :
    ∫ ω, Complex.exp (- ∑ j ∈ s, c j * ((N ω).real (B j) : ℂ)) ∂P =
      Complex.exp (∫ x, (Complex.exp (- ∑ j ∈ s, c j * (B j).indicator 1 x) - 1) ∂Λ) := by
  let F : ι → X → ℂ := fun j x ↦ c j * (B j).indicator 1 x
  have hF_meas : ∀ j ∈ s, Measurable (F j) :=
    fun j hj ↦ measurable_const.mul (measurable_const.indicator (hB_meas j hj))
  have hF_int : ∀ j ∈ s, Integrable (fun x ↦ min ‖F j x‖ 1) Λ := fun j hj ↦ by
    rw [show (fun x ↦ min ‖F j x‖ 1) = (B j).indicator (fun _ ↦ min ‖c j‖ 1) by
      ext x; by_cases hx : x ∈ B j <;> simp [F, hx], integrable_indicator_iff (hB_meas j hj)]
    exact integrableOn_const (hB_fin j hj).ne
  have hae : ∀ᵐ ω ∂P, ∑ j ∈ s, c j * ((N ω).real (B j) : ℂ) = ∫ x, (∑ j ∈ s, F j x) ∂N ω := by
    filter_upwards [(eventually_all_finset s).mpr fun j hj ↦
      h.ae_integrable_complex (hF_meas j hj) (hF_int j hj)] with ω hω
    rw [integral_finsetSum s hω]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [show F j = fun x ↦ c j * (((B j).indicator (1 : X → ℝ) x : ℝ) : ℂ) by
        ext x; by_cases hx : x ∈ B j <;> simp [F, hx],
        integral_const_mul, integral_complex_ofReal, integral_indicator_one (hB_meas j hj)]
  have hlhs : ∫ ω, Complex.exp (- ∑ j ∈ s, c j * ((N ω).real (B j) : ℂ)) ∂P =
      ∫ ω, Complex.exp (- ∫ x, (∑ j ∈ s, F j x) ∂N ω) ∂P :=
    integral_congr_ae (hae.mono fun ω hω ↦ by dsimp only; rw [hω])
  rw [hlhs, h.complex_campbell_finset_sum_eq s hF_meas hc_re hF_int]

end ComplexCampbell

end TauCeti.Probability
