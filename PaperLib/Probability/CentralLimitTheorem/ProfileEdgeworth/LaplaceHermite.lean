module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Bilateral Lattice Laplace Transforms and Probabilists' Hermite Fourier Identities

This module develops the bilateral lattice Laplace transform infrastructure and the probabilists'
Hermite Gaussian Fourier identity underlying saddle-point Edgeworth expansions on `ℤ`:

1. **Bilateral lattice Laplace transforms and compact Fourier inversion**: definition of
   `ProbabilityTheory.bilateralLatticeLaplace` and the open complex horizontal strip
   `ProbabilityTheory.complexStrip`, holomorphicity on vertical strips and `complexStrip` via the
   Weierstrass M-test, and compact Fourier inversion over `[-π, π]`.
2. **Probabilists' Hermite Gaussian Fourier identity**: integrability of polynomial-weighted
   complex Gaussian kernels and exact full-line Gaussian Fourier transform of `(i t)^m` yielding
   `Polynomial.hermite m` evaluated at `x` times `exp (-x^2 / 2)` under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.bilateralLatticeLaplace`, `ProbabilityTheory.complexStrip`: bilateral lattice
  Laplace transform and local saddle-point complex strip.
* `ProbabilityTheory.differentiableOn_bilateralLatticeLaplace`,
  `ProbabilityTheory.differentiableOn_bilateralLatticeLaplace_complexStrip`,
  `ProbabilityTheory.bilateralLatticeLaplace_fourier_inversion`: strip holomorphicity and compact
  Fourier inversion over `[-π, π]`.
* `ProbabilityTheory.integrable_pow_mul_cexp_neg_half_sq`,
  `ProbabilityTheory.gaussian_fourier_hermite`: Gaussian integrability and Fourier identity for
  probabilists' Hermite polynomials.

## References

* Emmanuel Kammerer, *Depth profile of depth-weighted trees with bounded weights*,
  arXiv:2607.05366 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Topology ENNReal BigOperators
open Filter MeasureTheory Set

namespace ProbabilityTheory

/-! ### Bilateral Lattice Laplace Transform and Compact Fourier Inversion -/

/-- Bilateral lattice Laplace transform
$\mathcal{L}_\mu(z) = \sum_{k \in \mathbb{Z}} \mu(k) e^{z k}$. -/
noncomputable def bilateralLatticeLaplace (μ : ℤ → ℝ) (z : ℂ) : ℂ :=
  ∑' k : ℤ, (μ k : ℂ) * Complex.exp (z * (k : ℂ))

theorem bilateralLatticeLaplace_def (μ : ℤ → ℝ) (z : ℂ) :
    bilateralLatticeLaplace μ z = ∑' k : ℤ, (μ k : ℂ) * Complex.exp (z * (k : ℂ)) :=
  bilateralLatticeLaplace.eq_1 μ z

/-- Conjugation symmetry $\mathcal{L}_\mu(\overline{z}) = \overline{\mathcal{L}_\mu(z)}$ for real
lattice profiles. -/
@[simp]
theorem bilateralLatticeLaplace_conj (μ : ℤ → ℝ) (z : ℂ) :
    bilateralLatticeLaplace μ (starRingEnd ℂ z) =
      starRingEnd ℂ (bilateralLatticeLaplace μ z) := by
  simp only [bilateralLatticeLaplace_def, Complex.conj_tsum, map_mul, Complex.conj_ofReal,
    ← Complex.exp_conj, map_intCast]

/-- Real-valuedness of $\mathcal{L}_\mu(\beta)$ on the real axis. -/
@[simp]
theorem bilateralLatticeLaplace_ofReal_im (μ : ℤ → ℝ) (β : ℝ) :
    (bilateralLatticeLaplace μ (β : ℂ)).im = 0 := by
  rw [← Complex.conj_eq_iff_im, ← bilateralLatticeLaplace_conj, Complex.conj_ofReal]

/-- Norm symmetry $\|\mathcal{L}_\mu(\beta - i u)\| = \|\mathcal{L}_\mu(\beta + i u)\|$ along
vertical lines. -/
theorem norm_bilateralLatticeLaplace_sub_I_mul (μ : ℤ → ℝ) (β u : ℝ) :
    ‖bilateralLatticeLaplace μ ((β : ℂ) - Complex.I * (u : ℂ))‖ =
      ‖bilateralLatticeLaplace μ ((β : ℂ) + Complex.I * (u : ℂ))‖ := by
  have hconj :
      (β : ℂ) - Complex.I * (u : ℂ) = starRingEnd ℂ ((β : ℂ) + Complex.I * (u : ℂ)) := by
    simp [map_add, map_mul, sub_eq_add_neg]
  rw [hconj, bilateralLatticeLaplace_conj, Complex.norm_conj]

/-- Triangle inequality bound $\|\mathcal{L}_\mu(z)\| \le \sum_{k \in \mathbb{Z}} |\mu(k)|
e^{\mathrm{Re}(z) k}$. -/
theorem norm_bilateralLatticeLaplace_le {μ : ℤ → ℝ} {z : ℂ}
    (hμ : Summable fun k : ℤ ↦ |μ k| * Real.exp (z.re * k)) :
    ‖bilateralLatticeLaplace μ z‖ ≤ ∑' k : ℤ, |μ k| * Real.exp (z.re * k) := by
  rw [bilateralLatticeLaplace_def]
  have hterm : ∀ k : ℤ,
      ‖(μ k : ℂ) * Complex.exp (z * (k : ℂ))‖ = |μ k| * Real.exp (z.re * k) :=
    fun k ↦ by simp [Complex.norm_exp]
  exact (norm_tsum_le_tsum_norm (hμ.congr fun k ↦ (hterm k).symm)).trans_eq (tsum_congr hterm)

/-- Open complex horizontal strip $\{z \in \mathbb{C} \mid \beta_1 < \mathrm{Re}(z) < \beta_2 \land
|\mathrm{Im}(z)| < \eta\}$. -/
def complexStrip (β₁ β₂ η : ℝ) : Set ℂ :=
  {z : ℂ | β₁ < z.re ∧ z.re < β₂ ∧ |z.im| < η}

theorem complexStrip_def (β₁ β₂ η : ℝ) :
    complexStrip β₁ β₂ η = {z : ℂ | β₁ < z.re ∧ z.re < β₂ ∧ |z.im| < η} :=
  complexStrip.eq_1 β₁ β₂ η

@[simp]
theorem mem_complexStrip {β₁ β₂ η : ℝ} {z : ℂ} :
    z ∈ complexStrip β₁ β₂ η ↔ β₁ < z.re ∧ z.re < β₂ ∧ |z.im| < η := by
  rw [complexStrip_def]; rfl

/-- Openness of `complexStrip β₁ β₂ η`. -/
theorem isOpen_complexStrip (β₁ β₂ η : ℝ) : IsOpen (complexStrip β₁ β₂ η) := by
  have h1 : IsOpen {z : ℂ | β₁ < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {z : ℂ | z.re < β₂} := isOpen_lt Complex.continuous_re continuous_const
  have h3 : IsOpen {z : ℂ | |z.im| < η} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  simpa [complexStrip_def, Set.ofPred_and] using h1.inter (h2.inter h3)

/-- Convexity of `complexStrip β₁ β₂ η` over `ℝ`. -/
theorem convex_complexStrip (β₁ β₂ η : ℝ) : Convex ℝ (complexStrip β₁ β₂ η) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [mem_complexStrip] at hz₁ hz₂ ⊢
  have hre : (a • z₁ + b • z₂).re = a * z₁.re + b * z₂.re := by simp [Complex.real_smul]
  have him : (a • z₁ + b • z₂).im = a * z₁.im + b * z₂.im := by simp [Complex.real_smul]
  have hlt : ∀ {c x y : ℝ}, c < x → c < y → c < a * x + b * y := fun {c x y} hx hy ↦ by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simpa [show b = 1 by linarith] using hy
    · calc c = a * c + b * c := by rw [← add_mul, hab, one_mul]
        _ < a * x + b * y := by
          nlinarith [mul_pos ha_pos (sub_pos.mpr hx), mul_nonneg hb (sub_pos.mpr hy).le]
  have hgt : ∀ {c x y : ℝ}, x < c → y < c → a * x + b * y < c := fun {c x y} hx hy ↦ by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simpa [show b = 1 by linarith] using hy
    · calc a * x + b * y < a * c + b * c := by
            nlinarith [mul_pos ha_pos (sub_pos.mpr hx), mul_nonneg hb (sub_pos.mpr hy).le]
        _ = c := by rw [← add_mul, hab, one_mul]
  refine ⟨hre ▸ hlt hz₁.1 hz₂.1, hre ▸ hgt hz₁.2.1 hz₂.2.1, ?_⟩
  rw [him]
  exact (abs_add_le _ _).trans_lt (by
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]; exact hgt hz₁.2.2 hz₂.2.2)

/-- Inclusion of the real interval `(β₁, β₂)` in `complexStrip β₁ β₂ η` when `0 < η`. -/
theorem ofReal_mem_complexStrip {β₁ β₂ η β : ℝ} (hβ : β ∈ Set.Ioo β₁ β₂) (hη : 0 < η) :
    (β : ℂ) ∈ complexStrip β₁ β₂ η := by
  simpa [mem_complexStrip, hη] using hβ

/-- Holomorphicity of `bilateralLatticeLaplace μ` on the open vertical strip
`{z : ℂ | β₁ < z.re ∧ z.re < β₂}`. -/
theorem differentiableOn_bilateralLatticeLaplace {μ : ℤ → ℝ} {β₁ β₂ : ℝ}
    (hsum : ∀ β ∈ Set.Ioo β₁ β₂, Summable fun k : ℤ ↦ |μ k| * Real.exp (β * k)) :
    DifferentiableOn ℂ (bilateralLatticeLaplace μ) {z : ℂ | β₁ < z.re ∧ z.re < β₂} := by
  intro z₀ hz₀
  let b₁ : ℝ := (β₁ + z₀.re) / 2
  let b₂ : ℝ := (z₀.re + β₂) / 2
  have hb₁ : b₁ ∈ Set.Ioo β₁ β₂ := by dsimp only [b₁]; constructor <;> linarith [hz₀.1, hz₀.2]
  have hb₂ : b₂ ∈ Set.Ioo β₁ β₂ := by dsimp only [b₂]; constructor <;> linarith [hz₀.1, hz₀.2]
  let U : Set ℂ := {z : ℂ | b₁ < z.re ∧ z.re < b₂}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hdiffU : DifferentiableOn ℂ (bilateralLatticeLaplace μ) U := by
    rw [show bilateralLatticeLaplace μ =
        fun z ↦ ∑' k : ℤ, (μ k : ℂ) * Complex.exp (z * (k : ℂ)) from
      funext (bilateralLatticeLaplace_def μ)]
    refine Complex.differentiableOn_tsum_of_summable_norm
      ((hsum b₁ hb₁).add (hsum b₂ hb₂)) (fun k ↦ ?_) hU_open (fun k z hz ↦ ?_)
    · exact ((differentiable_id.mul_const (k : ℂ)).cexp.const_mul (μ k : ℂ)).differentiableOn
    · have hre_le : z.re * (k : ℝ) ≤ max (b₁ * (k : ℝ)) (b₂ * (k : ℝ)) := by
        rcases le_total (0 : ℝ) (k : ℝ) with hk | hk
        · exact le_max_of_le_right (mul_le_mul_of_nonneg_right hz.2.le hk)
        · exact le_max_of_le_left (mul_le_mul_of_nonpos_right hz.1.le hk)
      have hexp_le : Real.exp (z.re * k) ≤ Real.exp (b₁ * k) + Real.exp (b₂ * k) := by
        have hm : Real.exp (max (b₁ * k) (b₂ * k)) =
            max (Real.exp (b₁ * k)) (Real.exp (b₂ * k)) := by
          rcases le_total (b₁ * k) (b₂ * k) with h | h <;> simp [h, Real.exp_le_exp.mpr]
        exact (Real.exp_le_exp.mpr hre_le).trans <| hm.trans_le <|
          max_le (le_add_of_nonneg_right (Real.exp_pos _).le)
            (le_add_of_nonneg_left (Real.exp_pos _).le)
      calc ‖(μ k : ℂ) * Complex.exp (z * (k : ℂ))‖
          = |μ k| * Real.exp (z.re * k) := by simp [Complex.norm_exp]
        _ ≤ |μ k| * (Real.exp (b₁ * k) + Real.exp (b₂ * k)) :=
          mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)
        _ = |μ k| * Real.exp (b₁ * k) + |μ k| * Real.exp (b₂ * k) := by ring
  have hzU : z₀ ∈ U := by dsimp only [U, b₁, b₂]; constructor <;> linarith [hz₀.1, hz₀.2]
  exact (hdiffU.differentiableAt (hU_open.mem_nhds hzU)).differentiableWithinAt

/-- Holomorphicity of `bilateralLatticeLaplace μ` on `complexStrip β₁ β₂ η`. -/
theorem differentiableOn_bilateralLatticeLaplace_complexStrip {μ : ℤ → ℝ} {β₁ β₂ η : ℝ}
    (hsum : ∀ β ∈ Set.Ioo β₁ β₂, Summable fun k : ℤ ↦ |μ k| * Real.exp (β * k)) :
    DifferentiableOn ℂ (bilateralLatticeLaplace μ) (complexStrip β₁ β₂ η) :=
  (differentiableOn_bilateralLatticeLaplace hsum).mono fun _ hz ↦
    let h := mem_complexStrip.mp hz; ⟨h.1, h.2.1⟩

/-- Continuity of `u ↦ bilateralLatticeLaplace μ (β + i u)` along a vertical line. -/
theorem continuous_bilateralLatticeLaplace_vertical {μ : ℤ → ℝ} {β : ℝ}
    (hμ : Summable fun k : ℤ ↦ |μ k| * Real.exp (β * k)) :
    Continuous fun u : ℝ ↦ bilateralLatticeLaplace μ ((β : ℂ) + Complex.I * (u : ℂ)) := by
  simp_rw [bilateralLatticeLaplace_def]
  exact continuous_tsum (fun k ↦ by fun_prop) hμ fun k u ↦ by simp [Complex.norm_exp]

/-- Uniform norm bound along a vertical line $\mathrm{Re}(z) = \beta$. -/
theorem norm_bilateralLatticeLaplace_vertical_le {μ : ℤ → ℝ} {β : ℝ}
    (hμ : Summable fun k : ℤ ↦ |μ k| * Real.exp (β * k)) (u : ℝ) :
    ‖bilateralLatticeLaplace μ ((β : ℂ) + Complex.I * (u : ℂ))‖ ≤
      ∑' k : ℤ, |μ k| * Real.exp (β * k) := by
  have hre : ((β : ℂ) + Complex.I * (u : ℂ)).re = β := by simp
  simpa [hre] using norm_bilateralLatticeLaplace_le (μ := μ)
    (z := (β : ℂ) + Complex.I * (u : ℂ)) (by simpa [hre] using hμ)

private lemma intervalIntegral_cexp_I_mul_intCast (k : ℤ) :
    ∫ t in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (t : ℂ) * (k : ℂ)) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp only [Int.cast_zero, mul_zero, Complex.exp_zero, intervalIntegral.integral_const,
      sub_neg_eq_add, Complex.real_smul, mul_one]
    push_cast; ring
  · have hk_ne : (Complex.I * (k : ℂ)) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    let F : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (t : ℂ) * (k : ℂ)) / (Complex.I * (k : ℂ))
    have hderiv : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp (Complex.I * (t : ℂ) * (k : ℂ))) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ) * (k : ℂ))
          (Complex.I * (k : ℂ)) t := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I).mul_const (k : ℂ)
      simpa [F, mul_div_cancel_right₀ _ hk_ne] using hlin.cexp.div_const (Complex.I * (k : ℂ))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hper : Complex.exp (Complex.I * (Real.pi : ℂ) * (k : ℂ)) =
        Complex.exp (Complex.I * ((-Real.pi : ℝ) : ℂ) * (k : ℂ)) := by
      rw [show Complex.I * (Real.pi : ℂ) * (k : ℂ) =
          Complex.I * ((-Real.pi : ℝ) : ℂ) * (k : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp [F, hper]

/-- Complex compact Fourier inversion recovering $e^{\beta k} \mu(k)$ from
$\mathcal{L}_\mu(\beta + i u)$ over $[-\pi, \pi]$. -/
theorem ofReal_exp_mul_eq_inv_two_pi_mul_integral_bilateralLatticeLaplace {μ : ℤ → ℝ} {β : ℝ}
    (hμ : Summable fun k : ℤ ↦ |μ k| * Real.exp (β * k)) (k : ℤ) :
    ((Real.exp (β * k) * μ k : ℝ) : ℂ) =
      (2 * (Real.pi : ℂ))⁻¹ *
        ∫ u in (-Real.pi)..Real.pi,
          bilateralLatticeLaplace μ ((β : ℂ) + Complex.I * (u : ℂ)) *
            Complex.exp (-Complex.I * (k : ℂ) * (u : ℂ)) := by
  let F : ℤ → ℝ → ℂ := fun m u ↦
    (μ m : ℂ) * Complex.exp (((β : ℂ) + Complex.I * (u : ℂ)) * (m : ℂ)) *
      Complex.exp (-Complex.I * (k : ℂ) * (u : ℂ))
  have hrew : ∀ u : ℝ,
      bilateralLatticeLaplace μ ((β : ℂ) + Complex.I * (u : ℂ)) *
        Complex.exp (-Complex.I * (k : ℂ) * (u : ℂ)) = ∑' m : ℤ, F m u := fun u ↦ by
    rw [bilateralLatticeLaplace_def, ← tsum_mul_right]
  let ν : Measure ℝ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)
  have hbound : ∑' m : ℤ, ∫⁻ u, ‖F m u‖ₑ ∂ν ≠ ∞ := by
    have hnorm : ∀ m u, ‖F m u‖ₑ = ENNReal.ofReal (|μ m| * Real.exp (β * m)) := fun m u ↦ by
      rw [← ofReal_norm]; congr 1; dsimp only [F]; simp [Complex.norm_exp]
    simp only [hnorm, lintegral_const]
    have hvol : ν Set.univ = ENNReal.ofReal (2 * Real.pi) := by
      simp [ν, Real.volume_Ioc, sub_neg_eq_add, two_mul]
    rw [hvol, ENNReal.tsum_mul_right]
    refine ENNReal.mul_ne_top ?_ ENNReal.ofReal_ne_top
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) hμ]
    exact ENNReal.ofReal_ne_top
  have hswap : ∫ u in (-Real.pi)..Real.pi, (∑' m : ℤ, F m u) =
      ∑' m : ℤ, ∫ u in (-Real.pi)..Real.pi, F m u := by
    simp_rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    exact integral_tsum (fun m ↦ (Continuous.aestronglyMeasurable (by fun_prop)).restrict) hbound
  have hterm : ∀ m : ℤ, ∫ u in (-Real.pi)..Real.pi, F m u =
      if m = k then (μ k : ℂ) * (Real.exp (β * k) : ℂ) * (2 * Real.pi : ℂ) else 0 := fun m ↦ by
    have hF_eq : ∀ u : ℝ, F m u = ((μ m : ℂ) * (Real.exp (β * m) : ℂ)) *
        Complex.exp (Complex.I * (u : ℂ) * ((m - k : ℤ) : ℂ)) := fun u ↦ by
      dsimp only [F]
      rw [Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
      conv_rhs => rw [mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    simp_rw [hF_eq, intervalIntegral.integral_const_mul, intervalIntegral_cexp_I_mul_intCast,
      sub_eq_zero]
    split_ifs with hm
    · subst hm; rfl
    · simp
  simp_rw [hrew, hswap, hterm, tsum_ite_eq]
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  push_cast; field_simp [h2pi]

/-- Real-part compact Fourier inversion recovering $e^{\beta k} \mu(k)$ over $[-\pi, \pi]$. -/
theorem bilateralLatticeLaplace_fourier_inversion {μ : ℤ → ℝ} {β : ℝ}
    (hμ : Summable fun k : ℤ ↦ |μ k| * Real.exp (β * k)) (k : ℤ) :
    Real.exp (β * k) * μ k =
      (2 * Real.pi)⁻¹ *
        (∫ u in (-Real.pi)..Real.pi,
          bilateralLatticeLaplace μ ((β : ℂ) + Complex.I * (u : ℂ)) *
            Complex.exp (-Complex.I * (k : ℂ) * (u : ℂ))).re := by
  have h := congrArg Complex.re
    (ofReal_exp_mul_eq_inv_two_pi_mul_integral_bilateralLatticeLaplace hμ k)
  rw [Complex.ofReal_re] at h
  rw [h, show (2 * (Real.pi : ℂ))⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul]

/-! ### Probabilists' Hermite Gaussian Fourier Identity -/

/-- Bochner integrability on `ℝ` of polynomial-weighted Gaussian Fourier integrands
$t \mapsto t^k e^{-t^2 / 2} e^{-i t x}$. -/
theorem integrable_pow_mul_cexp_neg_half_sq (k : ℕ) (x : ℝ) :
    Integrable (fun t : ℝ ↦
      (t : ℂ) ^ k * Complex.exp (-((t : ℂ) ^ 2 / 2)) *
        Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ))) := by
  have h0 : Integrable (fun t : ℝ ↦ ‖t ^ (k : ℝ) * Real.exp (-(1 / 2) * t ^ 2)‖) :=
    (integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) k] : (-1 : ℝ) < (k : ℝ))).norm
  have hbase : Integrable (fun t : ℝ ↦ |t| ^ k * Real.exp (-(1 / 2) * t ^ 2)) :=
    h0.congr (Filter.Eventually.of_forall fun t ↦ by
      dsimp only
      rw [Real.rpow_natCast, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)])
  refine hbase.mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (Filter.Eventually.of_forall fun t ↦ ?_)
  have hre : (-((t : ℂ) ^ 2 / 2)).re = -(1 / 2) * t ^ 2 := by
    rw [Complex.neg_re, ← Complex.ofReal_pow, show (2 : ℂ) = ((2 : ℝ) : ℂ) by rfl,
      ← Complex.ofReal_div, Complex.ofReal_re]
    ring
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_exp, Complex.norm_exp,
    hre, show (-Complex.I * (t : ℂ) * (x : ℂ)).re = 0 by simp [Complex.mul_re],
    Real.exp_zero, mul_one, Real.norm_eq_abs]

private lemma gaussian_fourier_hermite_integral_rec (m : ℕ) (x : ℝ) :
    ∫ t : ℝ, (Complex.I * (t : ℂ)) ^ (m + 1) * Complex.exp (-((t : ℂ) ^ 2 / 2)) *
        Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) =
      (x : ℂ) * (∫ t : ℝ, (Complex.I * (t : ℂ)) ^ m * Complex.exp (-((t : ℂ) ^ 2 / 2)) *
        Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ))) -
      (m : ℂ) * (∫ t : ℝ, (Complex.I * (t : ℂ)) ^ (m - 1) * Complex.exp (-((t : ℂ) ^ 2 / 2)) *
        Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ))) := by
  let u : ℝ → ℂ := fun t ↦ -Complex.I * (Complex.I * (t : ℂ)) ^ m *
    Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ))
  let u' : ℝ → ℂ := fun t ↦ ((m : ℂ) * (Complex.I * (t : ℂ)) ^ (m - 1) -
    (x : ℂ) * (Complex.I * (t : ℂ)) ^ m) * Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ))
  let v : ℝ → ℂ := fun t ↦ Complex.exp (-((t : ℂ) ^ 2 / 2))
  let v' : ℝ → ℂ := fun t ↦ -(t : ℂ) * Complex.exp (-((t : ℂ) ^ 2 / 2))
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hu : ∀ t : ℝ, HasDerivAt u (u' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
    have hexp_arg : HasDerivAt (fun s : ℝ ↦ -Complex.I * (s : ℂ) * (x : ℂ))
        (-Complex.I * (x : ℂ)) t := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-Complex.I)).mul_const (x : ℂ)
    convert ((h1.fun_pow m).const_mul (-Complex.I)).fun_mul hexp_arg.cexp using 1
    dsimp only [u']
    rcases m with _ | k
    · simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul, Nat.zero_sub, zero_sub]
      linear_combination -(x : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) * hI2
    · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      linear_combination
        (((k : ℂ) + 1) * (Complex.I * (t : ℂ)) ^ k - (x : ℂ) * (Complex.I * (t : ℂ)) ^ (k + 1)) *
          Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) * hI2
  have hv : ∀ t : ℝ, HasDerivAt v (v' t) t := fun t ↦ by
    have hsq : HasDerivAt (fun s : ℝ ↦ -((s : ℂ) ^ 2 / 2)) (-(t : ℂ)) t := by
      simpa using (((Complex.ofRealCLM.hasDerivAt (x := t)).fun_pow 2).div_const (2 : ℂ)).fun_neg
    simpa [v', mul_comm] using hsq.cexp
  have hint : ∀ (k : ℕ) (c : ℂ), Integrable (fun t : ℝ ↦
      c * ((t : ℂ) ^ k * Complex.exp (-((t : ℂ) ^ 2 / 2)) *
        Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)))) :=
    fun k c ↦ (integrable_pow_mul_cexp_neg_half_sq k x).const_mul c
  have huv' : Integrable (u * v') := (hint (m + 1) (Complex.I ^ (m + 1))).congr
    (Filter.Eventually.of_forall fun t ↦ by
      dsimp only [Pi.mul_apply, u, v']; rw [mul_pow, pow_succ, pow_succ]; ring)
  have hu'v : Integrable (u' * v) :=
    ((hint (m - 1) ((m : ℂ) * Complex.I ^ (m - 1))).sub
      (hint m ((x : ℂ) * Complex.I ^ m))).congr (Filter.Eventually.of_forall fun t ↦ by
      dsimp only [Pi.mul_apply, Pi.sub_apply, u', v]; rw [mul_pow, mul_pow]; ring)
  have huv : Integrable (u * v) := (hint m (-Complex.I * Complex.I ^ m)).congr
    (Filter.Eventually.of_forall fun t ↦ by dsimp only [Pi.mul_apply, u, v]; rw [mul_pow]; ring)
  have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun t _ ↦ hu t) (fun t _ ↦ hv t) huv' hu'v huv
  have hlhs : ∀ t : ℝ, u t * v' t = (Complex.I * (t : ℂ)) ^ (m + 1) *
      Complex.exp (-((t : ℂ) ^ 2 / 2)) * Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) := fun t ↦ by
    dsimp only [u, v']; rw [pow_succ]; ring_nf
  have hrhs1 : Integrable (fun t : ℝ ↦ (m : ℂ) * ((Complex.I * (t : ℂ)) ^ (m - 1) *
      Complex.exp (-((t : ℂ) ^ 2 / 2)) * Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)))) :=
    (hint (m - 1) ((m : ℂ) * Complex.I ^ (m - 1))).congr
      (Filter.Eventually.of_forall fun t ↦ by dsimp only; rw [mul_pow]; ring)
  have hrhs2 : Integrable (fun t : ℝ ↦ (x : ℂ) * ((Complex.I * (t : ℂ)) ^ m *
      Complex.exp (-((t : ℂ) ^ 2 / 2)) * Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)))) :=
    (hint m ((x : ℂ) * Complex.I ^ m)).congr
      (Filter.Eventually.of_forall fun t ↦ by dsimp only; rw [mul_pow]; ring)
  have hrhs_eq : ∀ t : ℝ, u' t * v t =
      (m : ℂ) * ((Complex.I * (t : ℂ)) ^ (m - 1) * Complex.exp (-((t : ℂ) ^ 2 / 2)) *
        Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ))) -
      (x : ℂ) * ((Complex.I * (t : ℂ)) ^ m * Complex.exp (-((t : ℂ) ^ 2 / 2)) *
        Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ))) := fun t ↦ by dsimp only [u', v]; ring
  simp_rw [hlhs, hrhs_eq] at hibp
  rw [integral_sub hrhs1 hrhs2, integral_const_mul, integral_const_mul] at hibp
  rw [hibp]; ring

/-- Gaussian Fourier identity for probabilists' Hermite polynomials:
$(2\pi)^{-1/2} \int_{\mathbb{R}} (i t)^m e^{-t^2 / 2} e^{-i t x} \, dt = \mathrm{He}_m(x)
e^{-x^2 / 2}$. -/
theorem gaussian_fourier_hermite (m : ℕ) (x : ℝ) :
    ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        ∫ t : ℝ, (Complex.I * (t : ℂ)) ^ m * Complex.exp (-((t : ℂ) ^ 2 / 2)) *
          Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) =
      (((Polynomial.aeval x (Polynomial.hermite m) : ℝ) * Real.exp (-x ^ 2 / 2) : ℝ) : ℂ) := by
  let J : ℕ → ℂ := fun k ↦ ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
    ∫ t : ℝ, (Complex.I * (t : ℂ)) ^ k * Complex.exp (-((t : ℂ) ^ 2 / 2)) *
      Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ))
  let H : ℕ → ℂ := fun k ↦
    (((Polynomial.aeval x (Polynomial.hermite k) : ℝ) * Real.exp (-x ^ 2 / 2) : ℝ) : ℂ)
  have hJ0 : J 0 = H 0 := by
    dsimp only [J, H]
    simp only [pow_zero, one_mul, Polynomial.hermite_zero, map_one]
    have hg := _root_.fourierIntegral_gaussian (b := (1 / 2 : ℂ)) (by norm_num) (-x : ℂ)
    have hrew : (fun t : ℝ ↦ Complex.exp (-((t : ℂ) ^ 2 / 2)) *
        Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ))) =
        fun t : ℝ ↦ Complex.exp (Complex.I * (-x : ℂ) * (t : ℂ)) *
          Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) ^ 2) := by
      ext t; rw [mul_comm]; congr 2 <;> ring
    have hsqrt : ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) =
        (Real.sqrt (2 * Real.pi) : ℂ) := by
      rw [div_div_eq_mul_div, div_one, mul_comm, Real.sqrt_eq_rpow,
        Complex.ofReal_cpow (mul_nonneg two_pos.le Real.pi_pos.le)]
      push_cast; rfl
    have hsq_pos : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    rw [hrew, hg, hsqrt, ← mul_assoc, inv_mul_cancel₀ hsq_pos, one_mul]
    push_cast; congr 1; ring
  have hJ1 : J 1 = H 1 := by
    have hJ : J 1 = (x : ℂ) * J 0 := by
      dsimp only [J]; rw [gaussian_fourier_hermite_integral_rec 0 x]; simp [mul_left_comm]
    rw [hJ, hJ0]
    simp only [H, Polynomial.hermite_one, Polynomial.aeval_X, Polynomial.hermite_zero, map_one,
      one_mul]
    push_cast; ring
  have hrec : ∀ k : ℕ, J (k + 2) = (x : ℂ) * J (k + 1) - ((k : ℂ) + 1) * J k ∧
      H (k + 2) = (x : ℂ) * H (k + 1) - ((k : ℂ) + 1) * H k := fun k ↦ by
    refine ⟨?_, ?_⟩
    · dsimp only [J]; rw [gaussian_fourier_hermite_integral_rec (k + 1) x]; push_cast; ring
    · dsimp only [H]
      have hhe := congrArg (Polynomial.aeval x) (Polynomial.hermite_add_two k)
      simp only [map_sub, map_mul, Polynomial.aeval_X] at hhe
      have hhe' : (Polynomial.aeval x (Polynomial.hermite (k + 2)) : ℝ) =
          x * (Polynomial.aeval x (Polynomial.hermite (k + 1)) : ℝ) -
            ((k : ℝ) + 1) * (Polynomial.aeval x (Polynomial.hermite k) : ℝ) := by
        simpa [add_comm] using hhe
      rw [hhe']; push_cast; ring
  have hall : ∀ k : ℕ, J k = H k ∧ J (k + 1) = H (k + 1) := fun k ↦ by
    induction k with
    | zero => exact ⟨hJ0, hJ1⟩
    | succ k ih => exact ⟨ih.2, by rw [(hrec k).1, (hrec k).2, ih.1, ih.2]⟩
  exact (hall m).1

end ProbabilityTheory
