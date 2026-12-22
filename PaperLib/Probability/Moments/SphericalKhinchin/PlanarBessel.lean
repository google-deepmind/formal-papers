/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.RadonTransform.BesselZero
public import PaperLib.Probability.Moments.SphericalKhinchin.IsotropicGaussian

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

/-!
# Planar Bessel Characteristic Function and Cosine-Difference Identities

This module connects the planar spherical characteristic function to the canonical zeroth-order
Bessel function `Real.besselJ 0` via the cosine-integral identity
$J_0(u) = \frac{1}{\pi}\int_0^\pi \cos(u \cos\theta)\,\mathrm{d}\theta$, and establishes its
cosine-difference and projection-norm identities, alternating partial-sum bounds on $[0, 12/5]$,
the exact $L^2$ Fourier--Bessel integral
$\int_0^\infty (1 - J_0(u)^2) / u^2\,\mathrm{d}u = 4 / \pi$, and the uniform tail bound
$|J_0(u)| \le \frac{1}{2}$ for $u \ge \frac{12}{5}$.

## Main declarations

* `ProbabilityTheory.besselJ_zero_eq_integral_cos`,
  `ProbabilityTheory.abs_besselJ_zero_sub_le`: cosine-integral representation and global
  $(2/\pi)$-Lipschitz bound for `Real.besselJ 0`, together with the spherical/Gaussian
  characteristic formulas (`integral_cos_inner_uniformSphereMeasure_dim_two`,
  `integral_cos_inner_isotropicSphereGaussian`,
  `integral_cos_inner_isotropicSphereGaussian_dim_two`).
* `ProbabilityTheory.integrableOn_one_sub_cos_div_sq`,
  `ProbabilityTheory.integral_one_sub_cos_div_sq_Ioi`,
  `ProbabilityTheory.integral_abs_inner_uniformSphereMeasure_dim_two`: cosine-difference integral
  and planar projection norm.
* `ProbabilityTheory.sum_le_besselJ_zero`, `ProbabilityTheory.besselJ_zero_le_sum`,
  `ProbabilityTheory.besselJ_zero_le_quad`,
  `ProbabilityTheory.besselJ_zero_le_exp_neg_sq_div_four`,
  `ProbabilityTheory.poly5_le_besselJ_zero`, `ProbabilityTheory.besselJ_zero_pos_of_le`:
  alternating partial-sum bounds on $[0, 12/5]$.
* `ProbabilityTheory.integrableOn_one_sub_sq_besselJ_zero_div_sq`,
  `ProbabilityTheory.integral_Ioi_one_sub_sq_besselJ_zero_div_sq`,
  `ProbabilityTheory.abs_besselJ_zero_le_half`: exact $L^2$ Fourier--Bessel integral and
  tail bound $|J_0(u)| \le 1/2$ for $u \ge 12/5$.

## References

* Jacek Jakimiuk, Colin Tang, Tomasz Tkocz, *Khinchin inequalities for uniforms on spheres with
  a deficit*, arXiv:2506.22040 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module ProbabilityTheory Set
open TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Planar Bessel Function $J_0$ and Spherical/Gaussian Characteristic Formulas -/

private lemma integral_cos_pow_even_zero_pi (k : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * k) =
      Real.pi * ((2 * k).factorial : ℝ) / ((4 : ℝ) ^ k * (k.factorial : ℝ) ^ 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := integral_cos_pow (a := (0 : ℝ)) (b := Real.pi) (n := 2 * k)
    simp only [Real.sin_pi, mul_zero, Real.sin_zero, sub_self, zero_div, zero_add] at hstep
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, hstep, ih]
    have hfac1 : ((2 * k + 2).factorial : ℝ) =
        ((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) * ((2 * k).factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have hfac2 : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2k2 : ((2 * k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [hfac1, hfac2, pow_succ]
    push_cast at hk1 h2k2 ⊢
    field_simp [hk1, h2k2, hkfac]; ring

/-- **Cosine-integral representation of `Real.besselJ 0`.** For every $u \in \mathbb{R}$,
$J_0(u) = \frac{1}{\pi} \int_0^\pi \cos(u \cos\theta)\,\mathrm{d}\theta$. -/
theorem besselJ_zero_eq_integral_cos (u : ℝ) :
    Real.besselJ 0 u = (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (u * Real.cos θ) := by
  let F : ℕ → ℝ → ℝ := fun k θ ↦
    (-1 : ℝ) ^ k * (u * Real.cos θ) ^ (2 * k) / ((2 * k).factorial : ℝ)
  let bound : ℕ → ℝ → ℝ := fun k _ ↦ |u| ^ (2 * k) / ((2 * k).factorial : ℝ)
  have hsum_bound : Summable (fun k : ℕ ↦ |u| ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
    have hexp : Summable (fun n : ℕ ↦ |u| ^ n / (n.factorial : ℝ)) :=
      (NormedSpace.expSeries_div_hasSum_exp |u|).summable
    exact hexp.comp_injective fun a b (hab : 2 * a = 2 * b) ↦ by omega
  have hsum_int : HasSum (fun k : ℕ ↦ ∫ θ in (0 : ℝ)..Real.pi, F k θ)
      (∫ θ in (0 : ℝ)..Real.pi, Real.cos (u * Real.cos θ)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence bound ?_ ?_ ?_ ?_ ?_
    · intro k
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · intro k
      filter_upwards with θ _
      rw [Real.norm_eq_abs]
      dsimp only [F, bound]
      rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow, abs_mul,
        mul_pow, abs_of_nonneg (a := ((2 * k).factorial : ℝ)) (Nat.cast_nonneg _)]
      have hcos : |Real.cos θ| ^ (2 * k) ≤ 1 :=
        pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ)
      calc |u| ^ (2 * k) * |Real.cos θ| ^ (2 * k) / ((2 * k).factorial : ℝ)
          ≤ |u| ^ (2 * k) * 1 / ((2 * k).factorial : ℝ) := by gcongr
        _ = |u| ^ (2 * k) / ((2 * k).factorial : ℝ) := by rw [mul_one]
    · exact ae_of_all _ fun _ _ ↦ hsum_bound
    · exact intervalIntegrable_const (c := ∑' k : ℕ, |u| ^ (2 * k) / ((2 * k).factorial : ℝ))
    · exact ae_of_all _ fun θ _ ↦ Real.hasSum_cos (u * Real.cos θ)
  have hscaled : HasSum
      (fun k : ℕ ↦ (-1 : ℝ) ^ k * (u / 2) ^ (2 * k) / ((k.factorial : ℝ) * (k.factorial : ℝ)))
      ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (u * Real.cos θ)) := by
    refine (hsum_int.mul_left (1 / Real.pi)).congr_fun fun k ↦ ?_
    dsimp only [F]
    have hfactor :
        (fun θ : ℝ ↦ (-1 : ℝ) ^ k * (u * Real.cos θ) ^ (2 * k) / ((2 * k).factorial : ℝ)) =
        fun θ : ℝ ↦ ((-1 : ℝ) ^ k * u ^ (2 * k) / ((2 * k).factorial : ℝ)) *
          Real.cos θ ^ (2 * k) := by
      funext θ; rw [mul_pow]; ring
    rw [hfactor, intervalIntegral.integral_const_mul, integral_cos_pow_even_zero_pi k]
    have h2kfac : ((2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hkfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfour : (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) := by rw [pow_mul]; norm_num
    rw [div_pow, ← hfour]
    field_simp [Real.pi_ne_zero, h2kfac, hkfac]
  have hbessel : HasSum
      (fun k : ℕ ↦ (-1 : ℝ) ^ k * (u / 2) ^ (2 * k) / ((k.factorial : ℝ) * (k.factorial : ℝ)))
      (Real.besselJ 0 u) := by
    simpa only [Nat.cast_zero, add_zero] using Real.hasSum_besselJ_natCast 0 u
  exact hbessel.unique hscaled

private lemma integral_abs_cos_zero_pi : ∫ θ in (0 : ℝ)..Real.pi, |Real.cos θ| = 2 := by
  have h1 : ∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ| = 1 := by
    rw [intervalIntegral.integral_congr (g := Real.cos) fun θ hθ ↦ by
      rw [uIcc_of_le (half_pos Real.pi_pos).le] at hθ
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)]
    rw [integral_cos]; simp
  have h2 : ∫ θ in (Real.pi / 2)..Real.pi, |Real.cos θ| = 1 := by
    rw [intervalIntegral.integral_congr (g := fun θ ↦ -Real.cos θ) fun θ hθ ↦ by
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      exact abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1
        (by linarith [hθ.2, Real.pi_pos]))]
    rw [intervalIntegral.integral_neg, integral_cos]; simp
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (Real.continuous_cos.abs.intervalIntegrable _ _)
    (Real.continuous_cos.abs.intervalIntegrable _ _), h1, h2]
  norm_num

/-- **Lipschitz bound for `Real.besselJ 0`.** For all $u, v \in \mathbb{R}$,
$|J_0(u) - J_0(v)| \le \frac{2}{\pi} |u - v|$. -/
theorem abs_besselJ_zero_sub_le (u v : ℝ) :
    |Real.besselJ 0 u - Real.besselJ 0 v| ≤ (2 / Real.pi) * |u - v| := by
  rw [besselJ_zero_eq_integral_cos, besselJ_zero_eq_integral_cos, ← mul_sub,
    ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), abs_mul,
    abs_of_pos (one_div_pos.mpr Real.pi_pos)]
  have h1 : |∫ θ in (0 : ℝ)..Real.pi, (Real.cos (u * Real.cos θ) - Real.cos (v * Real.cos θ))| ≤
      ∫ θ in (0 : ℝ)..Real.pi, |Real.cos (u * Real.cos θ) - Real.cos (v * Real.cos θ)| :=
    intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
  have h2 : ∫ θ in (0 : ℝ)..Real.pi, |Real.cos (u * Real.cos θ) - Real.cos (v * Real.cos θ)| ≤
      ∫ θ in (0 : ℝ)..Real.pi, |u - v| * |Real.cos θ| := by
    refine intervalIntegral.integral_mono_on Real.pi_pos.le
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun θ _ ↦ ?_
    calc |Real.cos (u * Real.cos θ) - Real.cos (v * Real.cos θ)|
        ≤ |u * Real.cos θ - v * Real.cos θ| := Real.abs_cos_sub_cos_le _ _
      _ = |u - v| * |Real.cos θ| := by rw [← sub_mul, abs_mul]
  rw [intervalIntegral.integral_const_mul, integral_abs_cos_zero_pi] at h2
  calc (1 / Real.pi) *
        |∫ θ in (0 : ℝ)..Real.pi, (Real.cos (u * Real.cos θ) - Real.cos (v * Real.cos θ))|
      ≤ (1 / Real.pi) * (|u - v| * 2) := by gcongr; exact h1.trans h2
    _ = (2 / Real.pi) * |u - v| := by ring

private lemma integral_cos_even_two_pi (f : ℝ → ℝ) (hf : Continuous f) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), f (Real.cos θ) =
      2 * ∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ) := by
  have hsecond : ∫ θ in Real.pi..(2 * Real.pi), f (Real.cos θ) =
      ∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ) := by
    have hsub := intervalIntegral.integral_comp_sub_left (fun θ ↦ f (Real.cos θ)) (2 * Real.pi)
      (a := (0 : ℝ)) (b := Real.pi)
    rw [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at hsub
    rw [← hsub]
    exact intervalIntegral.integral_congr fun θ _ ↦ by rw [Real.cos_two_pi_sub]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)
    (Continuous.intervalIntegrable (by fun_prop) Real.pi (2 * Real.pi)), hsecond]
  ring

private lemma integral_uniformSphereMeasure_dim_two_eq_circle
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hd : Module.finrank ℝ E = 2)
    (v : E) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ ξ : sphere (0 : E) 1, g ⟪v, (ξ : E)⟫ ∂uniformSphereMeasure E =
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), g (‖v‖ * Real.cos θ) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let i0 : Fin (Module.finrank ℝ E) := ⟨0, by omega⟩
  obtain ⟨f, hcoord⟩ := TauCeti.exists_linearIsometryEquiv_inner_eq_norm_mul_eval v i0
  let e : Fin (Module.finrank ℝ E) ≃ Fin 2 := finCongr hd
  let U : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    f.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e)
  have hU_coord : ∀ x : E, ⟪v, x⟫ = ‖v‖ * U x 0 := fun x ↦ by
    have he0 : e.symm 0 = i0 := by ext; simp [e, i0]
    calc ⟪v, x⟫ = ‖v‖ * f x i0 := hcoord x
      _ = ‖v‖ * U x 0 := by simp [U, LinearIsometryEquiv.piLpCongrLeft_apply, he0]
  let Us : sphere (0 : E) 1 → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Subtype.map U fun x hx ↦ by simpa using hx
  have hUs_meas : Measurable Us := U.continuous.measurable.subtype_map _
  have hmapU : (uniformSphereMeasure E).map Us =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) := U.map_uniformSphereMeasure
  have h1 : ∫ ξ : sphere (0 : E) 1, g ⟪v, (ξ : E)⟫ ∂uniformSphereMeasure E =
      ∫ η : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, g (‖v‖ * (η : EuclideanSpace ℝ (Fin 2)) 0)
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) := by
    rw [← hmapU, integral_map hUs_meas.aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    simp only [Us, Subtype.map, hU_coord]
  rw [h1, ← map_circleSphereHomeomorph_haarAddCircle,
    integral_map TauCeti.circleSphereHomeomorph.measurable.aemeasurable (by fun_prop),
    AddCircle.integral_haarAddCircle, smul_eq_mul, one_div]
  congr 1
  rw [← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0, zero_add]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp [TauCeti.circleSphereHomeomorph_coe]

section CharacteristicFormulas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Planar spherical characteristic function.** In a two-dimensional real inner product space $E$
with unit vector $e$, $\int_{S(E)} \cos(u \langle \xi, e \rangle)\,\mathrm{d}\mu_{S(E)}(\xi)
= J_0(u)$. -/
theorem integral_cos_inner_uniformSphereMeasure_dim_two (hd : Module.finrank ℝ E = 2)
    {e : E} (he : ‖e‖ = 1) (u : ℝ) :
    ∫ ξ : sphere (0 : E) 1, Real.cos (u * ⟪(ξ : E), e⟫) ∂uniformSphereMeasure E =
      Real.besselJ 0 u := by
  have hcomm : (fun ξ : sphere (0 : E) 1 ↦ Real.cos (u * ⟪(ξ : E), e⟫)) =
      fun ξ : sphere (0 : E) 1 ↦ Real.cos (u * ⟪e, (ξ : E)⟫) := by
    funext ξ; rw [real_inner_comm]
  rw [hcomm,
    integral_uniformSphereMeasure_dim_two_eq_circle hd e (g := fun t ↦ Real.cos (u * t))
      (by fun_prop),
    he]
  simp only [one_mul]
  rw [integral_cos_even_two_pi (fun t ↦ Real.cos (u * t)) (by fun_prop),
    besselJ_zero_eq_integral_cos]
  field_simp [Real.pi_ne_zero]

/-- **Planar projection norm.** In a two-dimensional real inner product space $E$,
$\int_{S(E)} |\langle x, \eta \rangle|\,\mathrm{d}\mu_{S(E)}(\eta) = \frac{2}{\pi} \|x\|$. -/
theorem integral_abs_inner_uniformSphereMeasure_dim_two (hd : Module.finrank ℝ E = 2) (x : E) :
    ∫ η : sphere (0 : E) 1, |⟪x, (η : E)⟫| ∂uniformSphereMeasure E =
      (2 / Real.pi) * ‖x‖ := by
  rw [integral_uniformSphereMeasure_dim_two_eq_circle hd x continuous_abs]
  have habs : (fun θ : ℝ ↦ |‖x‖ * Real.cos θ|) = fun θ ↦ ‖x‖ * |Real.cos θ| := by
    funext θ; rw [abs_mul, abs_of_nonneg (norm_nonneg x)]
  rw [habs, intervalIntegral.integral_const_mul,
    integral_cos_even_two_pi (fun t ↦ |t|) continuous_abs, integral_abs_cos_zero_pi]
  field_simp [Real.pi_ne_zero]

/-- **Isotropic spherical Gaussian characteristic function.** In dimension $d \ge 1$ with unit
vector $e$, $\int_E \cos(u \langle z, e \rangle)\,\mathrm{d}\gamma_{S(E)}(z)
= \exp(-u^2 / (2 d))$. -/
theorem integral_cos_inner_isotropicSphereGaussian (hd : 1 ≤ Module.finrank ℝ E)
    {e : E} (he : ‖e‖ = 1) (u : ℝ) :
    ∫ z : E, Real.cos (u * ⟪z, e⟫) ∂isotropicSphereGaussian E =
      Real.exp (-(u ^ 2) / (2 * (Module.finrank ℝ E : ℝ))) := by
  have hd_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnorm : ‖u • e‖ ^ 2 = u ^ 2 := by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
  have hcf : charFun (isotropicSphereGaussian E) (u • e) =
      Complex.exp (-((Module.finrank ℝ E : ℝ)⁻¹ * ‖u • e‖ ^ 2) / 2) := by
    rw [IsGaussian.charFun_eq']
    simp_rw [id_eq]
    rw [integral_id_isotropicSphereGaussian, inner_zero_right, Complex.ofReal_zero, zero_mul,
      zero_sub, covarianceBilin_isotropicSphereGaussian, ← Complex.ofReal_pow, hnorm]
    simp only [smul_apply, innerSL_apply_apply (𝕜 := ℝ), real_inner_self_eq_norm_sq, hnorm,
      smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
      Complex.ofReal_pow, neg_div]
  have hre_lhs : (charFun (isotropicSphereGaussian E) (u • e)).re =
      ∫ z : E, Real.cos (u * ⟪z, e⟫) ∂isotropicSphereGaussian E := by
    rw [charFun_apply]
    have hint_cf : Integrable (fun x : E ↦ Complex.exp (↑⟪x, u • e⟫ * Complex.I))
        (isotropicSphereGaussian E) := by
      refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun z ↦ ?_)
      rw [Complex.norm_exp_ofReal_mul_I]
    have hre := integral_re (f := fun x : E ↦ Complex.exp (↑⟪x, u • e⟫ * Complex.I)) hint_cf
    rw [show (∫ x : E, Complex.exp (↑⟪x, u • e⟫ * Complex.I) ∂isotropicSphereGaussian E).re =
        RCLike.re (∫ x : E, Complex.exp (↑⟪x, u • e⟫ * Complex.I) ∂isotropicSphereGaussian E) from
      rfl, ← hre]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [real_inner_smul_right]
    exact Complex.exp_ofReal_mul_I_re (u * ⟪z, e⟫)
  rw [← hre_lhs, hcf]
  have hcast : (-((Module.finrank ℝ E : ℝ)⁻¹ * (↑‖u • e‖ : ℂ) ^ 2) / 2 : ℂ) =
      ((-(u ^ 2) / (2 * (Module.finrank ℝ E : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, hnorm]
    push_cast
    field_simp [hd_pos.ne']
  rw [hcast, ← Complex.ofReal_exp, Complex.ofReal_re]

/-- Specialization of `integral_cos_inner_isotropicSphereGaussian` to dimension $2$:
$\int_E \cos(u \langle z, e \rangle)\,\mathrm{d}\gamma_{S(E)}(z) = \exp(-u^2 / 4)$. -/
theorem integral_cos_inner_isotropicSphereGaussian_dim_two (hd : Module.finrank ℝ E = 2)
    {e : E} (he : ‖e‖ = 1) (u : ℝ) :
    ∫ z : E, Real.cos (u * ⟪z, e⟫) ∂isotropicSphereGaussian E = Real.exp (-(u ^ 2) / 4) := by
  rw [integral_cos_inner_isotropicSphereGaussian (by omega) he u, hd]
  norm_num

end CharacteristicFormulas

/-! ### 2. Cosine-Difference Improper Integral -/

private lemma one_sub_cos_le_half_sq (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  linarith [Real.one_sub_sq_div_two_le_cos (x := x)]

private lemma one_sub_cos_nonneg (x : ℝ) : 0 ≤ 1 - Real.cos x := by
  linarith [Real.cos_le_one x]

/-- For every $y \in \mathbb{R}$, $t \mapsto (1 - \cos(t y)) / t^2$ is integrable on
$(0, \infty)$. -/
theorem integrableOn_one_sub_cos_div_sq (y : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (1 - Real.cos (t * y)) / t ^ 2) (Ioi 0) := by
  have hnum : Measurable (fun t : ℝ ↦ 1 - Real.cos (t * y)) := by fun_prop
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (1 - Real.cos (t * y)) / t ^ 2)
      (volume.restrict (Ioi 0)) := (hnum.div (measurable_id.pow_const 2)).aestronglyMeasurable
  have hIoc : IntegrableOn (fun t : ℝ ↦ (1 - Real.cos (t * y)) / t ^ 2) (Ioc 0 1) := by
    refine Integrable.mono' (integrableOn_const (C := y ^ 2 / 2) (hs := measure_Ioc_lt_top.ne))
      (hmeas.mono_set Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (div_nonneg (one_sub_cos_nonneg _) (sq_nonneg t))]
    calc (1 - Real.cos (t * y)) / t ^ 2 ≤ ((t * y) ^ 2 / 2) / t ^ 2 := by
          gcongr; exact one_sub_cos_le_half_sq (t * y)
      _ = y ^ 2 / 2 := by field_simp [ht.1.ne']
  have hIoi : IntegrableOn (fun t : ℝ ↦ (1 - Real.cos (t * y)) / t ^ 2) (Ioi 1) := by
    refine ((integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := 1) (by norm_num)
      zero_lt_one).const_mul 2).mono' (hmeas.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_of_nonneg (div_nonneg (one_sub_cos_nonneg _) (sq_nonneg t)),
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast,
      ← div_eq_mul_inv]
    have h2 : 1 - Real.cos (t * y) ≤ 2 := by linarith [Real.neg_one_le_cos (t * y)]
    gcongr
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hIoc.union hIoi

private lemma integral_one_sub_cos_div_sq_Icc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, (1 - Real.cos t) / t ^ 2 =
      (1 - Real.cos a) / a - (1 - Real.cos b) / b + ∫ t in a..b, Real.sin t / t := by
  have h0 : ∀ x ∈ uIcc a b, x ≠ 0 := fun x hx ↦ by rw [uIcc_of_le hab] at hx; linarith [hx.1]
  have hu : ∀ x ∈ uIcc a b, HasDerivAt (fun t ↦ 1 - Real.cos t) (Real.sin x) x := fun x _ ↦ by
    simpa only [zero_sub, neg_neg] using
      (hasDerivAt_const x (1 : ℝ)).fun_sub (Real.hasDerivAt_cos x)
  have hv : ∀ x ∈ uIcc a b, HasDerivAt (fun t ↦ -t⁻¹) (x ^ 2)⁻¹ x := fun x hx ↦ by
    simpa only [neg_neg] using (hasDerivAt_inv (h0 x hx)).fun_neg
  have hv' : IntervalIntegrable (fun t ↦ (t ^ 2)⁻¹) volume a b :=
    (continuousOn_inv₀.comp (continuous_pow 2).continuousOn fun x hx ↦
      pow_ne_zero 2 (h0 x hx)).intervalIntegrable
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (Real.continuous_sin.intervalIntegrable _ _) hv'
  simp_rw [← div_eq_mul_inv] at hibp
  rw [show (∫ t in a..b, Real.sin t * (-t⁻¹)) = -∫ t in a..b, Real.sin t / t by
    simp_rw [mul_neg, ← div_eq_mul_inv, intervalIntegral.integral_neg]] at hibp
  linear_combination hibp

private lemma tendsto_intervalIntegral_left_zero {f : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hint : IntegrableOn f (uIcc 0 R)) :
    Tendsto (fun ε : ℝ ↦ ∫ t in ε..R, f t) (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..R, f t)) :=
  (intervalIntegral.continuousOn_primitive_interval_left hint 0 left_mem_uIcc).tendsto.mono_left <|
    nhdsWithin_le_iff.mpr <| by
      rw [uIcc_of_le hR.le]; exact Filter.mem_of_superset (Ioo_mem_nhdsGT hR) Ioo_subset_Icc_self

private lemma integral_Ioi_one_sub_cos_div_sq_one :
    ∫ t in Ioi (0 : ℝ), (1 - Real.cos t) / t ^ 2 = Real.pi / 2 := by
  have hint : IntegrableOn (fun t : ℝ ↦ (1 - Real.cos t) / t ^ 2) (Ioi 0) := by
    simpa only [mul_one] using integrableOn_one_sub_cos_div_sq 1
  have hlim_a : ∀ R : ℝ, 0 < R →
      ∫ t in (0 : ℝ)..R, (1 - Real.cos t) / t ^ 2 =
        -(1 - Real.cos R) / R + ∫ t in (0 : ℝ)..R, Real.sin t / t := fun R hR ↦ by
    have hint_uIcc : IntegrableOn (fun t : ℝ ↦ (1 - Real.cos t) / t ^ 2) (uIcc 0 R) := by
      rw [uIcc_of_le hR.le, integrableOn_Icc_iff_integrableOn_Ioc]
      exact hint.mono_set Ioc_subset_Ioi_self
    have hsin_uIcc : IntegrableOn (fun t : ℝ ↦ Real.sin t / t) (uIcc 0 R) := by
      refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne))
        (Real.continuous_sin.measurable.div measurable_id).aestronglyMeasurable
        (ae_of_all _ fun t ↦ ?_)
      rw [Real.norm_eq_abs]
      rcases eq_or_ne t 0 with rfl | ht
      · simp
      · rw [abs_div, div_le_one (abs_pos.mpr ht)]; exact Real.abs_sin_le_abs
    have hzero : Tendsto (fun a : ℝ ↦ (1 - Real.cos a) / a) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero' (f := fun a ↦ (1 - Real.cos a) / a) (g := fun a ↦ a / 2) ?_ ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with a ha
        exact div_nonneg (one_sub_cos_nonneg a) (le_of_lt ha)
      · filter_upwards [self_mem_nhdsWithin] with a ha
        have ha' : (0 : ℝ) < a := ha
        calc (1 - Real.cos a) / a ≤ (a ^ 2 / 2) / a := by gcongr; exact one_sub_cos_le_half_sq a
          _ = a / 2 := by field_simp [ha'.ne']
      · have ht : Tendsto (fun a : ℝ ↦ a / 2) (𝓝 0) (𝓝 (0 / 2)) :=
          (continuous_id.div_const 2).tendsto 0
        rw [zero_div] at ht; exact ht.mono_left nhdsWithin_le_nhds
    have heq : (fun a : ℝ ↦ ∫ t in a..R, (1 - Real.cos t) / t ^ 2) =ᶠ[𝓝[>] 0]
        fun a : ℝ ↦ (1 - Real.cos a) / a - (1 - Real.cos R) / R + ∫ t in a..R, Real.sin t / t := by
      filter_upwards [Ioo_mem_nhdsGT hR] with a ha
      exact integral_one_sub_cos_div_sq_Icc ha.1 ha.2.le
    have huniq := tendsto_nhds_unique ((tendsto_intervalIntegral_left_zero hR hint_uIcc).congr' heq)
      ((hzero.sub tendsto_const_nhds).add (tendsto_intervalIntegral_left_zero hR hsin_uIcc))
    rwa [zero_sub, ← neg_div] at huniq
  have h2 : Tendsto (fun R : ℝ ↦ -(1 - Real.cos R) / R) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun R ↦ 2 * R⁻¹) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (one_sub_cos_nonneg R),
        abs_of_pos hR, div_eq_mul_inv]
      gcongr; linarith [Real.neg_one_le_cos R]
    · simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul (2 : ℝ)
  have heqR : (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, (1 - Real.cos t) / t ^ 2) =ᶠ[atTop]
      fun R : ℝ ↦ -(1 - Real.cos R) / R + ∫ t in (0 : ℝ)..R, Real.sin t / t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR using hlim_a R hR
  simpa only [zero_add] using tendsto_nhds_unique
    ((intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id).congr' heqR)
    (h2.add TauCeti.Contour.tendsto_integral_sin_div_atTop)

/-- **Cosine-difference improper integral.** For every $y \in \mathbb{R}$,
$\int_0^\infty (1 - \cos(t y)) / t^2\,\mathrm{d}t = \frac{\pi}{2} |y|$. -/
theorem integral_one_sub_cos_div_sq_Ioi (y : ℝ) :
    ∫ t in Ioi (0 : ℝ), (1 - Real.cos (t * y)) / t ^ 2 = (Real.pi / 2) * |y| := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · have hc : 0 < |y| := abs_pos.mpr hy
    have hcos : ∀ t : ℝ, Real.cos (t * y) = Real.cos (|y| * t) := fun t ↦ by
      rcases le_or_gt 0 y with h | h
      · rw [abs_of_nonneg h, mul_comm]
      · rw [abs_of_neg h, neg_mul, Real.cos_neg, mul_comm]
    have hscale := integral_comp_mul_left_Ioi' (fun s : ℝ ↦ (1 - Real.cos s) / s ^ 2) 0 hc
    rw [mul_zero, integral_Ioi_one_sub_cos_div_sq_one, smul_eq_mul] at hscale
    have hsimp : (fun t : ℝ ↦ (1 - Real.cos (|y| * t)) / (|y| * t) ^ 2) =
        fun t : ℝ ↦ (|y| ^ 2)⁻¹ * ((1 - Real.cos (t * y)) / t ^ 2) := by
      funext t; rw [hcos t, mul_pow]; ring
    rw [hsimp, integral_const_mul, ← mul_assoc,
      show |y| * (|y| ^ 2)⁻¹ = |y|⁻¹ by field_simp [hc.ne']] at hscale
    calc ∫ t in Ioi (0 : ℝ), (1 - Real.cos (t * y)) / t ^ 2
        = |y| * (|y|⁻¹ * ∫ t in Ioi (0 : ℝ), (1 - Real.cos (t * y)) / t ^ 2) := by
            rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
      _ = (Real.pi / 2) * |y| := by rw [hscale, mul_comm]

/-! ### 3. Alternating Partial-Sum Bounds -/

private def besselAbsTerm (u : ℝ) (k : ℕ) : ℝ := (u / 2) ^ (2 * k) / ((k.factorial : ℝ) ^ 2)

private lemma besselAbsTerm_succ_le {u : ℝ} {k : ℕ}
    (h : (u / 2) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2) :
    besselAbsTerm u (k + 1) ≤ besselAbsTerm u k := by
  dsimp only [besselAbsTerm]
  have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr (by omega))
  have hkfac : (0 : ℝ) < (k.factorial : ℝ) ^ 2 :=
    sq_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos k))
  have hnum : 0 ≤ (u / 2) ^ (2 * k) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k
  rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, hfac, mul_pow]
  calc (u / 2) ^ (2 * k) * (u / 2) ^ 2 / (((k + 1 : ℕ) : ℝ) ^ 2 * (k.factorial : ℝ) ^ 2)
      ≤ (u / 2) ^ (2 * k) * ((k + 1 : ℕ) : ℝ) ^ 2 /
          (((k + 1 : ℕ) : ℝ) ^ 2 * (k.factorial : ℝ) ^ 2) := by gcongr
    _ = (u / 2) ^ (2 * k) / (k.factorial : ℝ) ^ 2 := by field_simp [hk1.ne', hkfac.ne']

private lemma sum_range_even_le_of_hasSum_alternating {a : ℕ → ℝ} {S : ℝ}
    (hsum : HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * a k) S) {m : ℕ}
    (hanti : ∀ k, 2 * m ≤ k → a (k + 1) ≤ a k) :
    ∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ k * a k ≤ S := by
  have hmono : ∀ n : ℕ, ∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ k * a k ≤
      ∑ k ∈ Finset.range (2 * (m + n)), (-1 : ℝ) ^ k * a k := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (m + (n + 1)) = (2 * (m + n) + 1) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ]
      have heven : (-1 : ℝ) ^ (2 * (m + n)) = 1 := by rw [pow_mul]; norm_num
      rw [pow_succ, heven]
      linarith [hanti (2 * (m + n)) (by omega)]
  exact ge_of_tendsto (hsum.tendsto_sum_nat.comp
    (tendsto_atTop_mono (fun n ↦ show n ≤ 2 * (m + n) by omega) tendsto_id))
    (Eventually.of_forall hmono)

private lemma le_sum_range_odd_of_hasSum_alternating {a : ℕ → ℝ} {S : ℝ}
    (hsum : HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * a k) S) {m : ℕ}
    (hanti : ∀ k, 2 * m + 1 ≤ k → a (k + 1) ≤ a k) :
    S ≤ ∑ k ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ k * a k := by
  have hsplit : HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ (k + 1) * a (k + 1)) (S - a 0) := by
    simpa [Finset.sum_range_one] using
      (hasSum_nat_add_iff' 1 (f := fun k ↦ (-1 : ℝ) ^ k * a k)).mpr hsum
  have hneg : HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * a (k + 1)) (a 0 - S) := by
    convert hsplit.neg using 1
    · funext k; rw [pow_succ]; ring
    · ring
  have hle := sum_range_even_le_of_hasSum_alternating hneg (m := m) fun k hk ↦
    hanti (k + 1) (by omega)
  have hsum_eq := Finset.sum_range_succ' (fun k ↦ (-1 : ℝ) ^ k * a k) (2 * m)
  rw [pow_zero, one_mul, show ∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ (k + 1) * a (k + 1) =
    -(∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ k * a (k + 1)) by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [pow_succ]; ring]
    at hsum_eq
  linarith

private lemma hasSum_besselJ_zero_alt (u : ℝ) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * besselAbsTerm u k) (Real.besselJ 0 u) := by
  have hb : HasSum
      (fun k : ℕ ↦ (-1 : ℝ) ^ k * (u / 2) ^ (2 * k) / ((k.factorial : ℝ) * (k.factorial : ℝ)))
      (Real.besselJ 0 u) := by
    simpa only [Nat.cast_zero, add_zero] using Real.hasSum_besselJ_natCast 0 u
  exact hb.congr_fun fun k ↦ by dsimp only [besselAbsTerm]; ring

private lemma besselAbsTerm_succ_le_of_le_twelve_fifths {u : ℝ} (hu0 : 0 ≤ u)
    (hu : u ≤ 12 / 5) {k : ℕ} (hk : 1 ≤ k) :
    besselAbsTerm u (k + 1) ≤ besselAbsTerm u k := by
  refine besselAbsTerm_succ_le ?_
  have hk' : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 1)
  nlinarith

/-- **Alternating lower partial-sum bound for `Real.besselJ 0`.** For $0 \le u \le 12/5$ and
every $m \in \mathbb{N}$,
$\sum_{k=0}^{2 m + 1} \frac{(-1)^k}{(k!)^2} (u/2)^{2 k} \le J_0(u)$. -/
theorem sum_le_besselJ_zero {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 12 / 5) (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m + 2),
        (-1 : ℝ) ^ k / ((k.factorial : ℝ) ^ 2) * (u / 2) ^ (2 * k) ≤
      Real.besselJ 0 u := by
  have h := sum_range_even_le_of_hasSum_alternating (hasSum_besselJ_zero_alt u) (m := m + 1)
    (fun k hk ↦ besselAbsTerm_succ_le_of_le_twelve_fifths hu0 hu (by omega))
  convert h using 1
  rw [show 2 * (m + 1) = 2 * m + 2 by omega]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [besselAbsTerm]; ring

/-- **Alternating upper partial-sum bound for `Real.besselJ 0`.** For $0 \le u \le 12/5$ and
every $m \in \mathbb{N}$,
$J_0(u) \le \sum_{k=0}^{2 m} \frac{(-1)^k}{(k!)^2} (u/2)^{2 k}$. -/
theorem besselJ_zero_le_sum {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 12 / 5) (m : ℕ) :
    Real.besselJ 0 u ≤
      ∑ k ∈ Finset.range (2 * m + 1),
        (-1 : ℝ) ^ k / ((k.factorial : ℝ) ^ 2) * (u / 2) ^ (2 * k) := by
  have h := le_sum_range_odd_of_hasSum_alternating (hasSum_besselJ_zero_alt u) (m := m)
    (fun k hk ↦ besselAbsTerm_succ_le_of_le_twelve_fifths hu0 hu (by omega))
  convert h using 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [besselAbsTerm]; ring

/-- **Quadratic upper bound for `Real.besselJ 0`.** For $0 \le u \le 12/5$,
$J_0(u) \le 1 - u^2 / 4 + u^4 / 64$. -/
theorem besselJ_zero_le_quad {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 12 / 5) :
    Real.besselJ 0 u ≤ 1 - u ^ 2 / 4 + u ^ 4 / 64 := by
  have h := besselJ_zero_le_sum hu0 hu 1
  simp only [Nat.reduceMul, Nat.reduceAdd, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.factorial] at h
  linarith

/-- **Gaussian upper bound for `Real.besselJ 0`.** For $0 \le u \le 12/5$,
$J_0(u) \le \exp(-u^2 / 4)$. -/
theorem besselJ_zero_le_exp_neg_sq_div_four {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 12 / 5) :
    Real.besselJ 0 u ≤ Real.exp (-(u ^ 2) / 4) := by
  have hquad := besselJ_zero_le_quad hu0 hu
  let f : ℝ → ℝ := fun x ↦ Real.exp x * (1 - x + x ^ 2 / 4)
  have hf_anti : AntitoneOn f (Icc 0 2) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 2)
      (by fun_prop) (f' := fun x ↦ Real.exp x * (x * (x - 2) / 4)) ?_ ?_
    · intro x _
      have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 4) (2 * x / 4) x := by
        simpa using (hasDerivAt_pow 2 x).div_const 4
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
      have h2 : HasDerivAt (fun t : ℝ ↦ 1 - t + t ^ 2 / 4) (-1 + x / 2) x := by
        convert hlin.fun_add hp using 1; ring
      have hprod := (Real.hasDerivAt_exp x).fun_mul h2
      rw [show Real.exp x * (1 - x + x ^ 2 / 4) + Real.exp x * (-1 + x / 2) =
          Real.exp x * (x * (x - 2) / 4) by ring] at hprod
      exact hprod.hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos x).le (by nlinarith [hx.1, hx.2])
  have hx_mem : u ^ 2 / 4 ∈ Icc (0 : ℝ) 2 := ⟨by nlinarith, by nlinarith⟩
  have hle1 : f (u ^ 2 / 4) ≤ 1 := by simpa [f] using hf_anti ⟨le_rfl, by norm_num⟩ hx_mem hx_mem.1
  have hmul : Real.exp (u ^ 2 / 4) * (1 - u ^ 2 / 4 + u ^ 4 / 64) ≤ 1 := by
    convert hle1 using 1; dsimp only [f]; ring
  refine hquad.trans ?_
  rw [show -(u ^ 2) / 4 = -(u ^ 2 / 4) by ring, Real.exp_neg, ← one_div]
  exact (le_div_iff₀' (Real.exp_pos _)).mpr hmul

/-- **Degree-5 polynomial lower bound for `Real.besselJ 0`.** For $0 \le u \le 12/5$ with
$x = u^2 / 4$, $1 - x + x^2 / 4 - x^3 / 36 + x^4 / 576 - x^5 / 14400 \le J_0(u)$. -/
theorem poly5_le_besselJ_zero {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 12 / 5) :
    1 - u ^ 2 / 4 + (u ^ 2 / 4) ^ 2 / 4 - (u ^ 2 / 4) ^ 3 / 36 +
        (u ^ 2 / 4) ^ 4 / 576 - (u ^ 2 / 4) ^ 5 / 14400 ≤
      Real.besselJ 0 u := by
  have h := sum_le_besselJ_zero hu0 hu 2
  simp only [Nat.reduceMul, Nat.reduceAdd, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.factorial] at h
  linarith

/-- **Positivity of `Real.besselJ 0` on $[0, 12/5]$.** For $0 \le u \le 12/5$, $0 < J_0(u)$. -/
theorem besselJ_zero_pos_of_le {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 12 / 5) :
    0 < Real.besselJ 0 u := by
  let P : ℝ → ℝ := fun x ↦ 1 - x + x ^ 2 / 4 - x ^ 3 / 36 + x ^ 4 / 576 - x ^ 5 / 14400
  have hP_anti : AntitoneOn P (Icc 0 (36 / 25)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 (36 / 25))
      (by fun_prop) (f' := fun x ↦ -1 + x / 2 - x ^ 2 / 12 + x ^ 3 / 144 - x ^ 4 / 2880) ?_ ?_
    · intro x _
      have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
      have hd := ((((hd1.fun_add ((hasDerivAt_pow 2 x).div_const 4)).fun_sub
        ((hasDerivAt_pow 3 x).div_const 36)).fun_add
        ((hasDerivAt_pow 4 x).div_const 576)).fun_sub ((hasDerivAt_pow 5 x).div_const 14400))
      convert hd.hasDerivWithinAt using 1; ring
    · intro x hx
      rw [interior_Icc] at hx
      have h2 : -(x ^ 2 / 12) * (1 - x / 12) ≤ 0 := by nlinarith [sq_nonneg x, hx.2]
      have h3 : 0 ≤ x ^ 4 / 2880 := by positivity
      linarith [hx.1, hx.2]
  have hx_mem : u ^ 2 / 4 ∈ Icc (0 : ℝ) (36 / 25) := ⟨by nlinarith, by nlinarith⟩
  have hP_ge : P (36 / 25) ≤ P (u ^ 2 / 4) := hP_anti hx_mem ⟨by norm_num, le_rfl⟩ hx_mem.2
  have hP_end : (0 : ℝ) < P (36 / 25) := by dsimp only [P]; norm_num
  exact lt_of_lt_of_le (lt_of_lt_of_le hP_end hP_ge) (poly5_le_besselJ_zero hu0 hu)

/-! ### 4. Exact $L^2$ Fourier--Bessel Integral -/

private lemma integral_sin_mul_cos_zero_pi (u : ℝ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin (u * Real.cos θ) = 0 := by
  have hsub := intervalIntegral.integral_comp_sub_left (fun θ ↦ Real.sin (u * Real.cos θ)) Real.pi
    (a := (0 : ℝ)) (b := Real.pi)
  have hneg : ∫ θ in (0 : ℝ)..Real.pi, Real.sin (u * Real.cos (Real.pi - θ)) =
      -∫ θ in (0 : ℝ)..Real.pi, Real.sin (u * Real.cos θ) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun θ _ ↦ by rw [Real.cos_pi_sub, mul_neg, Real.sin_neg]
  rw [sub_zero, sub_self, hneg] at hsub; linarith

private lemma one_sub_sq_besselJ_zero_eq_integral (u : ℝ) :
    1 - Real.besselJ 0 u ^ 2 =
      (1 / Real.pi ^ 2) *
        ∫ p in Ioc (0 : ℝ) Real.pi ×ˢ Ioc (0 : ℝ) Real.pi,
          (1 - Real.cos (u * (Real.cos p.1 - Real.cos p.2))) := by
  have hint_prod : Integrable
      (fun p : ℝ × ℝ ↦ 1 - Real.cos (u * (Real.cos p.1 - Real.cos p.2)))
      ((volume.restrict (Ioc (0 : ℝ) Real.pi)).prod (volume.restrict (Ioc (0 : ℝ) Real.pi))) :=
    Integrable.of_bound (by fun_prop) 2 (ae_of_all _ fun p ↦ by
      rw [Real.norm_of_nonneg (one_sub_cos_nonneg _)]
      linarith [Real.neg_one_le_cos (u * (Real.cos p.1 - Real.cos p.2))])
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, MeasureTheory.integral_prod _ hint_prod]
  have hinner : ∀ θ : ℝ,
      ∫ φ in Ioc (0 : ℝ) Real.pi, (1 - Real.cos (u * (Real.cos θ - Real.cos φ))) =
        Real.pi - Real.cos (u * Real.cos θ) *
          (∫ φ in (0 : ℝ)..Real.pi, Real.cos (u * Real.cos φ)) := fun θ ↦ by
    rw [← intervalIntegral.integral_of_le Real.pi_pos.le]
    simp_rw [mul_sub, Real.cos_sub]
    have hi2 : IntervalIntegrable (fun φ ↦ Real.cos (u * Real.cos θ) * Real.cos (u * Real.cos φ))
        volume 0 Real.pi := Continuous.intervalIntegrable (by fun_prop) _ _
    have hi3 : IntervalIntegrable (fun φ ↦ Real.sin (u * Real.cos θ) * Real.sin (u * Real.cos φ))
        volume 0 Real.pi := Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hi2.add hi3),
      intervalIntegral.integral_add hi2 hi3, intervalIntegral.integral_const, smul_eq_mul,
      mul_one, sub_zero, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_sin_mul_cos_zero_pi u, mul_zero, add_zero]
  simp_rw [hinner, ← intervalIntegral.integral_of_le Real.pi_pos.le]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
    smul_eq_mul, sub_zero, intervalIntegral.integral_mul_const, besselJ_zero_eq_integral_cos]
  field_simp [Real.pi_ne_zero]

private lemma integral_abs_cos_sub_cos_zero_pi :
    ∫ p in Ioc (0 : ℝ) Real.pi ×ˢ Ioc (0 : ℝ) Real.pi, |Real.cos p.1 - Real.cos p.2| = 8 := by
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ |Real.cos p.1 - Real.cos p.2|)
      ((volume.restrict (Ioc (0 : ℝ) Real.pi)).prod (volume.restrict (Ioc (0 : ℝ) Real.pi))) :=
    Integrable.of_bound (by fun_prop) 2 (ae_of_all _ fun p ↦ by
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      linarith [abs_sub (Real.cos p.1) (Real.cos p.2), Real.abs_cos_le_one p.1,
        Real.abs_cos_le_one p.2])
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, MeasureTheory.integral_prod _ hint_prod]
  have hinner : ∀ θ ∈ Ioc (0 : ℝ) Real.pi,
      ∫ φ in Ioc (0 : ℝ) Real.pi, |Real.cos θ - Real.cos φ| =
        2 * Real.sin θ + (Real.pi - 2 * θ) * Real.cos θ := fun θ hθ ↦ by
    rw [← intervalIntegral.integral_of_le Real.pi_pos.le]
    have hcont : Continuous (fun φ : ℝ ↦ |Real.cos θ - Real.cos φ|) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 θ) (hcont.intervalIntegrable θ Real.pi)]
    have hleft : ∫ φ in (0 : ℝ)..θ, |Real.cos θ - Real.cos φ| = Real.sin θ - θ * Real.cos θ := by
      rw [intervalIntegral.integral_congr (g := fun φ ↦ Real.cos φ - Real.cos θ) fun φ hφ ↦ by
        rw [uIcc_of_le hθ.1.le] at hφ
        rw [abs_of_nonpos (sub_nonpos.mpr
          (Real.cos_le_cos_of_nonneg_of_le_pi hφ.1 hθ.2 hφ.2)), neg_sub]]
      rw [intervalIntegral.integral_sub (Real.continuous_cos.intervalIntegrable _ _)
        intervalIntegrable_const, integral_cos, intervalIntegral.integral_const, smul_eq_mul,
        Real.sin_zero, sub_zero, sub_zero]
    have hright : ∫ φ in θ..Real.pi, |Real.cos θ - Real.cos φ| =
        (Real.pi - θ) * Real.cos θ + Real.sin θ := by
      rw [intervalIntegral.integral_congr (g := fun φ ↦ Real.cos θ - Real.cos φ) fun φ hφ ↦ by
        rw [uIcc_of_le hθ.2] at hφ
        exact abs_of_nonneg (sub_nonneg.mpr
          (Real.cos_le_cos_of_nonneg_of_le_pi hθ.1.le hφ.2 hφ.1))]
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        (Real.continuous_cos.intervalIntegrable _ _), integral_cos,
        intervalIntegral.integral_const, smul_eq_mul, Real.sin_pi]; ring
    rw [hleft, hright]; ring
  rw [setIntegral_congr_fun measurableSet_Ioc hinner,
    ← intervalIntegral.integral_of_le Real.pi_pos.le]
  let G : ℝ → ℝ := fun θ ↦ (Real.pi - 2 * θ) * Real.sin θ - 4 * Real.cos θ
  have hG : ∀ θ ∈ uIcc (0 : ℝ) Real.pi,
      HasDerivAt G (2 * Real.sin θ + (Real.pi - 2 * θ) * Real.cos θ) θ := fun θ _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.pi - 2 * t) (-2) θ := by
      simpa only [mul_one, zero_sub] using
        (hasDerivAt_const θ Real.pi).fun_sub ((hasDerivAt_id' θ).const_mul 2)
    convert (h1.fun_mul (Real.hasDerivAt_sin θ)).fun_sub
      ((Real.hasDerivAt_cos θ).const_mul 4) using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [G]; norm_num

private lemma integrable_planarBessel_prod :
    Integrable
      (fun x : ℝ × (ℝ × ℝ) ↦ (1 - Real.cos (x.1 * (Real.cos x.2.1 - Real.cos x.2.2))) / x.1 ^ 2)
      ((volume.restrict (Ioi (0 : ℝ))).prod
        (volume.restrict (Ioc (0 : ℝ) Real.pi ×ˢ Ioc (0 : ℝ) Real.pi))) := by
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ × (ℝ × ℝ) ↦ (1 - Real.cos (x.1 * (Real.cos x.2.1 - Real.cos x.2.2))) / x.1 ^ 2)
      ((volume.restrict (Ioi (0 : ℝ))).prod
        (volume.restrict (Ioc (0 : ℝ) Real.pi ×ˢ Ioc (0 : ℝ) Real.pi))) := by
    have hnum : Measurable
        (fun x : ℝ × (ℝ × ℝ) ↦ 1 - Real.cos (x.1 * (Real.cos x.2.1 - Real.cos x.2.2))) := by
      fun_prop
    exact (hnum.div (measurable_fst.pow_const 2)).aestronglyMeasurable
  rw [integrable_prod_iff' hmeas]
  refine ⟨ae_of_all _ fun p ↦ integrableOn_one_sub_cos_div_sq (Real.cos p.1 - Real.cos p.2), ?_⟩
  have hnorm : (fun p : ℝ × ℝ ↦ ∫ u in Ioi (0 : ℝ),
        ‖(1 - Real.cos (u * (Real.cos p.1 - Real.cos p.2))) / u ^ 2‖) =
      fun p : ℝ × ℝ ↦ (Real.pi / 2) * |Real.cos p.1 - Real.cos p.2| := by
    funext p
    simp_rw [Real.norm_of_nonneg (div_nonneg (one_sub_cos_nonneg _) (sq_nonneg _)),
      integral_one_sub_cos_div_sq_Ioi]
  rw [hnorm]
  have hfin : volume (Ioc (0 : ℝ) Real.pi ×ˢ Ioc (0 : ℝ) Real.pi) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne
  refine Integrable.mono' (integrableOn_const (C := Real.pi) (hs := hfin)) (by fun_prop)
    (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (half_pos Real.pi_pos).le (abs_nonneg _))]
  have hle2 : |Real.cos p.1 - Real.cos p.2| ≤ 2 := by
    linarith [abs_sub (Real.cos p.1) (Real.cos p.2), Real.abs_cos_le_one p.1,
      Real.abs_cos_le_one p.2]
  calc (Real.pi / 2) * |Real.cos p.1 - Real.cos p.2| ≤ (Real.pi / 2) * 2 := by gcongr
    _ = Real.pi := by ring

/-- The function $u \mapsto (1 - J_0(u)^2) / u^2$ is integrable on $(0, \infty)$. -/
theorem integrableOn_one_sub_sq_besselJ_zero_div_sq :
    IntegrableOn (fun u : ℝ ↦ (1 - Real.besselJ 0 u ^ 2) / u ^ 2) (Ioi 0) := by
  refine (integrable_planarBessel_prod.integral_prod_left.const_mul (1 / Real.pi ^ 2)).congr
    (ae_of_all _ fun u ↦ ?_)
  dsimp only
  rw [one_sub_sq_besselJ_zero_eq_integral u]
  simp_rw [div_eq_mul_inv, MeasureTheory.integral_mul_const]; ring

/-- **Exact $L^2$ Fourier--Bessel integral.**
$\int_0^\infty (1 - J_0(u)^2) / u^2\,\mathrm{d}u = 4 / \pi$. -/
theorem integral_Ioi_one_sub_sq_besselJ_zero_div_sq :
    ∫ u in Ioi (0 : ℝ), (1 - Real.besselJ 0 u ^ 2) / u ^ 2 = 4 / Real.pi := by
  have heq : (fun u : ℝ ↦ (1 - Real.besselJ 0 u ^ 2) / u ^ 2) =
      fun u : ℝ ↦ (1 / Real.pi ^ 2) *
        ∫ p in Ioc (0 : ℝ) Real.pi ×ˢ Ioc (0 : ℝ) Real.pi,
          (1 - Real.cos (u * (Real.cos p.1 - Real.cos p.2))) / u ^ 2 := by
    funext u; rw [one_sub_sq_besselJ_zero_eq_integral u]
    simp_rw [div_eq_mul_inv, MeasureTheory.integral_mul_const]; ring
  rw [heq, integral_const_mul,
    MeasureTheory.integral_integral_swap integrable_planarBessel_prod]
  simp_rw [integral_one_sub_cos_div_sq_Ioi, integral_const_mul, integral_abs_cos_sub_cos_zero_pi]
  field_simp [Real.pi_ne_zero]; norm_num

/-! ### 5. Tail Bound $|J_0(u)| \le 1/2$ for $u \ge 12/5$ -/

private lemma besselJ_zero_eq_two_div_pi_mul_integral_half_pi (u : ℝ) :
    Real.besselJ 0 u =
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos (u * Real.cos θ) := by
  rw [besselJ_zero_eq_integral_cos]
  have hcont : Continuous (fun θ : ℝ ↦ Real.cos (u * Real.cos θ)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 (Real.pi / 2)) (hcont.intervalIntegrable (Real.pi / 2) Real.pi)]
  have hsecond : ∫ θ in (Real.pi / 2)..Real.pi, Real.cos (u * Real.cos θ) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos (u * Real.cos θ) := by
    have hsub := intervalIntegral.integral_comp_sub_left (fun θ ↦ Real.cos (u * Real.cos θ))
      Real.pi (a := (0 : ℝ)) (b := Real.pi / 2)
    rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hsub
    rw [← hsub]
    exact intervalIntegral.integral_congr fun θ _ ↦ by rw [Real.cos_pi_sub, mul_neg, Real.cos_neg]
  rw [hsecond]; ring

private lemma abs_besselJ_zero_le_half_of_twelve_le {u : ℝ} (hu : 12 ≤ u) :
    |Real.besselJ 0 u| ≤ 1 / 2 := by
  have hu_pos : 0 < u := by linarith
  have hpi6_le : Real.pi / 6 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  rw [besselJ_zero_eq_two_div_pi_mul_integral_half_pi u]
  have hcont : Continuous (fun θ : ℝ ↦ Real.cos (u * Real.cos θ)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 (Real.pi / 6))
    (hcont.intervalIntegrable (Real.pi / 6) (Real.pi / 2))]
  have hpart1 : |∫ θ in (0 : ℝ)..(Real.pi / 6), Real.cos (u * Real.cos θ)| ≤ Real.pi / 6 := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
      (b := Real.pi / 6) (C := (1 : ℝ)) (f := fun θ ↦ Real.cos (u * Real.cos θ)) fun θ _ ↦ by
        rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
    rwa [Real.norm_eq_abs, one_mul, sub_zero,
      abs_of_pos (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 6))] at hb
  have hpart2 : |∫ θ in (Real.pi / 6)..(Real.pi / 2), Real.cos (u * Real.cos θ)| ≤ 3 / u := by
    have hsin_pos : ∀ θ ∈ uIcc (Real.pi / 6) (Real.pi / 2), 0 < Real.sin θ := fun θ hθ ↦ by
      rw [uIcc_of_le hpi6_le] at hθ
      have hle := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hθ.2 hθ.1
      rw [Real.sin_pi_div_six] at hle; linarith
    have hcos_nonneg : ∀ θ ∈ uIcc (Real.pi / 6) (Real.pi / 2), 0 ≤ Real.cos θ := fun θ hθ ↦ by
      rw [uIcc_of_le hpi6_le] at hθ
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    let f : ℝ → ℝ := fun θ ↦ (u * Real.sin θ)⁻¹
    let f' : ℝ → ℝ := fun θ ↦ -Real.cos θ / (u * Real.sin θ ^ 2)
    let g : ℝ → ℝ := fun θ ↦ -Real.sin (u * Real.cos θ)
    let g' : ℝ → ℝ := fun θ ↦ u * Real.sin θ * Real.cos (u * Real.cos θ)
    have hf : ∀ θ ∈ uIcc (Real.pi / 6) (Real.pi / 2), HasDerivAt f (f' θ) θ := fun θ hθ ↦ by
      have hs : Real.sin θ ≠ 0 := (hsin_pos θ hθ).ne'
      convert ((Real.hasDerivAt_sin θ).const_mul u).inv (mul_ne_zero hu_pos.ne' hs) using 1
      dsimp only [f']; field_simp [hu_pos.ne', hs]
    have hg : ∀ θ ∈ uIcc (Real.pi / 6) (Real.pi / 2), HasDerivAt g (g' θ) θ := fun θ _ ↦ by
      have h2 := ((Real.hasDerivAt_sin (u * Real.cos θ)).comp θ
        ((Real.hasDerivAt_cos θ).const_mul u)).fun_neg
      have hfun : (fun i ↦ -(Real.sin ∘ fun t ↦ u * Real.cos t) i) = g := rfl
      have hval : -(Real.cos (u * Real.cos θ) * (u * -Real.sin θ)) = g' θ := by
        dsimp only [g']; ring
      rwa [hfun, hval] at h2
    have hf'_cont : ContinuousOn f' (uIcc (Real.pi / 6) (Real.pi / 2)) :=
      ContinuousOn.div Real.continuous_cos.neg.continuousOn
        (continuous_const.mul (Real.continuous_sin.pow 2)).continuousOn fun θ hθ ↦
          mul_ne_zero hu_pos.ne' (pow_ne_zero 2 (hsin_pos θ hθ).ne')
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hf hg
      hf'_cont.intervalIntegrable (Continuous.intervalIntegrable (by fun_prop) _ _)
    have hfg' : ∫ θ in (Real.pi / 6)..(Real.pi / 2), Real.cos (u * Real.cos θ) =
        ∫ θ in (Real.pi / 6)..(Real.pi / 2), f θ * g' θ :=
      intervalIntegral.integral_congr fun θ hθ ↦ by
        dsimp only [f, g']; have hs := (hsin_pos θ hθ).ne'; field_simp [hu_pos.ne', hs]
    rw [hfg', hibp]
    have hbdry : |f (Real.pi / 2) * g (Real.pi / 2) - f (Real.pi / 6) * g (Real.pi / 6)| ≤
        2 / u := by
      dsimp only [f, g]
      rw [Real.cos_pi_div_two, mul_zero, Real.sin_zero, neg_zero, mul_zero, zero_sub,
        Real.sin_pi_div_six, abs_neg, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr (by positivity))]
      calc (u * (1 / 2))⁻¹ * |Real.sin (u * Real.cos (Real.pi / 6))|
          ≤ (u * (1 / 2))⁻¹ * 1 := by gcongr; exact Real.abs_sin_le_one _
        _ = 2 / u := by field_simp [hu_pos.ne']
    have hrem : |∫ θ in (Real.pi / 6)..(Real.pi / 2), f' θ * g θ| ≤ 1 / u := by
      have h2 : ∫ θ in (Real.pi / 6)..(Real.pi / 2), |f' θ * g θ| ≤
          ∫ θ in (Real.pi / 6)..(Real.pi / 2), -f' θ := by
        refine intervalIntegral.integral_mono_on hpi6_le
          (hf'_cont.mul (Continuous.continuousOn (by fun_prop))).abs.intervalIntegrable
          hf'_cont.neg.intervalIntegrable fun θ hθ ↦ ?_
        have hθ' : θ ∈ uIcc (Real.pi / 6) (Real.pi / 2) := by rwa [uIcc_of_le hpi6_le]
        have hf'_np : f' θ ≤ 0 := div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (hcos_nonneg θ hθ')) (by positivity)
        rw [abs_mul, abs_of_nonpos hf'_np]
        have hg_le : |g θ| ≤ 1 := by dsimp only [g]; rw [abs_neg]; exact Real.abs_sin_le_one _
        nlinarith
      have hftc : ∫ θ in (Real.pi / 6)..(Real.pi / 2), -f' θ = 1 / u := by
        rw [intervalIntegral.integral_neg,
          intervalIntegral.integral_eq_sub_of_hasDerivAt hf hf'_cont.intervalIntegrable]
        dsimp only [f]; rw [Real.sin_pi_div_two, Real.sin_pi_div_six]; field_simp [hu_pos.ne']; ring
      exact ((intervalIntegral.abs_integral_le_integral_abs hpi6_le).trans h2).trans hftc.le
    calc |f (Real.pi / 2) * g (Real.pi / 2) - f (Real.pi / 6) * g (Real.pi / 6) -
            ∫ θ in (Real.pi / 6)..(Real.pi / 2), f' θ * g θ|
        ≤ 2 / u + 1 / u := (abs_sub _ _).trans (add_le_add hbdry hrem)
      _ = 3 / u := by ring
  rw [abs_mul, abs_of_pos (div_pos two_pos Real.pi_pos)]
  have htri : |(∫ θ in (0 : ℝ)..(Real.pi / 6), Real.cos (u * Real.cos θ)) +
        ∫ θ in (Real.pi / 6)..(Real.pi / 2), Real.cos (u * Real.cos θ)| ≤
      Real.pi / 6 + 3 / u := (abs_add_le _ _).trans (add_le_add hpart1 hpart2)
  have h6 : 6 / (Real.pi * u) ≤ 1 / 6 := by
    rw [div_le_div_iff₀ (mul_pos Real.pi_pos hu_pos) (by norm_num)]
    nlinarith [Real.pi_gt_three]
  calc (2 / Real.pi) *
        |(∫ θ in (0 : ℝ)..(Real.pi / 6), Real.cos (u * Real.cos θ)) +
          ∫ θ in (Real.pi / 6)..(Real.pi / 2), Real.cos (u * Real.cos θ)|
      ≤ (2 / Real.pi) * (Real.pi / 6 + 3 / u) := by gcongr
    _ = 1 / 3 + 6 / (Real.pi * u) := by field_simp [Real.pi_ne_zero, hu_pos.ne']; ring
    _ ≤ 1 / 2 := by linarith

private lemma abs_besselJ_zero_le_abs_sum_add_tail {v : ℝ} {m : ℕ}
    (hv : (v / 2) ^ 2 ≤ ((2 * m + 1 : ℕ) : ℝ) ^ 2) :
    |Real.besselJ 0 v| ≤
      |∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ k * besselAbsTerm v k| +
        besselAbsTerm v (2 * m) := by
  have hanti : ∀ k, 2 * m ≤ k → besselAbsTerm v (k + 1) ≤ besselAbsTerm v k := fun k hk ↦ by
    refine besselAbsTerm_succ_le (hv.trans ?_)
    have hk' : ((2 * m + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * m + 1 ≤ k + 1)
    nlinarith
  have hlow := sum_range_even_le_of_hasSum_alternating (hasSum_besselJ_zero_alt v) hanti
  have hhigh := le_sum_range_odd_of_hasSum_alternating (hasSum_besselJ_zero_alt v) (m := m)
    (fun k hk ↦ hanti k (by omega))
  rw [Finset.sum_range_succ, show (-1 : ℝ) ^ (2 * m) = 1 by rw [pow_mul]; norm_num,
    one_mul] at hhigh
  have hdiff : |Real.besselJ 0 v - ∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ k * besselAbsTerm v k| ≤
      besselAbsTerm v (2 * m) := by rw [abs_of_nonneg (sub_nonneg.mpr hlow)]; linarith
  calc |Real.besselJ 0 v|
      = |(∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ k * besselAbsTerm v k) +
          (Real.besselJ 0 v - ∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ k * besselAbsTerm v k)| := by
        ring_nf
    _ ≤ |∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ k * besselAbsTerm v k| +
          besselAbsTerm v (2 * m) := (abs_add_le _ _).trans (add_le_add le_rfl hdiff)

private def besselScaledSum (p r N : ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => besselScaledSum p r N k +
      (-1 : ℤ) ^ k * (p ^ (2 * k) * r ^ (2 * (N - k)) * (N.factorial / k.factorial) ^ 2 : ℕ)

private def besselScaledDen (r N : ℕ) : ℕ := r ^ (2 * N) * N.factorial ^ 2

private lemma besselScaledSum_cast (p r N : ℕ) (hr : 0 < r) :
    ∀ K ≤ N, ((besselScaledSum p r N K : ℤ) : ℝ) = (besselScaledDen r N : ℝ) *
      ∑ j ∈ Finset.range K, (-1 : ℝ) ^ j * besselAbsTerm (2 * (p : ℝ) / (r : ℝ)) j := by
  intro K hK
  induction K with
  | zero => simp [besselScaledSum]
  | succ k ih =>
    rw [besselScaledSum, Int.cast_add, ih (by omega), Finset.sum_range_succ, mul_add]
    congr 1; dsimp only [besselScaledDen, besselAbsTerm]
    have hdiv : ((N.factorial / k.factorial : ℕ) : ℝ) * (k.factorial : ℝ) = (N.factorial : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega))
    have hpow : (r : ℝ) ^ (2 * (N - k)) * (r : ℝ) ^ (2 * k) = (r : ℝ) ^ (2 * N) := by
      rw [← pow_add, show 2 * (N - k) + 2 * k = 2 * N by omega]
    have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
    have hkfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [show 2 * (p : ℝ) / (r : ℝ) / 2 = (p : ℝ) / (r : ℝ) by ring, div_pow]
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
      Nat.cast_mul, Nat.cast_pow]
    rw [← hdiv, ← hpow, mul_pow]; field_simp [hr', hkfac]

private lemma abs_besselJ_zero_le_of_scaled {p r m c d : ℕ} (hr : 0 < r) (hd : 0 < d)
    (hp : p ≤ r * (2 * m + 1))
    (hcert : (d : ℤ) * (|besselScaledSum p r (2 * m) (2 * m)| + (p ^ (2 * (2 * m)) : ℕ)) ≤
      (c : ℤ) * (besselScaledDen r (2 * m) : ℤ)) :
    |Real.besselJ 0 (2 * (p : ℝ) / (r : ℝ))| ≤ (c : ℝ) / (d : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hD_pos : (0 : ℝ) < (besselScaledDen r (2 * m) : ℝ) := by
    dsimp only [besselScaledDen]; positivity
  have hv_le : (2 * (p : ℝ) / (r : ℝ) / 2) ^ 2 ≤ ((2 * m + 1 : ℕ) : ℝ) ^ 2 := by
    have hp' : (p : ℝ) ≤ (r : ℝ) * ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast hp
    have hdiv : (p : ℝ) / (r : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) :=
      (div_le_iff₀ hr_pos).mpr (by linarith)
    rw [show 2 * (p : ℝ) / (r : ℝ) / 2 = (p : ℝ) / (r : ℝ) by ring]
    nlinarith [div_nonneg (Nat.cast_nonneg p) hr_pos.le]
  have htail_eq : (besselScaledDen r (2 * m) : ℝ) *
      besselAbsTerm (2 * (p : ℝ) / (r : ℝ)) (2 * m) = ((p ^ (2 * (2 * m)) : ℕ) : ℝ) := by
    dsimp only [besselScaledDen, besselAbsTerm]
    rw [show 2 * (p : ℝ) / (r : ℝ) / 2 = (p : ℝ) / (r : ℝ) by ring, div_pow]
    have hmfac : (((2 * m).factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast; field_simp [hr_pos.ne', hmfac]
  have hcert_real : (d : ℝ) * (|((besselScaledSum p r (2 * m) (2 * m) : ℤ) : ℝ)| +
      ((p ^ (2 * (2 * m)) : ℕ) : ℝ)) ≤ (c : ℝ) * (besselScaledDen r (2 * m) : ℝ) := by
    exact_mod_cast hcert
  rw [besselScaledSum_cast p r (2 * m) hr (2 * m) le_rfl, abs_mul, abs_of_pos hD_pos, ← htail_eq,
    ← mul_add] at hcert_real
  refine (abs_besselJ_zero_le_abs_sum_add_tail (m := m) hv_le).trans ((le_div_iff₀ hd_pos).mpr ?_)
  exact le_of_mul_le_mul_left (a := (besselScaledDen r (2 * m) : ℝ)) (by linarith) hD_pos

private lemma bessel_grid_cert_A :
    ∀ k : Fin 11,
      (12 : ℤ) * (|besselScaledSum (2 * (k.val + 9) + 1) 16 8 8| +
          ((2 * (k.val + 9) + 1) ^ 16 : ℕ)) ≤
        (5 : ℤ) * (besselScaledDen 16 8 : ℤ) := by decide

private lemma bessel_grid_cert_B :
    ∀ k : Fin 14,
      (3 : ℤ) * (|besselScaledSum (2 * (k.val + 10) + 1) 8 16 16| +
          ((2 * (k.val + 10) + 1) ^ 32 : ℕ)) ≤
        (1 : ℤ) * (besselScaledDen 8 16 : ℤ) := by decide

private lemma abs_besselJ_zero_le_of_lip {u v B δ : ℝ} (hdist : |u - v| ≤ δ)
    (hv : |Real.besselJ 0 v| ≤ B) :
    |Real.besselJ 0 u| ≤ B + (2 / 3) * δ := by
  have hpi : 2 / Real.pi ≤ 2 / 3 := by
    rw [div_le_div_iff₀ Real.pi_pos (by norm_num)]; linarith [Real.pi_gt_three]
  calc |Real.besselJ 0 u|
      = |Real.besselJ 0 v + (Real.besselJ 0 u - Real.besselJ 0 v)| := by ring_nf
    _ ≤ |Real.besselJ 0 v| + |Real.besselJ 0 u - Real.besselJ 0 v| := abs_add_le _ _
    _ ≤ B + (2 / 3) * δ := add_le_add hv
        ((abs_besselJ_zero_sub_le u v).trans (mul_le_mul hpi hdist (abs_nonneg _) (by norm_num)))

private lemma abs_besselJ_zero_le_half_of_grid {u : ℝ} {s k0 n m c d : ℕ} (hs : 0 < s)
    (hd : 0 < d) (hlo : (k0 : ℝ) ≤ (s : ℝ) * u) (hhi : (s : ℝ) * u < ((k0 + n : ℕ) : ℝ))
    (hm : 2 * (k0 + n) + 1 ≤ 4 * s * (2 * m + 1))
    (hsum_le : (c : ℝ) / (d : ℝ) + (2 / 3) * (1 / (2 * (s : ℝ))) ≤ 1 / 2)
    (hcert : ∀ j : Fin n,
      (d : ℤ) * (|besselScaledSum (2 * (j.val + k0) + 1) (4 * s) (2 * m) (2 * m)| +
          ((2 * (j.val + k0) + 1) ^ (2 * (2 * m)) : ℕ)) ≤
        (c : ℤ) * (besselScaledDen (4 * s) (2 * m) : ℤ)) :
    |Real.besselJ 0 u| ≤ 1 / 2 := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hsu_nonneg : 0 ≤ (s : ℝ) * u := (Nat.cast_nonneg k0).trans hlo
  let k : ℕ := ⌊(s : ℝ) * u⌋₊
  have hk_ge : k0 ≤ k := Nat.le_floor hlo
  have hk_lt : k < k0 + n := (Nat.floor_lt hsu_nonneg).mpr hhi
  have hk_lo : (k : ℝ) ≤ (s : ℝ) * u := Nat.floor_le hsu_nonneg
  have hk_hi : (s : ℝ) * u < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  let p : ℕ := 2 * k + 1
  let v : ℝ := 2 * (p : ℝ) / ((4 * s : ℕ) : ℝ)
  have hv_dist : |u - v| ≤ 1 / (2 * (s : ℝ)) := by
    dsimp only [v, p]; push_cast
    have hcalc : (u - 2 * (2 * (k : ℝ) + 1) / (4 * (s : ℝ))) * (2 * (s : ℝ)) =
        2 * ((s : ℝ) * u) - 2 * (k : ℝ) - 1 := by field_simp [hs_pos.ne']; ring
    rw [abs_le]
    exact ⟨by rw [← neg_div, div_le_iff₀ (by positivity)]; linarith,
      by rw [le_div_iff₀ (by positivity)]; linarith⟩
  have hv_bound : |Real.besselJ 0 v| ≤ (c : ℝ) / (d : ℝ) := by
    have hc := hcert ⟨k - k0, by omega⟩
    rw [show 2 * (k - k0 + k0) + 1 = p by dsimp only [p]; omega] at hc
    exact abs_besselJ_zero_le_of_scaled (by omega) hd (by dsimp only [p]; omega) hc
  exact (abs_besselJ_zero_le_of_lip hv_dist hv_bound).trans hsum_le

/-- **Uniform tail bound for `Real.besselJ 0`.** For every $u \ge 12/5$,
$|J_0(u)| \le 1/2$. -/
theorem abs_besselJ_zero_le_half {u : ℝ} (hu : 12 / 5 ≤ u) :
    |Real.besselJ 0 u| ≤ 1 / 2 := by
  by_cases h5 : u < 5
  · exact abs_besselJ_zero_le_half_of_grid (s := 4) (k0 := 9) (n := 11) (m := 4) (c := 5)
      (d := 12) (by omega) (by omega) (by push_cast; linarith) (by push_cast; linarith) (by omega)
      (by norm_num) bessel_grid_cert_A
  · by_cases h12 : u < 12
    · exact abs_besselJ_zero_le_half_of_grid (s := 2) (k0 := 10) (n := 14) (m := 8) (c := 1)
        (d := 3) (by omega) (by omega) (by push_cast; linarith [not_lt.mp h5])
        (by push_cast; linarith) (by omega) (by norm_num) bessel_grid_cert_B
    · exact abs_besselJ_zero_le_half_of_twelve_le (not_lt.mp h12)

end ProbabilityTheory

end

end
