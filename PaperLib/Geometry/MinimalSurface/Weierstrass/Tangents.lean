module

public import PaperLib.Geometry.MinimalSurface.Weierstrass.Frame
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Weierstrass Null Integrand, Coordinate Tangents, and Isothermal Conformality

Local complex-analytic construction of the Weierstrass--Enneper coordinate tangent vectors from a
holomorphic generator $F : \mathbb{C} \to \mathbb{C}$:

1. **Isotropic curve and null integrand**: `weierstrassPsi` and `weierstrassPhi`, complex
   isotropy (`sum_weierstrassPsi_sq = 0`, `sum_weierstrassPhi_sq = 0`), and Hermitian norm
   identities (`sum_norm_weierstrassPsi_sq`, `sum_norm_weierstrassPhi_sq`).
2. **Coordinate tangents and conformal factor**: `weierstrassTangentU`, `weierstrassTangentV`,
   and `weierstrassMetricFactor`, Cartesian and polar trigonometric expansions
   (`weierstrassTangentU_eq_of_exp`, `weierstrassTangentV_eq_of_exp`), and isothermal
   conformality (`norm_weierstrassTangentU`, `norm_weierstrassTangentV`,
   `inner_weierstrassTangentU_weierstrassTangentV`).

## Main declarations

- `WeierstrassMinimalSurface.weierstrassPsi`, `WeierstrassMinimalSurface.weierstrassPhi`,
  `WeierstrassMinimalSurface.sum_weierstrassPsi_sq`,
  `WeierstrassMinimalSurface.sum_weierstrassPhi_sq`,
  `WeierstrassMinimalSurface.sum_norm_weierstrassPsi_sq`,
  `WeierstrassMinimalSurface.sum_norm_weierstrassPhi_sq`.
- `WeierstrassMinimalSurface.weierstrassTangentU`,
  `WeierstrassMinimalSurface.weierstrassTangentV`,
  `WeierstrassMinimalSurface.weierstrassMetricFactor`,
  `WeierstrassMinimalSurface.weierstrassTangentU_eq_of_exp`,
  `WeierstrassMinimalSurface.weierstrassTangentV_eq_of_exp`,
  `WeierstrassMinimalSurface.norm_weierstrassTangentU`,
  `WeierstrassMinimalSurface.norm_weierstrassTangentV`,
  `WeierstrassMinimalSurface.inner_weierstrassTangentU_weierstrassTangentV`.

## References

* Ande M. Sonnet, Epifanio G. Virga, *Neutral Deformation Modes of Minimal Surfaces*,
  arXiv:2510.12987 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function Matrix WithLp
open scoped ComplexConjugate Matrix RealInnerProductSpace

noncomputable section

namespace WeierstrassMinimalSurface

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Weierstrass Null Integrand and Coordinate Tangents -/

section NullIntegrandAndTangents

/-- Isotropic complex null curve
`ψ(w) = ((1/2)(1 - w²), (i/2)(1 + w²), w)` in `ℂ³`. -/
def weierstrassPsi (w : ℂ) : Fin 3 → ℂ :=
  ![(1 / 2 : ℂ) * (1 - w ^ 2), (Complex.I / 2) * (1 + w ^ 2), w]

/-- Defining formula for `weierstrassPsi`. -/
theorem weierstrassPsi_def (w : ℂ) :
    weierstrassPsi w = ![(1 / 2 : ℂ) * (1 - w ^ 2), (Complex.I / 2) * (1 + w ^ 2), w] := rfl

@[simp, grind =]
theorem weierstrassPsi_zero (w : ℂ) :
    weierstrassPsi w 0 = (1 / 2 : ℂ) * (1 - w ^ 2) := rfl

@[simp, grind =]
theorem weierstrassPsi_one (w : ℂ) :
    weierstrassPsi w 1 = (Complex.I / 2) * (1 + w ^ 2) := rfl

@[simp, grind =]
theorem weierstrassPsi_two (w : ℂ) :
    weierstrassPsi w 2 = w := rfl

/-- Holomorphic Weierstrass null integrand `φ_F(w)_k = ψ_k(w) F(w)`. -/
def weierstrassPhi (F : ℂ → ℂ) (w : ℂ) : Fin 3 → ℂ :=
  fun k ↦ weierstrassPsi w k * F w

/-- Defining formula for `weierstrassPhi`. -/
theorem weierstrassPhi_def (F : ℂ → ℂ) (w : ℂ) :
    weierstrassPhi F w = fun k ↦ weierstrassPsi w k * F w := rfl

@[simp, grind =]
theorem weierstrassPhi_apply (F : ℂ → ℂ) (w : ℂ) (k : Fin 3) :
    weierstrassPhi F w k = weierstrassPsi w k * F w := rfl

/-- **Complex isotropy of `weierstrassPsi`.** The sum of squares of the components of
`weierstrassPsi w` vanishes identically on `ℂ`. -/
@[simp]
theorem sum_weierstrassPsi_sq (w : ℂ) :
    (∑ k : Fin 3, weierstrassPsi w k ^ 2) = 0 := by
  rw [Fin.sum_univ_three, weierstrassPsi_zero, weierstrassPsi_one, weierstrassPsi_two]
  linear_combination (1 / 4 : ℂ) * (1 + w ^ 2) ^ 2 * Complex.I_sq

/-- **Complex isotropy of `weierstrassPhi`.** For every function `F : ℂ → ℂ` and `w : ℂ`,
`∑ k, (weierstrassPhi F w k) ^ 2 = 0`. -/
theorem sum_weierstrassPhi_sq (F : ℂ → ℂ) (w : ℂ) :
    (∑ k : Fin 3, weierstrassPhi F w k ^ 2) = 0 := by
  have hmul : (∑ k : Fin 3, weierstrassPhi F w k ^ 2) =
      (∑ k : Fin 3, weierstrassPsi w k ^ 2) * F w ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [weierstrassPhi_apply, mul_pow]
  rw [hmul, sum_weierstrassPsi_sq, zero_mul]

/-- Norm squared of a complex number expressed in Cartesian coordinates. -/
private lemma norm_sq_eq_re_sq_add_im_sq (z : ℂ) :
    ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]

/-- **Hermitian norm identity for `weierstrassPsi`.** For every `w : ℂ`,
`∑ k, ‖weierstrassPsi w k‖ ^ 2 = (1 / 2) * (1 + ‖w‖ ^ 2) ^ 2`. -/
theorem sum_norm_weierstrassPsi_sq (w : ℂ) :
    (∑ k : Fin 3, ‖weierstrassPsi w k‖ ^ 2) = (1 / 2 : ℝ) * (1 + ‖w‖ ^ 2) ^ 2 := by
  rw [Fin.sum_univ_three, weierstrassPsi_zero, weierstrassPsi_one, weierstrassPsi_two]
  simp only [norm_sq_eq_re_sq_add_im_sq]
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.div_ofNat_re,
    Complex.div_ofNat_im, Complex.I_re, Complex.I_im]
  ring

/-- **Hermitian norm identity for `weierstrassPhi`.** For every `F : ℂ → ℂ` and `w : ℂ`,
`∑ k, ‖weierstrassPhi F w k‖ ^ 2 = (1 / 2) * ‖F w‖ ^ 2 * (1 + ‖w‖ ^ 2) ^ 2`. -/
theorem sum_norm_weierstrassPhi_sq (F : ℂ → ℂ) (w : ℂ) :
    (∑ k : Fin 3, ‖weierstrassPhi F w k‖ ^ 2) =
      (1 / 2 : ℝ) * ‖F w‖ ^ 2 * (1 + ‖w‖ ^ 2) ^ 2 := by
  have hsum : (∑ k : Fin 3, ‖weierstrassPhi F w k‖ ^ 2) =
      (∑ k : Fin 3, ‖weierstrassPsi w k‖ ^ 2) * ‖F w‖ ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [weierstrassPhi_apply, norm_mul, mul_pow]
  rw [hsum, sum_norm_weierstrassPsi_sq]
  ring

/-- First Weierstrass coordinate tangent vector `r_{,u}(w) = Re(φ_F(w))` in `ℝ³`. -/
def weierstrassTangentU (F : ℂ → ℂ) (w : ℂ) : ℝ³ :=
  toLp 2 fun k ↦ (weierstrassPhi F w k).re

/-- Defining formula for `weierstrassTangentU`. -/
theorem weierstrassTangentU_def (F : ℂ → ℂ) (w : ℂ) :
    weierstrassTangentU F w = toLp 2 fun k ↦ (weierstrassPhi F w k).re := rfl

@[simp, grind =]
theorem weierstrassTangentU_apply (F : ℂ → ℂ) (w : ℂ) (k : Fin 3) :
    weierstrassTangentU F w k = (weierstrassPhi F w k).re := rfl

/-- Second Weierstrass coordinate tangent vector `r_{,v}(w) = -Im(φ_F(w))` in `ℝ³`. -/
def weierstrassTangentV (F : ℂ → ℂ) (w : ℂ) : ℝ³ :=
  toLp 2 fun k ↦ -(weierstrassPhi F w k).im

/-- Defining formula for `weierstrassTangentV`. -/
theorem weierstrassTangentV_def (F : ℂ → ℂ) (w : ℂ) :
    weierstrassTangentV F w = toLp 2 fun k ↦ -(weierstrassPhi F w k).im := rfl

@[simp, grind =]
theorem weierstrassTangentV_apply (F : ℂ → ℂ) (w : ℂ) (k : Fin 3) :
    weierstrassTangentV F w k = -(weierstrassPhi F w k).im := rfl

/-- Conformal metric scale factor `|r_{,u}| = |r_{,v}| = (1 / 2) ‖F(w)‖ (1 + ‖w‖ ^ 2)`. -/
def weierstrassMetricFactor (F : ℂ → ℂ) (w : ℂ) : ℝ :=
  (1 / 2 : ℝ) * ‖F w‖ * (1 + ‖w‖ ^ 2)

/-- Defining formula for `weierstrassMetricFactor`. -/
theorem weierstrassMetricFactor_def (F : ℂ → ℂ) (w : ℂ) :
    weierstrassMetricFactor F w = (1 / 2 : ℝ) * ‖F w‖ * (1 + ‖w‖ ^ 2) := rfl

/-- `weierstrassMetricFactor F w` is nonnegative everywhere. -/
theorem weierstrassMetricFactor_nonneg (F : ℂ → ℂ) (w : ℂ) :
    0 ≤ weierstrassMetricFactor F w := by
  rw [weierstrassMetricFactor_def]
  positivity

/-- When `F w ≠ 0`, `weierstrassMetricFactor F w` is strictly positive. -/
theorem weierstrassMetricFactor_pos {F : ℂ → ℂ} {w : ℂ} (hF : F w ≠ 0) :
    0 < weierstrassMetricFactor F w := by
  rw [weierstrassMetricFactor_def]
  have hn : 0 < ‖F w‖ := norm_pos_iff.mpr hF
  positivity

/-- When `F w ≠ 0`, `weierstrassMetricFactor F w ≠ 0`. -/
theorem weierstrassMetricFactor_ne_zero {F : ℂ → ℂ} {w : ℂ} (hF : F w ≠ 0) :
    weierstrassMetricFactor F w ≠ 0 :=
  (weierstrassMetricFactor_pos hF).ne'

/-- Explicit Cartesian expansion of `weierstrassTangentU F w` in terms of `F(w).re` and
`F(w).im`. -/
theorem weierstrassTangentU_eq_smul_e (F : ℂ → ℂ) (w : ℂ) :
    weierstrassTangentU F w =
      (w.re * w.im * (F w).im + (1 / 2 : ℝ) * (1 - w.re ^ 2 + w.im ^ 2) * (F w).re) • e1 -
        (w.re * w.im * (F w).re + (1 / 2 : ℝ) * (1 + w.re ^ 2 - w.im ^ 2) * (F w).im) • e2 +
        (w.re * (F w).re - w.im * (F w).im) • e3 := by
  ext k
  fin_cases k
  · simp [weierstrassTangentU_apply, weierstrassPhi_apply, sq]; ring
  · simp [weierstrassTangentU_apply, weierstrassPhi_apply, sq]; ring
  · simp [weierstrassTangentU_apply, weierstrassPhi_apply]

/-- Explicit Cartesian expansion of `weierstrassTangentV F w` in terms of `F(w).re` and
`F(w).im`. -/
theorem weierstrassTangentV_eq_smul_e (F : ℂ → ℂ) (w : ℂ) :
    weierstrassTangentV F w =
      (w.re * w.im * (F w).re - (1 / 2 : ℝ) * (1 - w.re ^ 2 + w.im ^ 2) * (F w).im) • e1 +
        (w.re * w.im * (F w).im - (1 / 2 : ℝ) * (1 + w.re ^ 2 - w.im ^ 2) * (F w).re) • e2 -
        (w.re * (F w).im + w.im * (F w).re) • e3 := by
  ext k
  fin_cases k
  · simp [weierstrassTangentV_apply, weierstrassPhi_apply, sq]; ring
  · simp [weierstrassTangentV_apply, weierstrassPhi_apply, sq]; ring
  · simp [weierstrassTangentV_apply, weierstrassPhi_apply]

/-- Real and imaginary parts of `Complex.exp (Phi + I * chi)` for real `Phi, chi`. -/
theorem exp_ofReal_add_I_mul_re_im (Phi chi : ℝ) :
    (Complex.exp ((Phi : ℂ) + Complex.I * (chi : ℂ))).re = Real.exp Phi * Real.cos chi ∧
      (Complex.exp ((Phi : ℂ) + Complex.I * (chi : ℂ))).im = Real.exp Phi * Real.sin chi := by
  rw [Complex.exp_add, mul_comm Complex.I (chi : ℂ), Complex.exp_mul_I, ← Complex.ofReal_exp,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.mul_re, Complex.mul_im]
  simp [Complex.exp_ofReal_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

/-- Complex norm of `Complex.exp (Phi + I * chi)` equals `Real.exp Phi`. -/
theorem norm_exp_ofReal_add_I_mul (Phi chi : ℝ) :
    ‖Complex.exp ((Phi : ℂ) + Complex.I * (chi : ℂ))‖ = Real.exp Phi := by
  rw [Complex.exp_add, norm_mul, mul_comm Complex.I (chi : ℂ), Complex.norm_exp_ofReal_mul_I,
    mul_one, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos Phi).le]

/-- **Polar trigonometric expansion of `weierstrassTangentU`.** When
`F w = Complex.exp (Phi + Complex.I * chi)` with `Phi, chi : ℝ`, `weierstrassTangentU F w`
takes the standard exponential-trigonometric form in `(e1, e2, e3)`. -/
theorem weierstrassTangentU_eq_of_exp {F : ℂ → ℂ} {w : ℂ} {Phi chi : ℝ}
    (hF : F w = Complex.exp ((Phi : ℂ) + Complex.I * (chi : ℂ))) :
    let u := w.re
    let v := w.im
    weierstrassTangentU F w =
      Real.exp Phi •
        ((u * v * Real.sin chi + (1 / 2 : ℝ) * (1 - u ^ 2 + v ^ 2) * Real.cos chi) • e1 -
          (u * v * Real.cos chi + (1 / 2 : ℝ) * (1 + u ^ 2 - v ^ 2) * Real.sin chi) • e2 +
          (u * Real.cos chi - v * Real.sin chi) • e3) := by
  obtain ⟨hre, him⟩ := exp_ofReal_add_I_mul_re_im Phi chi
  intro u v
  rw [weierstrassTangentU_eq_smul_e, hF, hre, him]
  ext k; fin_cases k <;> simp <;> ring

/-- **Polar trigonometric expansion of `weierstrassTangentV`.** When
`F w = Complex.exp (Phi + Complex.I * chi)` with `Phi, chi : ℝ`, `weierstrassTangentV F w`
takes the standard exponential-trigonometric form in `(e1, e2, e3)`. -/
theorem weierstrassTangentV_eq_of_exp {F : ℂ → ℂ} {w : ℂ} {Phi chi : ℝ}
    (hF : F w = Complex.exp ((Phi : ℂ) + Complex.I * (chi : ℂ))) :
    let u := w.re
    let v := w.im
    weierstrassTangentV F w =
      Real.exp Phi •
        ((u * v * Real.cos chi - (1 / 2 : ℝ) * (1 - u ^ 2 + v ^ 2) * Real.sin chi) • e1 +
          (u * v * Real.sin chi - (1 / 2 : ℝ) * (1 + u ^ 2 - v ^ 2) * Real.cos chi) • e2 -
          (u * Real.sin chi + v * Real.cos chi) • e3) := by
  obtain ⟨hre, him⟩ := exp_ofReal_add_I_mul_re_im Phi chi
  intro u v
  rw [weierstrassTangentV_eq_smul_e, hF, hre, him]
  ext k; fin_cases k <;> simp <;> ring

/-- Polar specialization of `weierstrassMetricFactor` when
`F w = Complex.exp (Phi + Complex.I * chi)`. -/
theorem weierstrassMetricFactor_eq_of_exp {F : ℂ → ℂ} {w : ℂ} {Phi chi : ℝ}
    (hF : F w = Complex.exp ((Phi : ℂ) + Complex.I * (chi : ℂ))) :
    weierstrassMetricFactor F w = (1 / 2 : ℝ) * Real.exp Phi * (1 + ‖w‖ ^ 2) := by
  rw [weierstrassMetricFactor_def, hF, norm_exp_ofReal_add_I_mul]

private lemma norm_sq_tangentU_sub_tangentV (F : ℂ → ℂ) (w : ℂ) :
    ‖weierstrassTangentU F w‖ ^ 2 - ‖weierstrassTangentV F w‖ ^ 2 = 0 := by
  have hre := congrArg Complex.re (sum_weierstrassPhi_sq F w)
  rw [Complex.zero_re, Complex.re_sum] at hre
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
    PiLp.inner_apply, ← Finset.sum_sub_distrib, ← hre]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [weierstrassTangentU_apply, weierstrassTangentV_apply, RCLike.inner_apply,
    conj_trivial, sq, Complex.mul_re]
  ring

private lemma norm_sq_tangentU_add_tangentV (F : ℂ → ℂ) (w : ℂ) :
    ‖weierstrassTangentU F w‖ ^ 2 + ‖weierstrassTangentV F w‖ ^ 2 =
      2 * weierstrassMetricFactor F w ^ 2 := by
  calc
    ‖weierstrassTangentU F w‖ ^ 2 + ‖weierstrassTangentV F w‖ ^ 2
      = ∑ k : Fin 3, ((weierstrassPhi F w k).re ^ 2 + (weierstrassPhi F w k).im ^ 2) := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
            PiLp.inner_apply, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [weierstrassTangentU_apply, weierstrassTangentV_apply, RCLike.inner_apply,
            conj_trivial, sq]
          ring
    _ = ∑ k : Fin 3, ‖weierstrassPhi F w k‖ ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ (norm_sq_eq_re_sq_add_im_sq _).symm
    _ = 2 * weierstrassMetricFactor F w ^ 2 := by
          rw [sum_norm_weierstrassPhi_sq, weierstrassMetricFactor_def]
          ring

/-- **Conformality (length of `r_{,u}`).** For every `F : ℂ → ℂ` and `w : ℂ`,
`‖weierstrassTangentU F w‖ = weierstrassMetricFactor F w`. -/
@[simp, grind =]
theorem norm_weierstrassTangentU (F : ℂ → ℂ) (w : ℂ) :
    ‖weierstrassTangentU F w‖ = weierstrassMetricFactor F w := by
  have hsq : ‖weierstrassTangentU F w‖ ^ 2 = weierstrassMetricFactor F w ^ 2 := by
    linarith [norm_sq_tangentU_sub_tangentV F w, norm_sq_tangentU_add_tangentV F w]
  nlinarith [norm_nonneg (weierstrassTangentU F w), weierstrassMetricFactor_nonneg F w]

/-- **Conformality (length of `r_{,v}`).** For every `F : ℂ → ℂ` and `w : ℂ`,
`‖weierstrassTangentV F w‖ = weierstrassMetricFactor F w`. -/
@[simp, grind =]
theorem norm_weierstrassTangentV (F : ℂ → ℂ) (w : ℂ) :
    ‖weierstrassTangentV F w‖ = weierstrassMetricFactor F w := by
  have hsq : ‖weierstrassTangentV F w‖ ^ 2 = weierstrassMetricFactor F w ^ 2 := by
    linarith [norm_sq_tangentU_sub_tangentV F w, norm_sq_tangentU_add_tangentV F w]
  nlinarith [norm_nonneg (weierstrassTangentV F w), weierstrassMetricFactor_nonneg F w]

/-- **Conformality (orthogonality of `r_{,u}` and `r_{,v}`).** The coordinate tangent vectors
`weierstrassTangentU F w` and `weierstrassTangentV F w` are orthogonal everywhere. -/
@[simp, grind =]
theorem inner_weierstrassTangentU_weierstrassTangentV (F : ℂ → ℂ) (w : ℂ) :
    inner ℝ (weierstrassTangentU F w) (weierstrassTangentV F w) = 0 := by
  have him := congrArg Complex.im (sum_weierstrassPhi_sq F w)
  rw [Complex.zero_im, Complex.im_sum] at him
  have hinner : inner ℝ (weierstrassTangentU F w) (weierstrassTangentV F w) =
      -(1 / 2 : ℝ) * ∑ k : Fin 3, (weierstrassPhi F w k ^ 2).im := by
    rw [PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [weierstrassTangentU_apply, weierstrassTangentV_apply, RCLike.inner_apply,
      conj_trivial, sq, Complex.mul_im]
    ring
  rw [hinner, him, mul_zero]

@[simp, grind =]
theorem inner_weierstrassTangentV_weierstrassTangentU (F : ℂ → ℂ) (w : ℂ) :
    inner ℝ (weierstrassTangentV F w) (weierstrassTangentU F w) = 0 := by
  rw [real_inner_comm, inner_weierstrassTangentU_weierstrassTangentV]

end NullIntegrandAndTangents

end WeierstrassMinimalSurface
end
