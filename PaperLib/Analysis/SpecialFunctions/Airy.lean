module

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import TauCeti.Analysis.SpecialFunctions.Airy.Basic
public import TauCeti.Analysis.SpecialFunctions.Bessel.I

import Mathlib.Analysis.Convex.Deriv
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Airy Functions, Differential Equations, Wronskians, and Bessel Representations

This module extends `TauCeti.Analysis.SpecialFunctions.Airy.Basic` (`TauCeti.airyAi` and
`TauCeti.airyBi`) with the real Airy functions `Real.airyAi` and `Real.airyBi`, complex analyticity
and Schwarz reflection, the complex and real Airy differential equation $w''(z) = z w(z)$, the
Abel–Liouville Wronskian identity and solution-space basis theorem, the cyclic cube-root-of-unity
three-ray identity, the modified and ordinary Bessel representations of orders $\pm 1/3$ on the
positive and negative real half-lines, and strict positivity and monotonicity of `Real.airyBi` on
$[0, \infty)$.

## Main declarations

- `Real.airyAi`, `Real.airyBi`: real Airy functions on `ℝ`, with `Real.airyAi_zero`,
  `Real.airyBi_zero`, `Real.deriv_airyAi_zero`, `Real.deriv_airyBi_zero`,
  `Real.hasSum_airyAi_gamma`, `Real.hasSum_airyBi_gamma`, `Real.contDiff_airyAi`, and
  `Real.contDiff_airyBi`.
- `TauCeti.airyAi_conj`, `TauCeti.airyBi_conj`, `TauCeti.airyAi_ofReal`, `TauCeti.airyBi_ofReal`,
  `Real.ofReal_airyAi`, `Real.ofReal_airyBi`, `TauCeti.analyticOnNhd_airyAi`,
  `TauCeti.analyticOnNhd_airyBi`: Schwarz reflection, real-axis coercion, and complex analyticity.
- `TauCeti.deriv_deriv_airyAi`,
  `TauCeti.deriv_deriv_airyBi`, `Real.deriv_deriv_airyAi`, `Real.deriv_deriv_airyBi`:
  Airy ODEs.
- `TauCeti.wronskian_airyAi_airyBi`, `Real.wronskian_airyAi_airyBi`,
  `Real.airyAi_ne_zero_or_airyBi_ne_zero`, `Real.linearIndependent_airyAi_airyBi`,
  `Real.eq_mul_airyAi_add_mul_airyBi_of_deriv_deriv_eq`,
  `Real.existsUnique_airyAi_airyBi_of_deriv_deriv_eq`, `Real.mem_span_airyAi_airyBi_iff`:
  constant Wronskian $\pi^{-1}$, absence of common zeros, linear independence, and basis
  decomposition of twice-differentiable solutions of $y''(x) = x y(x)$ on `ℝ`.
- `TauCeti.airyAi_add_mul_airyAi_add_sq_mul_airyAi`, `TauCeti.airyAi_cyclic_exp_sq`,
  `TauCeti.airyAi_cyclic_exp`: cyclic three-ray connection identity for cube roots of unity.
- `Real.airyAi_eq_besselI`, `Real.airyBi_eq_besselI`, `TauCeti.airyAi_neg_ofReal_eq_besselJ`,
  `TauCeti.airyBi_neg_ofReal_eq_besselJ`, `Real.airyAi_neg_eq_besselJ_re`,
  `Real.airyBi_neg_eq_besselJ_re`, `Real.airyBi_pos`, `Real.deriv_airyBi_pos`,
  `Real.strictMonoOn_airyBi_Ici`, `Real.convexOn_airyBi_Ici`: order-$\pm 1/3$ Bessel connections and
  positivity, monotonicity, and convexity of `Real.airyBi` on `[0, ∞)`.
-/

public section

noncomputable section

open Filter Set
open scoped Nat Topology

namespace Complex

/-- Pointwise derivative formula `(d/dw) ₀F̃₁(; b; w) = ₀F̃₁(; b + 1; w)` on `ℂ`. -/
theorem deriv_regularizedHGFun_zero_singleton (b w : ℂ) :
    deriv (regularizedHGFun 0 {b}) w = regularizedHGFun 0 {b + 1} w :=
  (hasDerivAt_regularizedHGFun_zero_singleton b w).deriv

/-- Schwarz reflection for `regularizedHGFun 0 {(b : ℂ)}` at a real parameter `b : ℝ`. -/
theorem regularizedHGFun_zero_singleton_ofReal_conj (b : ℝ) (z : ℂ) :
    regularizedHGFun 0 {(b : ℂ)} (starRingEnd ℂ z) =
      starRingEnd ℂ (regularizedHGFun 0 {(b : ℂ)} z) :=
  regularizedHGFun_zero_ofReal_singleton_conj z b

end Complex

namespace Real

/-- The real Airy function of the first kind `Ai(x)`, defined as `(TauCeti.airyAi x).re`. -/
def airyAi (x : ℝ) : ℝ := (TauCeti.airyAi (x : ℂ)).re

/-- Definitional unfolding of `Real.airyAi`. -/
theorem airyAi_def (x : ℝ) : airyAi x = (TauCeti.airyAi (x : ℂ)).re := (rfl)

/-- The real Airy function of the second kind `Bi(x)`, defined as `(TauCeti.airyBi x).re`. -/
def airyBi (x : ℝ) : ℝ := (TauCeti.airyBi (x : ℂ)).re

/-- Definitional unfolding of `Real.airyBi`. -/
theorem airyBi_def (x : ℝ) : airyBi x = (TauCeti.airyBi (x : ℂ)).re := (rfl)

end Real

private theorem three_cpow_ofReal (a : ℝ) :
    (3 : ℂ) ^ (a : ℂ) = (((3 : ℝ) ^ a : ℝ) : ℂ) := by
  simpa using (Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 3) a).symm

private theorem three_cpow_mul_three (a : ℂ) : (3 : ℂ) ^ a * 3 = (3 : ℂ) ^ (a + 1) := by
  rw [Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]

private theorem deriv_ofReal_bridge {F : ℂ → ℂ} {f : ℝ → ℝ}
    (hF : Differentiable ℂ F) (hf : Differentiable ℝ f)
    (hbridge : ∀ x : ℝ, F (x : ℂ) = (f x : ℂ)) (x : ℝ) :
    deriv F (x : ℂ) = ((deriv f x : ℝ) : ℂ) := by
  have hc := (hF (x : ℂ)).hasDerivAt.comp_ofReal
  rw [funext hbridge] at hc
  exact hc.unique (hf x).hasDerivAt.ofReal_comp

private theorem wronskian_eq_at_zero {𝕜 : Type*} [RCLike 𝕜] {u v : 𝕜 → 𝕜}
    (hu : Differentiable 𝕜 u) (hu' : Differentiable 𝕜 (deriv u))
    (hv : Differentiable 𝕜 v) (hv' : Differentiable 𝕜 (deriv v))
    (hode_u : ∀ z, deriv (deriv u) z = z * u z)
    (hode_v : ∀ z, deriv (deriv v) z = z * v z) (z : 𝕜) :
    u z * deriv v z - deriv u z * v z = u 0 * deriv v 0 - deriv u 0 * v 0 := by
  let W : 𝕜 → 𝕜 := fun w ↦ u w * deriv v w - deriv u w * v w
  have hW_deriv (w : 𝕜) : HasDerivAt W 0 w := by
    refine (((hu w).hasDerivAt.mul (hv' w).hasDerivAt).sub
      ((hu' w).hasDerivAt.mul (hv w).hasDerivAt)).congr_deriv ?_
    rw [hode_u w, hode_v w]; ring
  exact is_const_of_deriv_eq_zero (fun w ↦ (hW_deriv w).differentiableAt)
    (fun w ↦ (hW_deriv w).deriv) z 0

private theorem eq_zero_of_wronskian_ne_zero {𝕜 : Type*} [RCLike 𝕜] {u v : 𝕜 → 𝕜}
    (hu : Differentiable 𝕜 u) (hv : Differentiable 𝕜 v)
    (hW : u 0 * deriv v 0 - deriv u 0 * v 0 ≠ 0) {c₁ c₂ : 𝕜}
    (h : ∀ z : 𝕜, c₁ * u z + c₂ * v z = 0) : c₁ = 0 ∧ c₂ = 0 := by
  have hder : c₁ * deriv u 0 + c₂ * deriv v 0 = 0 := by
    have hd := (((hu 0).hasDerivAt.const_mul c₁).add ((hv 0).hasDerivAt.const_mul c₂)).deriv
    rw [Pi.add_def, funext h, deriv_const] at hd
    exact hd.symm
  have hc1 : c₁ * (u 0 * deriv v 0 - deriv u 0 * v 0) = 0 := by
    linear_combination deriv v 0 * h 0 - v 0 * hder
  have hc2 : c₂ * (u 0 * deriv v 0 - deriv u 0 * v 0) = 0 := by
    linear_combination u 0 * hder - deriv u 0 * h 0
  exact ⟨(mul_eq_zero.mp hc1).resolve_right hW, (mul_eq_zero.mp hc2).resolve_right hW⟩

namespace TauCeti

private theorem conj_three_cpow_rat (p q : ℝ) :
    starRingEnd ℂ ((3 : ℂ) ^ ((p : ℂ) / (q : ℂ))) = (3 : ℂ) ^ ((p : ℂ) / (q : ℂ)) := by
  rw [show (p : ℂ) / (q : ℂ) = ((p / q : ℝ) : ℂ) by push_cast; rfl,
    three_cpow_ofReal, Complex.conj_ofReal]

/-- `TauCeti.airyAi` is complex analytic at every point `z : ℂ`. -/
@[fun_prop]
theorem analyticAt_airyAi (z : ℂ) : AnalyticAt ℂ airyAi z :=
  (differentiable_airyAi.differentiableOn.analyticOnNhd isOpen_univ) z (mem_univ z)

/-- `TauCeti.airyAi` is complex analytic on all of `ℂ`. -/
theorem analyticOnNhd_airyAi : AnalyticOnNhd ℂ airyAi Set.univ := fun z _ ↦ analyticAt_airyAi z

open scoped ContDiff in
/-- `TauCeti.airyAi` is `C^∞` over `ℂ`. -/
@[fun_prop]
theorem contDiff_airyAi : ContDiff ℂ ∞ airyAi := differentiable_airyAi.contDiff

/-- `TauCeti.airyBi` is complex analytic at every point `z : ℂ`. -/
@[fun_prop]
theorem analyticAt_airyBi (z : ℂ) : AnalyticAt ℂ airyBi z :=
  (differentiable_airyBi.differentiableOn.analyticOnNhd isOpen_univ) z (mem_univ z)

/-- `TauCeti.airyBi` is complex analytic on all of `ℂ`. -/
theorem analyticOnNhd_airyBi : AnalyticOnNhd ℂ airyBi Set.univ := fun z _ ↦ analyticAt_airyBi z

open scoped ContDiff in
/-- `TauCeti.airyBi` is `C^∞` over `ℂ`. -/
@[fun_prop]
theorem contDiff_airyBi : ContDiff ℂ ∞ airyBi := differentiable_airyBi.contDiff

/-- Schwarz reflection for `TauCeti.airyAi`: `Ai(conj z) = conj (Ai z)` for all `z : ℂ`. -/
theorem airyAi_conj (z : ℂ) : airyAi (starRingEnd ℂ z) = starRingEnd ℂ (airyAi z) := by
  have harg : (starRingEnd ℂ z) ^ 3 / 9 = starRingEnd ℂ (z ^ 3 / 9) := by
    simp [map_div₀, map_pow, map_ofNat]
  rw [airyAi_def, airyAi_def, harg,
    show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; rfl,
    show (4 / 3 : ℂ) = ((4 / 3 : ℝ) : ℂ) by push_cast; rfl,
    Complex.regularizedHGFun_zero_singleton_ofReal_conj,
    Complex.regularizedHGFun_zero_singleton_ofReal_conj, map_sub, map_mul, map_mul, map_mul,
    show (-2 / 3 : ℂ) = ((-2 : ℝ) : ℂ) / ((3 : ℝ) : ℂ) by norm_num,
    show (-4 / 3 : ℂ) = ((-4 : ℝ) : ℂ) / ((3 : ℝ) : ℂ) by norm_num,
    conj_three_cpow_rat, conj_three_cpow_rat]

/-- Schwarz reflection for `TauCeti.airyBi`: `Bi(conj z) = conj (Bi z)` for all `z : ℂ`. -/
theorem airyBi_conj (z : ℂ) : airyBi (starRingEnd ℂ z) = starRingEnd ℂ (airyBi z) := by
  have harg : (starRingEnd ℂ z) ^ 3 / 9 = starRingEnd ℂ (z ^ 3 / 9) := by
    simp [map_div₀, map_pow, map_ofNat]
  rw [airyBi_def, airyBi_def, harg,
    show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; rfl,
    show (4 / 3 : ℂ) = ((4 / 3 : ℝ) : ℂ) by push_cast; rfl,
    Complex.regularizedHGFun_zero_singleton_ofReal_conj,
    Complex.regularizedHGFun_zero_singleton_ofReal_conj, map_add, map_mul, map_mul, map_mul,
    show (-1 / 6 : ℂ) = ((-1 : ℝ) : ℂ) / ((6 : ℝ) : ℂ) by norm_num,
    show (-5 / 6 : ℂ) = ((-5 : ℝ) : ℂ) / ((6 : ℝ) : ℂ) by norm_num,
    conj_three_cpow_rat, conj_three_cpow_rat]

/-- Along the real axis, `TauCeti.airyAi` has zero imaginary part. -/
@[grind =]
theorem airyAi_ofReal_im (x : ℝ) : (airyAi (x : ℂ)).im = 0 := by
  have h := airyAi_conj (x : ℂ); rw [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h.symm

/-- Along the real axis, `TauCeti.airyBi` has zero imaginary part. -/
@[grind =]
theorem airyBi_ofReal_im (x : ℝ) : (airyBi (x : ℂ)).im = 0 := by
  have h := airyBi_conj (x : ℂ); rw [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h.symm

/-- At every real point `x : ℝ`, `TauCeti.airyAi (x : ℂ)` coincides with `(Real.airyAi x : ℂ)`. -/
@[simp, grind =]
theorem airyAi_ofReal (x : ℝ) : airyAi (x : ℂ) = (Real.airyAi x : ℂ) :=
  Complex.ext (by simp [Real.airyAi_def]) (by simp [airyAi_ofReal_im])

/-- At every real point `x : ℝ`, `TauCeti.airyBi (x : ℂ)` coincides with `(Real.airyBi x : ℂ)`. -/
@[simp, grind =]
theorem airyBi_ofReal (x : ℝ) : airyBi (x : ℂ) = (Real.airyBi x : ℂ) :=
  Complex.ext (by simp [Real.airyBi_def]) (by simp [airyBi_ofReal_im])

end TauCeti

namespace Real

/-- Coercion of `Real.airyAi x` to `ℂ` recovers `TauCeti.airyAi (x : ℂ)`. -/
theorem ofReal_airyAi (x : ℝ) : (airyAi x : ℂ) = TauCeti.airyAi (x : ℂ) :=
  (TauCeti.airyAi_ofReal x).symm

/-- Coercion of `Real.airyBi x` to `ℂ` recovers `TauCeti.airyBi (x : ℂ)`. -/
theorem ofReal_airyBi (x : ℝ) : (airyBi x : ℂ) = TauCeti.airyBi (x : ℂ) :=
  (TauCeti.airyBi_ofReal x).symm

open scoped ContDiff in
/-- `Real.airyAi` is smooth (`C^∞`) on `ℝ`. -/
@[fun_prop]
theorem contDiff_airyAi : ContDiff ℝ ∞ airyAi := by
  rw [funext airyAi_def]; exact TauCeti.contDiff_airyAi.real_of_complex

open scoped ContDiff in
/-- `Real.airyBi` is smooth (`C^∞`) on `ℝ`. -/
@[fun_prop]
theorem contDiff_airyBi : ContDiff ℝ ∞ airyBi := by
  rw [funext airyBi_def]; exact TauCeti.contDiff_airyBi.real_of_complex

/-- `Real.airyAi` is differentiable everywhere on `ℝ`. -/
@[fun_prop]
theorem differentiable_airyAi : Differentiable ℝ airyAi :=
  contDiff_airyAi.differentiable (by simp)

/-- `Real.airyBi` is differentiable everywhere on `ℝ`. -/
@[fun_prop]
theorem differentiable_airyBi : Differentiable ℝ airyBi :=
  contDiff_airyBi.differentiable (by simp)

/-- `Real.airyAi` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_airyAi : Continuous airyAi := contDiff_airyAi.continuous

/-- `Real.airyBi` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_airyBi : Continuous airyBi := contDiff_airyBi.continuous

/-- The everywhere convergent real Gamma-denominator Maclaurin series of `Real.airyAi`. -/
theorem hasSum_airyAi_gamma (x : ℝ) :
    HasSum (fun n : ℕ ↦
      (3 : ℝ) ^ (-2 / 3 : ℝ) * ((x ^ 3 / 9) ^ n / (n ! * Gamma (2 / 3 + n))) -
      (3 : ℝ) ^ (-4 / 3 : ℝ) * x *
        ((x ^ 3 / 9) ^ n / (n ! * Gamma (4 / 3 + n)))) (airyAi x) := by
  have hc := Complex.hasSum_re (TauCeti.hasSum_airyAi_gamma (x : ℂ))
  rw [← airyAi_def] at hc
  refine hc.congr_fun fun n ↦ ?_
  have hcast :
      (3 : ℂ) ^ (-2 / 3 : ℂ) * (((x : ℂ) ^ 3 / 9) ^ n / (n ! * Complex.Gamma (2 / 3 + n))) -
      (3 : ℂ) ^ (-4 / 3 : ℂ) * (x : ℂ) *
        (((x : ℂ) ^ 3 / 9) ^ n / (n ! * Complex.Gamma (4 / 3 + n))) =
      (((3 : ℝ) ^ (-2 / 3 : ℝ) * ((x ^ 3 / 9) ^ n / (n ! * Gamma (2 / 3 + n))) -
        (3 : ℝ) ^ (-4 / 3 : ℝ) * x *
          ((x ^ 3 / 9) ^ n / (n ! * Gamma (4 / 3 + n))) : ℝ) : ℂ) := by
    push_cast [← Complex.Gamma_ofReal, Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 3)]; rfl
  rw [hcast, Complex.ofReal_re]

/-- The everywhere convergent real Gamma-denominator Maclaurin series of `Real.airyBi`. -/
theorem hasSum_airyBi_gamma (x : ℝ) :
    HasSum (fun n : ℕ ↦
      (3 : ℝ) ^ (-1 / 6 : ℝ) * ((x ^ 3 / 9) ^ n / (n ! * Gamma (2 / 3 + n))) +
      (3 : ℝ) ^ (-5 / 6 : ℝ) * x *
        ((x ^ 3 / 9) ^ n / (n ! * Gamma (4 / 3 + n)))) (airyBi x) := by
  have hc := Complex.hasSum_re (TauCeti.hasSum_airyBi_gamma (x : ℂ))
  rw [← airyBi_def] at hc
  refine hc.congr_fun fun n ↦ ?_
  have hcast :
      (3 : ℂ) ^ (-1 / 6 : ℂ) * (((x : ℂ) ^ 3 / 9) ^ n / (n ! * Complex.Gamma (2 / 3 + n))) +
      (3 : ℂ) ^ (-5 / 6 : ℂ) * (x : ℂ) *
        (((x : ℂ) ^ 3 / 9) ^ n / (n ! * Complex.Gamma (4 / 3 + n))) =
      (((3 : ℝ) ^ (-1 / 6 : ℝ) * ((x ^ 3 / 9) ^ n / (n ! * Gamma (2 / 3 + n))) +
        (3 : ℝ) ^ (-5 / 6 : ℝ) * x *
          ((x ^ 3 / 9) ^ n / (n ! * Gamma (4 / 3 + n))) : ℝ) : ℂ) := by
    push_cast [← Complex.Gamma_ofReal, Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 3)]; rfl
  rw [hcast, Complex.ofReal_re]

/-- Value of `Real.airyAi` at the origin: `Ai(0) = 3^(-2/3) / Γ(2/3)`. -/
@[simp, grind =]
theorem airyAi_zero : airyAi 0 = (3 : ℝ) ^ (-2 / 3 : ℝ) / Gamma (2 / 3) := by
  apply Complex.ofReal_injective
  rw [ofReal_airyAi, Complex.ofReal_zero, TauCeti.airyAi_zero]
  push_cast [← Complex.Gamma_ofReal, Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 3)]; rfl

/-- Value of `Real.airyBi` at the origin: `Bi(0) = 3^(-1/6) / Γ(2/3)`. -/
@[simp, grind =]
theorem airyBi_zero : airyBi 0 = (3 : ℝ) ^ (-1 / 6 : ℝ) / Gamma (2 / 3) := by
  apply Complex.ofReal_injective
  rw [ofReal_airyBi, Complex.ofReal_zero, TauCeti.airyBi_zero]
  push_cast [← Complex.Gamma_ofReal, Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 3)]; rfl

end Real

namespace TauCeti

/-- At every real point `x : ℝ`, `deriv TauCeti.airyAi (x : ℂ)` equals `(deriv Real.airyAi x : ℂ)`.
-/
@[simp, grind =]
theorem deriv_airyAi_ofReal (x : ℝ) :
    deriv airyAi (x : ℂ) = ((deriv Real.airyAi x : ℝ) : ℂ) :=
  deriv_ofReal_bridge differentiable_airyAi Real.differentiable_airyAi airyAi_ofReal x

/-- At every real point `x : ℝ`, `deriv TauCeti.airyBi (x : ℂ)` equals `(deriv Real.airyBi x : ℂ)`.
-/
@[simp, grind =]
theorem deriv_airyBi_ofReal (x : ℝ) :
    deriv airyBi (x : ℂ) = ((deriv Real.airyBi x : ℝ) : ℂ) :=
  deriv_ofReal_bridge differentiable_airyBi Real.differentiable_airyBi airyBi_ofReal x

private theorem hasDerivAt_cubic_div_nine (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ w ^ 3 / 9) (z ^ 2 / 3) z := by
  convert ((hasDerivAt_pow 3 z).div_const (9 : ℂ)) using 1; ring

private theorem hasDerivAt_airy_comb (c₁ c₂ z : ℂ) :
    HasDerivAt
      (fun w : ℂ ↦ c₁ * Complex.regularizedHGFun 0 {(2 / 3 : ℂ)} (w ^ 3 / 9) +
        c₂ * w * Complex.regularizedHGFun 0 {(4 / 3 : ℂ)} (w ^ 3 / 9))
      ((c₁ / 3) * z ^ 2 * Complex.regularizedHGFun 0 {(5 / 3 : ℂ)} (z ^ 3 / 9) +
        (3 * c₂) * Complex.regularizedHGFun 0 {(1 / 3 : ℂ)} (z ^ 3 / 9)) z := by
  have heven := ((Complex.hasDerivAt_regularizedHGFun_zero_singleton (2 / 3) (z ^ 3 / 9)).comp z
    (hasDerivAt_cubic_div_nine z)).const_mul c₁
  have hF := (Complex.hasDerivAt_regularizedHGFun_zero_singleton (4 / 3) (z ^ 3 / 9)).comp z
    (hasDerivAt_cubic_div_nine z)
  have hodd := ((hasDerivAt_id z).mul hF).const_mul c₂
  refine ((heven.add hodd).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)).congr_deriv ?_
  · dsimp only [Pi.add_apply, Function.comp_apply, Pi.mul_apply, id_eq]; ring
  · dsimp only [Function.comp_apply, id_eq]
    have hcontig := Complex.regularizedHGFun_zero_singleton_eq_mul_add_mul (1 / 3 : ℂ) (z ^ 3 / 9)
    rw [show (2 / 3 : ℂ) + 1 = 5 / 3 by norm_num, show (4 / 3 : ℂ) + 1 = 7 / 3 by norm_num]
    rw [show (1 / 3 : ℂ) + 1 = 4 / 3 by norm_num,
      show (1 / 3 : ℂ) + 2 = 7 / 3 by norm_num] at hcontig
    linear_combination -3 * c₂ * hcontig

private theorem hasDerivAt_airy_comb_deriv (c₁ c₂ z : ℂ) :
    HasDerivAt
      (fun w : ℂ ↦ (c₁ / 3) * w ^ 2 * Complex.regularizedHGFun 0 {(5 / 3 : ℂ)} (w ^ 3 / 9) +
        (3 * c₂) * Complex.regularizedHGFun 0 {(1 / 3 : ℂ)} (z ^ 3 / 9 |> fun _ ↦ w ^ 3 / 9))
      (z * (c₁ * Complex.regularizedHGFun 0 {(2 / 3 : ℂ)} (z ^ 3 / 9) +
        c₂ * z * Complex.regularizedHGFun 0 {(4 / 3 : ℂ)} (z ^ 3 / 9))) z := by
  have hw2 : HasDerivAt (fun w : ℂ ↦ (c₁ / 3) * w ^ 2) ((c₁ / 3) * (2 * z)) z := by
    simpa using (hasDerivAt_pow 2 z).const_mul (c₁ / 3)
  have hF1 := (Complex.hasDerivAt_regularizedHGFun_zero_singleton (5 / 3) (z ^ 3 / 9)).comp z
    (hasDerivAt_cubic_div_nine z)
  have hF2 := ((Complex.hasDerivAt_regularizedHGFun_zero_singleton (1 / 3) (z ^ 3 / 9)).comp z
    (hasDerivAt_cubic_div_nine z)).const_mul (3 * c₂)
  refine (((hw2.mul hF1).add hF2).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ ?_)).congr_deriv ?_
  · dsimp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply]
  · dsimp only [Function.comp_apply]
    have hcontig := Complex.regularizedHGFun_zero_singleton_eq_mul_add_mul (2 / 3 : ℂ) (z ^ 3 / 9)
    rw [show (5 / 3 : ℂ) + 1 = 8 / 3 by norm_num, show (1 / 3 : ℂ) + 1 = 4 / 3 by norm_num]
    rw [show (2 / 3 : ℂ) + 1 = 5 / 3 by norm_num,
      show (2 / 3 : ℂ) + 2 = 8 / 3 by norm_num] at hcontig
    linear_combination -c₁ * z * hcontig

private theorem deriv_eq_airy_comb (F : ℂ → ℂ) (c₁ c₂ : ℂ)
    (hF : ∀ w : ℂ, F w = c₁ * Complex.regularizedHGFun 0 {(2 / 3 : ℂ)} (w ^ 3 / 9) +
      c₂ * w * Complex.regularizedHGFun 0 {(4 / 3 : ℂ)} (w ^ 3 / 9)) :
    deriv F = fun w : ℂ ↦ (c₁ / 3) * w ^ 2 *
      Complex.regularizedHGFun 0 {(5 / 3 : ℂ)} (w ^ 3 / 9) +
      (3 * c₂) * Complex.regularizedHGFun 0 {(1 / 3 : ℂ)} (w ^ 3 / 9) :=
  funext fun w ↦ ((hasDerivAt_airy_comb c₁ c₂ w).congr_of_eventuallyEq
    (Eventually.of_forall hF)).deriv

/-- Explicit hypergeometric derivative formula for `TauCeti.airyAi` on `ℂ`:
`Ai'(z) = 3^(-5/3) z² ₀F̃₁(; 5/3; z³/9) - 3^(-1/3) ₀F̃₁(; 1/3; z³/9)`. -/
theorem hasDerivAt_airyAi (z : ℂ) :
    HasDerivAt airyAi
      ((3 : ℂ) ^ (-5 / 3 : ℂ) * z ^ 2 * Complex.regularizedHGFun 0 {(5 / 3 : ℂ)} (z ^ 3 / 9) -
        (3 : ℂ) ^ (-1 / 3 : ℂ) * Complex.regularizedHGFun 0 {(1 / 3 : ℂ)} (z ^ 3 / 9)) z := by
  have h := hasDerivAt_airy_comb ((3 : ℂ) ^ (-2 / 3 : ℂ)) (-(3 : ℂ) ^ (-4 / 3 : ℂ)) z
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)).congr_deriv ?_
  · rw [airyAi_def]; ring
  · have hp1 : (3 : ℂ) ^ (-2 / 3 : ℂ) / 3 = (3 : ℂ) ^ (-5 / 3 : ℂ) := by
      rw [div_eq_iff (by norm_num : (3 : ℂ) ≠ 0), three_cpow_mul_three]; congr 1; norm_num
    have hp2 : (3 : ℂ) ^ (-4 / 3 : ℂ) * 3 = (3 : ℂ) ^ (-1 / 3 : ℂ) := by
      rw [three_cpow_mul_three]; congr 1; norm_num
    linear_combination z ^ 2 * Complex.regularizedHGFun 0 {(5 / 3 : ℂ)} (z ^ 3 / 9) * hp1 -
      Complex.regularizedHGFun 0 {(1 / 3 : ℂ)} (z ^ 3 / 9) * hp2

/-- Hypergeometric expression for `deriv TauCeti.airyAi z`. -/
theorem deriv_airyAi (z : ℂ) :
    deriv airyAi z =
      (3 : ℂ) ^ (-5 / 3 : ℂ) * z ^ 2 * Complex.regularizedHGFun 0 {(5 / 3 : ℂ)} (z ^ 3 / 9) -
        (3 : ℂ) ^ (-1 / 3 : ℂ) * Complex.regularizedHGFun 0 {(1 / 3 : ℂ)} (z ^ 3 / 9) :=
  (hasDerivAt_airyAi z).deriv

/-- Explicit hypergeometric derivative formula for `TauCeti.airyBi` on `ℂ`:
`Bi'(z) = 3^(-7/6) z² ₀F̃₁(; 5/3; z³/9) + 3^(1/6) ₀F̃₁(; 1/3; z³/9)`. -/
theorem hasDerivAt_airyBi (z : ℂ) :
    HasDerivAt airyBi
      ((3 : ℂ) ^ (-7 / 6 : ℂ) * z ^ 2 * Complex.regularizedHGFun 0 {(5 / 3 : ℂ)} (z ^ 3 / 9) +
        (3 : ℂ) ^ (1 / 6 : ℂ) * Complex.regularizedHGFun 0 {(1 / 3 : ℂ)} (z ^ 3 / 9)) z := by
  have h := hasDerivAt_airy_comb ((3 : ℂ) ^ (-1 / 6 : ℂ)) ((3 : ℂ) ^ (-5 / 6 : ℂ)) z
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)).congr_deriv ?_
  · rw [airyBi_def]
  · have hp1 : (3 : ℂ) ^ (-1 / 6 : ℂ) / 3 = (3 : ℂ) ^ (-7 / 6 : ℂ) := by
      rw [div_eq_iff (by norm_num : (3 : ℂ) ≠ 0), three_cpow_mul_three]; congr 1; norm_num
    have hp2 : (3 : ℂ) ^ (-5 / 6 : ℂ) * 3 = (3 : ℂ) ^ (1 / 6 : ℂ) := by
      rw [three_cpow_mul_three]; congr 1; norm_num
    linear_combination z ^ 2 * Complex.regularizedHGFun 0 {(5 / 3 : ℂ)} (z ^ 3 / 9) * hp1 +
      Complex.regularizedHGFun 0 {(1 / 3 : ℂ)} (z ^ 3 / 9) * hp2

/-- Hypergeometric expression for `deriv TauCeti.airyBi z`. -/
theorem deriv_airyBi (z : ℂ) :
    deriv airyBi z =
      (3 : ℂ) ^ (-7 / 6 : ℂ) * z ^ 2 * Complex.regularizedHGFun 0 {(5 / 3 : ℂ)} (z ^ 3 / 9) +
        (3 : ℂ) ^ (1 / 6 : ℂ) * Complex.regularizedHGFun 0 {(1 / 3 : ℂ)} (z ^ 3 / 9) :=
  (hasDerivAt_airyBi z).deriv

/-- **Complex Airy differential equation for `Ai`**: `Ai''(z) = z * Ai(z)` for every `z : ℂ`. -/
theorem deriv_deriv_airyAi (z : ℂ) : deriv (deriv airyAi) z = z * airyAi z := by
  have hd := deriv_eq_airy_comb airyAi ((3 : ℂ) ^ (-2 / 3 : ℂ)) (-(3 : ℂ) ^ (-4 / 3 : ℂ))
    (fun w ↦ by rw [airyAi_def]; ring)
  rw [hd, (hasDerivAt_airy_comb_deriv _ _ z).deriv, airyAi_def]
  ring

/-- **Complex Airy differential equation for `Bi`**: `Bi''(z) = z * Bi(z)` for every `z : ℂ`. -/
theorem deriv_deriv_airyBi (z : ℂ) : deriv (deriv airyBi) z = z * airyBi z := by
  have hd := deriv_eq_airy_comb airyBi ((3 : ℂ) ^ (-1 / 6 : ℂ)) ((3 : ℂ) ^ (-5 / 6 : ℂ)) airyBi_def
  rw [hd, (hasDerivAt_airy_comb_deriv _ _ z).deriv, airyBi_def]

private theorem differentiable_deriv_airyAi : Differentiable ℂ (deriv airyAi) := by
  rw [deriv_eq_airy_comb airyAi ((3 : ℂ) ^ (-2 / 3 : ℂ)) (-(3 : ℂ) ^ (-4 / 3 : ℂ))
    (fun w ↦ by rw [airyAi_def]; ring)]
  exact fun z ↦ (hasDerivAt_airy_comb_deriv _ _ z).differentiableAt

private theorem differentiable_deriv_airyBi : Differentiable ℂ (deriv airyBi) := by
  rw [deriv_eq_airy_comb airyBi ((3 : ℂ) ^ (-1 / 6 : ℂ)) ((3 : ℂ) ^ (-5 / 6 : ℂ)) airyBi_def]
  exact fun z ↦ (hasDerivAt_airy_comb_deriv _ _ z).differentiableAt

end TauCeti

namespace Real

/-- First derivative of `Real.airyAi` at the origin: `Ai'(0) = -3^(-1/3) / Γ(1/3)`. -/
@[simp, grind =]
theorem deriv_airyAi_zero : deriv airyAi 0 = -(3 : ℝ) ^ (-1 / 3 : ℝ) / Gamma (1 / 3) := by
  apply Complex.ofReal_injective
  rw [← TauCeti.deriv_airyAi_ofReal, Complex.ofReal_zero, TauCeti.deriv_airyAi_zero]
  push_cast [← Complex.Gamma_ofReal, Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 3)]; rfl

/-- First derivative of `Real.airyBi` at the origin: `Bi'(0) = 3^(1/6) / Γ(1/3)`. -/
@[simp, grind =]
theorem deriv_airyBi_zero : deriv airyBi 0 = (3 : ℝ) ^ (1 / 6 : ℝ) / Gamma (1 / 3) := by
  apply Complex.ofReal_injective
  rw [← TauCeti.deriv_airyBi_ofReal, Complex.ofReal_zero, TauCeti.deriv_airyBi_zero]
  push_cast [← Complex.Gamma_ofReal, Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 3)]; rfl

private theorem differentiable_deriv_airyAi : Differentiable ℝ (deriv airyAi) := by
  have heq : deriv airyAi = fun x : ℝ ↦ (deriv TauCeti.airyAi (x : ℂ)).re :=
    funext fun x ↦ by rw [TauCeti.deriv_airyAi_ofReal, Complex.ofReal_re]
  rw [heq]
  exact fun x ↦ (TauCeti.differentiable_deriv_airyAi (x : ℂ)).hasDerivAt.real_of_complex
    |>.differentiableAt

private theorem differentiable_deriv_airyBi : Differentiable ℝ (deriv airyBi) := by
  have heq : deriv airyBi = fun x : ℝ ↦ (deriv TauCeti.airyBi (x : ℂ)).re :=
    funext fun x ↦ by rw [TauCeti.deriv_airyBi_ofReal, Complex.ofReal_re]
  rw [heq]
  exact fun x ↦ (TauCeti.differentiable_deriv_airyBi (x : ℂ)).hasDerivAt.real_of_complex
    |>.differentiableAt

/-- **Real Airy differential equation for `Ai`**: `Ai''(x) = x * Ai(x)` for every `x : ℝ`. -/
theorem deriv_deriv_airyAi (x : ℝ) : deriv (deriv airyAi) x = x * airyAi x := by
  have h2 := deriv_ofReal_bridge TauCeti.differentiable_deriv_airyAi differentiable_deriv_airyAi
    TauCeti.deriv_airyAi_ofReal x
  apply Complex.ofReal_injective
  rw [← h2, TauCeti.deriv_deriv_airyAi, TauCeti.airyAi_ofReal, Complex.ofReal_mul]

/-- **Real Airy differential equation for `Bi`**: `Bi''(x) = x * Bi(x)` for every `x : ℝ`. -/
theorem deriv_deriv_airyBi (x : ℝ) : deriv (deriv airyBi) x = x * airyBi x := by
  have h2 := deriv_ofReal_bridge TauCeti.differentiable_deriv_airyBi differentiable_deriv_airyBi
    TauCeti.deriv_airyBi_ofReal x
  apply Complex.ofReal_injective
  rw [← h2, TauCeti.deriv_deriv_airyBi, TauCeti.airyBi_ofReal, Complex.ofReal_mul]

private theorem wronskian_airyAi_airyBi_zero :
    airyAi 0 * deriv airyBi 0 - deriv airyAi 0 * airyBi 0 = (Real.pi)⁻¹ := by
  have hGamma : Gamma (1 / 3) * Gamma (2 / 3) = 2 * Real.pi / Real.sqrt 3 := by
    have href := Gamma_mul_Gamma_one_sub (1 / 3 : ℝ)
    rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
      show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.sin_pi_div_three] at href
    have hsq3 : Real.sqrt 3 ≠ 0 := by positivity
    rw [href]; field_simp [hsq3]
  have hp1 : (3 : ℝ) ^ (-2 / 3 : ℝ) * (3 : ℝ) ^ (1 / 6 : ℝ) = (Real.sqrt 3)⁻¹ := by
    rw [← rpow_add (by norm_num : (0 : ℝ) < 3), show (-2 / 3 : ℝ) + 1 / 6 = -(1 / 2) by norm_num,
      rpow_neg (by norm_num : (0 : ℝ) ≤ 3), ← sqrt_eq_rpow]
  have hp2 : (3 : ℝ) ^ (-1 / 3 : ℝ) * (3 : ℝ) ^ (-1 / 6 : ℝ) = (Real.sqrt 3)⁻¹ := by
    rw [← rpow_add (by norm_num : (0 : ℝ) < 3),
      show (-1 / 3 : ℝ) + (-1 / 6) = -(1 / 2) by norm_num,
      rpow_neg (by norm_num : (0 : ℝ) ≤ 3), ← sqrt_eq_rpow]
  rw [airyAi_zero, deriv_airyBi_zero, deriv_airyAi_zero, airyBi_zero]
  have hG1 : Gamma (1 / 3) ≠ 0 := (Gamma_pos_of_pos (by norm_num)).ne'
  have hG2 : Gamma (2 / 3) ≠ 0 := (Gamma_pos_of_pos (by norm_num)).ne'
  have hsq3 : Real.sqrt 3 ≠ 0 := by positivity
  calc
    (3 : ℝ) ^ (-2 / 3 : ℝ) / Gamma (2 / 3) * ((3 : ℝ) ^ (1 / 6 : ℝ) / Gamma (1 / 3)) -
        -(3 : ℝ) ^ (-1 / 3 : ℝ) / Gamma (1 / 3) * ((3 : ℝ) ^ (-1 / 6 : ℝ) / Gamma (2 / 3))
      = ((3 : ℝ) ^ (-2 / 3 : ℝ) * (3 : ℝ) ^ (1 / 6 : ℝ) +
          (3 : ℝ) ^ (-1 / 3 : ℝ) * (3 : ℝ) ^ (-1 / 6 : ℝ)) /
          (Gamma (1 / 3) * Gamma (2 / 3)) := by field_simp [hG1, hG2]; ring
    _ = (2 * (Real.sqrt 3)⁻¹) / (2 * Real.pi / Real.sqrt 3) := by rw [hp1, hp2, hGamma]; ring
    _ = (Real.pi)⁻¹ := by field_simp [hsq3, Real.pi_ne_zero]

/-- **Abel–Liouville Wronskian identity on `ℝ`**:
`Ai(x) * Bi'(x) - Ai'(x) * Bi(x) = π⁻¹` for every `x : ℝ`. -/
theorem wronskian_airyAi_airyBi (x : ℝ) :
    airyAi x * deriv airyBi x - deriv airyAi x * airyBi x = (Real.pi)⁻¹ := by
  rw [wronskian_eq_at_zero differentiable_airyAi differentiable_deriv_airyAi
    differentiable_airyBi differentiable_deriv_airyBi deriv_deriv_airyAi deriv_deriv_airyBi x,
    wronskian_airyAi_airyBi_zero]

/-- `Real.airyAi` and `Real.airyBi` have no common zero on `ℝ`. -/
theorem airyAi_ne_zero_or_airyBi_ne_zero (x : ℝ) : airyAi x ≠ 0 ∨ airyBi x ≠ 0 := by
  by_contra! h
  have hW := wronskian_airyAi_airyBi x
  rw [h.1, h.2, zero_mul, mul_zero, sub_self] at hW
  exact (inv_ne_zero Real.pi_ne_zero) hW.symm

/-- If a real linear combination `c₁ * Ai(x) + c₂ * Bi(x)` vanishes identically on `ℝ`, then
`c₁ = 0` and `c₂ = 0`. -/
theorem eq_zero_of_mul_airyAi_add_mul_airyBi_eq_zero {c₁ c₂ : ℝ}
    (h : ∀ x : ℝ, c₁ * airyAi x + c₂ * airyBi x = 0) : c₁ = 0 ∧ c₂ = 0 :=
  eq_zero_of_wronskian_ne_zero differentiable_airyAi differentiable_airyBi
    (wronskian_airyAi_airyBi 0 ▸ inv_ne_zero Real.pi_ne_zero) h

/-- `Real.airyAi` and `Real.airyBi` are `ℝ`-linearly independent in `ℝ → ℝ`. -/
theorem linearIndependent_airyAi_airyBi : LinearIndependent ℝ ![airyAi, airyBi] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  obtain ⟨hc0, hc1⟩ := eq_zero_of_mul_airyAi_add_mul_airyBi_eq_zero fun x ↦ by
    simpa [Fin.sum_univ_two] using congr_fun hc x
  intro i; fin_cases i
  · exact hc0
  · exact hc1

/-- **Airy ODE solution representation**: every twice-differentiable function `y : ℝ → ℝ`
satisfying `y''(x) = x * y(x)` for all `x : ℝ` is explicitly determined by its initial values
`y 0` and `deriv y 0` in the `{Ai, Bi}` basis. -/
theorem eq_mul_airyAi_add_mul_airyBi_of_deriv_deriv_eq {y : ℝ → ℝ}
    (hy : Differentiable ℝ y) (hy' : Differentiable ℝ (deriv y))
    (hode : ∀ x : ℝ, deriv (deriv y) x = x * y x) (x : ℝ) :
    y x =
      Real.pi * (y 0 * deriv airyBi 0 - deriv y 0 * airyBi 0) * airyAi x +
        Real.pi * (airyAi 0 * deriv y 0 - deriv airyAi 0 * y 0) * airyBi x := by
  have hW_yBi := wronskian_eq_at_zero hy hy' differentiable_airyBi differentiable_deriv_airyBi
    hode deriv_deriv_airyBi x
  have hW_Aiy := wronskian_eq_at_zero differentiable_airyAi differentiable_deriv_airyAi hy hy'
    deriv_deriv_airyAi hode x
  have hW := wronskian_airyAi_airyBi x
  have hpi : Real.pi * (Real.pi)⁻¹ = 1 := mul_inv_cancel₀ Real.pi_ne_zero
  linear_combination
    Real.pi * airyAi x * hW_yBi + Real.pi * airyBi x * hW_Aiy -
      Real.pi * y x * hW - y x * hpi

/-- **Unique Airy basis coordinates**: every twice-differentiable solution `y : ℝ → ℝ` of
`y''(x) = x * y(x)` admits a unique pair of real coefficients `(c₁, c₂)` such that
`y(x) = c₁ * Ai(x) + c₂ * Bi(x)` for all `x : ℝ`. -/
theorem existsUnique_airyAi_airyBi_of_deriv_deriv_eq {y : ℝ → ℝ}
    (hy : Differentiable ℝ y) (hy' : Differentiable ℝ (deriv y))
    (hode : ∀ x : ℝ, deriv (deriv y) x = x * y x) :
    ∃! c : ℝ × ℝ, ∀ x : ℝ, y x = c.1 * airyAi x + c.2 * airyBi x := by
  refine ⟨(Real.pi * (y 0 * deriv airyBi 0 - deriv y 0 * airyBi 0),
    Real.pi * (airyAi 0 * deriv y 0 - deriv airyAi 0 * y 0)),
    fun x ↦ eq_mul_airyAi_add_mul_airyBi_of_deriv_deriv_eq hy hy' hode x, ?_⟩
  rintro ⟨c₁, c₂⟩ hc
  have hdiff (x : ℝ) :
      (c₁ - Real.pi * (y 0 * deriv airyBi 0 - deriv y 0 * airyBi 0)) * airyAi x +
        (c₂ - Real.pi * (airyAi 0 * deriv y 0 - deriv airyAi 0 * y 0)) * airyBi x = 0 := by
    linarith [eq_mul_airyAi_add_mul_airyBi_of_deriv_deriv_eq hy hy' hode x, hc x]
  obtain ⟨h1, h2⟩ := eq_zero_of_mul_airyAi_add_mul_airyBi_eq_zero hdiff
  exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)

/-- **Span characterization of the Airy solution space**: `y : ℝ → ℝ` belongs to the `ℝ`-submodule
spanned by `{Real.airyAi, Real.airyBi}` if and only if `y` and `deriv y` are differentiable on `ℝ`
and `deriv (deriv y) x = x * y x` for every `x : ℝ`. -/
theorem mem_span_airyAi_airyBi_iff (y : ℝ → ℝ) :
    y ∈ Submodule.span ℝ ({airyAi, airyBi} : Set (ℝ → ℝ)) ↔
      Differentiable ℝ y ∧ Differentiable ℝ (deriv y) ∧
        ∀ x : ℝ, deriv (deriv y) x = x * y x := by
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨c₁, c₂, rfl⟩
    have hy : Differentiable ℝ (c₁ • airyAi + c₂ • airyBi) :=
      (differentiable_airyAi.const_smul c₁).add (differentiable_airyBi.const_smul c₂)
    have hderiv_eq : deriv (c₁ • airyAi + c₂ • airyBi) =
        c₁ • deriv airyAi + c₂ • deriv airyBi :=
      funext fun x ↦ (((differentiable_airyAi x).hasDerivAt.const_smul c₁).add
        ((differentiable_airyBi x).hasDerivAt.const_smul c₂)).deriv
    refine ⟨hy, ?_, fun x ↦ ?_⟩
    · rw [hderiv_eq]
      exact (differentiable_deriv_airyAi.const_smul c₁).add
        (differentiable_deriv_airyBi.const_smul c₂)
    · rw [hderiv_eq]
      have hd2 := (((differentiable_deriv_airyAi x).hasDerivAt.const_smul c₁).add
        ((differentiable_deriv_airyBi x).hasDerivAt.const_smul c₂)).deriv
      rw [hd2, deriv_deriv_airyAi, deriv_deriv_airyBi]
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · rintro ⟨hy, hy', hode⟩
    refine ⟨Real.pi * (y 0 * deriv airyBi 0 - deriv y 0 * airyBi 0),
      Real.pi * (airyAi 0 * deriv y 0 - deriv airyAi 0 * y 0), ?_⟩
    ext x
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      eq_mul_airyAi_add_mul_airyBi_of_deriv_deriv_eq hy hy' hode x]

end Real

namespace TauCeti

/-- **Abel–Liouville Wronskian identity on `ℂ`**:
`Ai(z) * Bi'(z) - Ai'(z) * Bi(z) = π⁻¹` for every `z : ℂ`. -/
theorem wronskian_airyAi_airyBi (z : ℂ) :
    airyAi z * deriv airyBi z - deriv airyAi z * airyBi z = (Real.pi : ℂ)⁻¹ := by
  rw [wronskian_eq_at_zero differentiable_airyAi differentiable_deriv_airyAi
    differentiable_airyBi differentiable_deriv_airyBi deriv_deriv_airyAi deriv_deriv_airyBi z]
  have h0 : (0 : ℂ) = ((0 : ℝ) : ℂ) := Complex.ofReal_zero.symm
  rw [h0, airyAi_ofReal, airyBi_ofReal, deriv_airyAi_ofReal, deriv_airyBi_ofReal]
  exact_mod_cast Real.wronskian_airyAi_airyBi 0

/-- `TauCeti.airyAi` and `TauCeti.airyBi` have no common zero in `ℂ`. -/
theorem airyAi_ne_zero_or_airyBi_ne_zero (z : ℂ) : airyAi z ≠ 0 ∨ airyBi z ≠ 0 := by
  by_contra! h
  have hW := wronskian_airyAi_airyBi z
  rw [h.1, h.2, zero_mul, mul_zero, sub_self] at hW
  exact inv_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hW.symm

/-- `TauCeti.airyAi` and `TauCeti.airyBi` are `ℂ`-linearly independent in `ℂ → ℂ`. -/
theorem linearIndependent_airyAi_airyBi : LinearIndependent ℂ ![airyAi, airyBi] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  obtain ⟨hc0, hc1⟩ := eq_zero_of_wronskian_ne_zero differentiable_airyAi differentiable_airyBi
    (wronskian_airyAi_airyBi 0 ▸ inv_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    fun z ↦ by simpa [Fin.sum_univ_two] using congr_fun hc z
  intro i; fin_cases i
  · exact hc0
  · exact hc1

/-- **Cyclic three-ray identity for `Ai`**: for every nontrivial cube root of unity `ω : ℂ`
(`ω ^ 3 = 1` and `ω ≠ 1`) and every `z : ℂ`,
`Ai(z) + ω * Ai(ω * z) + ω ^ 2 * Ai(ω ^ 2 * z) = 0`. -/
theorem airyAi_add_mul_airyAi_add_sq_mul_airyAi {ω : ℂ} (hω3 : ω ^ 3 = 1) (hω1 : ω ≠ 1)
    (z : ℂ) :
    airyAi z + ω * airyAi (ω * z) + ω ^ 2 * airyAi (ω ^ 2 * z) = 0 := by
  have hfac : (ω - 1) * (1 + ω + ω ^ 2) = 0 := by linear_combination hω3
  have hsum : 1 + ω + ω ^ 2 = 0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω1)
  have hsum2 : 1 + ω ^ 2 + ω ^ 4 = 0 := by linear_combination hsum + ω * hω3
  have harg1 : (ω * z) ^ 3 / 9 = z ^ 3 / 9 := by rw [mul_pow, hω3, one_mul]
  have harg2 : (ω ^ 2 * z) ^ 3 / 9 = z ^ 3 / 9 := by
    rw [mul_pow, ← pow_mul, mul_comm 2 3, pow_mul, hω3, one_pow, one_mul]
  rw [airyAi_def z, airyAi_def (ω * z), airyAi_def (ω ^ 2 * z), harg1, harg2]
  linear_combination
    (3 : ℂ) ^ (-2 / 3 : ℂ) * Complex.regularizedHGFun 0 {(2 / 3 : ℂ)} (z ^ 3 / 9) * hsum -
      (3 : ℂ) ^ (-4 / 3 : ℂ) * z * Complex.regularizedHGFun 0 {(4 / 3 : ℂ)} (z ^ 3 / 9) * hsum2

/-- Specialization of the cyclic three-ray identity to `ω = exp(2πi / 3)` in squared form. -/
theorem airyAi_cyclic_exp_sq (z : ℂ) :
    let ω := Complex.exp (2 * Real.pi * Complex.I / 3)
    airyAi z + ω * airyAi (ω * z) + ω ^ 2 * airyAi (ω ^ 2 * z) = 0 := by
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 3)) 3 := by
    simpa using Complex.isPrimitiveRoot_exp 3 (by norm_num)
  exact airyAi_add_mul_airyAi_add_sq_mul_airyAi hprim.pow_eq_one (hprim.ne_one (by norm_num)) z

/-- Specialization of the cyclic three-ray identity to `exp(± 2πi / 3)`. -/
theorem airyAi_cyclic_exp (z : ℂ) :
    airyAi z +
      Complex.exp (2 * Real.pi * Complex.I / 3) *
        airyAi (Complex.exp (2 * Real.pi * Complex.I / 3) * z) +
      Complex.exp (-2 * Real.pi * Complex.I / 3) *
        airyAi (Complex.exp (-2 * Real.pi * Complex.I / 3) * z) = 0 := by
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 3)) 3 := by
    simpa using Complex.isPrimitiveRoot_exp 3 (by norm_num)
  have hsq : Complex.exp (-2 * Real.pi * Complex.I / 3) =
      Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 := by
    apply mul_left_cancel₀ (Complex.exp_ne_zero (2 * Real.pi * Complex.I / 3))
    rw [← Complex.exp_add,
      show 2 * (Real.pi : ℂ) * Complex.I / 3 + -2 * (Real.pi : ℂ) * Complex.I / 3 = 0 by ring,
      Complex.exp_zero, ← pow_succ', hprim.pow_eq_one]
  rw [hsq]
  exact airyAi_cyclic_exp_sq z

end TauCeti

/-! ### Bessel representations of order `±1/3` and positivity on `[0, ∞)` -/

private theorem bessel_arg_half_sq {x : ℝ} (hx : 0 ≤ x) :
    (2 / 3 * x ^ (3 / 2 : ℝ) / 2) ^ 2 = x ^ 3 / 9 := by
  have hsq : (x ^ (3 / 2 : ℝ)) ^ 2 = x ^ 3 := by
    rw [← Real.rpow_natCast (x ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hx,
      show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  rw [show 2 / 3 * x ^ (3 / 2 : ℝ) / 2 = x ^ (3 / 2 : ℝ) / 3 by ring, div_pow, hsq]; norm_num

private theorem sqrt_div_three_mul_arg_rpow_neg_third {x : ℝ} (hx : 0 < x) :
    Real.sqrt x / 3 * (2 / 3 * x ^ (3 / 2 : ℝ) / 2) ^ (-1 / 3 : ℝ) =
      (3 : ℝ) ^ (-2 / 3 : ℝ) := by
  rw [show 2 / 3 * x ^ (3 / 2 : ℝ) / 2 = (3 : ℝ)⁻¹ * x ^ (3 / 2 : ℝ) by ring,
    Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by norm_num),
    ← Real.rpow_neg (by norm_num), ← Real.rpow_mul hx.le, Real.sqrt_eq_rpow,
    show (3 / 2 : ℝ) * (-1 / 3) = -(1 / 2) by norm_num,
    show x ^ (1 / 2 : ℝ) / 3 * ((3 : ℝ) ^ (-(-1 / 3 : ℝ)) * x ^ (-(1 / 2 : ℝ))) =
      ((3 : ℝ) ^ (1 / 3 : ℝ) * (3 : ℝ) ^ (-1 : ℝ)) * (x ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ))) by
        rw [Real.rpow_neg_one]; norm_num; ring,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 3), ← Real.rpow_add hx,
    show (1 / 3 : ℝ) + -1 = -2 / 3 by norm_num, show (1 / 2 : ℝ) + -(1 / 2) = 0 by norm_num,
    Real.rpow_zero, mul_one]

private theorem sqrt_div_three_mul_arg_rpow_third {x : ℝ} (hx : 0 < x) :
    Real.sqrt x / 3 * (2 / 3 * x ^ (3 / 2 : ℝ) / 2) ^ (1 / 3 : ℝ) =
      (3 : ℝ) ^ (-4 / 3 : ℝ) * x := by
  rw [show 2 / 3 * x ^ (3 / 2 : ℝ) / 2 = (3 : ℝ)⁻¹ * x ^ (3 / 2 : ℝ) by ring,
    Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by norm_num),
    ← Real.rpow_neg (by norm_num), ← Real.rpow_mul hx.le, Real.sqrt_eq_rpow,
    show (3 / 2 : ℝ) * (1 / 3) = 1 / 2 by norm_num,
    show x ^ (1 / 2 : ℝ) / 3 * ((3 : ℝ) ^ (-(1 / 3 : ℝ)) * x ^ (1 / 2 : ℝ)) =
      ((3 : ℝ) ^ (-(1 / 3 : ℝ)) * (3 : ℝ) ^ (-1 : ℝ)) * (x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) by
        rw [Real.rpow_neg_one]; ring,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 3), ← Real.rpow_add hx,
    show -(1 / 3 : ℝ) + -1 = -4 / 3 by norm_num, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
    Real.rpow_one]

private theorem sqrt_div_three_eq {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (x / 3) = Real.sqrt 3 * (Real.sqrt x / 3) := by
  rw [Real.sqrt_div hx, div_eq_iff (by positivity : Real.sqrt 3 ≠ 0)]
  calc
    Real.sqrt x = Real.sqrt x / 3 * (Real.sqrt 3 * Real.sqrt 3) := by
      rw [Real.mul_self_sqrt (by norm_num)]; ring
    _ = Real.sqrt 3 * (Real.sqrt x / 3) * Real.sqrt 3 := by ring

private theorem sqrt_three_mul_rpow_neg_two_thirds :
    Real.sqrt 3 * (3 : ℝ) ^ (-2 / 3 : ℝ) = (3 : ℝ) ^ (-1 / 6 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]; congr 1; norm_num

private theorem sqrt_three_mul_rpow_neg_four_thirds :
    Real.sqrt 3 * (3 : ℝ) ^ (-4 / 3 : ℝ) = (3 : ℝ) ^ (-5 / 6 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]; congr 1; norm_num

namespace TauCeti

private theorem besselJ_neg_arg {x : ℝ} (hx : 0 ≤ x) :
    -((((2 / 3 * x ^ (3 / 2 : ℝ) : ℝ) : ℂ) / 2) ^ 2) = (-x : ℂ) ^ 3 / 9 := by
  have hc := congrArg Complex.ofReal (bessel_arg_half_sq hx)
  rw [show (((2 / 3 * x ^ (3 / 2 : ℝ) / 2) ^ 2 : ℝ) : ℂ) =
      (((2 / 3 * x ^ (3 / 2 : ℝ) : ℝ) : ℂ) / 2) ^ 2 by push_cast; rfl,
    show ((x ^ 3 / 9 : ℝ) : ℂ) = (x : ℂ) ^ 3 / 9 by push_cast; rfl] at hc
  linear_combination -hc

private theorem sqrt_div_three_mul_besselJ_neg_third {x : ℝ} (hx : 0 < x) :
    ((Real.sqrt x / 3 : ℝ) : ℂ) *
        Complex.besselJ (-1 / 3) ((2 / 3 * x ^ (3 / 2 : ℝ) : ℝ) : ℂ) =
      (3 : ℂ) ^ (-2 / 3 : ℂ) *
        Complex.regularizedHGFun 0 {(2 / 3 : ℂ)} ((-x : ℂ) ^ 3 / 9) := by
  rw [Complex.besselJ_def]; dsimp only
  have hrpow : ((Real.sqrt x / 3 : ℝ) : ℂ) *
      ((((2 / 3 * x ^ (3 / 2 : ℝ) : ℝ) : ℂ) / 2) ^ (-1 / 3 : ℂ)) =
      (3 : ℂ) ^ (-2 / 3 : ℂ) := by
    rw [show (((2 / 3 * x ^ (3 / 2 : ℝ) : ℝ) : ℂ) / 2) =
        ((2 / 3 * x ^ (3 / 2 : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      show (-1 / 3 : ℂ) = ((-1 / 3 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_mul,
      sqrt_div_three_mul_arg_rpow_neg_third hx,
      Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 3)]
    push_cast; rfl
  rw [show (-1 / 3 : ℂ) + 1 = 2 / 3 by norm_num, besselJ_neg_arg hx.le, ← mul_assoc, hrpow]

private theorem sqrt_div_three_mul_besselJ_third {x : ℝ} (hx : 0 < x) :
    ((Real.sqrt x / 3 : ℝ) : ℂ) *
        Complex.besselJ (1 / 3) ((2 / 3 * x ^ (3 / 2 : ℝ) : ℝ) : ℂ) =
      (3 : ℂ) ^ (-4 / 3 : ℂ) * (x : ℂ) *
        Complex.regularizedHGFun 0 {(4 / 3 : ℂ)} ((-x : ℂ) ^ 3 / 9) := by
  rw [Complex.besselJ_def]; dsimp only
  have hrpow : ((Real.sqrt x / 3 : ℝ) : ℂ) *
      ((((2 / 3 * x ^ (3 / 2 : ℝ) : ℝ) : ℂ) / 2) ^ (1 / 3 : ℂ)) =
      (3 : ℂ) ^ (-4 / 3 : ℂ) * (x : ℂ) := by
    rw [show (((2 / 3 * x ^ (3 / 2 : ℝ) : ℝ) : ℂ) / 2) =
        ((2 / 3 * x ^ (3 / 2 : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_mul,
      sqrt_div_three_mul_arg_rpow_third hx, Complex.ofReal_mul,
      Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 3)]
    push_cast; rfl
  rw [show (1 / 3 : ℂ) + 1 = 4 / 3 by norm_num, besselJ_neg_arg hx.le, ← mul_assoc, hrpow]

/-- **Bessel `J_{±1/3}` representation of `Ai(-x)` on `(0, ∞)`** (DLMF 9.6.6, complex form):
`Ai(-x) = (√x / 3) * (J_{-1/3}(2/3 x^(3/2)) + J_{1/3}(2/3 x^(3/2)))` for `x > 0`. -/
theorem airyAi_neg_ofReal_eq_besselJ {x : ℝ} (hx : 0 < x) :
    airyAi (-x : ℂ) =
      ((Real.sqrt x / 3 : ℝ) : ℂ) *
        (Complex.besselJ (-1 / 3) ((2 / 3 * x ^ (3 / 2 : ℝ) : ℝ) : ℂ) +
          Complex.besselJ (1 / 3) ((2 / 3 * x ^ (3 / 2 : ℝ) : ℝ) : ℂ)) := by
  rw [mul_add, sqrt_div_three_mul_besselJ_neg_third hx, sqrt_div_three_mul_besselJ_third hx,
    airyAi_def (-x : ℂ)]; ring

/-- **Bessel `J_{±1/3}` representation of `Bi(-x)` on `(0, ∞)`** (DLMF 9.6.8, complex form):
`Bi(-x) = √(x / 3) * (J_{-1/3}(2/3 x^(3/2)) - J_{1/3}(2/3 x^(3/2)))` for `x > 0`. -/
theorem airyBi_neg_ofReal_eq_besselJ {x : ℝ} (hx : 0 < x) :
    airyBi (-x : ℂ) =
      ((Real.sqrt (x / 3) : ℝ) : ℂ) *
        (Complex.besselJ (-1 / 3) ((2 / 3 * x ^ (3 / 2 : ℝ) : ℝ) : ℂ) -
          Complex.besselJ (1 / 3) ((2 / 3 * x ^ (3 / 2 : ℝ) : ℝ) : ℂ)) := by
  rw [sqrt_div_three_eq hx.le, Complex.ofReal_mul, mul_assoc, mul_sub,
    sqrt_div_three_mul_besselJ_neg_third hx, sqrt_div_three_mul_besselJ_third hx,
    airyBi_def (-x : ℂ)]
  have hp1 := congrArg Complex.ofReal sqrt_three_mul_rpow_neg_two_thirds
  have hp2 := congrArg Complex.ofReal sqrt_three_mul_rpow_neg_four_thirds
  rw [Complex.ofReal_mul, Complex.ofReal_cpow (by norm_num),
    Complex.ofReal_cpow (by norm_num)] at hp1 hp2
  push_cast at hp1 hp2
  linear_combination
    Complex.regularizedHGFun 0 {(2 / 3 : ℂ)} ((-x : ℂ) ^ 3 / 9) * hp1.symm -
      (x : ℂ) * Complex.regularizedHGFun 0 {(4 / 3 : ℂ)} ((-x : ℂ) ^ 3 / 9) * hp2.symm

end TauCeti

namespace Real

private theorem sqrt_div_three_mul_besselI_neg_third {x : ℝ} (hx : 0 < x) :
    Real.sqrt x / 3 * besselI (-1 / 3) (2 / 3 * x ^ (3 / 2 : ℝ)) =
      (3 : ℝ) ^ (-2 / 3 : ℝ) *
        (Complex.regularizedHGFun 0 {(2 / 3 : ℂ)} ((x : ℂ) ^ 3 / 9)).re := by
  rw [besselI_eq_rpow_mul, bessel_arg_half_sq hx.le,
    show ((-1 / 3 + 1 : ℝ) : ℂ) = (2 / 3 : ℂ) by norm_num,
    show ((x ^ 3 / 9 : ℝ) : ℂ) = (x : ℂ) ^ 3 / 9 by push_cast; rfl,
    ← mul_assoc, sqrt_div_three_mul_arg_rpow_neg_third hx]

private theorem sqrt_div_three_mul_besselI_third {x : ℝ} (hx : 0 < x) :
    Real.sqrt x / 3 * besselI (1 / 3) (2 / 3 * x ^ (3 / 2 : ℝ)) =
      (3 : ℝ) ^ (-4 / 3 : ℝ) * x *
        (Complex.regularizedHGFun 0 {(4 / 3 : ℂ)} ((x : ℂ) ^ 3 / 9)).re := by
  rw [besselI_eq_rpow_mul, bessel_arg_half_sq hx.le,
    show ((1 / 3 + 1 : ℝ) : ℂ) = (4 / 3 : ℂ) by norm_num,
    show ((x ^ 3 / 9 : ℝ) : ℂ) = (x : ℂ) ^ 3 / 9 by push_cast; rfl,
    ← mul_assoc, sqrt_div_three_mul_arg_rpow_third hx]

/-- **Modified Bessel representation of `Real.airyAi` on `(0, ∞)`** (DLMF 9.6.1):
`Ai(x) = (√x / 3) * (I_{-1/3}(2/3 x^(3/2)) - I_{1/3}(2/3 x^(3/2)))` for `x > 0`. -/
theorem airyAi_eq_besselI {x : ℝ} (hx : 0 < x) :
    airyAi x =
      Real.sqrt x / 3 *
        (besselI (-1 / 3) (2 / 3 * x ^ (3 / 2 : ℝ)) -
          besselI (1 / 3) (2 / 3 * x ^ (3 / 2 : ℝ))) := by
  rw [mul_sub, sqrt_div_three_mul_besselI_neg_third hx, sqrt_div_three_mul_besselI_third hx,
    airyAi_def, TauCeti.airyAi_def,
    show (-2 / 3 : ℂ) = ((-2 / 3 : ℝ) : ℂ) by push_cast; rfl,
    show (-4 / 3 : ℂ) = ((-4 / 3 : ℝ) : ℂ) by push_cast; rfl,
    three_cpow_ofReal, three_cpow_ofReal, Complex.sub_re, Complex.re_ofReal_mul,
    show (((3 : ℝ) ^ (-4 / 3 : ℝ) : ℝ) : ℂ) * (x : ℂ) =
      (((3 : ℝ) ^ (-4 / 3 : ℝ) * x : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul]

/-- **Modified Bessel representation of `Real.airyBi` on `(0, ∞)`** (DLMF 9.6.3):
`Bi(x) = √(x / 3) * (I_{-1/3}(2/3 x^(3/2)) + I_{1/3}(2/3 x^(3/2)))` for `x > 0`. -/
theorem airyBi_eq_besselI {x : ℝ} (hx : 0 < x) :
    airyBi x =
      Real.sqrt (x / 3) *
        (besselI (-1 / 3) (2 / 3 * x ^ (3 / 2 : ℝ)) +
          besselI (1 / 3) (2 / 3 * x ^ (3 / 2 : ℝ))) := by
  rw [sqrt_div_three_eq hx.le, mul_assoc, mul_add, sqrt_div_three_mul_besselI_neg_third hx,
    sqrt_div_three_mul_besselI_third hx, airyBi_def, TauCeti.airyBi_def,
    show (-1 / 6 : ℂ) = ((-1 / 6 : ℝ) : ℂ) by push_cast; rfl,
    show (-5 / 6 : ℂ) = ((-5 / 6 : ℝ) : ℂ) by push_cast; rfl,
    three_cpow_ofReal, three_cpow_ofReal, Complex.add_re, Complex.re_ofReal_mul,
    show (((3 : ℝ) ^ (-5 / 6 : ℝ) : ℝ) : ℂ) * (x : ℂ) =
      (((3 : ℝ) ^ (-5 / 6 : ℝ) * x : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul]
  linear_combination
    (Complex.regularizedHGFun 0 {(2 / 3 : ℂ)} ((x : ℂ) ^ 3 / 9)).re *
      sqrt_three_mul_rpow_neg_two_thirds.symm +
      x * (Complex.regularizedHGFun 0 {(4 / 3 : ℂ)} ((x : ℂ) ^ 3 / 9)).re *
        sqrt_three_mul_rpow_neg_four_thirds.symm

/-- **Bessel `J_{±1/3}` representation of `Real.airyAi (-x)`** for `x > 0` (DLMF 9.6.6). -/
theorem airyAi_neg_eq_besselJ_re {x : ℝ} (hx : 0 < x) :
    airyAi (-x) =
      Real.sqrt x / 3 *
        ((Complex.besselJ (-1 / 3) ((2 / 3 * x ^ (3 / 2 : ℝ) : ℝ) : ℂ)).re +
          (Complex.besselJ (1 / 3) ((2 / 3 * x ^ (3 / 2 : ℝ) : ℝ) : ℂ)).re) := by
  have hc := congrArg Complex.re (TauCeti.airyAi_neg_ofReal_eq_besselJ hx)
  rwa [← Complex.ofReal_neg, TauCeti.airyAi_ofReal, Complex.ofReal_re,
    Complex.re_ofReal_mul, Complex.add_re] at hc

/-- **Bessel `J_{±1/3}` representation of `Real.airyBi (-x)`** for `x > 0` (DLMF 9.6.8). -/
theorem airyBi_neg_eq_besselJ_re {x : ℝ} (hx : 0 < x) :
    airyBi (-x) =
      Real.sqrt (x / 3) *
        ((Complex.besselJ (-1 / 3) ((2 / 3 * x ^ (3 / 2 : ℝ) : ℝ) : ℂ)).re -
          (Complex.besselJ (1 / 3) ((2 / 3 * x ^ (3 / 2 : ℝ) : ℝ) : ℂ)).re) := by
  have hc := congrArg Complex.re (TauCeti.airyBi_neg_ofReal_eq_besselJ hx)
  rwa [← Complex.ofReal_neg, TauCeti.airyBi_ofReal, Complex.ofReal_re,
    Complex.re_ofReal_mul, Complex.sub_re] at hc

/-- `Real.airyBi x` is strictly positive for every `x ≥ 0`. -/
theorem airyBi_pos {x : ℝ} (hx : 0 ≤ x) : 0 < airyBi x := by
  rw [airyBi_def, TauCeti.airyBi_def]
  have h1 : (3 : ℂ) ^ (-1 / 6 : ℂ) = (((3 : ℝ) ^ (-1 / 6 : ℝ) : ℝ) : ℂ) := by
    simpa using three_cpow_ofReal (-1 / 6)
  have h2 : (3 : ℂ) ^ (-5 / 6 : ℂ) * (x : ℂ) = (((3 : ℝ) ^ (-5 / 6 : ℝ) * x : ℝ) : ℂ) := by
    push_cast [Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 3)]; rfl
  rw [h1, h2, show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; rfl,
    show (4 / 3 : ℂ) = ((4 / 3 : ℝ) : ℂ) by push_cast; rfl,
    show (x : ℂ) ^ 3 / 9 = ((x ^ 3 / 9 : ℝ) : ℂ) by push_cast; rfl,
    Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have hF1 := Complex.regularizedHGFun_zero_singleton_ofReal_re_pos
    (by norm_num : (0 : ℝ) < 2 / 3) (by positivity : 0 ≤ x ^ 3 / 9)
  have hF2 := Complex.regularizedHGFun_zero_singleton_ofReal_re_pos
    (by norm_num : (0 : ℝ) < 4 / 3) (by positivity : 0 ≤ x ^ 3 / 9)
  exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)

/-- `deriv Real.airyBi x` is strictly positive for every `x ≥ 0`. -/
theorem deriv_airyBi_pos {x : ℝ} (hx : 0 ≤ x) : 0 < deriv airyBi x := by
  have hc := congrArg Complex.re (TauCeti.deriv_airyBi_ofReal x).symm
  rw [Complex.ofReal_re, TauCeti.deriv_airyBi] at hc
  rw [hc]
  have h1 : (3 : ℂ) ^ (-7 / 6 : ℂ) * (x : ℂ) ^ 2 =
      (((3 : ℝ) ^ (-7 / 6 : ℝ) * x ^ 2 : ℝ) : ℂ) := by
    push_cast [Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 3)]; rfl
  have h2 : (3 : ℂ) ^ (1 / 6 : ℂ) = (((3 : ℝ) ^ (1 / 6 : ℝ) : ℝ) : ℂ) := by
    simpa using three_cpow_ofReal (1 / 6)
  rw [h1, h2, show (5 / 3 : ℂ) = ((5 / 3 : ℝ) : ℂ) by push_cast; rfl,
    show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by push_cast; rfl,
    show (x : ℂ) ^ 3 / 9 = ((x ^ 3 / 9 : ℝ) : ℂ) by push_cast; rfl,
    Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have hF1 := Complex.regularizedHGFun_zero_singleton_ofReal_re_pos
    (by norm_num : (0 : ℝ) < 5 / 3) (by positivity : 0 ≤ x ^ 3 / 9)
  have hF2 := Complex.regularizedHGFun_zero_singleton_ofReal_re_pos
    (by norm_num : (0 : ℝ) < 1 / 3) (by positivity : 0 ≤ x ^ 3 / 9)
  have hx0 : 0 ≤ (3 : ℝ) ^ (-7 / 6 : ℝ) * x ^ 2 := by positivity
  exact add_pos_of_nonneg_of_pos (mul_nonneg hx0 hF1.le) (by positivity)

/-- `Real.airyBi` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_airyBi_Ici : StrictMonoOn airyBi (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) continuous_airyBi.continuousOn fun x hx ↦ ?_
  rw [interior_Ici] at hx
  exact deriv_airyBi_pos hx.le

/-- `Real.airyBi` is convex on `[0, ∞)`. -/
theorem convexOn_airyBi_Ici : ConvexOn ℝ (Set.Ici 0) airyBi := by
  refine convexOn_of_deriv2_nonneg (convex_Ici 0) continuous_airyBi.continuousOn
    differentiable_airyBi.differentiableOn differentiable_deriv_airyBi.differentiableOn
    fun x hx ↦ ?_
  rw [interior_Ici] at hx
  change 0 ≤ deriv (deriv airyBi) x
  rw [deriv_deriv_airyBi]
  exact mul_nonneg hx.le (airyBi_pos hx.le).le

end Real
