/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Dissipativity and Generalized Tail-Growth Conditions in Optimization

Coordinate-free $R$-dissipativity, global dissipativity ($R = 0$), generalized $R$-dissipativity
with sub-quadratic exponent $p \in [0, 2)$, and $\tau$-growth gradient bounds on real inner
product spaces, together with origin-centered transfer lemmas and strong-convexity bridges.

## Main declarations

* `Optimization.IsRDissipative`, `Optimization.isRDissipative_def`,
  `Optimization.isRDissipative_iff`: $R$-dissipativity of a vector field $g : E \to E$ around a
  reference point $x^* \in E$ with parameters $\theta_1 > 0$, $\theta_2 \ge 0$, and $R \ge 0$.
* `Optimization.IsDissipative`, `Optimization.isDissipative_def`, `Optimization.isDissipative_iff`,
  `Optimization.IsDissipative.of_strongConvexOn`: global dissipativity ($R = 0$) and its derivation
  from $\mu$-strong convexity at a stationary point.
* `Optimization.IsRDissipative.of_origin`, `Optimization.IsRDissipative.le_lipschitz_const`:
  transfer from origin-centered dissipativity under $L$-smoothness and upper bound $\theta_1 \le L$
  on nontrivial spaces.
* `Optimization.IsGeneralizedRDissipative`, `Optimization.HasTauGrowthGrad`,
  `Optimization.HasTauGrowthGradOutside`: generalized $R$-dissipativity with exponent $p \in [0, 2)$
  and polynomial gradient growth of order $\tau \ge 0$.
* `Optimization.exists_isDissipative_and_not_isDissipative`,
  `Optimization.exists_strictly_rDissipative_not_zero_dissipative`,
  `Optimization.exists_generalizedRDissipative_and_tauGrowthGrad`: illustrative examples on
  $\mathbb{R}$.

## References

* Xiaoyu Wang, Mikael Johansson, *On Uniform Boundedness Properties of SGD and its Momentum
  Variants*, arXiv:2201.10245 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped RealInnerProductSpace

namespace Optimization

section QuadraticDissipativity

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A vector field `g : E → E` on a real inner product space is *`R`-dissipative* around `xStar`
with parameters `θ₁ > 0`, `θ₂ ≥ 0`, and `R ≥ 0` if `⟪x - xStar, g x⟫ ≥ θ₁ * ‖x - xStar‖ ^ 2 - θ₂`
whenever `R ≤ ‖x - xStar‖`. -/
@[expose] def IsRDissipative (g : E → E) (xStar : E) (θ₁ θ₂ R : ℝ) : Prop :=
  0 < θ₁ ∧ 0 ≤ θ₂ ∧ 0 ≤ R ∧
    ∀ x : E, R ≤ ‖x - xStar‖ → θ₁ * ‖x - xStar‖ ^ 2 - θ₂ ≤ ⟪x - xStar, g x⟫

/-- Defining condition for `Optimization.IsRDissipative`. -/
theorem isRDissipative_def (g : E → E) (xStar : E) (θ₁ θ₂ R : ℝ) :
    IsRDissipative g xStar θ₁ θ₂ R =
      (0 < θ₁ ∧ 0 ≤ θ₂ ∧ 0 ≤ R ∧
        ∀ x : E, R ≤ ‖x - xStar‖ → θ₁ * ‖x - xStar‖ ^ 2 - θ₂ ≤ ⟪x - xStar, g x⟫) := rfl

/-- Characterization of `Optimization.IsRDissipative`. -/
theorem isRDissipative_iff {g : E → E} {xStar : E} {θ₁ θ₂ R : ℝ} :
    IsRDissipative g xStar θ₁ θ₂ R ↔
      0 < θ₁ ∧ 0 ≤ θ₂ ∧ 0 ≤ R ∧
        ∀ x : E, R ≤ ‖x - xStar‖ → θ₁ * ‖x - xStar‖ ^ 2 - θ₂ ≤ ⟪x - xStar, g x⟫ := Iff.rfl

/-- Positivity of the quadratic coercivity constant `θ₁`. -/
theorem IsRDissipative.pos_θ₁ {g : E → E} {xStar : E} {θ₁ θ₂ R : ℝ}
    (h : IsRDissipative g xStar θ₁ θ₂ R) : 0 < θ₁ := h.1

/-- Nonnegativity of the additive offset `θ₂`. -/
theorem IsRDissipative.nonneg_θ₂ {g : E → E} {xStar : E} {θ₁ θ₂ R : ℝ}
    (h : IsRDissipative g xStar θ₁ θ₂ R) : 0 ≤ θ₂ := h.2.1

/-- Nonnegativity of the threshold radius `R`. -/
theorem IsRDissipative.nonneg_R {g : E → E} {xStar : E} {θ₁ θ₂ R : ℝ}
    (h : IsRDissipative g xStar θ₁ θ₂ R) : 0 ≤ R := h.2.2.1

/-- The `R`-dissipativity inner-product lower bound outside the ball of radius `R`. -/
theorem IsRDissipative.inner_ge {g : E → E} {xStar : E} {θ₁ θ₂ R : ℝ}
    (h : IsRDissipative g xStar θ₁ θ₂ R) {x : E} (hx : R ≤ ‖x - xStar‖) :
    θ₁ * ‖x - xStar‖ ^ 2 - θ₂ ≤ ⟪x - xStar, g x⟫ := h.2.2.2 x hx

/-- Monotonicity of `Optimization.IsRDissipative` under decreasing `θ₁`, increasing `θ₂`, and
increasing `R`. -/
theorem IsRDissipative.mono {g : E → E} {xStar : E} {θ₁ θ₂ R θ₁' θ₂' R' : ℝ}
    (h : IsRDissipative g xStar θ₁ θ₂ R) (h1 : 0 < θ₁') (h1' : θ₁' ≤ θ₁)
    (h2 : θ₂ ≤ θ₂') (hR : R ≤ R') :
    IsRDissipative g xStar θ₁' θ₂' R' := by
  refine ⟨h1, h.nonneg_θ₂.trans h2, h.nonneg_R.trans hR, fun x hx ↦ ?_⟩
  have hsq : θ₁' * ‖x - xStar‖ ^ 2 ≤ θ₁ * ‖x - xStar‖ ^ 2 :=
    mul_le_mul_of_nonneg_right h1' (sq_nonneg _)
  linarith [h.inner_ge (hR.trans hx)]

/-- Global dissipativity (`R = 0`) around `xStar`: `⟪x - xStar, g x⟫ ≥ θ₁ * ‖x - xStar‖ ^ 2 - θ₂`
for all `x : E`. -/
@[expose] def IsDissipative (g : E → E) (xStar : E) (θ₁ θ₂ : ℝ) : Prop :=
  IsRDissipative g xStar θ₁ θ₂ 0

/-- Defining condition for `Optimization.IsDissipative`. -/
theorem isDissipative_def (g : E → E) (xStar : E) (θ₁ θ₂ : ℝ) :
    IsDissipative g xStar θ₁ θ₂ = IsRDissipative g xStar θ₁ θ₂ 0 := rfl

/-- Characterization of `Optimization.IsDissipative`. -/
theorem isDissipative_iff {g : E → E} {xStar : E} {θ₁ θ₂ : ℝ} :
    IsDissipative g xStar θ₁ θ₂ ↔
      0 < θ₁ ∧ 0 ≤ θ₂ ∧ ∀ x : E, θ₁ * ‖x - xStar‖ ^ 2 - θ₂ ≤ ⟪x - xStar, g x⟫ := by
  simp only [IsDissipative, isRDissipative_iff, le_refl, true_and]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun x ↦ h3 x (norm_nonneg _)⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun x _ ↦ h3 x⟩⟩

/-- Global dissipativity implies `R`-dissipativity for every radius `R ≥ 0`. -/
theorem IsDissipative.toIsRDissipative {g : E → E} {xStar : E} {θ₁ θ₂ R : ℝ}
    (h : IsDissipative g xStar θ₁ θ₂) (hR : 0 ≤ R) :
    IsRDissipative g xStar θ₁ θ₂ R :=
  h.mono h.pos_θ₁ le_rfl le_rfl hR

/-- Origin-centered `R`-dissipativity `⟪x, g x⟫ ≥ θ₁' * ‖x‖ ^ 2 - θ₂'` for an `L`-smooth
function with `g xStar = 0` transfers to `R`-dissipativity around `xStar` with
`θ₁ = θ₁' / 2` and `θ₂ = (θ₁' + 2 * L + L ^ 2 / (2 * θ₁')) * ‖xStar‖ ^ 2 + θ₂'`. -/
theorem IsRDissipative.of_origin {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : F → ℝ} {g : F → F} {xStar : F} {L θ₁' θ₂' R : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hstat : g xStar = 0)
    (hθ₁ : 0 < θ₁') (hθ₂ : 0 ≤ θ₂') (hR : 0 ≤ R)
    (horig : ∀ x : F, R ≤ ‖x - xStar‖ → θ₁' * ‖x‖ ^ 2 - θ₂' ≤ ⟪x, g x⟫) :
    IsRDissipative g xStar (θ₁' / 2)
      ((θ₁' + 2 * L + L ^ 2 / (2 * θ₁')) * ‖xStar‖ ^ 2 + θ₂') R := by
  have hL : 0 ≤ L := hsmooth.nonneg
  have hθ₂_new : 0 ≤ (θ₁' + 2 * L + L ^ 2 / (2 * θ₁')) * ‖xStar‖ ^ 2 + θ₂' := by
    positivity
  refine ⟨half_pos hθ₁, hθ₂_new, hR, fun x hx ↦ ?_⟩
  have h0 := horig x hx
  have hnorm_tri : ‖x - xStar‖ - ‖xStar‖ ≤ ‖x‖ := by
    have := norm_sub_le x xStar
    linarith
  have hnorm_sq : ‖x - xStar‖ ^ 2 + ‖xStar‖ ^ 2 - 2 * ‖xStar‖ * ‖x - xStar‖ ≤ ‖x‖ ^ 2 := by
    by_cases hle : 0 ≤ ‖x - xStar‖ - ‖xStar‖
    · have := pow_le_pow_left₀ hle hnorm_tri 2
      linarith
    · push Not at hle
      have h1 : ‖x - xStar‖ < ‖xStar‖ := sub_lt_zero.mp hle
      have htri2 : ‖xStar‖ - ‖x - xStar‖ ≤ ‖x‖ := by
        have := norm_add_le x (xStar - x)
        rw [add_sub_cancel, norm_sub_rev] at this
        linarith
      have h2 : (‖xStar‖ - ‖x - xStar‖) ^ 2 ≤ ‖x‖ ^ 2 :=
        pow_le_pow_left₀ (sub_nonneg.mpr h1.le) htri2 2
      linarith
  have hinner_xStar : ⟪g x, xStar⟫ ≤ L * ‖x - xStar‖ * ‖xStar‖ := by
    calc ⟪g x, xStar⟫
        = ⟪g x - g xStar, xStar⟫ := by rw [hstat, sub_zero]
      _ ≤ ‖g x - g xStar‖ * ‖xStar‖ := real_inner_le_norm _ _
      _ ≤ (L * ‖x - xStar‖) * ‖xStar‖ :=
          mul_le_mul_of_nonneg_right (hsmooth.lipschitz x xStar) (norm_nonneg _)
  have hinner_split : ⟪x - xStar, g x⟫ = ⟪x, g x⟫ - ⟪g x, xStar⟫ := by
    rw [inner_sub_left, real_inner_comm xStar (g x)]
  have hcomb :
      θ₁' * ‖x - xStar‖ ^ 2 - (2 * θ₁' + L) * ‖xStar‖ * ‖x - xStar‖ +
        θ₁' * ‖xStar‖ ^ 2 - θ₂' ≤ ⟪x - xStar, g x⟫ := by
    have hm : θ₁' * (‖x - xStar‖ ^ 2 + ‖xStar‖ ^ 2 - 2 * ‖xStar‖ * ‖x - xStar‖) ≤
        θ₁' * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left hnorm_sq hθ₁.le
    linarith
  have hsq_nonneg : 0 ≤ (θ₁' * ‖x - xStar‖ - (2 * θ₁' + L) * ‖xStar‖) ^ 2 := sq_nonneg _
  have hident :
      2 * θ₁' * ((θ₁' / 2) * ‖x - xStar‖ ^ 2 -
        ((θ₁' + 2 * L + L ^ 2 / (2 * θ₁')) * ‖xStar‖ ^ 2 + θ₂')) =
      2 * θ₁' * (θ₁' * ‖x - xStar‖ ^ 2 - (2 * θ₁' + L) * ‖xStar‖ * ‖x - xStar‖ +
        θ₁' * ‖xStar‖ ^ 2 - θ₂') -
        (θ₁' * ‖x - xStar‖ - (2 * θ₁' + L) * ‖xStar‖) ^ 2 := by
    field_simp [hθ₁.ne']
    ring
  have hscaled : 2 * θ₁' * ((θ₁' / 2) * ‖x - xStar‖ ^ 2 -
      ((θ₁' + 2 * L + L ^ 2 / (2 * θ₁')) * ‖xStar‖ ^ 2 + θ₂')) ≤
      2 * θ₁' * ⟪x - xStar, g x⟫ := by
    have := mul_le_mul_of_nonneg_left hcomb (by linarith : 0 ≤ 2 * θ₁')
    linarith
  exact le_of_mul_le_mul_left hscaled (by linarith)

end QuadraticDissipativity

section NormedQuadratic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every `μ`-strongly convex differentiable function (`μ > 0`) with gradient `g` is globally
dissipative around any stationary point `g xStar = 0` with parameters `(μ, 0)`. -/
theorem IsDissipative.of_strongConvexOn {f : E → ℝ} {g : E → E} {xStar : E} {μ : ℝ}
    (hμ : 0 < μ) (hsc : StrongConvexOn Set.univ μ f)
    (hderiv : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) (hstat : g xStar = 0) :
    IsDissipative g xStar μ 0 := by
  rw [isDissipative_iff]
  refine ⟨hμ, le_rfl, fun x ↦ ?_⟩
  have h1 := hsc.add_inner_add_half_le_of_hasFDerivAt (hderiv xStar) x
  have h2 := hsc.add_inner_add_half_le_of_hasFDerivAt (hderiv x) xStar
  rw [hstat, inner_zero_left, add_zero] at h1
  have hcomm : ⟪g x, xStar - x⟫ = -⟪x - xStar, g x⟫ := by
    rw [real_inner_comm, ← inner_neg_left, neg_sub]
  rw [hcomm, norm_sub_rev] at h2
  linarith

/-- On any nontrivial real inner product space, the quadratic dissipativity parameter `θ₁` of an
`L`-smooth function cannot exceed its gradient Lipschitz constant `L`. -/
theorem IsRDissipative.le_lipschitz_const {f : E → ℝ} {g : E → E} {xStar : E} {L θ₁ θ₂ R : ℝ}
    (hne : ∃ v : E, v ≠ 0) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hdiss : IsRDissipative g xStar θ₁ θ₂ R) : θ₁ ≤ L := by
  by_contra hlt
  push Not at hlt
  obtain ⟨v, hv⟩ := hne
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hdiff : 0 < θ₁ - L := sub_pos.mpr hlt
  set M : ℝ := max R (‖g xStar‖ / (θ₁ - L) + Real.sqrt ((θ₂ + 1) / (θ₁ - L)) + 1)
  have hM_ge_R : R ≤ M := le_max_left _ _
  have hM_pos : 0 < M := by
    have : 0 < ‖g xStar‖ / (θ₁ - L) + Real.sqrt ((θ₂ + 1) / (θ₁ - L)) + 1 := by
      have : 0 ≤ ‖g xStar‖ / (θ₁ - L) := div_nonneg (norm_nonneg _) hdiff.le
      have : 0 ≤ Real.sqrt ((θ₂ + 1) / (θ₁ - L)) := Real.sqrt_nonneg _
      linarith
    exact this.trans_le (le_max_right _ _)
  let t : ℝ := M / ‖v‖
  have ht_pos : 0 < t := div_pos hM_pos hv_pos
  let x : E := xStar + t • v
  have hx_norm : ‖x - xStar‖ = M := by
    simp only [x, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le, t]
    exact div_mul_cancel₀ M hv_pos.ne'
  have hx_ge_R : R ≤ ‖x - xStar‖ := hx_norm ▸ hM_ge_R
  have h1 := hdiss.inner_ge hx_ge_R
  have h2 : ⟪x - xStar, g x⟫ ≤ L * ‖x - xStar‖ ^ 2 + ‖g xStar‖ * ‖x - xStar‖ := by
    calc ⟪x - xStar, g x⟫
        = ⟪x - xStar, g x - g xStar⟫ + ⟪x - xStar, g xStar⟫ := by
            rw [← inner_add_right, sub_add_cancel]
      _ ≤ ‖x - xStar‖ * ‖g x - g xStar‖ + ‖x - xStar‖ * ‖g xStar‖ :=
            add_le_add (real_inner_le_norm _ _) (real_inner_le_norm _ _)
      _ ≤ ‖x - xStar‖ * (L * ‖x - xStar‖) + ‖x - xStar‖ * ‖g xStar‖ :=
            add_le_add_left (mul_le_mul_of_nonneg_left (hsmooth.lipschitz x xStar)
              (norm_nonneg _)) _
      _ = L * ‖x - xStar‖ ^ 2 + ‖g xStar‖ * ‖x - xStar‖ := by ring
  rw [hx_norm] at h1 h2
  have h3 : (θ₁ - L) * M ^ 2 - ‖g xStar‖ * M ≤ θ₂ := by linarith
  have hM_bound : ‖g xStar‖ / (θ₁ - L) + Real.sqrt ((θ₂ + 1) / (θ₁ - L)) + 1 ≤ M :=
    le_max_right _ _
  have hM_gt_ratio : ‖g xStar‖ / (θ₁ - L) + Real.sqrt ((θ₂ + 1) / (θ₁ - L)) ≤ M := by linarith
  have hsub : Real.sqrt ((θ₂ + 1) / (θ₁ - L)) ≤ M - ‖g xStar‖ / (θ₁ - L) := by linarith
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsub 2
  rw [Real.sq_sqrt (div_nonneg (by linarith [hdiss.nonneg_θ₂]) hdiff.le)] at hsq
  have hmul : θ₂ + 1 ≤ (θ₁ - L) * (M - ‖g xStar‖ / (θ₁ - L)) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hsq hdiff.le
    rwa [mul_div_cancel₀ _ hdiff.ne'] at this
  have hquad : (θ₁ - L) * (M - ‖g xStar‖ / (θ₁ - L)) ^ 2 ≤
      (θ₁ - L) * M ^ 2 - ‖g xStar‖ * M := by
    have hid : (θ₁ - L) * (M - ‖g xStar‖ / (θ₁ - L)) ^ 2 =
        (θ₁ - L) * M ^ 2 - 2 * ‖g xStar‖ * M + ‖g xStar‖ ^ 2 / (θ₁ - L) := by
      field_simp [hdiff.ne']; ring
    have h4 : ‖g xStar‖ / (θ₁ - L) ≤ M := by
      have := Real.sqrt_nonneg ((θ₂ + 1) / (θ₁ - L)); linarith
    have h5 : ‖g xStar‖ ^ 2 / (θ₁ - L) ≤ ‖g xStar‖ * M := by
      calc ‖g xStar‖ ^ 2 / (θ₁ - L)
          = ‖g xStar‖ * (‖g xStar‖ / (θ₁ - L)) := by ring
        _ ≤ ‖g xStar‖ * M := mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
    linarith
  linarith

end NormedQuadratic

section GeneralizedDissipativity

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Generalized `R`-dissipativity with sub-quadratic tail exponent `p ∈ [0, 2)`:
`⟪g x, x - xStar⟫ ≥ θ₁ * ‖x - xStar‖ ^ p - θ₂` whenever `R ≤ ‖x - xStar‖`. -/
@[expose] def IsGeneralizedRDissipative (g : E → E) (xStar : E) (p θ₁ θ₂ R : ℝ) : Prop :=
  0 ≤ p ∧ p < 2 ∧ 0 < θ₁ ∧ 0 ≤ θ₂ ∧ 0 ≤ R ∧
    ∀ x : E, R ≤ ‖x - xStar‖ → θ₁ * ‖x - xStar‖ ^ p - θ₂ ≤ ⟪g x, x - xStar⟫

/-- Defining condition for `Optimization.IsGeneralizedRDissipative`. -/
theorem isGeneralizedRDissipative_def (g : E → E) (xStar : E) (p θ₁ θ₂ R : ℝ) :
    IsGeneralizedRDissipative g xStar p θ₁ θ₂ R =
      (0 ≤ p ∧ p < 2 ∧ 0 < θ₁ ∧ 0 ≤ θ₂ ∧ 0 ≤ R ∧
        ∀ x : E, R ≤ ‖x - xStar‖ → θ₁ * ‖x - xStar‖ ^ p - θ₂ ≤ ⟪g x, x - xStar⟫) := rfl

/-- Characterization of `Optimization.IsGeneralizedRDissipative`. -/
theorem isGeneralizedRDissipative_iff {g : E → E} {xStar : E} {p θ₁ θ₂ R : ℝ} :
    IsGeneralizedRDissipative g xStar p θ₁ θ₂ R ↔
      0 ≤ p ∧ p < 2 ∧ 0 < θ₁ ∧ 0 ≤ θ₂ ∧ 0 ≤ R ∧
        ∀ x : E, R ≤ ‖x - xStar‖ → θ₁ * ‖x - xStar‖ ^ p - θ₂ ≤ ⟪g x, x - xStar⟫ := Iff.rfl

/-- Nonnegativity of the growth exponent `p`. -/
theorem IsGeneralizedRDissipative.nonneg_p {g : E → E} {xStar : E} {p θ₁ θ₂ R : ℝ}
    (h : IsGeneralizedRDissipative g xStar p θ₁ θ₂ R) : 0 ≤ p := h.1

/-- Strict sub-quadratic upper bound `p < 2`. -/
theorem IsGeneralizedRDissipative.lt_two_p {g : E → E} {xStar : E} {p θ₁ θ₂ R : ℝ}
    (h : IsGeneralizedRDissipative g xStar p θ₁ θ₂ R) : p < 2 := h.2.1

/-- Positivity of the coercivity constant `θ₁`. -/
theorem IsGeneralizedRDissipative.pos_θ₁ {g : E → E} {xStar : E} {p θ₁ θ₂ R : ℝ}
    (h : IsGeneralizedRDissipative g xStar p θ₁ θ₂ R) : 0 < θ₁ := h.2.2.1

/-- Nonnegativity of the additive offset `θ₂`. -/
theorem IsGeneralizedRDissipative.nonneg_θ₂ {g : E → E} {xStar : E} {p θ₁ θ₂ R : ℝ}
    (h : IsGeneralizedRDissipative g xStar p θ₁ θ₂ R) : 0 ≤ θ₂ := h.2.2.2.1

/-- Nonnegativity of the threshold radius `R`. -/
theorem IsGeneralizedRDissipative.nonneg_R {g : E → E} {xStar : E} {p θ₁ θ₂ R : ℝ}
    (h : IsGeneralizedRDissipative g xStar p θ₁ θ₂ R) : 0 ≤ R := h.2.2.2.2.1

/-- The generalized `R`-dissipativity inner-product lower bound outside radius `R`. -/
theorem IsGeneralizedRDissipative.inner_ge {g : E → E} {xStar : E} {p θ₁ θ₂ R : ℝ}
    (h : IsGeneralizedRDissipative g xStar p θ₁ θ₂ R) {x : E} (hx : R ≤ ‖x - xStar‖) :
    θ₁ * ‖x - xStar‖ ^ p - θ₂ ≤ ⟪g x, x - xStar⟫ := h.2.2.2.2.2 x hx

/-- Every quadratic `R`-dissipative field with `1 ≤ R` is generalized `R`-dissipative for any
exponent `p ∈ [0, 2)` with the same `(θ₁, θ₂, R)`. -/
theorem IsRDissipative.toIsGeneralizedRDissipative {g : E → E} {xStar : E} {θ₁ θ₂ R p : ℝ}
    (h : IsRDissipative g xStar θ₁ θ₂ R) (hR1 : 1 ≤ R) (hp0 : 0 ≤ p) (hp2 : p < 2) :
    IsGeneralizedRDissipative g xStar p θ₁ θ₂ R := by
  refine ⟨hp0, hp2, h.pos_θ₁, h.nonneg_θ₂, h.nonneg_R, fun x hx ↦ ?_⟩
  have h1 : 1 ≤ ‖x - xStar‖ := hR1.trans hx
  have hrpow : ‖x - xStar‖ ^ p ≤ ‖x - xStar‖ ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1 hp2.le
  rw [Real.rpow_two] at hrpow
  have hmul := mul_le_mul_of_nonneg_left hrpow h.pos_θ₁.le
  rw [real_inner_comm]
  linarith [h.inner_ge hx]

end GeneralizedDissipativity

section GrowthBounds

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Global `τ`-growth gradient condition: `‖g x‖ ^ 2 ≤ θ₃ * (1 + ‖x - xStar‖ ^ (2 * τ))` for
every `x : E`, with `τ ≥ 0` and `θ₃ ≥ 0`. -/
@[expose] def HasTauGrowthGrad (g : E → E) (xStar : E) (τ θ₃ : ℝ) : Prop :=
  0 ≤ τ ∧ 0 ≤ θ₃ ∧ ∀ x : E, ‖g x‖ ^ 2 ≤ θ₃ * (1 + ‖x - xStar‖ ^ (2 * τ))

/-- Defining condition for `Optimization.HasTauGrowthGrad`. -/
theorem hasTauGrowthGrad_def (g : E → E) (xStar : E) (τ θ₃ : ℝ) :
    HasTauGrowthGrad g xStar τ θ₃ =
      (0 ≤ τ ∧ 0 ≤ θ₃ ∧ ∀ x : E, ‖g x‖ ^ 2 ≤ θ₃ * (1 + ‖x - xStar‖ ^ (2 * τ))) := rfl

/-- Characterization of `Optimization.HasTauGrowthGrad`. -/
theorem hasTauGrowthGrad_iff {g : E → E} {xStar : E} {τ θ₃ : ℝ} :
    HasTauGrowthGrad g xStar τ θ₃ ↔
      0 ≤ τ ∧ 0 ≤ θ₃ ∧ ∀ x : E, ‖g x‖ ^ 2 ≤ θ₃ * (1 + ‖x - xStar‖ ^ (2 * τ)) := Iff.rfl

/-- Exterior `τ`-growth gradient condition outside radius `R ≥ 0`:
`‖g x‖ ^ 2 ≤ θ₃ * (1 + ‖x - xStar‖ ^ (2 * τ))` whenever `R ≤ ‖x - xStar‖`. -/
@[expose] def HasTauGrowthGradOutside (g : E → E) (xStar : E) (τ θ₃ R : ℝ) : Prop :=
  0 ≤ τ ∧ 0 ≤ θ₃ ∧ 0 ≤ R ∧
    ∀ x : E, R ≤ ‖x - xStar‖ → ‖g x‖ ^ 2 ≤ θ₃ * (1 + ‖x - xStar‖ ^ (2 * τ))

/-- Defining condition for `Optimization.HasTauGrowthGradOutside`. -/
theorem hasTauGrowthGradOutside_def (g : E → E) (xStar : E) (τ θ₃ R : ℝ) :
    HasTauGrowthGradOutside g xStar τ θ₃ R =
      (0 ≤ τ ∧ 0 ≤ θ₃ ∧ 0 ≤ R ∧
        ∀ x : E, R ≤ ‖x - xStar‖ → ‖g x‖ ^ 2 ≤ θ₃ * (1 + ‖x - xStar‖ ^ (2 * τ))) := rfl

/-- Characterization of `Optimization.HasTauGrowthGradOutside`. -/
theorem hasTauGrowthGradOutside_iff {g : E → E} {xStar : E} {τ θ₃ R : ℝ} :
    HasTauGrowthGradOutside g xStar τ θ₃ R ↔
      0 ≤ τ ∧ 0 ≤ θ₃ ∧ 0 ≤ R ∧
        ∀ x : E, R ≤ ‖x - xStar‖ → ‖g x‖ ^ 2 ≤ θ₃ * (1 + ‖x - xStar‖ ^ (2 * τ)) := Iff.rfl

/-- Global `τ`-growth gradient implies exterior `τ`-growth gradient for any `R ≥ 0`. -/
theorem HasTauGrowthGrad.toOutside {g : E → E} {xStar : E} {τ θ₃ R : ℝ}
    (h : HasTauGrowthGrad g xStar τ θ₃) (hR : 0 ≤ R) :
    HasTauGrowthGradOutside g xStar τ θ₃ R :=
  ⟨h.1, h.2.1, hR, fun x _ ↦ h.2.2 x⟩

/-- Every `L`-smooth function with `g xStar = 0` has global `1`-growth gradient with
constant `L ^ 2`. -/
theorem HasTauGrowthGrad.of_hasLipschitzGrad {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {f : F → ℝ} {g : F → F} {xStar : F} {L : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hstat : g xStar = 0) :
    HasTauGrowthGrad g xStar 1 (L ^ 2) := by
  refine ⟨zero_le_one, sq_nonneg L, fun x ↦ ?_⟩
  have h1 : ‖g x‖ ≤ L * ‖x - xStar‖ := by
    simpa [hstat] using hsmooth.lipschitz x xStar
  have h2 : ‖g x‖ ^ 2 ≤ (L * ‖x - xStar‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : (2 : ℝ) * 1 = (2 : ℝ) := by norm_num
  rw [h3, Real.rpow_two]
  nlinarith [sq_nonneg L]

end GrowthBounds

section Examples

/-- On `ℝ`, `x ↦ x` is globally dissipative around `0` with parameters `(1, 0)`, whereas
`x ↦ -x` is not globally dissipative for any `θ₁ > 0` and `θ₂ ≥ 0`. -/
theorem exists_isDissipative_and_not_isDissipative :
    IsDissipative (id : ℝ → ℝ) 0 1 0 ∧
      ∀ θ₁ θ₂ : ℝ, ¬ IsDissipative (fun x : ℝ ↦ -x) 0 θ₁ θ₂ := by
  refine ⟨?_, fun θ₁ θ₂ h ↦ ?_⟩
  · rw [isDissipative_iff]
    refine ⟨zero_lt_one, le_rfl, fun x ↦ ?_⟩
    simp only [sub_zero, id_eq, Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]
    nlinarith
  · obtain ⟨hθ₁, hθ₂, hbound⟩ := isDissipative_iff.mp h
    let x : ℝ := Real.sqrt ((θ₂ + 1) / θ₁) + 1
    have hx_pos : 0 < x := by
      have : 0 ≤ Real.sqrt ((θ₂ + 1) / θ₁) := Real.sqrt_nonneg _
      linarith
    have hx_gt : Real.sqrt ((θ₂ + 1) / θ₁) ≤ x := by linarith
    have hx_sq : (θ₂ + 1) / θ₁ ≤ x ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx_gt 2
      rwa [Real.sq_sqrt (div_nonneg (by linarith) hθ₁.le)] at this
    have hmul : θ₂ + 1 ≤ θ₁ * x ^ 2 := by
      have := mul_le_mul_of_nonneg_left hx_sq hθ₁.le
      rwa [mul_div_cancel₀ _ hθ₁.ne'] at this
    have hx_bound := hbound x
    simp only [sub_zero, Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial] at hx_bound
    have hneg : x * -x ≤ 0 := by nlinarith
    linarith

/-- Separation between `R`-dissipativity (`R > 0`) and global `0`-offset dissipativity: the radial
field `g(x) = x` for `|x| ≥ 2` and `g(x) = -x` for `|x| < 2` is `2`-dissipative around `0` with
`(θ₁, θ₂) = (1, 0)`, yet fails `IsDissipative g 0 θ₁ 0` for every `θ₁ > 0`. -/
theorem exists_strictly_rDissipative_not_zero_dissipative :
    let g : ℝ → ℝ := fun x ↦ if 2 ≤ |x| then x else -x
    IsRDissipative g 0 1 0 2 ∧ ∀ θ₁ : ℝ, ¬ IsDissipative g 0 θ₁ 0 := by
  intro g
  refine ⟨⟨zero_lt_one, le_rfl, by norm_num, fun x hx ↦ ?_⟩, fun θ₁ h ↦ ?_⟩
  · simp only [sub_zero, Real.norm_eq_abs] at hx ⊢
    simp only [g, hx, ↓reduceIte, sq_abs, RCLike.inner_apply, conj_trivial]
    nlinarith
  · obtain ⟨hθ₁, _, hbound⟩ := isDissipative_iff.mp h
    have h1 := hbound 1
    have hlt : ¬ (2 : ℝ) ≤ (1 : ℝ) := by norm_num
    simp only [g, sub_zero, Real.norm_eq_abs, abs_one, hlt, ↓reduceIte, one_pow, mul_one,
      RCLike.inner_apply, conj_trivial] at h1
    linarith

/-- On `ℝ`, the constant-magnitude sign field `g(x) = if 0 ≤ x then 1 else -1` satisfies
`IsGeneralizedRDissipative` with `p = 1`, `θ₁ = 1`, `θ₂ = 0`, `R = 0`, and `HasTauGrowthGrad`
with `τ = 0`, `θ₃ = 1`. -/
theorem exists_generalizedRDissipative_and_tauGrowthGrad :
    let g : ℝ → ℝ := fun x ↦ if 0 ≤ x then 1 else -1
    IsGeneralizedRDissipative g 0 1 1 0 0 ∧ HasTauGrowthGrad g 0 0 1 := by
  intro g
  refine ⟨⟨zero_le_one, by norm_num, zero_lt_one, le_rfl, le_rfl, fun x _ ↦ ?_⟩,
    ⟨le_rfl, zero_le_one, fun x ↦ ?_⟩⟩
  · simp only [sub_zero, Real.rpow_one, one_mul, Real.norm_eq_abs, RCLike.inner_apply,
      conj_trivial, g]
    split_ifs with hx
    · rw [abs_of_nonneg hx]; linarith
    · push Not at hx; rw [abs_of_neg hx]; linarith
  · simp only [sub_zero, mul_zero, Real.rpow_zero, Real.norm_eq_abs, g]
    split_ifs <;> norm_num

end Examples

end Optimization
