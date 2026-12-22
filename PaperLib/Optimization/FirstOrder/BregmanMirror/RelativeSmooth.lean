module

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Optimization.FirstOrder.BregmanMirror.Legendre
public import PaperLib.Optimization.FirstOrder.RelativeSmoothness
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Relative Smoothness, Bregman Taylor Integrals, and Local Hessian Duality

This module develops relative `L`-smoothness of scalar potentials with respect to a reference
potential on real Hilbert spaces, restricted Baillon–Haddad local gradient Lipschitzness on balls,
Taylor's integral formula and quadratic sandwiches for Bregman divergences of `C²` potentials, and
local `C²` inverse-Hessian duality for Legendre-conjugate gradient pairs.

## Main declarations

- `PaperLib.Optimization.IsRelSmoothOn`, `PaperLib.Optimization.isRelSmoothOn_def`,
  `PaperLib.Optimization.isRelSmoothOn_iff`,
  `PaperLib.Optimization.IsRelSmoothOn.bregmanDivergence_le`,
  `PaperLib.Optimization.IsRelSmoothOn.mono`, `PaperLib.Optimization.isRelSmoothOn_zero_left`,
  `PaperLib.Optimization.isRelSmoothOn_iff_convexOn_sub`: relative `L`-smoothness and its
  equivalence with convexity of `L * ω - f`.
- `PaperLib.Optimization.bregmanDivergence_le_half_mul_norm_sq_of_gradient_lipschitz`,
  `PaperLib.Optimization.ball_gradient_lipschitz_of_bregmanDivergence_le`,
  `PaperLib.Optimization.ball_gradient_lipschitz_of_isRelSmoothOn`,
  `PaperLib.Optimization.ball_gradient_lipschitz_of_gradient_lipschitz`,
  `PaperLib.Optimization.exists_ball_gradient_lipschitz_of_bregmanDivergence_le`,
  `PaperLib.Optimization.exists_ball_gradient_lipschitz_of_isRelSmoothOn`: restricted
  Baillon–Haddad local gradient Lipschitzness on balls ($B(x_0, 3r) \to B(x_0, r)$ and
  shrunk-ball variants).
- `PaperLib.Optimization.bregmanDivergence_eq_intervalIntegral_hessian`,
  `PaperLib.Optimization.hasDerivAt_hessian_quad_of_contDiffOn`,
  `PaperLib.Optimization.bregmanDivergence_le_half_mul_inner_of_hessian_le`,
  `PaperLib.Optimization.half_mul_inner_le_bregmanDivergence_of_le_hessian`,
  `PaperLib.Optimization.half_mul_norm_sq_le_bregmanDivergence_of_le_hessian`,
  `PaperLib.Optimization.bregmanDivergence_le_half_mul_norm_sq_of_hessian_le`,
  `PaperLib.Optimization.norm_gradient_sub_le_of_hessian_le`,
  `PaperLib.Optimization.le_inner_gradient_sub_of_le_hessian`: Taylor's integral formula,
  third-order directional derivative of the Hessian quadratic form, and quadratic sandwiches /
  gradient bounds.
- `PaperLib.Optimization.contDiffAt_two_of_local_inverse_gradient`,
  `PaperLib.Optimization.exists_nhds_contDiffAt_fderiv_gradient_legendreConj`,
  `PaperLib.Optimization.exists_local_hessian_bounds_of_posDef`,
  `PaperLib.Optimization.exists_shrunk_dual_ball_comparable`: local `C²` inverse-Hessian duality
  and relative spectral comparability on shrunk neighborhoods.
- `PaperLib.Optimization.isRelSmoothOn_half_norm_sq`,
  `PaperLib.Optimization.not_isRelSmoothOn_half_norm_sq_of_lt_one`,
  `PaperLib.Optimization.not_isRelSmoothOn_pow_four_half_sq`,
  `PaperLib.Optimization.not_isRelSmoothOn_quartic_half_sq`,
  `PaperLib.Optimization.inGamma0_quarticReg`, `PaperLib.Optimization.isSupercoercive_quarticReg`,
  `PaperLib.Optimization.isLegendre_quarticReg`,
  `PaperLib.Optimization.isRelSmoothOn_quartic_quarticReg`: positive, sharpness, and separation
  witnesses.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace

namespace PaperLib.Optimization

section Auxiliary

private lemma hasDerivAt_line_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u d : E) (t : ℝ) : HasDerivAt (fun s : ℝ ↦ u + s • d) d t := by
  simpa using ((hasDerivAt_id t).smul_const d).const_add u

private lemma opNorm_le_of_symmetric_quad_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : E →L[ℝ] E} (hT : (T : E →ₗ[ℝ] E).IsSymmetric) {M : ℝ}
    (hM : 0 ≤ M) (hquad : ∀ v : E, |⟪v, T v⟫_ℝ| ≤ M * ‖v‖ ^ 2) : ‖T‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound T hM fun v ↦ ?_
  by_cases hTv : T v = 0
  · rw [hTv, norm_zero]; positivity
  · by_cases hv : v = 0
    · simp [hv]
    · set w : E := (‖v‖ / ‖T v‖) • T v
      have hw_norm : ‖w‖ = ‖v‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hTv)]
      have hpol : 4 * ⟪w, T v⟫_ℝ = ⟪v + w, T (v + w)⟫_ℝ - ⟪v - w, T (v - w)⟫_ℝ := by
        have hsym : ⟪v, T w⟫_ℝ = ⟪w, T v⟫_ℝ := by
          calc
            ⟪v, T w⟫_ℝ = ⟪T v, w⟫_ℝ := (hT v w).symm
            _ = ⟪w, T v⟫_ℝ := real_inner_comm _ _
        simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
          inner_sub_right]
        linarith
      have hpar : ‖v + w‖ ^ 2 + ‖v - w‖ ^ 2 = 2 * ‖v‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
        rw [norm_add_sq_real, norm_sub_sq_real]; ring
      have h1 := (abs_le.mp (hquad (v + w))).2
      have h2 := (abs_le.mp (hquad (v - w))).1
      have h4 : 4 * ⟪w, T v⟫_ℝ ≤ 4 * (M * ‖v‖ ^ 2) := by
        rw [hpol]
        have : M * ‖v + w‖ ^ 2 + M * ‖v - w‖ ^ 2 = 4 * (M * ‖v‖ ^ 2) := by
          rw [← mul_add, hpar, hw_norm]; ring
        linarith
      have hinner_w : ⟪w, T v⟫_ℝ = ‖v‖ * ‖T v‖ := by
        rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, sq]
        field_simp [norm_ne_zero_iff.mpr hTv]
      rw [hinner_w] at h4
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      nlinarith

private lemma inverse_spectral_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A B : E →L[ℝ] E} {μ M : ℝ} (hμ : 0 < μ) (hM : 0 < M)
    (hA_symm : (A : E →ₗ[ℝ] E).IsSymmetric) (hAB : A.comp B = ContinuousLinearMap.id ℝ E)
    (hlow : ∀ w : E, μ * ‖w‖ ^ 2 ≤ ⟪w, A w⟫_ℝ) (hup : ∀ w : E, ⟪w, A w⟫_ℝ ≤ M * ‖w‖ ^ 2) :
    ∀ v : E, M⁻¹ * ‖v‖ ^ 2 ≤ ⟪v, B v⟫_ℝ ∧ ⟪v, B v⟫_ℝ ≤ μ⁻¹ * ‖v‖ ^ 2 := by
  intro v
  set w : E := B v
  have hAw : A w = v := by simpa [w] using DFunLike.congr_fun hAB v
  have hvw : ⟪v, w⟫_ℝ = ⟪w, A w⟫_ℝ := by rw [← hAw, real_inner_comm]
  constructor
  · have hpos : ∀ z : E, 0 ≤ ⟪A z, z⟫_ℝ := fun z ↦ by
      rw [real_inner_comm]; exact le_trans (by positivity) (hlow z)
    set z : E := w - M⁻¹ • v
    have h0 : 0 ≤ ⟪A z, z⟫_ℝ := hpos z
    have hexp : ⟪A z, z⟫_ℝ = ⟪v, w⟫_ℝ - 2 * M⁻¹ * ‖v‖ ^ 2 + M⁻¹ ^ 2 * ⟪v, A v⟫_ℝ := by
      have hsym : ⟪A v, w⟫_ℝ = ⟪v, v⟫_ℝ := by
        calc
          ⟪A v, w⟫_ℝ = ⟪v, A w⟫_ℝ := hA_symm v w
          _ = ⟪v, v⟫_ℝ := by rw [hAw]
      simp only [z, map_sub, map_smul, hAw, inner_sub_left, inner_sub_right, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real, hsym, real_inner_self_eq_norm_sq,
        real_inner_comm (A v) v]
      ring
    have hmul : M⁻¹ ^ 2 * ⟪v, A v⟫_ℝ ≤ M⁻¹ * ‖v‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left (hup v) (sq_nonneg _)).trans_eq (by field_simp [hM.ne'])
    linarith
  · have hlow_w : μ * ‖w‖ ^ 2 ≤ ⟪v, w⟫_ℝ := by rw [hvw]; exact hlow w
    have hcs : ⟪v, w⟫_ℝ ≤ ‖v‖ * ‖w‖ := real_inner_le_norm v w
    have hnorm_w : μ * ‖w‖ ≤ ‖v‖ := by
      by_cases hw : ‖w‖ = 0
      · rw [hw, mul_zero]; exact norm_nonneg v
      · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
        nlinarith
    have h1 : μ * ⟪v, w⟫_ℝ ≤ ‖v‖ ^ 2 := by
      calc
        μ * ⟪v, w⟫_ℝ ≤ μ * (‖v‖ * ‖w‖) := mul_le_mul_of_nonneg_left hcs hμ.le
        _ = ‖v‖ * (μ * ‖w‖) := by ring
        _ ≤ ‖v‖ * ‖v‖ := mul_le_mul_of_nonneg_left hnorm_w (norm_nonneg v)
        _ = ‖v‖ ^ 2 := by ring
    have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hμ.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hμ.ne', one_mul] at this

private lemma abs_inner_sub_le_opNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A B : E →L[ℝ] E) (v : E) :
    |⟪v, A v⟫_ℝ - ⟪v, B v⟫_ℝ| ≤ ‖A - B‖ * ‖v‖ ^ 2 := by
  rw [show ⟪v, A v⟫_ℝ - ⟪v, B v⟫_ℝ = ⟪v, (A - B) v⟫_ℝ by rw [sub_apply, inner_sub_right]]
  calc
    |⟪v, (A - B) v⟫_ℝ| ≤ ‖v‖ * ‖(A - B) v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖A - B‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖A - B‖ * ‖v‖ ^ 2 := by ring

private lemma integral_one_sub_mul_const (c : ℝ) :
    ∫ t in (0 : ℝ)..1, (1 - t) * c = (1 / 2 : ℝ) * c := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (s - s ^ 2 / 2) * c) ((1 - t) * c) t := fun t _ ↦ by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1; push_cast; ring
    exact ((hasDerivAt_id t).sub hsq).mul_const c
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 - t) * c) (Set.uIcc 0 1) :=
    ((continuous_const.sub continuous_id).mul continuous_const).continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  ring

end Auxiliary

section HilbertSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-! ### Relative `L`-smoothness -/

/-- A potential `f : E → ℝ` is `L`-relatively smooth with respect to a reference potential
`ω : E → ℝ` on a set `C : Set E` if `f x ≤ f y + ⟪gradient f y, x - y⟫_ℝ + L * D_ω(x, y)` for
all `x, y ∈ C` (factored onto the canonical normed-space predicate
`Optimization.IsRelativelySmoothOn`). -/
@[expose]
def IsRelSmoothOn (ω : E → ℝ) (C : Set E) (L : ℝ) (f : E → ℝ) : Prop :=
  let _ := ‹CompleteSpace E›
  _root_.Optimization.IsRelativelySmoothOn C L ω f

/-- Definitional unfolding of `IsRelSmoothOn`. -/
theorem isRelSmoothOn_def (ω : E → ℝ) (C : Set E) (L : ℝ) (f : E → ℝ) :
    IsRelSmoothOn ω C L f ↔
      ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C →
        f x ≤ f y + ⟪gradient f y, x - y⟫_ℝ + L * bregmanDivergence ω x y := by
  change _root_.Optimization.IsRelativelySmoothOn C L ω f ↔ _
  rw [_root_.Optimization.isRelativelySmoothOn_iff]
  refine forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ ?_
  rw [gradient, InnerProductSpace.toDual_symm_apply]
  constructor <;> intro h <;> linarith

/-- `grind`-normal unfolding of `IsRelSmoothOn`. -/
@[grind =]
theorem isRelSmoothOn_iff {ω : E → ℝ} {C : Set E} {L : ℝ} {f : E → ℝ} :
    IsRelSmoothOn ω C L f ↔
      ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C →
        f x ≤ f y + ⟪gradient f y, x - y⟫_ℝ + L * bregmanDivergence ω x y :=
  isRelSmoothOn_def ω C L f

/-- Relative `L`-smoothness gives the Bregman divergence domination
`D_f(x, y) ≤ L * D_ω(x, y)` whenever `f` is differentiable at `y`. -/
theorem IsRelSmoothOn.bregmanDivergence_le {ω f : E → ℝ} {C : Set E} {L : ℝ}
    (hf : IsRelSmoothOn ω C L f) {x y : E} (hx : x ∈ C) (hy : y ∈ C)
    (hdiff : DifferentiableAt ℝ f y) :
    bregmanDivergence f x y ≤ L * bregmanDivergence ω x y :=
  let _ := hdiff
  _root_.Optimization.IsRelativelySmoothOn.bregmanDivergence_le hf hx hy

/-- Increasing the relative smoothness constant preserves `IsRelSmoothOn` when the reference
Bregman divergence is nonnegative on `C`. -/
theorem IsRelSmoothOn.mono {ω f : E → ℝ} {C : Set E} {L₁ L₂ : ℝ}
    (hf : IsRelSmoothOn ω C L₁ f) (hL : L₁ ≤ L₂)
    (hω : ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → 0 ≤ bregmanDivergence ω x y) :
    IsRelSmoothOn ω C L₂ f :=
  _root_.Optimization.IsRelativelySmoothOn.mono_of_bregmanDivergence_nonneg hf hL
    fun _ hx _ hy ↦ hω hx hy

/-- The zero potential is `0`-relatively smooth on any set with respect to any reference potential
`ω`. -/
theorem isRelSmoothOn_zero_left (ω : E → ℝ) (C : Set E) :
    IsRelSmoothOn ω C 0 (0 : E → ℝ) :=
  _root_.Optimization.isRelativelySmoothOn_zero_right C ω

/-- On a convex set `C` where `ω` and `f` are differentiable, `f` is `L`-relatively smooth with
respect to `ω` if and only if `L * ω - f` is convex on `C`. -/
theorem isRelSmoothOn_iff_convexOn_sub {ω f : E → ℝ} {C : Set E} {L : ℝ}
    (hC_conv : Convex ℝ C)
    (hω : ∀ x ∈ C, DifferentiableAt ℝ ω x) (hf : ∀ x ∈ C, DifferentiableAt ℝ f x) :
    IsRelSmoothOn ω C L f ↔ ConvexOn ℝ C (fun x ↦ L * ω x - f x) :=
  _root_.Optimization.isRelativelySmoothOn_iff_convexOn_sub hC_conv
    (fun x hx ↦ (hω x hx).hasFDerivAt) (fun x hx ↦ (hf x hx).hasFDerivAt)

private lemma bregmanDivergence_eq_sub_inner_gradient {f : E → ℝ} {y : E}
    (hf : DifferentiableAt ℝ f y) (x : E) :
    bregmanDivergence f x y = f x - f y - ⟪gradient f y, x - y⟫_ℝ := by
  rw [hf.hasGradientAt.hasFDerivAt.bregmanDivergence_eq, InnerProductSpace.toDual_apply_apply]

/-! ### Restricted Baillon–Haddad local gradient Lipschitzness -/

/-- If `ω` is differentiable on a convex set `C` and `gradient ω` is `M`-Lipschitz on `C`,
then `bregmanDivergence ω u v ≤ (M / 2) * ‖u - v‖ ^ 2` for all `u, v ∈ C`. -/
theorem bregmanDivergence_le_half_mul_norm_sq_of_gradient_lipschitz {ω : E → ℝ} {C : Set E}
    {M : ℝ} (hC : Convex ℝ C) (hdiff : ∀ x ∈ C, DifferentiableAt ℝ ω x)
    (hlip : ∀ u ∈ C, ∀ v ∈ C, ‖gradient ω u - gradient ω v‖ ≤ M * ‖u - v‖)
    {u v : E} (hu : u ∈ C) (hv : v ∈ C) :
    bregmanDivergence ω u v ≤ (M / 2) * ‖u - v‖ ^ 2 := by
  let γ : ℝ → E := fun t ↦ v + t • (u - v)
  have hseg : ∀ t ∈ Set.uIcc (0 : ℝ) 1, γ t ∈ C := fun t ht ↦
    hC.add_smul_sub_mem hv hu (by rwa [Set.uIcc_of_le zero_le_one] at ht)
  have hF_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ ω (γ s)) ⟪gradient ω (γ t), u - v⟫_ℝ t := fun t ht ↦ by
    simpa only [γ, Function.comp_def, InnerProductSpace.toDual_apply_apply, real_inner_comm]
      using (hdiff (γ t) (hseg t ht)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_line_vec v (u - v) t)
  have hF_cont : ContinuousOn (fun t ↦ ⟪gradient ω (γ t), u - v⟫_ℝ) (Set.uIcc 0 1) := fun t ht ↦ by
    have hg_cont : ContinuousWithinAt (fun s ↦ gradient ω (γ s)) (Set.uIcc 0 1) t := by
      rw [Metric.continuousWithinAt_iff]; intro ε hε
      by_cases huv : u = v
      · exact ⟨1, zero_lt_one, fun s _ _ ↦ by simp [γ, huv, hε]⟩
      · have huv_pos : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
        have hM_nn : 0 ≤ M := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hlip u hu v hv))
          huv_pos
        refine ⟨ε / ((M + 1) * ‖u - v‖), by positivity, fun s hs hst ↦ ?_⟩
        rw [dist_eq_norm] at hst ⊢
        have hdiff_γ : γ s - γ t = (s - t) • (u - v) := by simp only [γ]; module
        calc
          ‖gradient ω (γ s) - gradient ω (γ t)‖
              ≤ M * ‖γ s - γ t‖ := hlip (γ s) (hseg s hs) (γ t) (hseg t ht)
          _ = M * (|s - t| * ‖u - v‖) := by rw [hdiff_γ, norm_smul, Real.norm_eq_abs]
          _ ≤ (M + 1) * (|s - t| * ‖u - v‖) := by gcongr; linarith
          _ < (M + 1) * (ε / ((M + 1) * ‖u - v‖) * ‖u - v‖) := by
            rw [Real.norm_eq_abs] at hst
            exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hst huv_pos) (by positivity)
          _ = ε := by field_simp [(by positivity : (M + 1) ≠ 0), huv_pos.ne']
    exact ((innerSL ℝ (u - v)).continuous.continuousAt.comp_continuousWithinAt hg_cont).congr
      (fun s _ ↦ real_inner_comm _ _) (real_inner_comm _ _)
  have hftc : ω u - ω v = ∫ t in (0 : ℝ)..1, ⟪gradient ω (γ t), u - v⟫_ℝ := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hF_cont.intervalIntegrable
    simpa [γ] using this.symm
  have hbd : bregmanDivergence ω u v =
      ∫ t in (0 : ℝ)..1, ⟪gradient ω (γ t) - gradient ω v, u - v⟫_ℝ := by
    rw [bregmanDivergence_eq_sub_inner_gradient (hdiff v hv) u, hftc]
    have hconst : ∫ _ in (0 : ℝ)..1, ⟪gradient ω v, u - v⟫_ℝ = ⟪gradient ω v, u - v⟫_ℝ := by simp
    rw [← hconst, ← intervalIntegral.integral_sub hF_cont.intervalIntegrable
      intervalIntegrable_const]
    exact intervalIntegral.integral_congr fun t _ ↦ (inner_sub_left _ _ _).symm
  have hrhs : (M / 2) * ‖u - v‖ ^ 2 = ∫ t in (0 : ℝ)..1, t * (M * ‖u - v‖ ^ 2) := by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ (s ^ 2 / 2) * (M * ‖u - v‖ ^ 2))
          (t * (M * ‖u - v‖ ^ 2)) t := fun t _ ↦
      (by convert (hasDerivAt_pow 2 t).div_const 2 using 1; push_cast; ring :
        HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t).mul_const _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_id.mul continuous_const).continuousOn.intervalIntegrable)]; ring
  rw [hbd, hrhs]
  refine intervalIntegral.integral_mono_on zero_le_one
    (hF_cont.sub continuousOn_const |>.congr fun t _ ↦ inner_sub_left _ _ _).intervalIntegrable
    ((continuous_id.mul continuous_const).continuousOn.intervalIntegrable) fun t ht ↦ ?_
  calc
    ⟪gradient ω (γ t) - gradient ω v, u - v⟫_ℝ
        ≤ ‖gradient ω (γ t) - gradient ω v‖ * ‖u - v‖ := real_inner_le_norm _ _
    _ ≤ (M * ‖γ t - v‖) * ‖u - v‖ :=
      mul_le_mul_of_nonneg_right (hlip (γ t) (hseg t (by rwa [Set.uIcc_of_le zero_le_one])) v hv)
        (norm_nonneg _)
    _ = t * (M * ‖u - v‖ ^ 2) := by
      rw [show γ t - v = t • (u - v) by simp [γ], norm_smul, Real.norm_of_nonneg ht.1]; ring

/-- **Explicit $B(x_0, 3r) \to B(x_0, r)$ local gradient Lipschitzness from Bregman quadratic
domination**: if `f` is convex and differentiable on `Metric.ball x₀ (3 * r)` (`r > 0`) and
`D_f(u, v) ≤ (S / 2) * ‖u - v‖ ^ 2` for all `u, v ∈ Metric.ball x₀ (3 * r)` (`S ≥ 0`), then
`‖gradient f y - gradient f x‖ ≤ S * ‖y - x‖` for all `x, y ∈ Metric.ball x₀ r` (with no a priori
continuity assumption on `gradient f`). -/
theorem ball_gradient_lipschitz_of_bregmanDivergence_le {x₀ : E} {r S : ℝ}
    (hr : 0 < r) (hS : 0 ≤ S) {f : E → ℝ}
    (hconv : ConvexOn ℝ (Metric.ball x₀ (3 * r)) f)
    (hdiff : ∀ x ∈ Metric.ball x₀ (3 * r), DifferentiableAt ℝ f x)
    (hsmooth : ∀ u ∈ Metric.ball x₀ (3 * r), ∀ v ∈ Metric.ball x₀ (3 * r),
      bregmanDivergence f u v ≤ (S / 2) * ‖u - v‖ ^ 2) :
    ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r,
      ‖gradient f y - gradient f x‖ ≤ S * ‖y - x‖ := by
  have hbreg_nonneg : ∀ u ∈ Metric.ball x₀ (3 * r), ∀ v ∈ Metric.ball x₀ (3 * r),
      0 ≤ bregmanDivergence f u v := fun u hu v hv ↦ by
    have htan := (convexOn_iff_tangent_le_of_hasFDerivWithinAt (convex_ball x₀ (3 * r))
      (fun z hz ↦ (hdiff z hz).hasFDerivAt.hasFDerivWithinAt)).mp hconv u hu v hv
    rw [bregmanDivergence_def]; linarith
  have hr_lt_3r : r < 3 * r := by linarith
  intro x hx y hy
  have hxB : x ∈ Metric.ball x₀ (3 * r) := Metric.ball_subset_ball hr_lt_3r.le hx
  have hyB : y ∈ Metric.ball x₀ (3 * r) := Metric.ball_subset_ball hr_lt_3r.le hy
  by_cases hS0 : S = 0
  · subst hS0; rw [zero_mul]
    have hconst : ∀ u ∈ Metric.ball x₀ (3 * r), ∀ v ∈ Metric.ball x₀ (3 * r),
        bregmanDivergence f u v = 0 := fun u hu v hv ↦
      le_antisymm (by simpa using hsmooth u hu v hv) (hbreg_nonneg u hu v hv)
    have hlin : ∀ w ∈ Metric.ball x₀ (3 * r), ⟪gradient f y - gradient f x, w - y⟫_ℝ = 0 :=
      fun w hw ↦ by
        have h3 := bregmanDivergence_three_point f w y x
        rw [hconst w hw y hyB, hconst w hw x hxB, hconst y hyB x hxB,
          (hdiff y hyB).hasGradientAt.hasFDerivAt.fderiv,
          (hdiff x hxB).hasGradientAt.hasFDerivAt.fderiv] at h3
        simp only [sub_apply, InnerProductSpace.toDual_apply_apply, ← inner_sub_left] at h3
        linarith
    by_cases hgyx : gradient f y = gradient f x
    · rw [hgyx, sub_self, norm_zero]
    · exfalso
      set v := gradient f y - gradient f x
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hgyx)
      set t : ℝ := r / ‖v‖
      have hwB : y + t • v ∈ Metric.ball x₀ (3 * r) := by
        rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
        have htri : ‖y + t • v - x₀‖ ≤ ‖y - x₀‖ + ‖t • v‖ := by
          simpa [add_sub_right_comm] using norm_add_le (y - x₀) (t • v)
        have htv : ‖t • v‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg (div_pos hr hv_pos).le, div_mul_cancel₀ _ hv_pos.ne']
        linarith
      have h0v := hlin (y + t • v) hwB
      rw [add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq] at h0v
      linarith [show 0 < t * ‖v‖ ^ 2 by positivity]
  · have hSpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hS0)
    have hstep : ∀ u ∈ Metric.ball x₀ r, ∀ v ∈ Metric.ball x₀ r,
        (1 / (2 * S)) * ‖gradient f v - gradient f u‖ ^ 2 ≤ bregmanDivergence f v u := by
      intro u hu v hv
      have huB : u ∈ Metric.ball x₀ (3 * r) := Metric.ball_subset_ball hr_lt_3r.le hu
      have hvB : v ∈ Metric.ball x₀ (3 * r) := Metric.ball_subset_ball hr_lt_3r.le hv
      set g : E := gradient f v - gradient f u
      have hg_lt : ‖g‖ < 2 * S * r := by
        by_contra hge; push Not at hge
        have hg_pos : 0 < ‖g‖ := lt_of_lt_of_le (by positivity) hge
        have huv_lt : ‖v - u‖ < 2 * r := by
          rw [Metric.mem_ball, dist_eq_norm] at hu hv
          have htri : ‖v - u‖ ≤ ‖v - x₀‖ + ‖x₀ - u‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (v - x₀) (x₀ - u)
          rw [norm_sub_rev x₀ u] at htri; linarith
        have hquad_pos : 0 < 4 * r ^ 2 - ‖v - u‖ ^ 2 := by
          have := sq_lt_sq' (by linarith [norm_nonneg (v - u)]) huv_lt; linarith
        set δ : ℝ := (4 * r ^ 2 - ‖v - u‖ ^ 2) / (4 * r)
        have hδ_pos : 0 < δ := div_pos hquad_pos (by positivity)
        have hδ_lt : δ < 2 * r := by
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * r)]
          nlinarith [sq_nonneg ‖v - u‖, sq_pos_of_pos hr]
        set α : ℝ := 2 * r - δ
        have hα_pos : 0 < α := sub_pos.mpr hδ_lt
        have hα_lt : α < 2 * r := sub_lt_self (2 * r) hδ_pos
        set w : E := v - (α / ‖g‖) • g
        have hwB : w ∈ Metric.ball x₀ (3 * r) := by
          rw [Metric.mem_ball, dist_eq_norm] at hv ⊢
          have htri : ‖w - x₀‖ ≤ ‖v - x₀‖ + ‖(α / ‖g‖) • g‖ := by
            rw [show w - x₀ = (v - x₀) - (α / ‖g‖) • g by simp [w, sub_right_comm]]
            exact norm_sub_le _ _
          have hnorm_step : ‖(α / ‖g‖) • g‖ = α := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hg_pos.ne']
          linarith
        have hwu := hbreg_nonneg w hwB u huB
        have hwv := hsmooth w hwB v hvB; have hvu := hsmooth v hvB u huB
        have h3 := bregmanDivergence_three_point f w v u
        rw [(hdiff v hvB).hasGradientAt.hasFDerivAt.fderiv,
          (hdiff u huB).hasGradientAt.hasFDerivAt.fderiv] at h3
        have hwv_diff : w - v = -((α / ‖g‖) • g) := by simp [w]
        have hinner : (InnerProductSpace.toDual ℝ E (gradient f v) -
            InnerProductSpace.toDual ℝ E (gradient f u)) (w - v) = -α * ‖g‖ := by
          rw [sub_apply, InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
            ← inner_sub_left, hwv_diff, inner_neg_right, inner_smul_right,
            real_inner_self_eq_norm_sq, sq]
          field_simp [hg_pos.ne']; ring
        have hnorm_wv : ‖w - v‖ ^ 2 = α ^ 2 := by
          rw [hwv_diff, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity),
            div_mul_cancel₀ _ hg_pos.ne']
        rw [hinner] at h3; rw [hnorm_wv] at hwv
        have h2Sr : 2 * S * r * α ≤ α * ‖g‖ :=
          (mul_le_mul_of_nonneg_right hge hα_pos.le).trans_eq (by ring)
        have hdiv : 4 * r * α - α ^ 2 ≤ ‖v - u‖ ^ 2 :=
          le_of_mul_le_mul_left (by linarith : S * (4 * r * α - α ^ 2) ≤ S * ‖v - u‖ ^ 2) hSpos
        have halg : 4 * r * α - α ^ 2 = 4 * r ^ 2 - δ ^ 2 := by simp [α]; ring
        have hδ_eq : 4 * r * δ = 4 * r ^ 2 - ‖v - u‖ ^ 2 := by
          dsimp only [δ]; field_simp [hr.ne']
        nlinarith
      set z : E := v - (1 / S) • g
      have hzB : z ∈ Metric.ball x₀ (3 * r) := by
        rw [Metric.mem_ball, dist_eq_norm] at hv ⊢
        have hstep_norm : ‖(1 / S) • g‖ < 2 * r := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_lt_iff₀ hSpos]
          linarith
        have htri_z : ‖z - x₀‖ ≤ ‖v - x₀‖ + ‖(1 / S) • g‖ := by
          rw [show z - x₀ = (v - x₀) - (1 / S) • g by simp [z, sub_right_comm]]
          exact norm_sub_le _ _
        linarith
      have h3 := bregmanDivergence_three_point f z v u
      have hzv := hsmooth z hzB v hvB; have hzu := hbreg_nonneg z hzB u huB
      rw [(hdiff v hvB).hasGradientAt.hasFDerivAt.fderiv,
        (hdiff u huB).hasGradientAt.hasFDerivAt.fderiv] at h3
      have hzv_diff : z - v = -((1 / S) • g) := by simp [z]
      have hinner : (InnerProductSpace.toDual ℝ E (gradient f v) -
          InnerProductSpace.toDual ℝ E (gradient f u)) (z - v) = -(1 / S) * ‖g‖ ^ 2 := by
        rw [sub_apply, InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
          ← inner_sub_left, hzv_diff, inner_neg_right, inner_smul_right,
          real_inner_self_eq_norm_sq]; ring
      have hnorm_zv : ‖z - v‖ ^ 2 = (1 / S) ^ 2 * ‖g‖ ^ 2 := by
        rw [hzv_diff, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
      rw [hinner] at h3; rw [hnorm_zv] at hzv
      have halg : S / 2 * ((1 / S) ^ 2 * ‖g‖ ^ 2) - (1 / S) * ‖g‖ ^ 2 =
          -(1 / (2 * S)) * ‖g‖ ^ 2 := by field_simp [hSpos.ne']; ring
      change (1 / (2 * S)) * ‖g‖ ^ 2 ≤ bregmanDivergence f v u; linarith
    have h1 := hstep x hx y hy; have h2 := hstep y hy x hx
    rw [norm_sub_rev (gradient f x) (gradient f y)] at h2
    have hsymm := bregmanDivergence_add_symm f y x
    rw [(hdiff y hyB).hasGradientAt.hasFDerivAt.fderiv,
      (hdiff x hxB).hasGradientAt.hasFDerivAt.fderiv] at hsymm
    have hsymm_inner : (InnerProductSpace.toDual ℝ E (gradient f y) -
        InnerProductSpace.toDual ℝ E (gradient f x)) (y - x) =
        ⟪gradient f y - gradient f x, y - x⟫_ℝ := by simp [inner_sub_left]
    rw [hsymm_inner] at hsymm
    have hcoco : (1 / S) * ‖gradient f y - gradient f x‖ ^ 2 ≤
        ⟪gradient f y - gradient f x, y - x⟫_ℝ := by
      have htwo : (1 / (2 * S)) * ‖gradient f y - gradient f x‖ ^ 2 +
          (1 / (2 * S)) * ‖gradient f y - gradient f x‖ ^ 2 =
          (1 / S) * ‖gradient f y - gradient f x‖ ^ 2 := by field_simp [hSpos.ne']; ring
      linarith
    by_cases hgn : ‖gradient f y - gradient f x‖ = 0
    · rw [hgn]; positivity
    · have hgpos : 0 < ‖gradient f y - gradient f x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hgn)
      have hmul := mul_le_mul_of_nonneg_left (hcoco.trans (real_inner_le_norm _ _)) hSpos.le
      have hlhs : S * ((1 / S) * ‖gradient f y - gradient f x‖ ^ 2) =
          ‖gradient f y - gradient f x‖ * ‖gradient f y - gradient f x‖ := by
        rw [← mul_assoc, mul_one_div_cancel hSpos.ne', one_mul, sq]
      exact le_of_mul_le_mul_right (by linarith) hgpos

/-- **Explicit $B(x_0, 3r) \to B(x_0, r)$ local gradient Lipschitzness under relative smoothness**:
if `f` and `ω` are differentiable on `Metric.ball x₀ (3 * r)` (`r > 0`), `f` is convex and
`L`-smooth relative to `ω` on `Metric.ball x₀ (3 * r)` (`L ≥ 0`), and
`D_ω(u, v) ≤ (M / 2) * ‖u - v‖ ^ 2` on `Metric.ball x₀ (3 * r)` (`M ≥ 0`), then
`‖gradient f y - gradient f x‖ ≤ (L * M) * ‖y - x‖` for all `x, y ∈ Metric.ball x₀ r` (without any
continuity assumption on `gradient f`). -/
theorem ball_gradient_lipschitz_of_isRelSmoothOn {ω f : E → ℝ} {x₀ : E} {r L M : ℝ}
    (hr : 0 < r) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hdiff_f : ∀ x ∈ Metric.ball x₀ (3 * r), DifferentiableAt ℝ f x)
    (hdiff_ω : ∀ x ∈ Metric.ball x₀ (3 * r), DifferentiableAt ℝ ω x)
    (hconv : ConvexOn ℝ (Metric.ball x₀ (3 * r)) f)
    (hrel : IsRelSmoothOn ω (Metric.ball x₀ (3 * r)) L f)
    (hω : ∀ u ∈ Metric.ball x₀ (3 * r), ∀ v ∈ Metric.ball x₀ (3 * r),
      bregmanDivergence ω u v ≤ (M / 2) * ‖u - v‖ ^ 2) :
    ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r,
      ‖gradient f y - gradient f x‖ ≤ (L * M) * ‖y - x‖ := by
  refine ball_gradient_lipschitz_of_bregmanDivergence_le hr (mul_nonneg hL hM) hconv hdiff_f
    fun u hu v hv ↦ ?_
  have hω_le := hω u hu v hv
  rw [bregmanDivergence_eq_sub_inner_gradient (hdiff_ω v hv) u] at hω_le
  calc
    bregmanDivergence f u v ≤ L * bregmanDivergence ω u v :=
      hrel.bregmanDivergence_le hu hv (hdiff_f v hv)
    _ = L * (ω u - ω v - ⟪gradient ω v, u - v⟫_ℝ) := by
      rw [bregmanDivergence_eq_sub_inner_gradient (hdiff_ω v hv) u]
    _ ≤ L * ((M / 2) * ‖u - v‖ ^ 2) := mul_le_mul_of_nonneg_left hω_le hL
    _ = (L * M / 2) * ‖u - v‖ ^ 2 := by ring

/-- **Gradient-Lipschitz reference specialization of `ball_gradient_lipschitz_of_isRelSmoothOn`**:
if `gradient ω` is `M`-Lipschitz on `Metric.ball x₀ (3 * r)`, then
`D_ω(u, v) ≤ (M / 2) * ‖u - v‖ ^ 2` on `Metric.ball x₀ (3 * r)` and hence `gradient f` is
`(L * M)`-Lipschitz on `Metric.ball x₀ r`. -/
theorem ball_gradient_lipschitz_of_gradient_lipschitz {ω f : E → ℝ} {x₀ : E} {r L M : ℝ}
    (hr : 0 < r) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hdiff_f : ∀ x ∈ Metric.ball x₀ (3 * r), DifferentiableAt ℝ f x)
    (hdiff_ω : ∀ x ∈ Metric.ball x₀ (3 * r), DifferentiableAt ℝ ω x)
    (hconv : ConvexOn ℝ (Metric.ball x₀ (3 * r)) f)
    (hrel : IsRelSmoothOn ω (Metric.ball x₀ (3 * r)) L f)
    (hω_lip : ∀ u ∈ Metric.ball x₀ (3 * r), ∀ v ∈ Metric.ball x₀ (3 * r),
      ‖gradient ω u - gradient ω v‖ ≤ M * ‖u - v‖) :
    ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r,
      ‖gradient f y - gradient f x‖ ≤ (L * M) * ‖y - x‖ :=
  ball_gradient_lipschitz_of_isRelSmoothOn hr hL hM hdiff_f hdiff_ω hconv hrel fun _ hu _ hv ↦
    bregmanDivergence_le_half_mul_norm_sq_of_gradient_lipschitz (convex_ball x₀ (3 * r)) hdiff_ω
      hω_lip hu hv

/-- **Restricted Baillon–Haddad local gradient Lipschitzness**: if `f` is convex and differentiable
on `Metric.ball x₀ r` (`r > 0`) and `D_f(x, y) ≤ (L_f / 2) * ‖x - y‖ ^ 2` on `Metric.ball x₀ r`
(`L_f ≥ 0`), then there exists `r' ∈ (0, r)` on whose ball `gradient f` is `L_f`-Lipschitz. -/
theorem exists_ball_gradient_lipschitz_of_bregmanDivergence_le {x₀ : E} {r L_f : ℝ}
    (hr : 0 < r) (hL : 0 ≤ L_f) {f : E → ℝ}
    (hconv : ConvexOn ℝ (Metric.ball x₀ r) f)
    (hdiff : ∀ x ∈ Metric.ball x₀ r, DifferentiableAt ℝ f x)
    (hsmooth : ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r,
      bregmanDivergence f x y ≤ (L_f / 2) * ‖x - y‖ ^ 2) :
    ∃ r' ∈ Set.Ioo (0 : ℝ) r,
      ∀ x ∈ Metric.ball x₀ r', ∀ y ∈ Metric.ball x₀ r',
        ‖gradient f x - gradient f y‖ ≤ L_f * ‖x - y‖ := by
  refine ⟨r / 3, ⟨by positivity, by linarith⟩, fun x hx y hy ↦ ?_⟩
  have hsub : Metric.ball x₀ (3 * (r / 3)) ⊆ Metric.ball x₀ r :=
    Metric.ball_subset_ball (by linarith)
  exact ball_gradient_lipschitz_of_bregmanDivergence_le (by positivity) hL
    (hconv.subset hsub (convex_ball x₀ _)) (fun z hz ↦ hdiff z (hsub hz))
    (fun u hu v hv ↦ hsmooth u (hsub hu) v (hsub hv)) y hy x hx

/-- **Restricted Baillon–Haddad local gradient Lipschitzness under relative smoothness**:
combining `IsRelSmoothOn ω C L f` (`L ≥ 0`), convexity and differentiability of `f` on `C`,
and a local quadratic upper bound `D_ω(x, y) ≤ (M / 2) ‖x - y‖²` on `Metric.ball x₀ r ⊆ C`
(`M ≥ 0`) yields a radius `r' ∈ (0, r)` on whose ball `gradient f` is `(L * M)`-Lipschitz. -/
theorem exists_ball_gradient_lipschitz_of_isRelSmoothOn {ω f : E → ℝ} {C : Set E} {x₀ : E}
    {r L M : ℝ} (hr : 0 < r) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hrel : IsRelSmoothOn ω C L f) (hconv : ConvexOn ℝ C f)
    (hdiff : ∀ x ∈ C, DifferentiableAt ℝ f x)
    (hsub : Metric.ball x₀ r ⊆ C)
    (hω : ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r,
      bregmanDivergence ω x y ≤ (M / 2) * ‖x - y‖ ^ 2) :
    ∃ r' ∈ Set.Ioo (0 : ℝ) r,
      ∀ x ∈ Metric.ball x₀ r', ∀ y ∈ Metric.ball x₀ r',
        ‖gradient f x - gradient f y‖ ≤ (L * M) * ‖x - y‖ := by
  refine exists_ball_gradient_lipschitz_of_bregmanDivergence_le hr (mul_nonneg hL hM)
    (hconv.subset hsub (convex_ball x₀ r)) (fun x hx ↦ hdiff x (hsub hx)) fun x hx y hy ↦ ?_
  calc
    bregmanDivergence f x y ≤ L * bregmanDivergence ω x y :=
      hrel.bregmanDivergence_le (hsub hx) (hsub hy) (hdiff y (hsub hy))
    _ ≤ L * ((M / 2) * ‖x - y‖ ^ 2) := mul_le_mul_of_nonneg_left (hω x hx y hy) hL
    _ = (L * M / 2) * ‖x - y‖ ^ 2 := by ring

/-! ### Taylor integral formula and quadratic sandwiches for Bregman divergences -/

private lemma continuousOn_hessian_integrand {U : Set E} (hU : IsOpen U) {H : E → ℝ}
    (hH : ContDiffOn ℝ 2 H U) (u d : E) (a b : ℝ) (hseg : ∀ t ∈ Set.uIcc a b, u + t • d ∈ U) :
    ContinuousOn (fun t : ℝ ↦ (b - t) * ⟪d, fderiv ℝ (gradient H) (u + t • d) d⟫_ℝ)
      (Set.uIcc a b) := by
  let γ : ℝ → E := fun t ↦ u + t • d
  refine fun t ht ↦ ((continuousAt_const.sub continuousAt_id).mul <|
    (innerSL ℝ d).continuous.continuousAt.comp <|
      (ContinuousLinearMap.apply ℝ E d).continuous.continuousAt.comp <|
        ((hH.contDiffAt (x := γ t) (hU.mem_nhds (hseg t ht))).continuousAt_fderiv_gradient
          le_rfl).comp (hasDerivAt_line_vec u d t).continuousAt).continuousWithinAt

/-- **Taylor's integral formula for Bregman divergences**: if `U` is open, `H : E → ℝ` is `C²` on
`U`, and the segment `{u + t • d | t ∈ uIcc a b}` lies in `U`, then
`D_H(u + b • d, u + a • d) = ∫ t in a..b, (b - t) * ⟪d, fderiv ℝ (gradient H) (u + t • d) d⟫_ℝ`. -/
theorem bregmanDivergence_eq_intervalIntegral_hessian {U : Set E} (hU : IsOpen U) {H : E → ℝ}
    (hH : ContDiffOn ℝ 2 H U) (u d : E) (a b : ℝ)
    (hseg : ∀ t ∈ Set.uIcc a b, u + t • d ∈ U) :
    bregmanDivergence H (u + b • d) (u + a • d) =
      ∫ t in a..b, (b - t) * ⟪d, fderiv ℝ (gradient H) (u + t • d) d⟫_ℝ := by
  let γ : ℝ → E := fun t ↦ u + t • d
  have hH_at : ∀ t ∈ Set.uIcc a b, ContDiffAt ℝ 2 H (γ t) := fun t ht ↦
    hH.contDiffAt (hU.mem_nhds (hseg t ht))
  have hdiff_H : ∀ t ∈ Set.uIcc a b, DifferentiableAt ℝ H (γ t) := fun t ht ↦
    (hH_at t ht).differentiableAt (by decide)
  have hφ : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s ↦ H (γ s)) ⟪d, gradient H (γ t)⟫_ℝ t := fun t ht ↦ by
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply, real_inner_comm] using
      (hdiff_H t ht).hasGradientAt.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line_vec u d t)
  have hψ : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s ↦ ⟪d, gradient H (γ s)⟫_ℝ)
        ⟪d, fderiv ℝ (gradient H) (γ t) d⟫_ℝ t := fun t ht ↦ by
    have hg := ((hH_at t ht).gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
    simpa only [Function.comp_def, innerSL_apply_apply] using
      (innerSL ℝ d).hasFDerivAt.comp_hasDerivAt t
        (hg.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line_vec u d t))
  let F : ℝ → ℝ := fun t ↦ H (γ t) + (b - t) * ⟪d, gradient H (γ t)⟫_ℝ
  have hF_deriv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt F ((b - t) * ⟪d, fderiv ℝ (gradient H) (γ t) d⟫_ℝ) t := fun t ht ↦ by
    have hbt : HasDerivAt (fun s : ℝ ↦ b - s) (-1) t := by
      simpa [sub_eq_add_neg] using (hasDerivAt_id t).neg.const_add b
    convert (hφ t ht).add (hbt.mul (hψ t ht)) using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      (continuousOn_hessian_integrand hU hH u d a b hseg).intervalIntegrable,
    bregmanDivergence_eq_sub_inner_gradient (hdiff_H a Set.left_mem_uIcc)]
  have hsub : γ b - γ a = (b - a) • d := by simp only [γ]; module
  change H (γ b) - H (γ a) - ⟪gradient H (γ a), γ b - γ a⟫_ℝ = F b - F a
  rw [hsub, inner_smul_right, real_inner_comm]
  simp only [F, sub_self, zero_mul, add_zero]; ring

/-- **Third-order directional derivative of the Hessian quadratic form**: if `U` is open, `H` is
`C³` on `U`, and `u + t • d ∈ U`, then
`s ↦ ⟪d, fderiv ℝ (gradient H) (u + s • d) d⟫_ℝ` has derivative
`iteratedFDeriv ℝ 3 H (u + t • d) ![d, d, d]` at `t`. -/
theorem hasDerivAt_hessian_quad_of_contDiffOn {U : Set E} (hU : IsOpen U) {H : E → ℝ}
    (hH : ContDiffOn ℝ 3 H U) (u d : E) (t : ℝ) (ht : u + t • d ∈ U) :
    HasDerivAt (fun s ↦ ⟪d, fderiv ℝ (gradient H) (u + s • d) d⟫_ℝ)
      (iteratedFDeriv ℝ 3 H (u + t • d) ![d, d, d]) t := by
  let x := u + t • d
  have hHx : ContDiffAt ℝ 3 H x := hH.contDiffAt (hU.mem_nhds ht)
  have hdiff_2 : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 H) x :=
    (hHx.iteratedFDeriv_right (m := 1) (i := 2) (by norm_num)).differentiableAt one_ne_zero
  let toDualCLM : E →L[ℝ] StrongDual ℝ E :=
    (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
  have hquad_eq : ∀ᶠ y in 𝓝 x,
      ⟪d, fderiv ℝ (gradient H) y d⟫_ℝ = iteratedFDeriv ℝ 2 H y ![d, d] := by
    filter_upwards [hHx.eventually_differentiableAt_gradient (by norm_num)] with y hy
    have hL : (toDualCLM : E → StrongDual ℝ E) ∘ gradient H = fderiv ℝ H := by
      ext z w; simp [toDualCLM, toDual_gradient]
    have hderiv_f : HasFDerivAt (fderiv ℝ H) (toDualCLM.comp (fderiv ℝ (gradient H) y)) y := by
      rw [← hL]; exact toDualCLM.hasFDerivAt.comp y hy.hasFDerivAt
    rw [iteratedFDeriv_two_apply, hderiv_f.fderiv]
    simp [toDualCLM, Matrix.cons_val_zero, Matrix.cons_val_one, real_inner_comm]
  have hquad_at : HasFDerivAt (fun y ↦ iteratedFDeriv ℝ 2 H y ![d, d])
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![d, d]).comp
        (fderiv ℝ (iteratedFDeriv ℝ 2 H) x)) x :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![d, d]).hasFDerivAt.comp x
      hdiff_2.hasFDerivAt
  have hcomp : HasDerivAt (fun s ↦ iteratedFDeriv ℝ 2 H (u + s • d) ![d, d])
      (iteratedFDeriv ℝ 3 H x ![d, d, d]) t := by
    have h1 := hquad_at.comp_hasDerivAt t (hasDerivAt_line_vec u d t)
    have hval : (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![d, d] ∘L
        fderiv ℝ (iteratedFDeriv ℝ 2 H) x) d = iteratedFDeriv ℝ 3 H x ![d, d, d] := by
      change (fderiv ℝ (iteratedFDeriv ℝ 2 H) x d) ![d, d] = iteratedFDeriv ℝ 3 H x ![d, d, d]
      rw [iteratedFDeriv_succ_apply_left (n := 2) ![d, d, d]]
      have htail : Fin.tail ![d, d, d] = ![d, d] := by ext i; fin_cases i <;> rfl
      simp [htail]
    rwa [hval] at h1
  exact hcomp.congr_of_eventuallyEq ((hasDerivAt_line_vec u d t).continuousAt.eventually hquad_eq)

/-- **Upper quadratic Bregman sandwich from a Hessian operator bound**: on an open convex set `U`
where `H` is `C²`, if `⟪v, fderiv ℝ (gradient H) z v⟫_ℝ ≤ ⟪v, P v⟫_ℝ` for all `z ∈ U` and `v : E`,
then `D_H(x, y) ≤ (1 / 2) * ⟪x - y, P (x - y)⟫_ℝ` for all `x, y ∈ U`. -/
theorem bregmanDivergence_le_half_mul_inner_of_hessian_le {U : Set E} (hU : IsOpen U)
    (hU_conv : Convex ℝ U) {H : E → ℝ} (hH : ContDiffOn ℝ 2 H U) (P : E →L[ℝ] E)
    (hbound : ∀ z ∈ U, ∀ v : E, ⟪v, fderiv ℝ (gradient H) z v⟫_ℝ ≤ ⟪v, P v⟫_ℝ)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    bregmanDivergence H x y ≤ (1 / 2 : ℝ) * ⟪x - y, P (x - y)⟫_ℝ := by
  have hseg : ∀ t ∈ Set.uIcc (0 : ℝ) 1, y + t • (x - y) ∈ U := fun t ht ↦
    hU_conv.add_smul_sub_mem hy hx (by rwa [Set.uIcc_of_le zero_le_one] at ht)
  have hbd : bregmanDivergence H x y =
      ∫ t in (0 : ℝ)..1, (1 - t) * ⟪x - y, fderiv ℝ (gradient H) (y + t • (x - y)) (x - y)⟫_ℝ := by
    simpa using bregmanDivergence_eq_intervalIntegral_hessian hU hH y (x - y) 0 1 hseg
  rw [hbd, ← integral_one_sub_mul_const ⟪x - y, P (x - y)⟫_ℝ]
  refine intervalIntegral.integral_mono_on zero_le_one
    (continuousOn_hessian_integrand hU hH y (x - y) 0 1 hseg).intervalIntegrable
    (((continuous_const.sub continuous_id).mul continuous_const).continuousOn.intervalIntegrable)
    fun t ht ↦ mul_le_mul_of_nonneg_left
      (hbound _ (hU_conv.add_smul_sub_mem hy hx ht) (x - y)) (sub_nonneg.mpr ht.2)

/-- **Lower quadratic Bregman sandwich from a Hessian operator bound**: on an open convex set `U`
where `H` is `C²`, if `⟪v, P v⟫_ℝ ≤ ⟪v, fderiv ℝ (gradient H) z v⟫_ℝ` for all `z ∈ U` and `v : E`,
then `(1 / 2) * ⟪x - y, P (x - y)⟫_ℝ ≤ D_H(x, y)` for all `x, y ∈ U`. -/
theorem half_mul_inner_le_bregmanDivergence_of_le_hessian {U : Set E} (hU : IsOpen U)
    (hU_conv : Convex ℝ U) {H : E → ℝ} (hH : ContDiffOn ℝ 2 H U) (P : E →L[ℝ] E)
    (hbound : ∀ z ∈ U, ∀ v : E, ⟪v, P v⟫_ℝ ≤ ⟪v, fderiv ℝ (gradient H) z v⟫_ℝ)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    (1 / 2 : ℝ) * ⟪x - y, P (x - y)⟫_ℝ ≤ bregmanDivergence H x y := by
  have hseg : ∀ t ∈ Set.uIcc (0 : ℝ) 1, y + t • (x - y) ∈ U := fun t ht ↦
    hU_conv.add_smul_sub_mem hy hx (by rwa [Set.uIcc_of_le zero_le_one] at ht)
  have hbd : bregmanDivergence H x y =
      ∫ t in (0 : ℝ)..1, (1 - t) * ⟪x - y, fderiv ℝ (gradient H) (y + t • (x - y)) (x - y)⟫_ℝ := by
    simpa using bregmanDivergence_eq_intervalIntegral_hessian hU hH y (x - y) 0 1 hseg
  rw [hbd, ← integral_one_sub_mul_const ⟪x - y, P (x - y)⟫_ℝ]
  refine intervalIntegral.integral_mono_on zero_le_one
    (((continuous_const.sub continuous_id).mul continuous_const).continuousOn.intervalIntegrable)
    (continuousOn_hessian_integrand hU hH y (x - y) 0 1 hseg).intervalIntegrable fun t ht ↦
      mul_le_mul_of_nonneg_left
        (hbound _ (hU_conv.add_smul_sub_mem hy hx ht) (x - y)) (sub_nonneg.mpr ht.2)

/-- Norm specialization of `half_mul_inner_le_bregmanDivergence_of_le_hessian`: a uniform lower
bound `μ * ‖v‖ ^ 2 ≤ ⟪v, fderiv ℝ (gradient H) z v⟫_ℝ` on an open convex set `U` yields
`(μ / 2) * ‖x - y‖ ^ 2 ≤ D_H(x, y)`. -/
theorem half_mul_norm_sq_le_bregmanDivergence_of_le_hessian {U : Set E} (hU : IsOpen U)
    (hU_conv : Convex ℝ U) {H : E → ℝ} (hH : ContDiffOn ℝ 2 H U) {μ : ℝ}
    (hbound : ∀ z ∈ U, ∀ v : E, μ * ‖v‖ ^ 2 ≤ ⟪v, fderiv ℝ (gradient H) z v⟫_ℝ)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    (μ / 2) * ‖x - y‖ ^ 2 ≤ bregmanDivergence H x y := by
  have hle := half_mul_inner_le_bregmanDivergence_of_le_hessian hU hU_conv hH
    (μ • ContinuousLinearMap.id ℝ E)
    (fun z hz v ↦ by simpa [inner_smul_right, real_inner_self_eq_norm_sq] using hbound z hz v)
    hx hy
  simp only [smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
    real_inner_self_eq_norm_sq] at hle
  linarith

/-- Norm specialization of `bregmanDivergence_le_half_mul_inner_of_hessian_le`: a uniform upper
bound `⟪v, fderiv ℝ (gradient H) z v⟫_ℝ ≤ M * ‖v‖ ^ 2` on an open convex set `U` yields
`D_H(x, y) ≤ (M / 2) * ‖x - y‖ ^ 2`. -/
theorem bregmanDivergence_le_half_mul_norm_sq_of_hessian_le {U : Set E} (hU : IsOpen U)
    (hU_conv : Convex ℝ U) {H : E → ℝ} (hH : ContDiffOn ℝ 2 H U) {M : ℝ}
    (hbound : ∀ z ∈ U, ∀ v : E, ⟪v, fderiv ℝ (gradient H) z v⟫_ℝ ≤ M * ‖v‖ ^ 2)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    bregmanDivergence H x y ≤ (M / 2) * ‖x - y‖ ^ 2 := by
  have hle := bregmanDivergence_le_half_mul_inner_of_hessian_le hU hU_conv hH
    (M • ContinuousLinearMap.id ℝ E)
    (fun z hz v ↦ by simpa [inner_smul_right, real_inner_self_eq_norm_sq] using hbound z hz v)
    hx hy
  simp only [smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
    real_inner_self_eq_norm_sq] at hle
  linarith

private lemma isSymmetric_fderiv_gradient {H : E → ℝ} {z : E} (hH : ContDiffAt ℝ 2 H z) :
    ((fderiv ℝ (gradient H) z : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric :=
  TauCeti.isSymmetric_of_hasFDerivAt_gradient
    ((hH.eventually (by decide)).mono fun _ hw ↦ hw.differentiableAt (by decide))
    ((hH.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt

/-- **Gradient Lipschitz bound from a two-sided Hessian bound**: on an open convex set `U` where
`H` is `C²`, if `0 ≤ M` and `|⟪v, fderiv ℝ (gradient H) z v⟫_ℝ| ≤ M * ‖v‖ ^ 2` for all `z ∈ U`
and `v : E`, then `‖gradient H x - gradient H y‖ ≤ M * ‖x - y‖` for all `x, y ∈ U`. -/
theorem norm_gradient_sub_le_of_hessian_le {U : Set E} (hU : IsOpen U) (hU_conv : Convex ℝ U)
    {H : E → ℝ} (hH : ContDiffOn ℝ 2 H U) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ z ∈ U, ∀ v : E, |⟪v, fderiv ℝ (gradient H) z v⟫_ℝ| ≤ M * ‖v‖ ^ 2)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    ‖gradient H x - gradient H y‖ ≤ M * ‖x - y‖ :=
  hU_conv.norm_image_sub_le_of_norm_fderivWithin_le
    (fun z hz ↦ (((hH.contDiffAt (hU.mem_nhds hz)).gradient_right (m := 1) le_rfl).differentiableAt
      one_ne_zero).differentiableWithinAt)
    (fun z hz ↦ by
      rw [fderivWithin_of_isOpen hU hz]
      exact opNorm_le_of_symmetric_quad_bound
        (isSymmetric_fderiv_gradient (hH.contDiffAt (hU.mem_nhds hz))) hM (hbound z hz))
    hy hx

/-- **Strong monotonicity of the gradient from a Hessian lower bound**: on an open convex set `U`
where `H` is `C²`, if `μ * ‖v‖ ^ 2 ≤ ⟪v, fderiv ℝ (gradient H) z v⟫_ℝ` for all `z ∈ U` and `v : E`,
then `μ * ‖x - y‖ ^ 2 ≤ ⟪gradient H x - gradient H y, x - y⟫_ℝ` for all `x, y ∈ U`. -/
theorem le_inner_gradient_sub_of_le_hessian {U : Set E} (hU : IsOpen U) (hU_conv : Convex ℝ U)
    {H : E → ℝ} (hH : ContDiffOn ℝ 2 H U) {μ : ℝ}
    (hbound : ∀ z ∈ U, ∀ v : E, μ * ‖v‖ ^ 2 ≤ ⟪v, fderiv ℝ (gradient H) z v⟫_ℝ)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    μ * ‖x - y‖ ^ 2 ≤ ⟪gradient H x - gradient H y, x - y⟫_ℝ := by
  have h1 := half_mul_norm_sq_le_bregmanDivergence_of_le_hessian hU hU_conv hH hbound hx hy
  have h2 := half_mul_norm_sq_le_bregmanDivergence_of_le_hessian hU hU_conv hH hbound hy hx
  rw [norm_sub_rev y x] at h2
  have hsymm := bregmanDivergence_add_symm H x y
  have hdx : DifferentiableAt ℝ H x := (hH.contDiffAt (hU.mem_nhds hx)).differentiableAt (by decide)
  have hdy : DifferentiableAt ℝ H y := (hH.contDiffAt (hU.mem_nhds hy)).differentiableAt (by decide)
  rw [hdx.hasGradientAt.hasFDerivAt.fderiv, hdy.hasGradientAt.hasFDerivAt.fderiv] at hsymm
  simp only [sub_apply, InnerProductSpace.toDual_apply_apply, ← inner_sub_left] at hsymm
  linarith

/-! ### Local `C²` inverse-Hessian duality -/

/-- On a shrunk ball around `u₀`, if `H` is `C²` at `u₀` with strictly positive Hessian
`P := fderiv ℝ (gradient H) u₀`, then for any `ε > 0` there is a radius `r_u > 0` on which `H` is
`C²`, `‖fderiv ℝ (gradient H) u - P‖ ≤ ε`, and
`(1 - ε) * ⟪v, P v⟫_ℝ ≤ ⟪v, fderiv ℝ (gradient H) u v⟫_ℝ ≤ (1 + ε) * ⟪v, P v⟫_ℝ`. -/
theorem exists_shrunk_dual_ball_comparable {H : E → ℝ} {u₀ : E}
    (hH : ContDiffAt ℝ 2 H u₀)
    (hP_pos : ∃ c > 0, ∀ v : E, c * ‖v‖ ^ 2 ≤ ⟪v, fderiv ℝ (gradient H) u₀ v⟫_ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r_u > 0, ∀ u ∈ Metric.ball u₀ r_u,
      ContDiffAt ℝ 2 H u ∧
        ‖fderiv ℝ (gradient H) u - fderiv ℝ (gradient H) u₀‖ ≤ ε ∧
        ∀ v : E,
          (1 - ε) * ⟪v, fderiv ℝ (gradient H) u₀ v⟫_ℝ ≤ ⟪v, fderiv ℝ (gradient H) u v⟫_ℝ ∧
          ⟪v, fderiv ℝ (gradient H) u v⟫_ℝ ≤ (1 + ε) * ⟪v, fderiv ℝ (gradient H) u₀ v⟫_ℝ := by
  obtain ⟨c, hc_pos, hc⟩ := hP_pos
  set P := fderiv ℝ (gradient H) u₀
  have hcont : ContinuousAt (fderiv ℝ (gradient H)) u₀ := hH.continuousAt_fderiv_gradient le_rfl
  set η : ℝ := min ε (ε * c)
  have hη_pos : 0 < η := lt_min hε (mul_pos hε hc_pos)
  have hev_norm : ∀ᶠ u in 𝓝 u₀, ‖fderiv ℝ (gradient H) u - P‖ < η := by
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont η hη_pos
    exact Filter.eventually_of_mem (Metric.ball_mem_nhds u₀ hδ_pos) fun u hu ↦ by
      simpa [dist_eq_norm, P] using hδ hu
  obtain ⟨r_u, hr_u_pos, hr_u⟩ :=
    Metric.eventually_nhds_iff_ball.mp ((hH.eventually (by decide)).and hev_norm)
  refine ⟨r_u, hr_u_pos, fun u hu ↦ ?_⟩
  obtain ⟨hu_c2, hu_norm⟩ := hr_u u hu
  refine ⟨hu_c2, le_trans hu_norm.le (min_le_left _ _), fun v ↦ ?_⟩
  have hdiff : |⟪v, fderiv ℝ (gradient H) u v⟫_ℝ - ⟪v, P v⟫_ℝ| ≤ ε * ⟪v, P v⟫_ℝ :=
    (abs_inner_sub_le_opNorm _ _ v).trans <|
      (mul_le_mul_of_nonneg_right (le_trans hu_norm.le (min_le_right _ _)) (sq_nonneg _)).trans <|
        by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hc v) hε.le
  obtain ⟨hlo, hhi⟩ := abs_le.mp hdiff
  exact ⟨by linarith, by linarith⟩

/-- **Local `C²` inverse-Hessian duality**: on a finite-dimensional real inner product space, if
`ω` is `C²` at `x₀` with strictly positive Hessian `P₀ := fderiv ℝ (gradient ω) x₀` (automatically
symmetric by Schwarz's theorem), and `H` is differentiable near `u₀ = gradient ω x₀` with
`gradient H (gradient ω x) = x` near `x₀`, then `H` is `C²` at `u₀`, `fderiv ℝ (gradient H) u₀`
is the two-sided inverse of `P₀`, is symmetric, and is strictly positive. -/
theorem contDiffAt_two_of_local_inverse_gradient [FiniteDimensional ℝ E] {ω H : E → ℝ}
    {x₀ u₀ : E} (hu₀ : u₀ = gradient ω x₀) (hω : ContDiffAt ℝ 2 ω x₀)
    (hP₀_pos : ∃ μ₀ > 0, ∀ v : E, μ₀ * ‖v‖ ^ 2 ≤ ⟪v, fderiv ℝ (gradient ω) x₀ v⟫_ℝ)
    (hH_diff : ∀ᶠ u in 𝓝 u₀, DifferentiableAt ℝ H u)
    (hleft : ∀ᶠ x in 𝓝 x₀, gradient H (gradient ω x) = x) :
    ContDiffAt ℝ 2 H u₀ ∧
      (fderiv ℝ (gradient H) u₀).comp (fderiv ℝ (gradient ω) x₀) =
        ContinuousLinearMap.id ℝ E ∧
      (fderiv ℝ (gradient ω) x₀).comp (fderiv ℝ (gradient H) u₀) =
        ContinuousLinearMap.id ℝ E ∧
      ((fderiv ℝ (gradient H) u₀ : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric ∧
      ∃ c > 0, ∀ v : E, c * ‖v‖ ^ 2 ≤ ⟪v, fderiv ℝ (gradient H) u₀ v⟫_ℝ := by
  obtain ⟨μ₀, hμ₀_pos, hμ₀⟩ := hP₀_pos
  set P₀ : E →L[ℝ] E := fderiv ℝ (gradient ω) x₀
  have hgrad_c1 : ContDiffAt ℝ 1 (gradient ω) x₀ := hω.gradient_right (m := 1) le_rfl
  have hP₀_symm : (P₀ : E →ₗ[ℝ] E).IsSymmetric :=
    TauCeti.isSymmetric_of_hasFDerivAt_gradient
      ((hω.eventually (by decide)).mono fun _ hx ↦ hx.differentiableAt (by decide))
      (hgrad_c1.differentiableAt one_ne_zero).hasFDerivAt
  have hP₀_inj : Function.Injective (P₀ : E →ₗ[ℝ] E) := by
    intro v₁ v₂ hv
    have h0 : P₀ (v₁ - v₂) = 0 := by rw [map_sub, sub_eq_zero]; exact hv
    have hle := hμ₀ (v₁ - v₂)
    rw [h0, inner_zero_right] at hle
    have hsq0 : ‖v₁ - v₂‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hle hμ₀_pos) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
  let e : E ≃L[ℝ] E :=
    (LinearEquiv.ofInjectiveEndo (P₀ : E →ₗ[ℝ] E) hP₀_inj).toContinuousLinearEquiv
  have he_coe : (e : E →L[ℝ] E) = P₀ := by ext v; rfl
  have hgrad_fderiv : HasFDerivAt (gradient ω) (e : E →L[ℝ] E) x₀ := by
    rw [he_coe]; exact (hgrad_c1.differentiableAt one_ne_zero).hasFDerivAt
  have hstrict : HasStrictFDerivAt (gradient ω) (e : E →L[ℝ] E) x₀ :=
    hgrad_c1.hasStrictFDerivAt hgrad_fderiv one_ne_zero
  have hgH_c1 : ContDiffAt ℝ 1 (gradient H) u₀ :=
    (hu₀ ▸ hgrad_c1.to_localInverse hgrad_fderiv one_ne_zero).congr_of_eventuallyEq
      (hu₀ ▸ hstrict.localInverse_unique hleft)
  have hH_c2 : ContDiffAt ℝ 2 H u₀ := by
    let toDualCLM : E →L[ℝ] StrongDual ℝ E :=
      (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
    have h2 : ContDiffAt ℝ ((1 : ℕ) + 1) H u₀ := by
      rw [contDiffAt_succ_iff_hasFDerivAt]
      refine ⟨fun u ↦ toDualCLM (gradient H u), ?_, toDualCLM.contDiff.contDiffAt.comp u₀ hgH_c1⟩
      obtain ⟨U, hU_nhds, hU_diff⟩ := Filter.eventually_iff_exists_mem.mp hH_diff
      exact ⟨U, hU_nhds, fun u hu ↦ (hU_diff u hu).hasGradientAt.hasFDerivAt⟩
    convert h2 using 1
    norm_num
  have hQ₀_eq : fderiv ℝ (gradient H) u₀ = (e.symm : E →L[ℝ] E) :=
    (hu₀ ▸ hstrict.to_local_left_inverse hleft).hasFDerivAt.fderiv
  have hcomp_left : (fderiv ℝ (gradient H) u₀).comp P₀ = ContinuousLinearMap.id ℝ E := by
    rw [hQ₀_eq, ← he_coe]; ext v; simp
  have hcomp_right : P₀.comp (fderiv ℝ (gradient H) u₀) = ContinuousLinearMap.id ℝ E := by
    rw [hQ₀_eq, ← he_coe]; ext v; simp
  have hQ₀_symm : ((fderiv ℝ (gradient H) u₀ : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric := by
    intro v w
    have hv : P₀ (fderiv ℝ (gradient H) u₀ v) = v := by
      simpa using DFunLike.congr_fun hcomp_right v
    have hw : P₀ (fderiv ℝ (gradient H) u₀ w) = w := by
      simpa using DFunLike.congr_fun hcomp_right w
    calc
      ⟪fderiv ℝ (gradient H) u₀ v, w⟫_ℝ
          = ⟪fderiv ℝ (gradient H) u₀ v, P₀ (fderiv ℝ (gradient H) u₀ w)⟫_ℝ := by rw [hw]
      _ = ⟪P₀ (fderiv ℝ (gradient H) u₀ v), fderiv ℝ (gradient H) u₀ w⟫_ℝ := (hP₀_symm _ _).symm
      _ = ⟪v, fderiv ℝ (gradient H) u₀ w⟫_ℝ := by rw [hv]
  have hQ₀_pos : ∃ c > 0, ∀ v : E, c * ‖v‖ ^ 2 ≤ ⟪v, fderiv ℝ (gradient H) u₀ v⟫_ℝ := by
    set M₀ : ℝ := ‖P₀‖ + 1
    have hM₀_pos : 0 < M₀ := by positivity
    refine ⟨M₀⁻¹, by positivity, fun v ↦ (inverse_spectral_bounds hμ₀_pos hM₀_pos hP₀_symm
      hcomp_right hμ₀ (fun w ↦ by
        have h1 : ⟪w, P₀ w⟫_ℝ ≤ ‖P₀‖ * ‖w‖ ^ 2 :=
          (real_inner_le_norm _ _).trans
            ((mul_le_mul_of_nonneg_left (P₀.le_opNorm w) (norm_nonneg w)).trans_eq (by ring))
        have hM₀ : ‖P₀‖ * ‖w‖ ^ 2 ≤ M₀ * ‖w‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        exact h1.trans hM₀) v).1⟩
  exact ⟨hH_c2, hcomp_left, hcomp_right, hQ₀_symm, hQ₀_pos⟩

/-- **Neighborhood $C^2$ regularity and inverse-Hessian identity for Legendre conjugates**: if
$\omega \in \Gamma_0(E)$ is Legendre and supercoercive on a finite-dimensional real inner product
space $E$, $x_0 \in \mathrm{int}(\mathrm{dom}\,\omega)$, $\omega$ is $C^2$ at $x_0$, and
$\nabla^2\omega(x_0) \succ 0$, then there is an open neighborhood $V_0$ of
$u_0 := \nabla\omega(x_0)$ on which `legendreConj ω` is $C^2$,
$\nabla^2(\omega^\star)(u)$ and $\nabla^2\omega(\nabla\omega^\star(u))$ are two-sided inverses for
every $u \in V_0$, and $\nabla^2(\omega^\star)(u_0)$ is the two-sided inverse of
$\nabla^2\omega(x_0)$. -/
theorem exists_nhds_contDiffAt_fderiv_gradient_legendreConj [FiniteDimensional ℝ E]
    {ω : E → EReal} (hω : VariationalAnalysis.InGamma0 ω)
    (hleg : VariationalAnalysis.IsLegendre ω)
    (hsup : VariationalAnalysis.IsSupercoercive ω) {x₀ : E}
    (hx₀ : x₀ ∈ interior {z : E | ω z ≠ ⊤})
    (hω_c2 : ContDiffAt ℝ 2 (fun z ↦ (ω z).toReal) x₀)
    (hQ_pos : ∃ μ₀ > 0, ∀ v : E,
      μ₀ * ‖v‖ ^ 2 ≤ ⟪v, fderiv ℝ (fun z ↦ gradient (fun w ↦ (ω w).toReal) z) x₀ v⟫_ℝ) :
    ∃ V₀ : Set E, IsOpen V₀ ∧ gradient (fun z ↦ (ω z).toReal) x₀ ∈ V₀ ∧
      ContDiffOn ℝ 2 (legendreConj ω) V₀ ∧
      (∀ u ∈ V₀,
        (fderiv ℝ (gradient (legendreConj ω)) u).comp
          (fderiv ℝ (fun z ↦ gradient (fun w ↦ (ω w).toReal) z) (gradient (legendreConj ω) u)) =
            ContinuousLinearMap.id ℝ E ∧
        (fderiv ℝ (fun z ↦ gradient (fun w ↦ (ω w).toReal) z) (gradient (legendreConj ω) u)).comp
          (fderiv ℝ (gradient (legendreConj ω)) u) =
            ContinuousLinearMap.id ℝ E) ∧
      ((fderiv ℝ (gradient (legendreConj ω)) (gradient (fun z ↦ (ω z).toReal) x₀)).comp
        (fderiv ℝ (fun z ↦ gradient (fun w ↦ (ω w).toReal) z) x₀) =
          ContinuousLinearMap.id ℝ E ∧
      (fderiv ℝ (fun z ↦ gradient (fun w ↦ (ω w).toReal) z) x₀).comp
        (fderiv ℝ (gradient (legendreConj ω)) (gradient (fun z ↦ (ω z).toReal) x₀)) =
          ContinuousLinearMap.id ℝ E) := by
  set u₀ : E := gradient (fun z ↦ (ω z).toReal) x₀
  have hH_diff : Differentiable ℝ (legendreConj ω) :=
    differentiable_legendreConj_of_isLegendre hω hleg hsup
  have hleft : ∀ᶠ x in 𝓝 x₀,
      gradient (legendreConj ω) (gradient (fun z ↦ (ω z).toReal) x) = x := by
    filter_upwards [isOpen_interior.mem_nhds hx₀] with x hx
    exact gradient_legendreConj_comp_gradient hω hleg hsup hx
  obtain ⟨hH_c2, hcomp_left₀, hcomp_right₀, _, _⟩ :=
    contDiffAt_two_of_local_inverse_gradient rfl hω_c2 hQ_pos
      (Eventually.of_forall hH_diff) hleft
  have hcont_conj : Continuous (gradient (legendreConj ω)) :=
    continuous_gradient_legendreConj_of_isLegendre hω hleg hsup
  have hmem_x₀ : gradient (legendreConj ω) u₀ = x₀ :=
    gradient_legendreConj_comp_gradient hω hleg hsup hx₀
  have hev_ω_c2 : ∀ᶠ u in 𝓝 u₀,
      ContDiffAt ℝ 2 (fun z ↦ (ω z).toReal) (gradient (legendreConj ω) u) :=
    hcont_conj.continuousAt.eventually (by rw [hmem_x₀]; exact hω_c2.eventually (by decide))
  have hev : ∀ᶠ u in 𝓝 u₀,
      ContDiffAt ℝ 2 (legendreConj ω) u ∧
      ContDiffAt ℝ 2 (fun z ↦ (ω z).toReal) (gradient (legendreConj ω) u) :=
    (hH_c2.eventually (by decide)).and hev_ω_c2
  obtain ⟨V₀, hV₀_sub, hV₀_open, hu₀_mem⟩ := eventually_nhds_iff.mp hev
  refine ⟨V₀, hV₀_open, hu₀_mem, fun u hu ↦ (hV₀_sub u hu).1.contDiffWithinAt,
    fun u hu ↦ ?_, hcomp_left₀, hcomp_right₀⟩
  obtain ⟨hu_H_c2, hu_ω_c2⟩ := hV₀_sub u hu
  have hgu_diff : DifferentiableAt ℝ (gradient (legendreConj ω)) u :=
    (hu_H_c2.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hω_gu_diff :
      DifferentiableAt ℝ (fun z ↦ gradient (fun w ↦ (ω w).toReal) z)
        (gradient (legendreConj ω) u) :=
    (hu_ω_c2.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hright_id : (fun v ↦ gradient (fun w ↦ (ω w).toReal) (gradient (legendreConj ω) v)) =
      id := funext (gradient_comp_gradient_legendreConj hω hleg hsup)
  have hcomp_R :
      (fderiv ℝ (fun z ↦ gradient (fun w ↦ (ω w).toReal) z) (gradient (legendreConj ω) u)).comp
        (fderiv ℝ (gradient (legendreConj ω)) u) = ContinuousLinearMap.id ℝ E := by
    have hc := hω_gu_diff.hasFDerivAt.comp u hgu_diff.hasFDerivAt
    have hc' : HasFDerivAt
        (fun v ↦ gradient (fun w ↦ (ω w).toReal) (gradient (legendreConj ω) v))
        ((fderiv ℝ (fun z ↦ gradient (fun w ↦ (ω w).toReal) z) (gradient (legendreConj ω) u)).comp
          (fderiv ℝ (gradient (legendreConj ω)) u)) u := hc
    rw [hright_id] at hc'
    exact hc'.unique (hasFDerivAt_id u)
  have hleft_id :
      (fun z ↦ gradient (legendreConj ω) (gradient (fun w ↦ (ω w).toReal) z)) =ᶠ[
        𝓝 (gradient (legendreConj ω) u)] id := by
    filter_upwards [isOpen_interior.mem_nhds (gradient_legendreConj_mem_interior hω hleg hsup u)]
      with z hz
    exact gradient_legendreConj_comp_gradient hω hleg hsup hz
  have hcomp_L :
      (fderiv ℝ (gradient (legendreConj ω)) u).comp
        (fderiv ℝ (fun z ↦ gradient (fun w ↦ (ω w).toReal) z) (gradient (legendreConj ω) u)) =
          ContinuousLinearMap.id ℝ E := by
    have hu_H_at_gu : ContDiffAt ℝ 2 (legendreConj ω)
        (gradient (fun z ↦ (ω z).toReal) (gradient (legendreConj ω) u)) := by
      rw [gradient_comp_gradient_legendreConj hω hleg hsup u]
      exact hu_H_c2
    have hgH_at_gu : DifferentiableAt ℝ (gradient (legendreConj ω))
        (gradient (fun z ↦ (ω z).toReal) (gradient (legendreConj ω) u)) :=
      (hu_H_at_gu.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have hc := hgH_at_gu.hasFDerivAt.comp (gradient (legendreConj ω) u) hω_gu_diff.hasFDerivAt
    rw [gradient_comp_gradient_legendreConj hω hleg hsup u] at hc
    exact (hc.congr_of_eventuallyEq hleft_id.symm).unique (hasFDerivAt_id _)
  exact ⟨hcomp_L, hcomp_R⟩

/-- **Local simultaneous primal/dual Hessian bounds**: under the hypotheses of
`contDiffAt_two_of_local_inverse_gradient` together with `gradient ω (gradient H u) = u` near `u₀`
and `gradient H u₀ = x₀`, for any `ε > 0` there exist `μ > 0`, `M > 0`, `r_x > 0`, and `r_u > 0`
such that on `Metric.ball x₀ r_x` the Hessian of `ω` is sandwiched between `μ` and `M`, while on
`Metric.ball u₀ r_u` the Hessian of `H` is sandwiched between `M⁻¹` and `μ⁻¹`, lies within operator
norm `ε` of `fderiv ℝ (gradient H) u₀`, and is `(1 ± ε)`-comparable to
`fderiv ℝ (gradient H) u₀`. -/
theorem exists_local_hessian_bounds_of_posDef [FiniteDimensional ℝ E] {ω H : E → ℝ}
    {x₀ u₀ : E} (hu₀ : u₀ = gradient ω x₀) (hω : ContDiffAt ℝ 2 ω x₀)
    (hP₀_pos : ∃ μ₀ > 0, ∀ v : E, μ₀ * ‖v‖ ^ 2 ≤ ⟪v, fderiv ℝ (gradient ω) x₀ v⟫_ℝ)
    (hH_diff : ∀ᶠ u in 𝓝 u₀, DifferentiableAt ℝ H u)
    (hH_u₀ : gradient H u₀ = x₀)
    (hright : ∀ᶠ u in 𝓝 u₀, gradient ω (gradient H u) = u)
    (hleft : ∀ᶠ x in 𝓝 x₀, gradient H (gradient ω x) = x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ μ > 0, ∃ M > 0, ∃ r_x > 0, ∃ r_u > 0,
      (∀ x ∈ Metric.ball x₀ r_x,
        ContDiffAt ℝ 2 ω x ∧
          ∀ v : E, μ * ‖v‖ ^ 2 ≤ ⟪v, fderiv ℝ (gradient ω) x v⟫_ℝ ∧
            ⟪v, fderiv ℝ (gradient ω) x v⟫_ℝ ≤ M * ‖v‖ ^ 2) ∧
      (∀ u ∈ Metric.ball u₀ r_u,
        ContDiffAt ℝ 2 H u ∧
          (∀ v : E, M⁻¹ * ‖v‖ ^ 2 ≤ ⟪v, fderiv ℝ (gradient H) u v⟫_ℝ ∧
            ⟪v, fderiv ℝ (gradient H) u v⟫_ℝ ≤ μ⁻¹ * ‖v‖ ^ 2) ∧
          ‖fderiv ℝ (gradient H) u - fderiv ℝ (gradient H) u₀‖ ≤ ε ∧
          ∀ v : E,
            (1 - ε) * ⟪v, fderiv ℝ (gradient H) u₀ v⟫_ℝ ≤ ⟪v, fderiv ℝ (gradient H) u v⟫_ℝ ∧
            ⟪v, fderiv ℝ (gradient H) u v⟫_ℝ ≤ (1 + ε) * ⟪v, fderiv ℝ (gradient H) u₀ v⟫_ℝ) := by
  obtain ⟨hH_c2, _, _, _, hQ₀_pos⟩ :=
    contDiffAt_two_of_local_inverse_gradient hu₀ hω hP₀_pos hH_diff hleft
  obtain ⟨μ₀, hμ₀_pos, hμ₀⟩ := hP₀_pos
  set P₀ := fderiv ℝ (gradient ω) x₀
  set μ : ℝ := μ₀ / 2
  set M : ℝ := ‖P₀‖ + μ₀ / 2 + 1
  have hμ_pos : 0 < μ := half_pos hμ₀_pos
  have hM_pos : 0 < M := by positivity
  have hev_ω : ∀ᶠ x in 𝓝 x₀,
      ContDiffAt ℝ 2 ω x ∧ ‖fderiv ℝ (gradient ω) x - P₀‖ < μ₀ / 2 := by
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
      (hω.continuousAt_fderiv_gradient le_rfl) (μ₀ / 2) (half_pos hμ₀_pos)
    exact (hω.eventually (by decide)).and
      (Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ hδ_pos) fun x hx ↦ by
        simpa [dist_eq_norm, P₀] using hδ hx)
  obtain ⟨r_x, hr_x_pos, hr_x⟩ := Metric.eventually_nhds_iff_ball.mp hev_ω
  have hprimal : ∀ x ∈ Metric.ball x₀ r_x,
      ContDiffAt ℝ 2 ω x ∧
        ∀ v : E, μ * ‖v‖ ^ 2 ≤ ⟪v, fderiv ℝ (gradient ω) x v⟫_ℝ ∧
          ⟪v, fderiv ℝ (gradient ω) x v⟫_ℝ ≤ M * ‖v‖ ^ 2 := by
    intro x hx
    obtain ⟨hx_c2, hx_norm⟩ := hr_x x hx
    refine ⟨hx_c2, fun v ↦ ?_⟩
    have hdiff : |⟪v, fderiv ℝ (gradient ω) x v⟫_ℝ - ⟪v, P₀ v⟫_ℝ| ≤ (μ₀ / 2) * ‖v‖ ^ 2 :=
      (abs_inner_sub_le_opNorm _ _ v).trans (mul_le_mul_of_nonneg_right hx_norm.le (sq_nonneg _))
    have hP₀v_up : ⟪v, P₀ v⟫_ℝ ≤ ‖P₀‖ * ‖v‖ ^ 2 :=
      (real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (P₀.le_opNorm v) (norm_nonneg v)).trans_eq (by ring))
    obtain ⟨hlo, hhi⟩ := abs_le.mp hdiff
    have hlow_res : μ * ‖v‖ ^ 2 ≤ ⟪v, fderiv ℝ (gradient ω) x v⟫_ℝ := by
      have h2 : μ₀ * ‖v‖ ^ 2 - (μ₀ / 2) * ‖v‖ ^ 2 = μ * ‖v‖ ^ 2 := by simp only [μ]; ring
      linarith [hμ₀ v]
    have hup_res : ⟪v, fderiv ℝ (gradient ω) x v⟫_ℝ ≤ M * ‖v‖ ^ 2 := by
      have hM_eq : M * ‖v‖ ^ 2 = (‖P₀‖ + μ₀ / 2 + 1) * ‖v‖ ^ 2 := rfl
      nlinarith [sq_nonneg ‖v‖]
    exact ⟨hlow_res, hup_res⟩
  obtain ⟨r_c, hr_c_pos, hr_c⟩ := exists_shrunk_dual_ball_comparable hH_c2 hQ₀_pos hε
  have hH_cont : ContinuousAt (gradient H) u₀ :=
    (hH_c2.gradient_right (m := 1) le_rfl).continuousAt
  have hmem_ball_x : ∀ᶠ u in 𝓝 u₀, gradient H u ∈ Metric.ball x₀ r_x :=
    hH_cont.eventually (by rw [hH_u₀]; exact Metric.ball_mem_nhds x₀ hr_x_pos)
  have hev_dual : ∀ᶠ u in 𝓝 u₀,
      u ∈ Metric.ball u₀ r_c ∧ gradient H u ∈ Metric.ball x₀ r_x ∧
        DifferentiableAt ℝ (gradient H) u ∧ (∀ᶠ u' in 𝓝 u, gradient ω (gradient H u') = u') :=
    (Filter.eventually_of_mem (Metric.ball_mem_nhds u₀ hr_c_pos) fun _ h ↦ h).and
      (hmem_ball_x.and
        ((hH_c2.eventually_differentiableAt_gradient le_rfl).and
          (eventually_eventually_nhds.mpr hright)))
  obtain ⟨r_u, hr_u_pos, hr_u⟩ := Metric.eventually_nhds_iff_ball.mp hev_dual
  refine ⟨μ, hμ_pos, M, hM_pos, r_x, hr_x_pos, r_u, hr_u_pos, hprimal, fun u hu ↦ ?_⟩
  obtain ⟨hu_rc, hgu_rx, hgu_diff, hright_u⟩ := hr_u u hu
  obtain ⟨hu_c2, hu_norm, hu_comp⟩ := hr_c u hu_rc
  obtain ⟨hω_gu_c2, hω_gu_bds⟩ := hprimal (gradient H u) hgu_rx
  have hω_gu_diff : DifferentiableAt ℝ (gradient ω) (gradient H u) :=
    (hω_gu_c2.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hchain :
      (fderiv ℝ (gradient ω) (gradient H u)).comp (fderiv ℝ (gradient H) u) =
        ContinuousLinearMap.id ℝ E := by
    have hcomp_deriv := hω_gu_diff.hasFDerivAt.comp u hgu_diff.hasFDerivAt
    exact (hcomp_deriv.congr_of_eventuallyEq (hright_u.mono fun _ h ↦ h.symm)).unique
      (hasFDerivAt_id u)
  have hω_gu_symm :
      ((fderiv ℝ (gradient ω) (gradient H u) : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric :=
    TauCeti.isSymmetric_of_hasFDerivAt_gradient
      ((hω_gu_c2.eventually (by decide)).mono fun _ hz ↦ hz.differentiableAt (by decide))
      hω_gu_diff.hasFDerivAt
  have hdual_bds := inverse_spectral_bounds hμ_pos hM_pos hω_gu_symm hchain
    (fun v ↦ (hω_gu_bds v).1) (fun v ↦ (hω_gu_bds v).2)
  exact ⟨hu_c2, hdual_bds, hu_norm, hu_comp⟩

/-! ### Nontrivial witnesses -/

/-- **Positive nontrivial witness**: on any real Hilbert space, the quadratic potential
`x ↦ (1 / 2) * ‖x‖ ^ 2` is `1`-relatively smooth with respect to itself on `Set.univ`. -/
theorem isRelSmoothOn_half_norm_sq :
    IsRelSmoothOn (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) Set.univ 1
      (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) :=
  _root_.Optimization.isRelativelySmoothOn_self_one Set.univ _

end HilbertSpace

/-- **Sharpness witness**: on `ℝ`, `x ↦ (1 / 2) * x ^ 2` is not `L`-relatively smooth with
respect to itself on `Set.univ` for any `L < 1` (in particular for `L ∈ [0, 1)`). -/
theorem not_isRelSmoothOn_half_norm_sq_of_lt_one {L : ℝ} (hL : L < 1) :
    ¬ IsRelSmoothOn (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) Set.univ L
      (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) := by
  intro hrel
  have hle := hrel.bregmanDivergence_le (Set.mem_univ (1 : ℝ)) (Set.mem_univ (0 : ℝ)) (by fun_prop)
  have hhalf_eq : (fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2) = fun z : ℝ ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
    ext z; rw [Real.norm_eq_abs, sq_abs]
  rw [hhalf_eq, bregmanDivergence_half_norm_sq] at hle
  norm_num at hle
  linarith

/-- **Negative nontrivial witness**: the quartic potential `x ↦ x ^ 4` on `ℝ` is not
`L`-relatively smooth with respect to `x ↦ x ^ 2 / 2` on `Set.univ` for any `L : ℝ`. -/
theorem not_isRelSmoothOn_pow_four_half_sq (L : ℝ) :
    ¬ IsRelSmoothOn (fun x : ℝ ↦ x ^ 2 / 2) Set.univ L (fun x : ℝ ↦ x ^ 4) := by
  intro hrel
  have hhalf : (fun x : ℝ ↦ x ^ 2 / 2) = fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2 := by ext x; ring
  exact _root_.Optimization.not_isRelativelySmoothOn_pow_four_half_sq L (hhalf ▸ hrel)

/-- **Negative nontrivial witness (`1/4 * x ^ 4` vs `1/2 * x ^ 2`)**: on `ℝ`, the quartic potential
`x ↦ (1 / 4) * x ^ 4` is not `L`-relatively smooth with respect to `x ↦ (1 / 2) * x ^ 2` on
`Set.univ` for any `L : ℝ`. -/
theorem not_isRelSmoothOn_quartic_half_sq (L : ℝ) :
    ¬ IsRelSmoothOn (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) Set.univ L
      (fun x : ℝ ↦ (1 / 4 : ℝ) * x ^ 4) := by
  intro hrel
  have h4 : _root_.Optimization.IsRelativelySmoothOn (Set.univ : Set ℝ) (4 * L)
      (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) (fun x : ℝ ↦ x ^ 4) := by
    simpa [mul_assoc] using
      _root_.Optimization.IsRelativelySmoothOn.const_mul hrel (by norm_num : (0 : ℝ) ≤ 4)
  exact _root_.Optimization.not_isRelativelySmoothOn_pow_four_half_sq (4 * L) h4

private lemma strictConvexOn_quarticReg_real :
    StrictConvexOn ℝ Set.univ (fun x : ℝ ↦ (1 / 4 : ℝ) * x ^ 4 + (1 / 2 : ℝ) * x ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hdiff_pos : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
  have hquad' : (a * x + b * y) ^ 2 < a * x ^ 2 + b * y ^ 2 := by
    have : (a * x + b * y) ^ 2 + a * b * (x - y) ^ 2 = a * x ^ 2 + b * y ^ 2 := by
      have h1 : a = 1 - b := by linarith
      subst h1; ring
    nlinarith [mul_pos ha hb]
  have hpow4 : (a * x + b * y) ^ 4 ≤ a * x ^ 4 + b * y ^ 4 := by
    have hsq_le : ((a * x + b * y) ^ 2) ^ 2 ≤ (a * x ^ 2 + b * y ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) hquad'.le 2
    have hcs : (a * x ^ 2 + b * y ^ 2) ^ 2 ≤ a * x ^ 4 + b * y ^ 4 := by
      have h1 : a = 1 - b := by linarith
      have : a * x ^ 4 + b * y ^ 4 - (a * x ^ 2 + b * y ^ 2) ^ 2 =
          a * b * (x ^ 2 - y ^ 2) ^ 2 := by subst h1; ring
      nlinarith [mul_pos ha hb, sq_nonneg (x ^ 2 - y ^ 2)]
    linarith [show ((a * x + b * y) ^ 2) ^ 2 = (a * x + b * y) ^ 4 by ring]
  linarith

/-- The regularized quartic kernel $\omega_{\mathrm{q}}(x) := \frac{1}{4} x^4 + \frac{1}{2} x^2$
on $\mathbb{R}$ belongs to $\Gamma_0(\mathbb{R})$. -/
theorem inGamma0_quarticReg :
    VariationalAnalysis.InGamma0
      (fun x : ℝ ↦ (((1 / 4 : ℝ) * x ^ 4 + (1 / 2 : ℝ) * x ^ 2 : ℝ) : EReal)) := by
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩, ?_, ?_⟩
  · exact EReal.continuous_coe_iff.mpr (by fun_prop) |>.lowerSemicontinuous
  · intro ⟨x, r⟩ hx ⟨y, s⟩ hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
      EReal.coe_le_coe_iff] at hx hy ⊢
    have hconv := strictConvexOn_quarticReg_real.convexOn.2 (Set.mem_univ x) (Set.mem_univ y)
      ha hb hab
    simp only [smul_eq_mul] at hconv
    nlinarith

/-- The regularized quartic kernel $\omega_{\mathrm{q}}(x) := \frac{1}{4} x^4 + \frac{1}{2} x^2$
on $\mathbb{R}$ is supercoercive. -/
theorem isSupercoercive_quarticReg :
    VariationalAnalysis.IsSupercoercive
      (fun x : ℝ ↦ (((1 / 4 : ℝ) * x ^ 4 + (1 / 2 : ℝ) * x ^ 2 : ℝ) : EReal)) := by
  intro M
  refine ⟨max (2 * M) 0, fun x hx ↦ ?_⟩
  rw [Real.norm_eq_abs] at hx
  change ((M * ‖x‖ : ℝ) : EReal) ≤ (((1 / 4 : ℝ) * x ^ 4 + (1 / 2 : ℝ) * x ^ 2 : ℝ) : EReal)
  rw [EReal.coe_le_coe_iff, Real.norm_eq_abs]
  have hx4 : 0 ≤ (1 / 4 : ℝ) * x ^ 4 := by positivity
  have hquad : M * |x| ≤ (1 / 2 : ℝ) * x ^ 2 := by
    rw [← sq_abs x]
    nlinarith [(le_max_right (2 * M) 0).trans hx, (le_max_left (2 * M) 0).trans hx]
  linarith

private lemma eq_gradient_of_mem_subdifferential_real {ω : ℝ → EReal} {x g : ℝ}
    (hdiff : DifferentiableAt ℝ (fun z : ℝ ↦ (ω z).toReal) x)
    (hfin : ∀ z : ℝ, ω z ≠ ⊤) (hg : g ∈ TauCeti.subdifferential (innerₗ ℝ) ω x) :
    g = gradient (fun z : ℝ ↦ (ω z).toReal) x := by
  have hd : HasDerivAt (fun z : ℝ ↦ (ω z).toReal) (gradient (fun z : ℝ ↦ (ω z).toReal) x) x := by
    simpa using hdiff.hasGradientAt.hasDerivAt
  have hge : ∀ t : ℝ, 0 < t → g ≤ t⁻¹ * ((ω (x + t)).toReal - (ω x).toReal) := fun t ht ↦ by
    have h1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ ℝ) hg (hfin (x + t))
    simp only [innerₗ_apply_apply, add_sub_cancel_left, RCLike.inner_apply, conj_trivial] at h1
    rw [le_inv_mul_iff₀ ht]; linarith
  have hle : ∀ t : ℝ, t < 0 → t⁻¹ * ((ω (x + t)).toReal - (ω x).toReal) ≤ g := fun t ht ↦ by
    have h1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ ℝ) hg (hfin (x + t))
    simp only [innerₗ_apply_apply, add_sub_cancel_left, RCLike.inner_apply, conj_trivial] at h1
    have hnt : 0 < -t := neg_pos.mpr ht
    have hneg : (-t)⁻¹ * ((ω x).toReal - (ω (x + t)).toReal) ≤ g := by
      rw [inv_mul_le_iff₀ hnt]; linarith
    have heq : t⁻¹ * ((ω (x + t)).toReal - (ω x).toReal) =
        (-t)⁻¹ * ((ω x).toReal - (ω (x + t)).toReal) := by
      rw [inv_neg]; ring
    rwa [heq]
  have hlim_r : Tendsto (fun t : ℝ ↦ t⁻¹ * ((ω (x + t)).toReal - (ω x).toReal))
      (𝓝[>] 0) (𝓝 (gradient (fun z : ℝ ↦ (ω z).toReal) x)) := by
    simpa [slope_def_field, div_eq_inv_mul] using hd.tendsto_slope_zero_right
  have hlim_l : Tendsto (fun t : ℝ ↦ t⁻¹ * ((ω (x + t)).toReal - (ω x).toReal))
      (𝓝[<] 0) (𝓝 (gradient (fun z : ℝ ↦ (ω z).toReal) x)) := by
    simpa [slope_def_field, div_eq_inv_mul] using hd.tendsto_slope_zero_left
  exact le_antisymm
    (ge_of_tendsto hlim_r (Filter.eventually_of_mem self_mem_nhdsWithin hge))
    (le_of_tendsto hlim_l (Filter.eventually_of_mem self_mem_nhdsWithin hle))

/-- The regularized quartic kernel $\omega_{\mathrm{q}}(x) := \frac{1}{4} x^4 + \frac{1}{2} x^2$
on $\mathbb{R}$ is Legendre. -/
theorem isLegendre_quarticReg :
    VariationalAnalysis.IsLegendre
      (fun x : ℝ ↦ (((1 / 4 : ℝ) * x ^ 4 + (1 / 2 : ℝ) * x ^ 2 : ℝ) : EReal)) := by
  set ωq : ℝ → EReal := fun x : ℝ ↦ (((1 / 4 : ℝ) * x ^ 4 + (1 / 2 : ℝ) * x ^ 2 : ℝ) : EReal)
  have hωq_g0 : VariationalAnalysis.InGamma0 ωq := inGamma0_quarticReg
  have hess : VariationalAnalysis.IsEssentiallySmooth ωq := by
    refine ⟨?_, fun x g₁ hg₁ g₂ hg₂ ↦ ?_⟩
    · rw [eq_univ_of_forall (s := {x : ℝ | ωq x ≠ ⊤}) (fun _ ↦ EReal.coe_ne_top _),
        interior_univ]
      exact ⟨0, Set.mem_univ 0⟩
    · have hdiff : DifferentiableAt ℝ (fun z : ℝ ↦ (ωq z).toReal) x := by
        simp only [ωq, EReal.toReal_coe]; fun_prop
      exact (eq_gradient_of_mem_subdifferential_real hdiff (fun _ ↦ EReal.coe_ne_top _) hg₁).trans
        (eq_gradient_of_mem_subdifferential_real hdiff (fun _ ↦ EReal.coe_ne_top _) hg₂).symm
  have hesc : VariationalAnalysis.IsEssentiallyStrictlyConvex ωq := by
    rw [hωq_g0.isEssentiallyStrictlyConvex_iff_isSetStrictlyMonotone_subdifferential,
      hωq_g0.isSetStrictlyMonotone_subdifferential_iff_forall_strictConvexOn]
    intro s hs _
    have heq : (fun x : ℝ ↦ (ωq x).toReal) =
        fun x : ℝ ↦ (1 / 4 : ℝ) * x ^ 4 + (1 / 2 : ℝ) * x ^ 2 := by
      ext x; exact EReal.toReal_coe _
    rw [heq]
    exact ⟨hs, fun x _ y _ hxy a b ha hb hab ↦
      strictConvexOn_quarticReg_real.2 (Set.mem_univ x) (Set.mem_univ y) hxy ha hb hab⟩
  exact ⟨hess, hesc⟩

/-- **Positive separation witness**: on `ℝ`, the quartic objective `x ↦ (1 / 4) * x ^ 4` is
`1`-relatively smooth with respect to `ω_q(x) := (1 / 4) * x ^ 4 + (1 / 2) * x ^ 2` on
`Set.univ`. -/
theorem isRelSmoothOn_quartic_quarticReg :
    IsRelSmoothOn (fun x : ℝ ↦ (1 / 4 : ℝ) * x ^ 4 + (1 / 2 : ℝ) * x ^ 2) Set.univ 1
      (fun x : ℝ ↦ (1 / 4 : ℝ) * x ^ 4) := by
  rw [isRelSmoothOn_iff_convexOn_sub convex_univ (fun _ _ ↦ by fun_prop) (fun _ _ ↦ by fun_prop)]
  have heq : (fun x : ℝ ↦ 1 * ((1 / 4 : ℝ) * x ^ 4 + (1 / 2 : ℝ) * x ^ 2) -
      (1 / 4 : ℝ) * x ^ 4) = fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2 := by
    ext x; ring
  rw [heq]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have h1 : a = 1 - b := by linarith
  have hdiff : a * ((1 / 2 : ℝ) * x ^ 2) + b * ((1 / 2 : ℝ) * y ^ 2) -
      (1 / 2 : ℝ) * (a * x + b * y) ^ 2 = (1 / 2 : ℝ) * a * b * (x - y) ^ 2 := by
    subst h1; ring
  nlinarith [mul_nonneg ha hb, sq_nonneg (x - y)]

end PaperLib.Optimization
