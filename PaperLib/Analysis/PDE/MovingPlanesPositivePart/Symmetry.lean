/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.HopfLemma
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Gidas–Ni–Nirenberg Moving-Planes Symmetry for Positive-Part Elliptic Equations

Every strictly positive decaying $C^2$ solution $\varphi : \mathbb{R}^N \to \mathbb{R}$ ($N \ge 1$,
$\lambda > 0$, $W > 0$) of $-\Delta \varphi + \varphi = \lambda (\varphi - W)_+$ is radially
symmetric and strictly decreasing about a unique global maximizer $y_0 \in \mathbb{R}^N$. Because
the positive-part nonlinearity vanishes on $\{\varphi \le W\}$, any negative interior local minimum
of a reflected difference $w_\mu(x) = \varphi(R_\mu x) - \varphi(x)$ must lie inside the compact
superlevel set $\{\varphi \ge W\}$. Combining this localization with the strong minimum principle
and Hopf's boundary-point lemma yields a $C^2$ strictly decreasing radial profile $w_{\mathrm{rad}}$
with $w_{\mathrm{rad}}'(0) = 0$, a unique threshold radius $a > 0$ where $w_{\mathrm{rad}}(a) = W$,
and the radial ODE on $(0, \infty)$.

## Main declarations

* `PDE.exists_radial_profile_of_laplacian_eq_posPart`: Gidas–Ni–Nirenberg radial symmetry,
  unique global maximizer, unique threshold radius $a > 0$, strict radial decrease, and radial ODE
  for positive decaying $C^2$ solutions of $-\Delta \varphi + \varphi = \lambda (\varphi - W)_+$.

## References

* Shanfa Lai, Guolin Qin, Weicheng Zhan, *Existence and Stability of the Lamb Dipoles for the
  Quasi-Geostrophic Shallow-Water Equations*, arXiv:2206.02174 (2022) (source licensed under CC
  BY 4.0).
-/

public section
noncomputable section

namespace PDE

open TauCeti
open Filter InnerProductSpace Laplacian Metric Set Topology
open scoped ContDiff InnerProductSpace Laplacian Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)

/-! ### Hyperplane reflections and global maximum -/

section Reflection

/-- Orthogonal reflection across the hyperplane orthogonal to a unit vector `e`. -/
private def reflectLinear {N : ℕ} (e : ℝ^[N]) (he : ‖e‖ = 1) :
    ℝ^[N] ≃ₗᵢ[ℝ] ℝ^[N] :=
  { toLinearEquiv :=
      { toFun := fun x ↦ x - (2 * ⟪x, e⟫_ℝ) • e
        invFun := fun x ↦ x - (2 * ⟪x, e⟫_ℝ) • e
        map_add' := fun x y ↦ by rw [inner_add_left, mul_add, add_smul]; abel
        map_smul' := fun c x ↦ by
          simp only [RingHom.id_apply, inner_smul_left, RCLike.conj_to_real, smul_sub, smul_smul]
          congr 2; ring
        left_inv := fun x ↦ by
          dsimp only
          rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, he,
            one_pow, mul_one,
            show 2 * (⟪x, e⟫_ℝ - 2 * ⟪x, e⟫_ℝ) = -(2 * ⟪x, e⟫_ℝ) by ring,
            neg_smul, sub_neg_eq_add, sub_add_cancel]
        right_inv := fun x ↦ by
          dsimp only
          rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, he,
            one_pow, mul_one,
            show 2 * (⟪x, e⟫_ℝ - 2 * ⟪x, e⟫_ℝ) = -(2 * ⟪x, e⟫_ℝ) by ring,
            neg_smul, sub_neg_eq_add, sub_add_cancel] }
    norm_map' := fun x ↦ by
      change ‖x - (2 * ⟪x, e⟫_ℝ) • e‖ = ‖x‖
      have hsq : ‖x - (2 * ⟪x, e⟫_ℝ) • e‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs]
        ring
      nlinarith [norm_nonneg (x - (2 * ⟪x, e⟫_ℝ) • e), norm_nonneg x] }

private lemma reflectLinear_apply {N : ℕ} (e : ℝ^[N]) (he : ‖e‖ = 1) (x : ℝ^[N]) :
    reflectLinear e he x = x - (2 * ⟪x, e⟫_ℝ) • e := rfl

/-- Affine reflection across the hyperplane `{x | ⟪x, e⟫ = μ}` for a unit vector `e`. -/
private def reflectPlane {N : ℕ} (e : ℝ^[N]) (μ : ℝ) (he : ‖e‖ = 1) :
    ℝ^[N] ≃ᵃⁱ[ℝ] ℝ^[N] :=
  (reflectLinear e he).toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.vaddConst ℝ ((2 * μ) • e))

private lemma reflectPlane_eq_linear_add {N : ℕ} (e : ℝ^[N]) (μ : ℝ) (he : ‖e‖ = 1) (x : ℝ^[N]) :
    reflectPlane e μ he x = (reflectLinear e he).toContinuousLinearMap x + (2 * μ) • e := by
  simp only [reflectPlane, AffineIsometryEquiv.coe_trans, Function.comp_apply,
    AffineIsometryEquiv.coe_vaddConst, LinearIsometryEquiv.coe_toAffineIsometryEquiv, vadd_eq_add]
  rfl

private lemma reflectPlane_apply {N : ℕ} (e : ℝ^[N]) (μ : ℝ) (he : ‖e‖ = 1) (x : ℝ^[N]) :
    reflectPlane e μ he x = x - (2 * (⟪x, e⟫_ℝ - μ)) • e := by
  rw [reflectPlane_eq_linear_add]
  change (x - (2 * ⟪x, e⟫_ℝ) • e) + (2 * μ) • e = x - (2 * (⟪x, e⟫_ℝ - μ)) • e
  rw [mul_sub, sub_smul]; abel

private lemma reflectPlane_involutive {N : ℕ} (e : ℝ^[N]) (μ : ℝ) (he : ‖e‖ = 1) (x : ℝ^[N]) :
    reflectPlane e μ he (reflectPlane e μ he x) = x := by
  rw [reflectPlane_apply, reflectPlane_apply, inner_sub_left, inner_smul_left,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, he, one_pow, mul_one,
    show 2 * (⟪x, e⟫_ℝ - 2 * (⟪x, e⟫_ℝ - μ) - μ) = -(2 * (⟪x, e⟫_ℝ - μ)) by ring,
    neg_smul, sub_neg_eq_add, sub_add_cancel]

private lemma inner_reflectPlane {N : ℕ} (e : ℝ^[N]) (μ : ℝ) (he : ‖e‖ = 1) (x : ℝ^[N]) :
    ⟪reflectPlane e μ he x, e⟫_ℝ = 2 * μ - ⟪x, e⟫_ℝ := by
  rw [reflectPlane_apply, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, he, one_pow, mul_one]; ring

private lemma reflectPlane_eq_self_of_inner_eq {N : ℕ} (e : ℝ^[N]) (μ : ℝ) (he : ‖e‖ = 1)
    {x : ℝ^[N]} (hx : ⟪x, e⟫_ℝ = μ) : reflectPlane e μ he x = x := by
  rw [reflectPlane_apply, hx, sub_self, mul_zero, zero_smul, sub_zero]

private lemma reflectPlane_comp_reflectPlane {N : ℕ} (e : ℝ^[N]) (μ₁ μ₂ : ℝ)
    (he : ‖e‖ = 1) (x : ℝ^[N]) :
    reflectPlane e μ₁ he (reflectPlane e μ₂ he x) = x + (2 * (μ₁ - μ₂)) • e := by
  rw [reflectPlane_apply, reflectPlane_apply, inner_sub_left, inner_smul_left,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, he, one_pow, mul_one,
    show 2 * (⟪x, e⟫_ℝ - 2 * (⟪x, e⟫_ℝ - μ₂) - μ₁) =
      -(2 * (⟪x, e⟫_ℝ - μ₂)) - 2 * (μ₁ - μ₂) by ring, sub_smul, neg_smul]; abel

private lemma contDiff_reflectPlane {N : ℕ} (e : ℝ^[N]) (μ : ℝ) (he : ‖e‖ = 1) :
    ContDiff ℝ 2 (reflectPlane e μ he : ℝ^[N] → ℝ^[N]) := by
  rw [show (reflectPlane e μ he : ℝ^[N] → ℝ^[N]) =
      fun x ↦ (reflectLinear e he).toContinuousLinearMap x + (2 * μ) • e from
    funext (reflectPlane_eq_linear_add e μ he)]
  exact (reflectLinear e he).toContinuousLinearMap.contDiff.add contDiff_const

private lemma hasFDerivAt_reflectPlane {N : ℕ} (e : ℝ^[N]) (μ : ℝ) (he : ‖e‖ = 1) (x : ℝ^[N]) :
    HasFDerivAt (reflectPlane e μ he : ℝ^[N] → ℝ^[N])
      (reflectLinear e he).toContinuousLinearMap x := by
  rw [show (reflectPlane e μ he : ℝ^[N] → ℝ^[N]) =
      fun z ↦ (reflectLinear e he).toContinuousLinearMap z + (2 * μ) • e from
    funext (reflectPlane_eq_linear_add e μ he)]
  exact (reflectLinear e he).toContinuousLinearMap.hasFDerivAt.add_const ((2 * μ) • e)

private lemma reflectLinear_apply_self {N : ℕ} (e : ℝ^[N]) (he : ‖e‖ = 1) :
    (reflectLinear e he).toContinuousLinearMap e = -e := by
  change reflectLinear e he e = -e
  rw [reflectLinear_apply, real_inner_self_eq_norm_sq, he, one_pow, mul_one, two_smul]; abel

private lemma tendsto_cocompact_reflectPlane {N : ℕ} (e : ℝ^[N]) (μ : ℝ) (he : ‖e‖ = 1) :
    Tendsto (reflectPlane e μ he) (cocompact ℝ^[N]) (cocompact ℝ^[N]) := by
  rw [tendsto_iff_forall_eventually_mem]
  intro s hs
  rw [hasBasis_cocompact.mem_iff] at hs
  obtain ⟨K, hK_comp, hK_sub⟩ := hs
  rw [hasBasis_cocompact.eventually_iff]
  refine ⟨reflectPlane e μ he '' K, hK_comp.image (reflectPlane e μ he).continuous, fun x hx ↦ ?_⟩
  exact hK_sub fun hmem ↦ hx ⟨reflectPlane e μ he x, hmem, reflectPlane_involutive e μ he x⟩

private lemma exists_global_max_of_pos_cocompact {N : ℕ} {φ : ℝ^[N] → ℝ}
    (hφ_cont : Continuous φ) (hφ_pos : ∀ x : ℝ^[N], 0 < φ x)
    (hdecay : Tendsto φ (cocompact ℝ^[N]) (𝓝 0)) :
    ∃ x_max : ℝ^[N], ∀ x : ℝ^[N], φ x ≤ φ x_max := by
  have hev : ∀ᶠ x : ℝ^[N] in cocompact ℝ^[N], φ x < φ 0 :=
    hdecay.eventually (Iio_mem_nhds (hφ_pos 0))
  rw [hasBasis_cocompact.eventually_iff] at hev
  obtain ⟨K, hK_comp, hK_sub⟩ := hev
  obtain ⟨R₀, hR₀⟩ := hK_comp.isBounded.subset_closedBall (0 : ℝ^[N])
  set R : ℝ := max 1 R₀
  have hR_nn : 0 ≤ R := le_trans zero_le_one (le_max_left _ _)
  obtain ⟨x_max, _, hx_max⟩ := (isCompact_closedBall (0 : ℝ^[N]) R).exists_isMaxOn
    (nonempty_closedBall.mpr hR_nn) hφ_cont.continuousOn
  refine ⟨x_max, fun x ↦ ?_⟩
  by_cases hx : x ∈ closedBall (0 : ℝ^[N]) R
  · exact hx_max hx
  · have hxK : x ∉ K := fun hmem ↦
      hx (closedBall_subset_closedBall (le_max_right _ _) (hR₀ hmem))
    exact (hK_sub hxK).le.trans (hx_max (mem_closedBall_self hR_nn))

end Reflection

/-! ### Moving planes in a fixed direction -/

section FixedDirection

/-- Reflected difference `w_μ(x) = φ(R_μ x) - φ(x)`. -/
private def reflDiff {N : ℕ} (φ : ℝ^[N] → ℝ) (e : ℝ^[N]) (μ : ℝ) (he : ‖e‖ = 1) : ℝ^[N] → ℝ :=
  fun x ↦ φ (reflectPlane e μ he x) - φ x

private lemma contDiff_reflDiff {N : ℕ} {φ : ℝ^[N] → ℝ} (hφ_c2 : ContDiff ℝ 2 φ)
    (e : ℝ^[N]) (μ : ℝ) (he : ‖e‖ = 1) : ContDiff ℝ 2 (reflDiff φ e μ he) :=
  (hφ_c2.comp (contDiff_reflectPlane e μ he)).sub hφ_c2

private lemma fderiv_reflDiff_apply_self {N : ℕ} {φ : ℝ^[N] → ℝ} (hφ_c2 : ContDiff ℝ 2 φ)
    (e : ℝ^[N]) (μ : ℝ) (he : ‖e‖ = 1) (x : ℝ^[N]) :
    fderiv ℝ (reflDiff φ e μ he) x e =
      -(fderiv ℝ φ (reflectPlane e μ he x) e) - fderiv ℝ φ x e := by
  have hφ1 : HasFDerivAt φ (fderiv ℝ φ (reflectPlane e μ he x)) (reflectPlane e μ he x) :=
    (hφ_c2.differentiable (by norm_num) _).hasFDerivAt
  have hφ2 : HasFDerivAt φ (fderiv ℝ φ x) x :=
    (hφ_c2.differentiable (by norm_num) _).hasFDerivAt
  have hcomp : HasFDerivAt (fun z ↦ φ (reflectPlane e μ he z))
      ((fderiv ℝ φ (reflectPlane e μ he x)).comp (reflectLinear e he).toContinuousLinearMap) x :=
    hφ1.comp x (hasFDerivAt_reflectPlane e μ he x)
  rw [show reflDiff φ e μ he = (fun z ↦ φ (reflectPlane e μ he z)) - φ from rfl,
    (hcomp.sub hφ2).fderiv]
  simp only [sub_apply, ContinuousLinearMap.comp_apply, reflectLinear_apply_self, map_neg]

private lemma laplacian_reflDiff {N : ℕ} {lam W : ℝ} {φ : ℝ^[N] → ℝ}
    (hφ_c2 : ContDiff ℝ 2 φ)
    (hφ_pde : ∀ x : ℝ^[N], -(Δ φ x) + φ x = lam * max (φ x - W) 0)
    (e : ℝ^[N]) (μ : ℝ) (he : ‖e‖ = 1) (x : ℝ^[N]) :
    Δ (reflDiff φ e μ he) x =
      reflDiff φ e μ he x -
        lam * (max (φ (reflectPlane e μ he x) - W) 0 - max (φ x - W) 0) := by
  have hsub : Δ (reflDiff φ e μ he) x = Δ (φ ∘ reflectPlane e μ he) x - Δ φ x :=
    (hφ_c2.comp (contDiff_reflectPlane e μ he)).contDiffAt.laplacian_sub hφ_c2.contDiffAt
  have hiso : Δ (φ ∘ reflectPlane e μ he) x = Δ φ (reflectPlane e μ he x) :=
    congrFun (laplacian_comp_affineIsometryEquiv_right (reflectPlane e μ he) φ) x
  have hΔφ : ∀ z : ℝ^[N], Δ φ z = φ z - lam * max (φ z - W) 0 := fun z ↦ by linarith [hφ_pde z]
  rw [hsub, hiso, hΔφ, hΔφ]; dsimp only [reflDiff]; ring

/-- Any negative value of `w_μ` on `Σ_μ = {x | ⟪x, e⟫ > μ}` produces an interior local minimum
`x₀ ∈ Σ_μ` with `W < φ x₀`. -/
private lemma exists_neg_localMin_gt_threshold {N : ℕ} {lam W : ℝ}
    {φ : ℝ^[N] → ℝ} (hφ_c2 : ContDiff ℝ 2 φ)
    (hφ_pde : ∀ x : ℝ^[N], -(Δ φ x) + φ x = lam * max (φ x - W) 0)
    (hdecay : Tendsto φ (cocompact ℝ^[N]) (𝓝 0))
    {e : ℝ^[N]} (he : ‖e‖ = 1) {μ : ℝ} {x₁ : ℝ^[N]}
    (hx₁ : μ < ⟪x₁, e⟫_ℝ) (hneg : reflDiff φ e μ he x₁ < 0) :
    ∃ x₀ : ℝ^[N], μ < ⟪x₀, e⟫_ℝ ∧ reflDiff φ e μ he x₀ < 0 ∧
      IsLocalMin (reflDiff φ e μ he) x₀ ∧ W < φ x₀ := by
  have hw_cont : Continuous (reflDiff φ e μ he) := (contDiff_reflDiff hφ_c2 e μ he).continuous
  have hw_decay : Tendsto (reflDiff φ e μ he) (cocompact ℝ^[N]) (𝓝 0) := by
    have h1 : Tendsto (φ ∘ reflectPlane e μ he) (cocompact ℝ^[N]) (𝓝 0) :=
      hdecay.comp (tendsto_cocompact_reflectPlane e μ he)
    have h2 : Tendsto (fun x ↦ φ (reflectPlane e μ he x) - φ x)
        (cocompact ℝ^[N]) (𝓝 (0 - 0)) := h1.sub hdecay
    unfold reflDiff
    simpa only [sub_self] using h2
  have hev : ∀ᶠ x : ℝ^[N] in cocompact ℝ^[N],
      reflDiff φ e μ he x₁ / 2 < reflDiff φ e μ he x :=
    hw_decay.eventually (Ioi_mem_nhds (by linarith))
  rw [hasBasis_cocompact.eventually_iff] at hev
  obtain ⟨K, hK_comp, hK_sub⟩ := hev
  obtain ⟨R₁, hR₁⟩ := hK_comp.isBounded.subset_closedBall (0 : ℝ^[N])
  set R : ℝ := max (‖x₁‖ + 1) (R₁ + 1)
  have hH_closed : IsClosed {x : ℝ^[N] | μ ≤ ⟪x, e⟫_ℝ} :=
    isClosed_le continuous_const (continuous_id.inner continuous_const)
  set C : Set ℝ^[N] := closedBall (0 : ℝ^[N]) R ∩ {x : ℝ^[N] | μ ≤ ⟪x, e⟫_ℝ}
  have hC_comp : IsCompact C := (isCompact_closedBall (0 : ℝ^[N]) R).inter_right hH_closed
  have hx₁_mem : x₁ ∈ C :=
    ⟨mem_closedBall_zero_iff.mpr (by linarith [le_max_left (‖x₁‖ + 1) (R₁ + 1)]), hx₁.le⟩
  obtain ⟨x₀, hx₀C, hx₀min⟩ := hC_comp.exists_isMinOn ⟨x₁, hx₁_mem⟩ hw_cont.continuousOn
  have hw_x₀_le : reflDiff φ e μ he x₀ ≤ reflDiff φ e μ he x₁ := hx₀min hx₁_mem
  have hw_x₀_neg : reflDiff φ e μ he x₀ < 0 := lt_of_le_of_lt hw_x₀_le hneg
  have hx₀_inner : μ < ⟪x₀, e⟫_ℝ := by
    refine lt_of_le_of_ne hx₀C.2 fun heq ↦ ?_
    have h0 : reflDiff φ e μ he x₀ = 0 := by
      dsimp only [reflDiff]
      rw [reflectPlane_eq_self_of_inner_eq e μ he heq.symm, sub_self]
    linarith
  have hx₀_norm : ‖x₀‖ < R := by
    by_contra hge
    push Not at hge
    have hx₀_notK : x₀ ∉ K := fun hmem ↦ by
      have hle : ‖x₀‖ ≤ R₁ := mem_closedBall_zero_iff.mp (hR₁ hmem)
      linarith [le_max_right (‖x₁‖ + 1) (R₁ + 1)]
    have hgt := hK_sub hx₀_notK
    linarith
  have hlocalMin : IsLocalMin (reflDiff φ e μ he) x₀ := by
    have hopen : IsOpen (ball (0 : ℝ^[N]) R ∩ {x : ℝ^[N] | μ < ⟪x, e⟫_ℝ}) :=
      isOpen_ball.inter (isOpen_lt continuous_const (continuous_id.inner continuous_const))
    filter_upwards [hopen.mem_nhds ⟨mem_ball_zero_iff.mpr hx₀_norm, hx₀_inner⟩] with y hy
    have hy2 : μ < ⟪y, e⟫_ℝ := hy.2
    exact hx₀min ⟨ball_subset_closedBall hy.1, hy2.le⟩
  have hΔ_nn : 0 ≤ Δ (reflDiff φ e μ he) x₀ :=
    laplacian_nonneg_of_isLocalMin (contDiff_reflDiff hφ_c2 e μ he).contDiffAt hlocalMin
  have hW_lt : W < φ x₀ := by
    by_contra hle
    push Not at hle
    have hrefl_le : φ (reflectPlane e μ he x₀) ≤ W := by linarith [sub_neg.mp hw_x₀_neg]
    have hΔ_eq := laplacian_reflDiff hφ_c2 hφ_pde e μ he x₀
    rw [max_eq_right (sub_nonpos.mpr hrefl_le), max_eq_right (sub_nonpos.mpr hle)] at hΔ_eq
    linarith
  exact ⟨x₀, hx₀_inner, hw_x₀_neg, hlocalMin, hW_lt⟩

/-- Strong minimum principle and Hopf boundary-point lemma on the half-space
`Σ_μ = {x | ⟪x, e⟫ > μ}` when `w_μ ≥ 0` on `Σ_μ` and `w_μ ≢ 0` there. -/
private lemma pos_and_hopf_of_nonneg_not_eq_zero {N : ℕ} {lam W : ℝ}
    (hlam : 0 < lam) {φ : ℝ^[N] → ℝ} (hφ_c2 : ContDiff ℝ 2 φ)
    (hφ_pde : ∀ x : ℝ^[N], -(Δ φ x) + φ x = lam * max (φ x - W) 0)
    {e : ℝ^[N]} (he : ‖e‖ = 1) {μ : ℝ}
    (hnn : ∀ x : ℝ^[N], μ < ⟪x, e⟫_ℝ → 0 ≤ reflDiff φ e μ he x)
    (hne : ∃ x₁ : ℝ^[N], μ < ⟪x₁, e⟫_ℝ ∧ reflDiff φ e μ he x₁ ≠ 0) :
    (∀ x : ℝ^[N], μ < ⟪x, e⟫_ℝ → 0 < reflDiff φ e μ he x) ∧
    (∀ x : ℝ^[N], ⟪x, e⟫_ℝ = μ → fderiv ℝ φ x e < 0) := by
  set U : Set ℝ^[N] := {x : ℝ^[N] | μ < ⟪x, e⟫_ℝ}
  have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have hU_conv : Convex ℝ U := fun x hx y hy a b ha hb hab ↦ by
    change μ < ⟪a • x + b • y, e⟫_ℝ
    rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real]
    have hx' : μ < ⟪x, e⟫_ℝ := hx
    have hy' : μ < ⟪y, e⟫_ℝ := hy
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab; simpa using hy'
    · have h1 : a * μ < a * ⟪x, e⟫_ℝ := mul_lt_mul_of_pos_left hx' ha_pos
      have h2 : b * μ ≤ b * ⟪y, e⟫_ℝ := mul_le_mul_of_nonneg_left hy'.le hb
      have h3 : (a + b) * μ = μ := by rw [hab, one_mul]
      linarith
  have hsuper : ∀ x ∈ U, Δ (reflDiff φ e μ he) x ≤ 1 * reflDiff φ e μ he x := fun x hx ↦ by
    have hΔ := laplacian_reflDiff hφ_c2 hφ_pde e μ he x
    have hmax : max (φ x - W) 0 ≤ max (φ (reflectPlane e μ he x) - W) 0 :=
      max_le_max_right 0 (sub_le_sub_right (sub_nonneg.mp (hnn x hx)) W)
    linarith [mul_nonneg hlam.le (sub_nonneg.mpr hmax)]
  have hbbdd : ∀ x ∈ U, (𝓝 x).IsBoundedUnder (· ≤ ·) fun _ ↦ ‖(0 : ℝ^[N])‖ := fun _ _ ↦ by
    simpa using (isBoundedUnder_const : (𝓝 _).IsBoundedUnder (· ≤ ·) fun _ ↦ (0 : ℝ))
  have hpos : ∀ x : ℝ^[N], μ < ⟪x, e⟫_ℝ → 0 < reflDiff φ e μ he x := by
    intro a ha
    by_contra hle
    have ha0 : reflDiff φ e μ he a = 0 := le_antisymm (not_lt.mp hle) (hnn a ha)
    have heq := eqOn_const_of_laplacian_add_fderiv_le_mul_of_isMinOn
      (U := U) (a := a) (b := fun _ ↦ (0 : ℝ^[N])) (c := fun _ ↦ (1 : ℝ))
      hU_open ha hU_conv.isPreconnected (fun x _ ↦ (contDiff_reflDiff hφ_c2 e μ he).contDiffAt)
      (fun _ _ ↦ zero_le_one) (fun _ _ ↦ isBoundedUnder_const) hbbdd
      (fun x hx ↦ by simpa only [map_zero, add_zero] using hsuper x hx)
      ha0.le (fun x hx ↦ by simp only [ha0]; exact hnn x hx)
    obtain ⟨x₁, hx₁, hx₁_ne⟩ := hne
    exact hx₁_ne (by simpa [ha0] using heq hx₁)
  refine ⟨hpos, fun x₀ hx₀ ↦ ?_⟩
  set y : ℝ^[N] := x₀ + e
  have hy_eq : y + (1 : ℝ) • (-e) = x₀ := by simp [y]
  have hne_norm : ‖-e‖ = 1 := by rw [norm_neg, he]
  have hball_U : ∀ x ∈ ball y 1, x ∈ U := fun x hx ↦ by
    have hcs : ⟪x - y, -e⟫_ℝ < 1 :=
      (real_inner_le_norm (x - y) (-e)).trans_lt (by rwa [hne_norm, mul_one, ← mem_ball_iff_norm])
    rw [inner_neg_right, inner_sub_left, inner_add_left, real_inner_self_eq_norm_sq, he,
      one_pow, hx₀] at hcs
    change μ < ⟪x, e⟫_ℝ; linarith
  have hsphere_ge : ∀ x ∈ sphere y 1, 0 ≤ reflDiff φ e μ he x := fun x hx ↦ by
    have hcs : ⟪x - y, -e⟫_ℝ ≤ 1 :=
      (real_inner_le_norm (x - y) (-e)).trans
        (by rw [mem_sphere_iff_norm.mp hx, hne_norm, mul_one])
    rw [inner_neg_right, inner_sub_left, inner_add_left, real_inner_self_eq_norm_sq, he,
      one_pow, hx₀] at hcs
    rcases eq_or_lt_of_le (show μ ≤ ⟪x, e⟫_ℝ by linarith) with heqm | hltm
    · dsimp only [reflDiff]
      rw [reflectPlane_eq_self_of_inner_eq e μ he heqm.symm, sub_self]
    · exact hnn x hltm
  have hw0 : reflDiff φ e μ he x₀ = 0 := by
    dsimp only [reflDiff]; rw [reflectPlane_eq_self_of_inner_eq e μ he hx₀, sub_self]
  have hhopf := fderiv_neg_of_laplacian_add_fderiv_le_mul_of_gt_ball_of_ge_sphere
    (u := reflDiff φ e μ he) (c := fun _ ↦ (1 : ℝ)) (b := fun _ ↦ (0 : ℝ^[N]))
    (y := y) (e := -e) (R := 1) (β := 0) (γ := 1)
    one_pos hne_norm (contDiff_reflDiff hφ_c2 e μ he).continuous.continuousOn
    (fun x _ ↦ (contDiff_reflDiff hφ_c2 e μ he).contDiffAt)
    ((contDiff_reflDiff hφ_c2 e μ he).differentiable (by norm_num) _)
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp)
    (fun x hx ↦ by simpa only [map_zero, add_zero] using hsuper x (hball_U x hx))
    (by rw [hy_eq, hw0])
    (fun x hx ↦ by rw [hy_eq, hw0]; exact hpos x (hball_U x hx))
    (fun x hx ↦ by rw [hy_eq, hw0]; exact hsphere_ge x hx)
  rw [hy_eq, map_neg, neg_lt_zero, fderiv_reflDiff_apply_self hφ_c2 e μ he x₀,
    reflectPlane_eq_self_of_inner_eq e μ he hx₀] at hhopf
  linarith

/-- Moving-planes theorem in a single unit direction `e`. -/
private lemma exists_moving_plane_symmetry {N : ℕ} {lam W : ℝ} (hlam : 0 < lam) (hW : 0 < W)
    {φ : ℝ^[N] → ℝ} (hφ_c2 : ContDiff ℝ 2 φ) (hφ_pos : ∀ x : ℝ^[N], 0 < φ x)
    (hφ_pde : ∀ x : ℝ^[N], -(Δ φ x) + φ x = lam * max (φ x - W) 0)
    (hdecay : Tendsto φ (cocompact ℝ^[N]) (𝓝 0))
    {e : ℝ^[N]} (he : ‖e‖ = 1) :
    ∃ μ₀ : ℝ,
      (∀ x : ℝ^[N], φ (reflectPlane e μ₀ he x) = φ x) ∧
      (∀ x : ℝ^[N], μ₀ < ⟪x, e⟫_ℝ → fderiv ℝ φ x e < 0) := by
  have hev : ∀ᶠ x : ℝ^[N] in cocompact ℝ^[N], φ x < W := hdecay.eventually (Iio_mem_nhds hW)
  rw [hasBasis_cocompact.eventually_iff] at hev
  obtain ⟨K, hK_comp, hK_sub⟩ := hev
  obtain ⟨R₁, hR₁⟩ := hK_comp.isBounded.subset_closedBall (0 : ℝ^[N])
  set R₀ : ℝ := max 1 (R₁ + 1)
  have hR₀_bound : ∀ x : ℝ^[N], W < φ x → ‖x‖ < R₀ := fun x hx ↦ by
    have hxK : x ∈ K := by by_contra hnot; linarith [hK_sub hnot]
    linarith [mem_closedBall_zero_iff.mp (hR₁ hxK), le_max_right (1 : ℝ) (R₁ + 1)]
  set S : Set ℝ :=
    {μ : ℝ | ∀ μ' : ℝ, μ ≤ μ' → ∀ x : ℝ^[N], μ' < ⟪x, e⟫_ℝ → 0 ≤ reflDiff φ e μ' he x}
  have hS_ne : S.Nonempty := by
    refine ⟨R₀, fun μ' hμ' x hx ↦ ?_⟩
    by_contra hneg
    push Not at hneg
    obtain ⟨x₀, hx₀_in, _, _, hW_lt⟩ :=
      exists_neg_localMin_gt_threshold hφ_c2 hφ_pde hdecay he hx hneg
    have hcs : ⟪x₀, e⟫_ℝ ≤ ‖x₀‖ := by simpa only [he, mul_one] using real_inner_le_norm x₀ e
    linarith [hR₀_bound x₀ hW_lt]
  obtain ⟨x_max, _⟩ := exists_global_max_of_pos_cocompact hφ_c2.continuous hφ_pos hdecay
  have hS_bdd : BddBelow S := by
    have hev_m : ∀ᶠ x : ℝ^[N] in cocompact ℝ^[N], φ x < φ x_max :=
      hdecay.eventually (Iio_mem_nhds (hφ_pos x_max))
    rw [hasBasis_cocompact.eventually_iff] at hev_m
    obtain ⟨Km, hKm_comp, hKm_sub⟩ := hev_m
    obtain ⟨Rm, hRm⟩ := hKm_comp.isBounded.subset_closedBall (0 : ℝ^[N])
    refine ⟨min ⟪x_max, e⟫_ℝ ((⟪x_max, e⟫_ℝ - (max 1 Rm + 1)) / 2), fun μ hμ ↦ ?_⟩
    by_cases hlt : μ < ⟪x_max, e⟫_ℝ
    · have hge : φ x_max ≤ φ (reflectPlane e μ he x_max) := sub_nonneg.mp (hμ μ le_rfl x_max hlt)
      have hmemKm : reflectPlane e μ he x_max ∈ Km := by by_contra hnot; linarith [hKm_sub hnot]
      have hnorm : ‖reflectPlane e μ he x_max‖ ≤ Rm := mem_closedBall_zero_iff.mp (hRm hmemKm)
      have hinner : |2 * μ - ⟪x_max, e⟫_ℝ| ≤ Rm := by
        rw [← inner_reflectPlane e μ he x_max]
        exact (abs_real_inner_le_norm _ _).trans (by rwa [he, mul_one])
      exact (min_le_right _ _).trans
        (by linarith [(abs_le.mp hinner).1, le_max_right (1 : ℝ) Rm])
    · exact (min_le_left _ _).trans (not_lt.mp hlt)
  set μ₀ : ℝ := sInf S
  have hμ₀_mem : μ₀ ∈ S := by
    intro μ' hμ' x hx
    rcases eq_or_lt_of_le hμ' with rfl | hgt
    · have hten : Tendsto (fun k : ℕ ↦ reflDiff φ e (μ₀ + 1 / ((k : ℝ) + 1)) he x)
          atTop (𝓝 (reflDiff φ e μ₀ he x)) := by
        have hμ_ten : Tendsto (fun k : ℕ ↦ μ₀ + 1 / ((k : ℝ) + 1)) atTop (𝓝 μ₀) := by
          simpa only [add_zero] using
            (tendsto_const_nhds (x := μ₀)).add
              (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have hrefl_ten : Tendsto (fun k : ℕ ↦ reflectPlane e (μ₀ + 1 / ((k : ℝ) + 1)) he x)
            atTop (𝓝 (reflectPlane e μ₀ he x)) := by
          simp_rw [reflectPlane_apply]
          exact tendsto_const_nhds.sub
            ((tendsto_const_nhds.mul (tendsto_const_nhds.sub hμ_ten)).smul tendsto_const_nhds)
        exact (hφ_c2.continuous.continuousAt.tendsto.comp hrefl_ten).sub tendsto_const_nhds
      refine ge_of_tendsto hten ?_
      obtain ⟨K₀, hK₀⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
      refine eventually_atTop.mpr ⟨K₀, fun k hk ↦ ?_⟩
      have hlt_x : μ₀ + 1 / ((k : ℝ) + 1) < ⟪x, e⟫_ℝ := by
        have hmono : 1 / ((k : ℝ) + 1) ≤ 1 / ((K₀ : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
        linarith
      obtain ⟨μ₁, hμ₁S, hμ₁lt⟩ :=
        Real.lt_sInf_add_pos hS_ne (show 0 < 1 / ((k : ℝ) + 1) by positivity)
      exact hμ₁S _ hμ₁lt.le x hlt_x
    · obtain ⟨μ₁, hμ₁S, hμ₁lt⟩ := Real.lt_sInf_add_pos hS_ne (sub_pos.mpr hgt)
      exact hμ₁S μ' (by linarith) x hx
  have hsymm_half : ∀ x : ℝ^[N], μ₀ < ⟪x, e⟫_ℝ → reflDiff φ e μ₀ he x = 0 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨hpos0, hhopf0⟩ :=
      pos_and_hopf_of_nonneg_not_eq_zero hlam hφ_c2 hφ_pde he (hμ₀_mem μ₀ le_rfl) hnot
    have hex : ∀ k : ℕ, ∃ (μk : ℝ) (xk : ℝ^[N]),
        μ₀ - 1 / ((k : ℝ) + 1) ≤ μk ∧ μk < μ₀ ∧ μk < ⟪xk, e⟫_ℝ ∧
        reflDiff φ e μk he xk < 0 ∧ IsLocalMin (reflDiff φ e μk he) xk ∧ ‖xk‖ < R₀ := by
      intro k
      have hnotS : μ₀ - 1 / ((k : ℝ) + 1) ∉ S := fun hmem ↦ by
        have hle := csInf_le hS_bdd hmem
        have hposk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
      simp only [S, mem_ofPred_eq, not_forall, not_le] at hnotS
      obtain ⟨μk, hμk_ge, xk', hxk'_in, hxk'_neg⟩ := hnotS
      have hμk_lt : μk < μ₀ := by
        by_contra hge; push Not at hge; linarith [hμ₀_mem μk hge xk' hxk'_in]
      obtain ⟨xk, hxk_in, hxk_neg, hxk_min, hW_lt⟩ :=
        exists_neg_localMin_gt_threshold hφ_c2 hφ_pde hdecay he hxk'_in hxk'_neg
      exact ⟨μk, xk, hμk_ge, hμk_lt, hxk_in, hxk_neg, hxk_min, hR₀_bound xk hW_lt⟩
    choose μseq xseq hμ_ge hμ_lt hx_in hx_neg hx_min hx_norm using hex
    obtain ⟨x_star, _, σ, hσ_mono, hx_ten⟩ :=
      (isCompact_closedBall (0 : ℝ^[N]) R₀).tendsto_subseq
        (fun k ↦ mem_closedBall_zero_iff.mpr (hx_norm k).le)
    have hμ_ten : Tendsto (μseq ∘ σ) atTop (𝓝 μ₀) := by
      have hlow : Tendsto (fun k : ℕ ↦ μ₀ - 1 / ((σ k : ℝ) + 1)) atTop (𝓝 μ₀) := by
        have hinv : Tendsto (fun k : ℕ ↦ 1 / ((σ k : ℝ) + 1)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hσ_mono.tendsto_atTop
        simpa only [sub_zero] using (tendsto_const_nhds (x := μ₀)).sub hinv
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
        (fun k ↦ hμ_ge (σ k)) (fun k ↦ (hμ_lt (σ k)).le)
    have hinner_ge : μ₀ ≤ ⟪x_star, e⟫_ℝ :=
      le_of_tendsto_of_tendsto hμ_ten (hx_ten.inner tendsto_const_nhds)
        (Eventually.of_forall fun k ↦ (hx_in (σ k)).le)
    have hrefl_ten : Tendsto (fun k : ℕ ↦ reflectPlane e (μseq (σ k)) he (xseq (σ k)))
        atTop (𝓝 (reflectPlane e μ₀ he x_star)) := by
      simp_rw [reflectPlane_apply]
      exact hx_ten.sub ((tendsto_const_nhds.mul
        ((hx_ten.inner tendsto_const_nhds).sub hμ_ten)).smul tendsto_const_nhds)
    have hw_le0 : reflDiff φ e μ₀ he x_star ≤ 0 :=
      le_of_tendsto
        ((hφ_c2.continuous.continuousAt.tendsto.comp hrefl_ten).sub
          (hφ_c2.continuous.continuousAt.tendsto.comp hx_ten))
        (Eventually.of_forall fun k ↦ (hx_neg (σ k)).le)
    rcases eq_or_lt_of_le hinner_ge with hbdry | hint
    · have hfd_cont : Continuous (fun z : ℝ^[N] ↦ fderiv ℝ φ z e) :=
        (hφ_c2.continuous_fderiv (by norm_num)).clm_apply continuous_const
      have hfd_zero : ∀ k : ℕ,
          -(fderiv ℝ φ (reflectPlane e (μseq (σ k)) he (xseq (σ k))) e) -
            fderiv ℝ φ (xseq (σ k)) e = 0 := fun k ↦ by
        rw [← fderiv_reflDiff_apply_self hφ_c2 e (μseq (σ k)) he (xseq (σ k)),
          (hx_min (σ k)).fderiv_eq_zero, zero_apply]
      have hlim0 : -(fderiv ℝ φ (reflectPlane e μ₀ he x_star) e) - fderiv ℝ φ x_star e = 0 :=
        tendsto_nhds_unique
          ((hfd_cont.continuousAt.tendsto.comp hrefl_ten).neg.sub
            (hfd_cont.continuousAt.tendsto.comp hx_ten))
          (tendsto_const_nhds.congr fun k ↦ (hfd_zero k).symm)
      rw [reflectPlane_eq_self_of_inner_eq e μ₀ he hbdry.symm] at hlim0
      linarith [hhopf0 x_star hbdry.symm]
    · linarith [hpos0 x_star hint]
  have hsymm : ∀ x : ℝ^[N], φ (reflectPlane e μ₀ he x) = φ x := fun x ↦ by
    rcases lt_trichotomy μ₀ ⟪x, e⟫_ℝ with hlt | heq | hgt
    · exact sub_eq_zero.mp (hsymm_half x hlt)
    · rw [reflectPlane_eq_self_of_inner_eq e μ₀ he heq.symm]
    · have h := sub_eq_zero.mp (hsymm_half (reflectPlane e μ₀ he x)
        (by rw [inner_reflectPlane]; linarith))
      rw [reflectPlane_involutive] at h
      exact h.symm
  refine ⟨μ₀, hsymm, fun x hx ↦ ?_⟩
  set μ : ℝ := ⟪x, e⟫_ℝ
  have hμ_gt : μ₀ < μ := hx
  have hne_μ : ∃ x₁ : ℝ^[N], μ < ⟪x₁, e⟫_ℝ ∧ reflDiff φ e μ he x₁ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsymm_μ : ∀ z : ℝ^[N], φ (reflectPlane e μ he z) = φ z := fun z ↦ by
      rcases lt_trichotomy μ ⟪z, e⟫_ℝ with hlt | heq | hgt
      · exact sub_eq_zero.mp (hall z hlt)
      · rw [reflectPlane_eq_self_of_inner_eq e μ he heq.symm]
      · have h := sub_eq_zero.mp (hall (reflectPlane e μ he z)
          (by rw [inner_reflectPlane]; linarith))
        rw [reflectPlane_involutive] at h
        exact h.symm
    set v : ℝ^[N] := (2 * (μ - μ₀)) • e
    have hv_norm : ‖v‖ = 2 * (μ - μ₀) := by
      rw [norm_smul, Real.norm_eq_abs, he, mul_one, abs_of_pos (by linarith)]
    have hshift : ∀ z : ℝ^[N], φ (z + v) = φ z := fun z ↦ by
      rw [← reflectPlane_comp_reflectPlane e μ μ₀ he z, hsymm_μ, hsymm]
    have hiter : ∀ k : ℕ, φ ((k : ℝ) • v) = φ 0 := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.cast_succ, add_smul, one_smul, hshift, ih]
    have hten_cocomp : Tendsto (fun k : ℕ ↦ (k : ℝ) • v) atTop (cocompact ℝ^[N]) := by
      rw [tendsto_iff_forall_eventually_mem]
      intro s hs
      rw [hasBasis_cocompact.mem_iff] at hs
      obtain ⟨K', hK'_comp, hK'_sub⟩ := hs
      obtain ⟨R', hR'⟩ := hK'_comp.isBounded.subset_closedBall (0 : ℝ^[N])
      obtain ⟨K₀, hK₀⟩ := exists_nat_gt (max 0 R' / (2 * (μ - μ₀)))
      refine eventually_atTop.mpr ⟨K₀, fun k hk ↦ hK'_sub fun hmem ↦ ?_⟩
      have hle : ‖(k : ℝ) • v‖ ≤ R' := mem_closedBall_zero_iff.mp (hR' hmem)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg k), hv_norm] at hle
      have hk' : (K₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hgt' := (div_lt_iff₀ (show (0 : ℝ) < 2 * (μ - μ₀) by linarith)).mp
        (lt_of_lt_of_le hK₀ hk')
      linarith [le_max_right (0 : ℝ) R']
    have h0 : φ 0 = 0 := tendsto_nhds_unique
      (tendsto_const_nhds.congr fun k ↦ (hiter k).symm) (hdecay.comp hten_cocomp)
    linarith [hφ_pos 0]
  exact (pos_and_hopf_of_nonneg_not_eq_zero hlam hφ_c2 hφ_pde he
    (hμ₀_mem μ hμ_gt.le) hne_μ).2 x rfl

end FixedDirection

/-! ### Global radial symmetry, threshold radius, and radial ODE -/

section RadialSymmetry

/-- **Gidas–Ni–Nirenberg moving-planes radial symmetry theorem** for positive decaying $C^2$
solutions of $-\Delta \varphi + \varphi = \lambda (\varphi - W)_+$ on $\mathbb{R}^N$
($N \ge 1$, $\lambda > 0$, $W > 0$). Produces a unique global maximizer $y_0$, a $C^2$ strictly
decreasing radial profile $w_{\mathrm{rad}}$ solving the radial ODE on $(0, \infty)$, and a unique
threshold radius $a > 0$ where $w_{\mathrm{rad}}(a) = W$. -/
theorem exists_radial_profile_of_laplacian_eq_posPart {N : ℕ} (hN : 1 ≤ N)
    {lam W : ℝ} (hlam : 0 < lam) (hW : 0 < W) {φ : ℝ^[N] → ℝ}
    (hφ_c2 : ContDiff ℝ 2 φ) (hφ_pos : ∀ x : ℝ^[N], 0 < φ x)
    (hφ_decay : Tendsto φ (cocompact ℝ^[N]) (𝓝 0))
    (hφ_pde : ∀ x : ℝ^[N], -(Δ φ x) + φ x = lam * max (φ x - W) 0) :
    ∃ (y₀ : ℝ^[N]) (w_rad : ℝ → ℝ) (a : ℝ),
      (∀ x : ℝ^[N], φ x = w_rad ‖x - y₀‖) ∧
      ContDiff ℝ 2 w_rad ∧
      (∀ r : ℝ, 0 ≤ r → 0 < w_rad r) ∧
      StrictAntiOn w_rad (Ici 0) ∧
      deriv w_rad 0 = 0 ∧
      Tendsto w_rad atTop (𝓝 0) ∧
      (0 < a ∧ w_rad a = W ∧ (∀ r ∈ Ico 0 a, W < w_rad r) ∧ (∀ r ∈ Ioi a, w_rad r < W)) ∧
      (∀ r : ℝ, 0 < r →
        -(deriv (deriv w_rad) r) - ((N : ℝ) - 1) / r * deriv w_rad r + w_rad r =
          lam * max (w_rad r - W) 0) ∧
      (∀ x : ℝ^[N], φ x = φ y₀ → x = y₀) := by
  have he_norm : ∀ i : Fin N, ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := fun i ↦ by
    have hsq : ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_right, one_mul,
        RCLike.conj_to_real]
      simp [EuclideanSpace.single]
    nlinarith [norm_nonneg (EuclideanSpace.single i (1 : ℝ))]
  have hcoord : ∀ i : Fin N, ∃ μi : ℝ,
      (∀ x : ℝ^[N], φ (reflectPlane (EuclideanSpace.single i 1) μi (he_norm i) x) = φ x) ∧
      (∀ x : ℝ^[N], μi < ⟪x, EuclideanSpace.single i 1⟫_ℝ →
        fderiv ℝ φ x (EuclideanSpace.single i 1) < 0) :=
    fun i ↦ exists_moving_plane_symmetry hlam hW hφ_c2 hφ_pos hφ_pde hφ_decay (he_norm i)
  choose μc hsymm_c hneg_c using hcoord
  let y₀ : ℝ^[N] := (EuclideanSpace.equiv (Fin N) ℝ).symm μc
  have hcrit_eq_y₀ : ∀ x : ℝ^[N], fderiv ℝ φ x = 0 → x = y₀ := fun x hfd0 ↦ by
    ext i
    have hxi : ⟪x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = μc i := by
      rcases lt_trichotomy (μc i) ⟪x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ with hlt | heq | hgt
      · exfalso; have h := hneg_c i x hlt; rw [hfd0, zero_apply] at h; exact lt_irrefl 0 h
      · exact heq.symm
      · exfalso
        set x' := reflectPlane (EuclideanSpace.single i 1) (μc i) (he_norm i) x
        have hx'_gt : μc i < ⟪x', EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
          rw [inner_reflectPlane]; linarith
        have hcomp : HasFDerivAt (fun z ↦ φ (reflectPlane (EuclideanSpace.single i 1) (μc i)
            (he_norm i) z)) ((fderiv ℝ φ x').comp
              (reflectLinear (EuclideanSpace.single i 1) (he_norm i)).toContinuousLinearMap) x :=
          (hφ_c2.differentiable (by norm_num) _).hasFDerivAt.comp x
            (hasFDerivAt_reflectPlane _ _ _ x)
        rw [show (fun z ↦ φ (reflectPlane (EuclideanSpace.single i 1) (μc i) (he_norm i) z)) = φ
          from funext (hsymm_c i)] at hcomp
        have hval :=
          congrArg (fun L : ℝ^[N] →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) hcomp.fderiv
        simp only [ContinuousLinearMap.comp_apply, reflectLinear_apply_self, map_neg,
          hfd0, zero_apply] at hval
        linarith [hneg_c i x' hx'_gt]
    rw [EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real] at hxi
    exact hxi
  obtain ⟨x_max, hx_max⟩ := exists_global_max_of_pos_cocompact hφ_c2.continuous hφ_pos hφ_decay
  have hx_loc : IsLocalMax φ x_max := Eventually.of_forall hx_max
  have hxmax_eq_y₀ : x_max = y₀ := hcrit_eq_y₀ x_max hx_loc.fderiv_eq_zero
  have hy₀_max : ∀ x : ℝ^[N], φ x ≤ φ y₀ := by rw [← hxmax_eq_y₀]; exact hx_max
  have hy₀_loc : IsLocalMax φ y₀ := Eventually.of_forall hy₀_max
  have hy₀_unique_max : ∀ x : ℝ^[N], φ x = φ y₀ → x = y₀ := fun x hφx ↦ by
    have hx_isMax : IsLocalMax φ x :=
      Eventually.of_forall fun z ↦ (hy₀_max z).trans_eq hφx.symm
    exact hcrit_eq_y₀ x hx_isMax.fderiv_eq_zero
  have hW_lt_max : W < φ y₀ := by
    by_contra hle; push Not at hle
    have hΔ_le : Δ φ y₀ ≤ 0 := laplacian_nonpos_of_isLocalMax hφ_c2.contDiffAt hy₀_loc
    have hpde0 := hφ_pde y₀
    rw [max_eq_right (sub_nonpos.mpr hle), mul_zero] at hpde0
    linarith [hφ_pos y₀]
  have hsymm_any : ∀ {e : ℝ^[N]} (he : ‖e‖ = 1),
      (∀ x : ℝ^[N], φ (reflectPlane e ⟪y₀, e⟫_ℝ he x) = φ x) ∧
      (∀ x : ℝ^[N], ⟪y₀, e⟫_ℝ < ⟪x, e⟫_ℝ → fderiv ℝ φ x e < 0) := by
    intro e he
    obtain ⟨μ₀, hsymm₀, hneg₀⟩ :=
      exists_moving_plane_symmetry hlam hW hφ_c2 hφ_pos hφ_pde hφ_decay he
    have hμ₀_eq : μ₀ = ⟪y₀, e⟫_ℝ := by
      have hfix : reflectPlane e μ₀ he y₀ = y₀ := hy₀_unique_max _ (hsymm₀ y₀)
      have hin := inner_reflectPlane e μ₀ he y₀
      rw [hfix] at hin; linarith
    rw [← hμ₀_eq]; exact ⟨hsymm₀, hneg₀⟩
  have hradial : ∀ u v : ℝ^[N], ‖u‖ = ‖v‖ → φ (y₀ + u) = φ (y₀ + v) := by
    intro u v huv
    by_cases hEq : u = v
    · rw [hEq]
    · have hnorm_pos : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hEq)
      set e : ℝ^[N] := ‖u - v‖⁻¹ • (u - v)
      have he : ‖e‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
          inv_mul_cancel₀ hnorm_pos.ne']
      have hinner_uv : 2 * ⟪u, u - v⟫_ℝ = ‖u - v‖ ^ 2 := by
        have h1 : ‖v‖ ^ 2 = ‖u - (u - v)‖ ^ 2 := by abel_nf
        rw [norm_sub_sq_real, huv] at h1; linarith
      have hrefl_eq : reflectPlane e ⟪y₀, e⟫_ℝ he (y₀ + u) = y₀ + v := by
        rw [reflectPlane_apply, inner_add_left, add_sub_cancel_left]
        have hcoeff : 2 * ⟪u, e⟫_ℝ = ‖u - v‖ := by
          dsimp only [e]
          rw [inner_smul_right, ← mul_assoc, mul_comm 2, mul_assoc, hinner_uv, sq,
            inv_mul_cancel_left₀ hnorm_pos.ne']
        rw [hcoeff]; dsimp only [e]
        rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]; abel
      have h := (hsymm_any he).1 (y₀ + u)
      rw [hrefl_eq] at h; exact h.symm
  set e₀ : ℝ^[N] := EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := he_norm ⟨0, hN⟩
  set w_rad : ℝ → ℝ := fun r ↦ φ (y₀ + r • e₀)
  have hφ_eq : ∀ x : ℝ^[N], φ x = w_rad ‖x - y₀‖ := fun x ↦ by
    have hnorm : ‖x - y₀‖ = ‖‖x - y₀‖ • e₀‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), he₀, mul_one]
    simpa only [add_sub_cancel] using hradial (x - y₀) (‖x - y₀‖ • e₀) hnorm
  have hw_c2 : ContDiff ℝ 2 w_rad :=
    hφ_c2.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hw_deriv : ∀ r : ℝ, deriv w_rad r = fderiv ℝ φ (y₀ + r • e₀) e₀ := fun r ↦ by
    have hray : HasDerivAt (fun t : ℝ ↦ y₀ + t • e₀) e₀ r := by
      simpa only [one_smul] using ((hasDerivAt_id' r).smul_const e₀).const_add y₀
    exact ((hφ_c2.differentiable (by norm_num) (y₀ + r • e₀)).hasFDerivAt.comp_hasDerivAt r
      hray).deriv
  have hw_strictAnti : StrictAntiOn w_rad (Ici 0) :=
    strictAntiOn_of_deriv_neg (convex_Ici 0) hw_c2.continuous.continuousOn fun r hr ↦ by
      rw [interior_Ici] at hr
      have hr' : 0 < r := hr
      rw [hw_deriv r]
      refine (hsymm_any he₀).2 (y₀ + r • e₀) ?_
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, he₀,
        one_pow, mul_one]
      linarith
  have hw_deriv0 : deriv w_rad 0 = 0 := by
    rw [hw_deriv 0, zero_smul, add_zero, hy₀_loc.fderiv_eq_zero, zero_apply]
  have hw_decay : Tendsto w_rad atTop (𝓝 0) := by
    have hray_cocomp : Tendsto (fun r : ℝ ↦ y₀ + r • e₀) atTop (cocompact ℝ^[N]) := by
      rw [tendsto_iff_forall_eventually_mem]
      intro s hs
      rw [hasBasis_cocompact.mem_iff] at hs
      obtain ⟨K, hK_comp, hK_sub⟩ := hs
      obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall (0 : ℝ^[N])
      refine eventually_atTop.mpr ⟨max 0 R + ‖y₀‖ + 1, fun r hr ↦ hK_sub fun hmem ↦ ?_⟩
      have hle : ‖y₀ + r • e₀‖ ≤ R := mem_closedBall_zero_iff.mp (hR hmem)
      have htri : ‖r • e₀‖ ≤ ‖y₀ + r • e₀‖ + ‖y₀‖ := by
        simpa only [add_sub_cancel_left] using norm_sub_le (y₀ + r • e₀) y₀
      rw [norm_smul, Real.norm_eq_abs, he₀, mul_one,
        abs_of_nonneg (by linarith [le_max_left (0 : ℝ) R, norm_nonneg y₀])] at htri
      linarith [le_max_right (0 : ℝ) R]
    exact hφ_decay.comp hray_cocomp
  have hw0_gt : W < w_rad 0 := by simpa only [w_rad, zero_smul, add_zero] using hW_lt_max
  obtain ⟨R_tail, hR_tail_pos, hR_tail_lt⟩ : ∃ R > 0, w_rad R < W := by
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hw_decay.eventually (Iio_mem_nhds hW))
    exact ⟨max 1 M, by positivity, hM _ (le_max_right 1 M)⟩
  obtain ⟨a, ha_mem, hwa⟩ := intermediate_value_Icc' hR_tail_pos.le
    hw_c2.continuous.continuousOn ⟨hR_tail_lt.le, hw0_gt.le⟩
  have ha_pos : 0 < a := lt_of_le_of_ne ha_mem.1 fun h0 ↦ by rw [← h0] at hwa; linarith
  have hw_ode : ∀ r : ℝ, 0 < r →
      -(deriv (deriv w_rad) r) - ((N : ℝ) - 1) / r * deriv w_rad r + w_rad r =
        lam * max (w_rad r - W) 0 := by
    intro r hr
    set x : ℝ^[N] := r • e₀
    have hx_norm : ‖x‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, he₀, mul_one]
    have hx_ne : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx_norm; linarith
    have hfun : (fun z : ℝ^[N] ↦ φ (z + y₀)) = fun z : ℝ^[N] ↦ w_rad ‖z‖ :=
      funext fun z ↦ by rw [hφ_eq (z + y₀), add_sub_cancel_right]
    have hΔ_trans : Δ (fun z : ℝ^[N] ↦ φ (z + y₀)) x = Δ φ (x + y₀) :=
      congrFun (laplacian_comp_add_right φ y₀) x
    have hΔ_comp : Δ (fun z : ℝ^[N] ↦ w_rad ‖z‖) x =
        deriv (deriv w_rad) ‖x‖ + ((N : ℝ) - 1) * deriv w_rad ‖x‖ / ‖x‖ := by
      simpa only [finrank_euclideanSpace_fin] using hw_c2.contDiffAt.laplacian_comp_norm hx_ne
    rw [hfun, hΔ_comp, hx_norm] at hΔ_trans
    have hφ_xy : φ (x + y₀) = w_rad r := by rw [hφ_eq (x + y₀), add_sub_cancel_right, hx_norm]
    have hpde_xy := hφ_pde (x + y₀)
    rw [← hΔ_trans, hφ_xy] at hpde_xy
    linarith [show ((N : ℝ) - 1) * deriv w_rad r / r = ((N : ℝ) - 1) / r * deriv w_rad r by ring]
  exact ⟨y₀, w_rad, a, hφ_eq, hw_c2, fun r _ ↦ hφ_pos (y₀ + r • e₀), hw_strictAnti, hw_deriv0,
    hw_decay, ⟨ha_pos, hwa,
      fun r hr ↦ by rw [← hwa]; exact hw_strictAnti hr.1 ha_pos.le hr.2,
      fun r hr ↦ by rw [← hwa]; exact hw_strictAnti ha_pos.le (le_trans ha_pos.le hr.le) hr⟩,
    hw_ode, hy₀_unique_max⟩

end RadialSymmetry

end PDE
