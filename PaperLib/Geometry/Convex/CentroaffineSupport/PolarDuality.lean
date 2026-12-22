module

public import PaperLib.Geometry.Convex.MixedVolume.SupportCalculus
public import PaperLib.Geometry.Convex.Polar
public import PaperLib.Geometry.Convex.SmoothBody

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Smooth Polar Duality, Boundary Parameterization, and Gauss Curvature

This module develops the differential polar duality of smooth strictly convex bodies ($C^\infty_+$),
the support-gradient boundary parameterization and unit-sphere rigidity of $C^2_+$ convex bodies,
and the polar Gauss curvature identity on finite-dimensional real inner product spaces:

- **Smooth strictly convex bodies, Gauss curvature, and polar Gauss direction**:
  `ConvexBody.IsSmoothStrictlyConvex`, Minkowski closure properties, Gauss curvature
  `ConvexBody.gaussCurvature` defined by $(\det A[h_K]_x)^{-1}$, characterization of
  $0 \in \mathrm{int}(K)$ via strict positivity of $h_K$ on the unit sphere, and the polar Gauss
  direction `ConvexBody.polarGaussDir` ($x^\ast = D h_K(x) / \|D h_K(x)\|$).
- **Boundary parameterization, smoothness, strict convexity, and unit-sphere rigidity**:
  nonemptiness of the interior, $\partial K = D h_K(\mathbb{S}^{d-1})$, smoothness
  (`ConvexBody.IsSmooth`) and strict convexity (`StrictConvex ℝ`) of $C^2_+$ bodies in dimension
  $d \ge 2$, and the characterization $\partial K = \mathbb{S}^{d-1} \iff K = \overline{B}(0, 1)$.
- **Smooth polar duality and the polar Gauss curvature identity**:
  determinant identity $\det D(h_K D h_K)(x) = h_K(x)^{\dim E + 1} / \mathcal{K}_K(x)$,
  polarity preservation (`ConvexBody.IsSmoothStrictlyConvex.polarBody`), dual support and gradient
  evaluations at $x^\ast$, involutivity $(x^\ast)^\ast = x$, and the polar Gauss curvature identity
  $h_K(x)^{n+2} h_{K^\circ}(x^\ast)^{n+2} / (\mathcal{K}_K(x) \mathcal{K}_{K^\circ}(x^\ast)) = 1$,
  together with positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `ConvexBody.IsSmoothStrictlyConvex`, `ConvexBody.gaussCurvature`, `ConvexBody.polarGaussDir`
- `ConvexBody.zero_mem_interior_iff_forall_sphere_pos`, `ConvexBody.IsC2Plus.interior_nonempty`,
  `ConvexBody.IsC2Plus.frontier_eq_image_gradient`,
  `ConvexBody.IsC2Plus.isSmooth_of_two_le_finrank`,
  `ConvexBody.IsC2Plus.strictConvex_of_two_le_finrank`,
  `ConvexBody.frontier_eq_sphere_iff_eq_closedBall`
- `ConvexBody.IsC2Plus.det_fderiv_innerSupportFun_smul_gradient`,
  `ConvexBody.IsSmoothStrictlyConvex.polarBody`, `ConvexBody.polarBody_innerSupportFun_gradient`,
  `ConvexBody.polarBody_innerSupportFun_polarGaussDir`,
  `ConvexBody.polarBody_gradient_polarGaussDir`, `ConvexBody.polarBody_polarGaussDir_involutive`,
  `ConvexBody.polarBody_gaussCurvature_finrank_eq_one`, `ConvexBody.polarBody_gaussCurvature_eq_one`

## References

* Yingxiang Hu, Mohammad N. Ivaki, *On the uniqueness of solutions to the isotropic $L_{p}$ dual
  Minkowski problem*, arXiv:2309.15598 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ContDiff Gradient Pointwise RealInnerProductSpace

namespace ConvexBody

/-! ### Private directional and calculus helpers -/

private lemma sphere_val_ne_zero {E : Type*} [NormedAddCommGroup E]
    (u : Metric.sphere (0 : E) 1) : (u : E) ≠ 0 := fun h0 ↦ by
  have hnorm := norm_eq_of_mem_sphere u; rw [h0, norm_zero] at hnorm; norm_num at hnorm

private lemma norm_inv_smul_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_pos_iff.mpr hx).ne']

private def unitDir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} (hx : x ≠ 0) :
    Metric.sphere (0 : E) 1 :=
  ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_inv_smul_eq_one hx)⟩

private lemma norm_smul_unitDir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    (hx : x ≠ 0) : ‖x‖ • (unitDir hx : E) = x := by
  simp [unitDir, smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hx).ne']

private lemma differentiableAt_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {h : E → ℝ} (hh_diff : ContDiffOn ℝ 2 h ({0}ᶜ : Set E)) {x : E}
    (hx : x ≠ 0) : DifferentiableAt ℝ h x :=
  (hh_diff.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx)).differentiableAt (by simp)

private lemma hasFDerivAt_eq_innerSL_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {h : E → ℝ}
    (hh_diff : ContDiffOn ℝ 2 h ({0}ᶜ : Set E)) {x : E} (hx : x ≠ 0) :
    HasFDerivAt h (innerSL ℝ (gradient h x)) x := by
  convert (differentiableAt_of_contDiffOn hh_diff hx).hasGradientAt.hasFDerivAt using 1
  ext v; simp

private lemma gradient_differentiableAt_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {h : E → ℝ}
    (hh_diff : ContDiffOn ℝ 2 h ({0}ᶜ : Set E)) {x : E} (hx : x ≠ 0) :
    DifferentiableAt ℝ (gradient h) x :=
  ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.differentiableAt).comp x
    (((hh_diff.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx)).fderiv_right
      le_rfl).differentiableAt one_ne_zero)

private lemma eq_gradient_of_le_of_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {h : E → ℝ} (hh_diff : ContDiffOn ℝ 2 h ({0}ᶜ : Set E)) {p u : E}
    (hu : u ≠ 0) (hle : ∀ v : E, ⟪p, v⟫ ≤ h v) (heq : ⟪p, u⟫ = h u) : p = gradient h u := by
  have hmin : IsLocalMin (fun v : E ↦ h v - ⟪p, v⟫) u :=
    Filter.Eventually.of_forall fun v ↦ by dsimp only; linarith [hle v, heq]
  have hzero := hmin.fderiv_eq_zero
  have hsub : HasFDerivAt (fun v : E ↦ h v - ⟪p, v⟫) (innerSL ℝ (gradient h u) - innerSL ℝ p) u :=
    (hasFDerivAt_eq_innerSL_gradient hh_diff hu).sub (innerSL ℝ p).hasFDerivAt
  rw [hsub.fderiv] at hzero
  have hdiff : ∀ v : E, ⟪gradient h u - p, v⟫ = 0 := fun v ↦ by
    simpa [inner_sub_left] using DFunLike.congr_fun hzero v
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp (hdiff (gradient h u - p)))).symm

private lemma isOuterNormal_ne_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ConvexBody E} {p u : E} (hu : K.IsOuterNormal p u) : u ≠ 0 := fun h0 ↦ by
  have hn := hu.norm_eq_one; rw [h0, norm_zero] at hn; norm_num at hn

private lemma mem_frontier_of_mem_of_inner_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ConvexBody E} {p u : E} (hp : p ∈ (K : Set E)) (hu : ‖u‖ = 1)
    (hpu : ⟪p, u⟫ = K.innerSupportFun u) : p ∈ frontier (K : Set E) := by
  refine ⟨subset_closure hp, fun hp_int ↦ ?_⟩
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp_int
  have hpert : p + (δ / 2) • u ∈ (K : Set E) := interior_subset (hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (half_pos hδ_pos).le, hu, mul_one]
    exact half_lt_self hδ_pos))
  have hle := K.inner_le_innerSupportFun u hpert
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one,
    hpu] at hle
  linarith

/-! ### Smooth strictly convex bodies, Gauss curvature, and polar Gauss direction -/

section SmoothStrictlyConvex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A convex body `K` in a complete real inner product space `E` is *smooth and strictly convex*
(of class $C^\infty_+$) if its inner support function is $C^\infty$ on $E \setminus \{0\}$ and
`K.IsC2Plus` holds. -/
def IsSmoothStrictlyConvex (K : ConvexBody E) : Prop :=
  ContDiffOn ℝ ∞ K.innerSupportFun ({0}ᶜ : Set E) ∧ K.IsC2Plus

/-- Definitional unfolding of `ConvexBody.IsSmoothStrictlyConvex`. -/
theorem isSmoothStrictlyConvex_def (K : ConvexBody E) :
    K.IsSmoothStrictlyConvex = (ContDiffOn ℝ ∞ K.innerSupportFun ({0}ᶜ : Set E) ∧ K.IsC2Plus) :=
  (rfl)

@[simp, grind =]
theorem isSmoothStrictlyConvex_iff {K : ConvexBody E} :
    K.IsSmoothStrictlyConvex ↔ ContDiffOn ℝ ∞ K.innerSupportFun ({0}ᶜ : Set E) ∧ K.IsC2Plus :=
  Iff.rfl

/-- The inner support function of a $C^\infty_+$ convex body is $C^\infty$ on
$E \setminus \{0\}$. -/
theorem IsSmoothStrictlyConvex.contDiffOn {K : ConvexBody E} (hK : K.IsSmoothStrictlyConvex) :
    ContDiffOn ℝ ∞ K.innerSupportFun ({0}ᶜ : Set E) := hK.1

/-- Every $C^\infty_+$ convex body is of class $C^2_+$ (`ConvexBody.IsC2Plus`). -/
theorem IsSmoothStrictlyConvex.isC2Plus {K : ConvexBody E} (hK : K.IsSmoothStrictlyConvex) :
    K.IsC2Plus := hK.2

/-- The inner support function of a $C^\infty_+$ convex body is $C^k$ on $E \setminus \{0\}$ for
every $k \le \infty$. -/
theorem IsSmoothStrictlyConvex.contDiffOn_of_le {K : ConvexBody E}
    (hK : K.IsSmoothStrictlyConvex) {k : WithTop ℕ∞} (hk : k ≤ ∞) :
    ContDiffOn ℝ k K.innerSupportFun ({0}ᶜ : Set E) := hK.contDiffOn.of_le hk

/-- The Minkowski sum of two $C^\infty_+$ convex bodies is $C^\infty_+$. -/
theorem IsSmoothStrictlyConvex.add {K L : ConvexBody E} (hK : K.IsSmoothStrictlyConvex)
    (hL : L.IsSmoothStrictlyConvex) : (K + L).IsSmoothStrictlyConvex := by
  refine ⟨?_, hK.isC2Plus.add hL.isC2Plus⟩
  rw [show (K + L).innerSupportFun = fun x ↦ K.innerSupportFun x + L.innerSupportFun x from
    funext fun x ↦ by
      rw [innerSupportFun_eq_supportFun_toDual, supportFun_add,
        ← innerSupportFun_eq_supportFun_toDual, ← innerSupportFun_eq_supportFun_toDual]]
  exact hK.contDiffOn.add hL.contDiffOn

/-- A positive scalar multiple of a $C^\infty_+$ convex body is $C^\infty_+$. -/
theorem IsSmoothStrictlyConvex.smul {K : ConvexBody E} (hK : K.IsSmoothStrictlyConvex) {c : ℝ}
    (hc : 0 < c) : (c • K).IsSmoothStrictlyConvex := by
  refine ⟨?_, hK.isC2Plus.smul hc⟩
  rw [show (c • K).innerSupportFun = fun x ↦ c * K.innerSupportFun x from
    funext fun x ↦ by
      rw [innerSupportFun_eq_supportFun_toDual, supportFun_smul_eq_mul_of_nonneg hc.le,
        ← innerSupportFun_eq_supportFun_toDual]]
  exact contDiffOn_const.mul hK.contDiffOn

/-- Any translate of a $C^\infty_+$ convex body is $C^\infty_+$. -/
theorem IsSmoothStrictlyConvex.vadd {K : ConvexBody E} (hK : K.IsSmoothStrictlyConvex) (w : E) :
    (w +ᵥ K).IsSmoothStrictlyConvex := by
  refine ⟨?_, hK.isC2Plus.vadd w⟩
  rw [show (w +ᵥ K).innerSupportFun = fun x ↦ ⟪w, x⟫ + K.innerSupportFun x from
    funext fun x ↦ innerSupportFun_vadd w K x]
  exact (InnerProductSpace.toDual ℝ E w).contDiff.contDiffOn.add hK.contDiffOn

end SmoothStrictlyConvex

section GaussCurvatureAndPolarDir

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma innerSupportFun_closedBall_eq (x₀ : E) {r : ℝ} (hr : 0 ≤ r) :
    (ConvexBody.closedBall x₀ _ hr).innerSupportFun = fun x ↦ ⟪x₀, x⟫ + r * ‖x‖ := by
  ext x
  rw [innerSupportFun_eq_supportFun_toDual, supportFun_closedBall,
    InnerProductSpace.toDual_apply_apply, real_inner_comm, LinearIsometryEquiv.norm_map]

/-- Every closed ball of strictly positive radius in a finite-dimensional real inner product space
is smooth and strictly convex ($C^\infty_+$). -/
theorem IsSmoothStrictlyConvex.closedBall (x₀ : E) {r : ℝ} (hr : 0 < r) :
    (ConvexBody.closedBall x₀ _ hr.le).IsSmoothStrictlyConvex := by
  refine ⟨?_, IsC2Plus.closedBall x₀ hr⟩
  rw [innerSupportFun_closedBall_eq x₀ hr.le]
  have hnorm : ContDiffOn ℝ ∞ (fun x : E ↦ ‖x‖) ({0}ᶜ : Set E) :=
    fun _ hx ↦ (contDiffAt_norm ℝ hx).contDiffWithinAt
  exact (InnerProductSpace.toDual ℝ E x₀).contDiff.contDiffOn.add (contDiffOn_const.mul hnorm)

/-- The *Gauss curvature* $\mathcal{K}_K(x) = (\det A[h_K]_x)^{-1}$ of a convex body `K` at a unit
normal $x \in \mathbb{S}^{d-1}$. -/
def gaussCurvature (K : ConvexBody E) (x : Metric.sphere (0 : E) 1) : ℝ :=
  (LinearMap.det (tangentialHessian K.innerSupportFun (x : E)))⁻¹

/-- Definitional unfolding of `ConvexBody.gaussCurvature`. -/
theorem gaussCurvature_def (K : ConvexBody E) (x : Metric.sphere (0 : E) 1) :
    K.gaussCurvature x = (LinearMap.det (tangentialHessian K.innerSupportFun (x : E)))⁻¹ := (rfl)

/-- The Gauss curvature of a $C^2_+$ convex body is strictly positive at every unit direction. -/
theorem IsC2Plus.gaussCurvature_pos {K : ConvexBody E} (hK : K.IsC2Plus)
    (x : Metric.sphere (0 : E) 1) : 0 < K.gaussCurvature x := by
  rw [gaussCurvature_def]; exact inv_pos.mpr (hK.det_tangentialHessian_pos x)

/-- The Gauss curvature of a $C^2_+$ convex body is nonzero at every unit direction. -/
theorem IsC2Plus.gaussCurvature_ne_zero {K : ConvexBody E} (hK : K.IsC2Plus)
    (x : Metric.sphere (0 : E) 1) : K.gaussCurvature x ≠ 0 := (hK.gaussCurvature_pos x).ne'

/-- For a $C^2_+$ convex body, the determinant of the tangential Hessian at $x$ equals
$\mathcal{K}_K(x)^{-1}$. -/
theorem IsC2Plus.det_tangentialHessian_eq_inv_gaussCurvature {K : ConvexBody E}
    (hK : K.IsC2Plus) (x : Metric.sphere (0 : E) 1) :
    LinearMap.det (tangentialHessian K.innerSupportFun (x : E)) = (K.gaussCurvature x)⁻¹ :=
  eq_inv_of_mul_eq_one_left
    (by rw [gaussCurvature_def]; exact mul_inv_cancel₀ (hK.det_tangentialHessian_pos x).ne')

/-- The Gauss curvature of a closed ball $\overline{B}(x_0, r)$ ($r > 0$) at every unit direction is
$(r^{\dim E - 1})^{-1}$. -/
theorem gaussCurvature_closedBall (x₀ : E) {r : ℝ} (hr : 0 < r) (x : Metric.sphere (0 : E) 1) :
    (ConvexBody.closedBall x₀ _ hr.le).gaussCurvature x = (r ^ (Module.finrank ℝ E - 1))⁻¹ := by
  have hx_ne : (x : E) ≠ 0 := sphere_val_ne_zero x
  have hnorm_two : ContDiffOn ℝ 2 (fun z : E ↦ ‖z‖) ({0}ᶜ : Set E) :=
    fun _ hz ↦ (contDiffAt_norm ℝ hz).contDiffWithinAt
  have hev : gradient (ConvexBody.closedBall x₀ _ hr.le).innerSupportFun =ᶠ[𝓝 (x : E)]
      fun z : E ↦ x₀ + r • gradient (fun y : E ↦ ‖y‖) z := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx_ne] with z hz
    rw [innerSupportFun_closedBall_eq x₀ hr.le]
    exact (hasGradientAt_iff_hasFDerivAt.mpr (by
      rw [map_add, map_smul]
      exact (InnerProductSpace.toDual ℝ E x₀).hasFDerivAt.add
        ((differentiableAt_of_contDiffOn hnorm_two hz).hasGradientAt.hasFDerivAt.const_mul
          r))).gradient
  have hfderiv : fderiv ℝ (gradient (ConvexBody.closedBall x₀ _ hr.le).innerSupportFun) (x : E) =
      r • fderiv ℝ (gradient (fun y : E ↦ ‖y‖)) (x : E) := by
    rw [hev.fderiv_eq]
    have hd := (hasFDerivAt_const x₀ (x : E)).add
      ((gradient_differentiableAt_of_contDiffOn hnorm_two hx_ne).hasFDerivAt.const_smul r)
    rw [zero_add] at hd
    exact hd.fderiv
  have hhess : tangentialHessian (ConvexBody.closedBall x₀ _ hr.le).innerSupportFun (x : E) =
      r • LinearMap.id := by
    ext v
    have hv := congrArg Subtype.val (LinearMap.congr_fun
      (tangentialHessian_norm_eq_id (norm_eq_of_mem_sphere x)) v)
    rw [coe_tangentialHessian_apply] at hv ⊢
    rw [hfderiv, smul_apply, map_smul, hv]; rfl
  have hfin : Module.finrank ℝ (ℝ ∙ (x : E))ᗮ = Module.finrank ℝ E - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (x : E))
    rw [finrank_span_singleton hx_ne] at hsum; omega
  rw [gaussCurvature_def, hhess, LinearMap.det_smul, hfin, LinearMap.det_id, mul_one]

/-- The Gauss curvature of any closed ball of radius $1$ equals $1$ everywhere on the unit
sphere. -/
@[simp, grind =]
theorem gaussCurvature_closedBall_one (x₀ : E) (x : Metric.sphere (0 : E) 1) :
    (ConvexBody.closedBall x₀ 1 zero_le_one).gaussCurvature x = 1 := by
  simpa using gaussCurvature_closedBall x₀ zero_lt_one x

/-- In a finite-dimensional real inner product space, $0 \in \mathrm{int}(K)$ if and only if
$h_K(x) > 0$ for every unit vector $x \in \mathbb{S}^{d-1}$. -/
theorem zero_mem_interior_iff_forall_sphere_pos (K : ConvexBody E) :
    (0 : E) ∈ interior (K : Set E) ↔
      ∀ x : Metric.sphere (0 : E) 1, 0 < K.innerSupportFun (x : E) := by
  refine ⟨fun h0 x ↦ (K.innerSupportFun_pos_iff h0).mpr (sphere_val_ne_zero x), fun hpos ↦ ?_⟩
  by_cases hsub : Subsingleton E
  · obtain ⟨x₀, hx₀⟩ := K.nonempty
    have huniv : (K : Set E) = Set.univ :=
      Set.eq_univ_of_forall fun y ↦ Subsingleton.elim x₀ y ▸ hx₀
    rw [huniv, interior_univ]; exact mem_univ 0
  · have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
    have hcont : Continuous K.innerSupportFun := by
      rw [show K.innerSupportFun = K.supportFun ∘ InnerProductSpace.toDual ℝ E from
        funext K.innerSupportFun_eq_supportFun_toDual]
      have hlip : LipschitzWith ⟨sSup ((‖·‖) '' (K : Set E)), K.sSup_norm_image_nonneg⟩
          K.supportFun := LipschitzWith.of_dist_le_mul fun f g ↦ by
        rw [Real.dist_eq, dist_eq_norm]; exact K.abs_supportFun_sub_le f g
      exact hlip.continuous.comp (InnerProductSpace.toDual ℝ E).continuous
    obtain ⟨u₀, hu₀_sph, hu₀_min⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
      ⟨unitDir hv₀, (unitDir hv₀).property⟩ hcont.continuousOn
    set m : ℝ := K.innerSupportFun u₀
    have hm_pos : 0 < m := hpos ⟨u₀, hu₀_sph⟩
    have hsub_K : Metric.closedBall (0 : E) m ⊆ (K : Set E) := fun y hy ↦ by
      rw [K.coe_eq_halfspaces]; intro v
      by_cases hv : v = 0
      · subst hv; simp
      · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        have hyu : ⟪y, (unitDir hv : E)⟫ ≤ m :=
          (real_inner_le_norm _ _).trans (by
            rw [norm_eq_of_mem_sphere (unitDir hv), mul_one]
            exact mem_closedBall_zero_iff.mp hy)
        rw [← norm_smul_unitDir hv, K.innerSupportFun_smul_of_nonneg _ hv_pos.le,
          real_inner_smul_right]
        exact mul_le_mul_of_nonneg_left (hyu.trans (hu₀_min (unitDir hv).property)) hv_pos.le
    exact interior_mono hsub_K (mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds 0 hm_pos))

/-- For a $C^2_+$ convex body containing $0$ in its interior, the gradient of its inner support
function never vanishes on the unit sphere. -/
theorem IsC2Plus.gradient_innerSupportFun_ne_zero {K : ConvexBody E} (hK : K.IsC2Plus)
    (h0 : (0 : E) ∈ interior (K : Set E)) (x : Metric.sphere (0 : E) 1) :
    gradient K.innerSupportFun (x : E) ≠ 0 := fun hzero ↦ by
  have heq := inner_gradient_self_eq (isC2Plus_iff.mp hK).1
    (fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc) (sphere_val_ne_zero x)
  rw [hzero, inner_zero_left] at heq
  exact ((zero_mem_interior_iff_forall_sphere_pos K).mp h0 x).ne heq

/-- When $0 \in \mathrm{int}(K)$, the *polar Gauss direction*
$x^\ast = D h_K(x) / \|D h_K(x)\| \in \mathbb{S}^{d-1}$ associated to $x \in \mathbb{S}^{d-1}$. -/
def polarGaussDir {K : ConvexBody E} (hK : K.IsC2Plus) (h0 : (0 : E) ∈ interior (K : Set E))
    (x : Metric.sphere (0 : E) 1) : Metric.sphere (0 : E) 1 :=
  ⟨‖gradient K.innerSupportFun (x : E)‖⁻¹ • gradient K.innerSupportFun (x : E),
    mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_pos_iff.mpr (hK.gradient_innerSupportFun_ne_zero h0 x)).ne'])⟩

/-- Definitional unfolding of `ConvexBody.polarGaussDir`. -/
theorem polarGaussDir_def {K : ConvexBody E} (hK : K.IsC2Plus) (h0 : (0 : E) ∈ interior (K : Set E))
    (x : Metric.sphere (0 : E) 1) :
    K.polarGaussDir hK h0 x =
      ⟨‖gradient K.innerSupportFun (x : E)‖⁻¹ • gradient K.innerSupportFun (x : E),
        mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
            inv_mul_cancel₀ (norm_pos_iff.mpr (hK.gradient_innerSupportFun_ne_zero h0 x)).ne'])⟩ :=
  (rfl)

@[simp, grind =]
theorem coe_polarGaussDir {K : ConvexBody E} (hK : K.IsC2Plus) (h0 : (0 : E) ∈ interior (K : Set E))
    (x : Metric.sphere (0 : E) 1) :
    (K.polarGaussDir hK h0 x : E) =
      ‖gradient K.innerSupportFun (x : E)‖⁻¹ • gradient K.innerSupportFun (x : E) := (rfl)

end GaussCurvatureAndPolarDir

/-! ### Boundary parameterization, strict convexity, smoothness, and unit-sphere rigidity -/

section BoundaryAndRigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- For a $C^2_+$ convex body `K`, the support gradient `gradient K.innerSupportFun (x : E)` at any
unit vector $x \in \mathbb{S}^{d-1}$ lies on the topological boundary $\partial K$. -/
theorem IsC2Plus.gradient_innerSupportFun_mem_frontier {K : ConvexBody E} (hK : K.IsC2Plus)
    (x : Metric.sphere (0 : E) 1) : gradient K.innerSupportFun (x : E) ∈ frontier (K : Set E) := by
  have hh_diff := (isC2Plus_iff.mp hK).1
  have hh_hom : ∀ z (c : ℝ), 0 ≤ c → K.innerSupportFun (c • z) = c * K.innerSupportFun z :=
    fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc
  have hx_ne : (x : E) ≠ 0 := sphere_val_ne_zero x
  have hp_mem : gradient K.innerSupportFun (x : E) ∈ (K : Set E) := by
    rw [K.coe_eq_halfspaces]
    exact fun v ↦ inner_gradient_le_of_subadd hh_diff hh_hom K.innerSupportFun_add_le hx_ne v
  exact mem_frontier_of_mem_of_inner_eq hp_mem (norm_eq_of_mem_sphere x)
    (inner_gradient_self_eq hh_diff hh_hom hx_ne)

/-- For a $C^2_+$ convex body `K` and $x \in \mathbb{S}^{d-1}$, $(x : E)$ is an outer unit normal
to `K` at `gradient K.innerSupportFun (x : E)`. -/
theorem IsC2Plus.isOuterNormal_gradient_sphere {K : ConvexBody E} (hK : K.IsC2Plus)
    (x : Metric.sphere (0 : E) 1) :
    K.IsOuterNormal (gradient K.innerSupportFun (x : E)) (x : E) := by
  rw [isOuterNormal_iff]
  refine ⟨hK.gradient_innerSupportFun_mem_frontier x, norm_eq_of_mem_sphere x, fun y hy ↦ ?_⟩
  rw [real_inner_comm y (x : E), real_inner_comm _ (x : E),
    inner_gradient_self_eq (isC2Plus_iff.mp hK).1
      (fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc) (sphere_val_ne_zero x)]
  exact K.inner_le_innerSupportFun (x : E) hy

/-- For a $C^2_+$ convex body `K`, if $u$ is an outer unit normal to `K` at $p$, then
$p = D h_K(u)$. -/
theorem IsC2Plus.eq_gradient_innerSupportFun_of_isOuterNormal {K : ConvexBody E} (hK : K.IsC2Plus)
    {p u : E} (hu : K.IsOuterNormal p u) : p = gradient K.innerSupportFun u := by
  obtain ⟨y₀, hy₀, hy₀_eq⟩ := K.exists_mem_inner_eq_innerSupportFun u
  have hpu_ge : K.innerSupportFun u ≤ ⟪p, u⟫ := by
    rw [← hy₀_eq, real_inner_comm u y₀, real_inner_comm u p]; exact hu.inner_le hy₀
  exact eq_gradient_of_le_of_eq (isC2Plus_iff.mp hK).1 (isOuterNormal_ne_zero hu)
    (fun v ↦ K.inner_le_innerSupportFun v hu.mem)
    (le_antisymm (K.inner_le_innerSupportFun u hu.mem) hpu_ge)

private lemma width_pos_of_isC2Plus {K : ConvexBody E} (hK : K.IsC2Plus)
    (hdim : 2 ≤ Module.finrank ℝ E) (u : Metric.sphere (0 : E) 1) :
    0 < K.innerSupportFun (u : E) + K.innerSupportFun (-(u : E)) := by
  let h := K.innerSupportFun
  have hh_diff := (isC2Plus_iff.mp hK).1
  have hh_hom : ∀ z (c : ℝ), 0 ≤ c → h (c • z) = c * h z :=
    fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc
  have hu_ne : (u : E) ≠ 0 := sphere_val_ne_zero u
  have hrank : 0 < Module.finrank ℝ (ℝ ∙ (u : E))ᗮ := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (u : E))
    rw [finrank_span_singleton hu_ne] at hsum; omega
  have : Nontrivial (ℝ ∙ (u : E))ᗮ := Module.nontrivial_of_finrank_pos hrank
  obtain ⟨w, hw⟩ := exists_ne (0 : (ℝ ∙ (u : E))ᗮ)
  have hw_ne : (w : E) ≠ 0 := Subtype.coe_ne_coe.mpr hw
  have huw : ⟪(u : E), (w : E)⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property
  have hray_ne (t : ℝ) : (w : E) + t • (u : E) ≠ 0 := fun hzero ↦ by
    have hin := congrArg (fun z : E ↦ ⟪z, (w : E)⟫) hzero
    simp only [inner_add_left, real_inner_smul_left, huw, mul_zero, add_zero,
      real_inner_self_eq_norm_sq, inner_zero_left] at hin
    exact hw_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hin))
  let g : ℝ → ℝ := fun t ↦ h ((w : E) + t • (u : E))
  let g' : ℝ → ℝ := fun t ↦ ⟪gradient h ((w : E) + t • (u : E)), (u : E)⟫
  have hray_d (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (w : E) + s • (u : E)) (u : E) t := by
    simpa [one_smul] using ((hasDerivAt_id t).smul_const (u : E)).const_add (w : E)
  have hg_d (t : ℝ) : HasDerivAt g (g' t) t := by
    have hd := (differentiableAt_of_contDiffOn hh_diff
      (hray_ne t)).hasFDerivAt.comp_hasDerivAt t (hray_d t)
    rwa [show fderiv ℝ h ((w : E) + t • (u : E)) (u : E) = g' t by
      dsimp only [g']; rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]] at hd
  have hg'_d (t : ℝ) :
      HasDerivAt g' ⟪fderiv ℝ (gradient h) ((w : E) + t • (u : E)) (u : E), (u : E)⟫ t := by
    have hd := (InnerProductSpace.toDual ℝ E (u : E)).hasFDerivAt.comp_hasDerivAt t
      ((gradient_differentiableAt_of_contDiffOn hh_diff (hray_ne t)).hasFDerivAt.comp_hasDerivAt t
        (hray_d t))
    change HasDerivAt (fun s ↦ ⟪(u : E), gradient h ((w : E) + s • (u : E))⟫)
      ⟪(u : E), fderiv ℝ (gradient h) ((w : E) + t • (u : E)) (u : E)⟫ t at hd
    rwa [show (fun s ↦ ⟪(u : E), gradient h ((w : E) + s • (u : E))⟫) = g' from
      funext fun _ ↦ real_inner_comm _ _, real_inner_comm] at hd
  have hg''_pos (t : ℝ) :
      0 < ⟪fderiv ℝ (gradient h) ((w : E) + t • (u : E)) (u : E), (u : E)⟫ := by
    set z : E := (w : E) + t • (u : E)
    have hz_ne : z ≠ 0 := hray_ne t
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    let q : Metric.sphere (0 : E) 1 := unitDir hz_ne
    have hq_ne : (q : E) ≠ 0 := sphere_val_ne_zero q
    let u_perp : (ℝ ∙ (q : E))ᗮ := (ℝ ∙ (q : E))ᗮ.orthogonalProjectionOnto (u : E)
    have hu_perp_ne : u_perp ≠ 0 := fun h0 ↦ by
      have hmem : (u : E) ∈ ℝ ∙ (q : E) := by
        rw [← Submodule.orthogonal_orthogonal (ℝ ∙ (q : E)),
          ← (ℝ ∙ (q : E))ᗮ.starProjection_apply_eq_zero_iff]
        exact congrArg Subtype.val h0
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      have hin := congrArg (fun x : E ↦ ⟪x, (w : E)⟫) hc
      simp only [q, unitDir, smul_smul, real_inner_smul_left, z, inner_add_left,
        real_inner_self_eq_norm_sq, huw, mul_zero, add_zero] at hin
      rcases mul_eq_zero.mp hin with hc0 | hw0
      · have : c = 0 := (mul_eq_zero.mp hc0).resolve_right (inv_ne_zero hz_pos.ne')
        rw [this, zero_smul] at hc; exact hu_ne hc.symm
      · exact hw_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hw0))
    have hscale : fderiv ℝ (gradient h) z = ‖z‖⁻¹ • fderiv ℝ (gradient h) (q : E) := by
      conv_lhs => rw [← norm_smul_unitDir hz_ne]
      exact fderiv_gradient_smul_of_pos hh_diff hh_hom hq_ne hz_pos
    have hu_decomp : (u : E) = (u_perp : E) + ⟪(q : E), (u : E)⟫ • (q : E) := by
      have hsub : (u : E) - ⟪(q : E), (u : E)⟫ • (q : E) ∈ (ℝ ∙ (q : E))ᗮ := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
          real_inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere q, one_pow,
          mul_one, sub_self]
      have h1 := (ℝ ∙ (q : E))ᗮ.starProjection_eq_self_iff.mpr hsub
      have hq_orth : (q : E) ∈ (ℝ ∙ (q : E))ᗮᗮ :=
        Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton_self (q : E))
      rw [map_sub, map_smul, (ℝ ∙ (q : E))ᗮ.starProjection_apply_eq_zero_iff.mpr hq_orth,
        smul_zero, sub_zero] at h1
      change (u : E) = (ℝ ∙ (q : E))ᗮ.starProjection (u : E) + _; rw [h1]; abel
    have hTq : fderiv ℝ (gradient h) (q : E) (q : E) = 0 :=
      fderiv_gradient_self hh_diff hh_hom hq_ne
    have hquad : ⟪fderiv ℝ (gradient h) z (u : E), (u : E)⟫ =
        ‖z‖⁻¹ * ⟪fderiv ℝ (gradient h) (q : E) (u_perp : E), (u_perp : E)⟫ := by
      rw [hscale, smul_apply, real_inner_smul_left]; congr 1
      conv_lhs => rw [hu_decomp]
      rw [map_add, map_smul, hTq, smul_zero, add_zero, inner_add_right, real_inner_smul_right,
        inner_fderiv_gradient_symm hh_diff hq_ne (u_perp : E) (q : E), hTq, inner_zero_right,
        mul_zero, add_zero]
    rw [hquad]
    exact mul_pos (inv_pos.mpr hz_pos) ((isC2Plus_iff.mp hK).2 q u_perp hu_perp_ne)
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_deriv_eq_slope g (show (-1 : ℝ) < 0 by norm_num)
    (fun t _ ↦ (hg_d t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hg_d t).differentiableAt.differentiableWithinAt)
  obtain ⟨c₂, hc₂, hslope₂⟩ := exists_deriv_eq_slope g zero_lt_one
    (fun t _ ↦ (hg_d t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hg_d t).differentiableAt.differentiableWithinAt)
  obtain ⟨c₃, _, hslope₃⟩ := exists_deriv_eq_slope g' (hc₁.2.trans hc₂.1)
    (fun t _ ↦ (hg'_d t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hg'_d t).differentiableAt.differentiableWithinAt)
  have hlt_deriv : g' c₁ < g' c₂ := by
    have hpos₃ : 0 < (g' c₂ - g' c₁) / (c₂ - c₁) := by
      rw [← hslope₃, (hg'_d c₃).deriv]; exact hg''_pos c₃
    linarith [(div_pos_iff_of_pos_right (sub_pos.mpr (hc₁.2.trans hc₂.1))).mp hpos₃]
  rw [← (hg_d c₁).deriv, ← (hg_d c₂).deriv, hslope₁, hslope₂] at hlt_deriv
  have hstrict : 2 * h (w : E) < h ((w : E) + (u : E)) + h ((w : E) + -(u : E)) := by
    linarith [show g 0 = h (w : E) by simp [g], show g 1 = h ((w : E) + (u : E)) by simp [g],
      show g (-1) = h ((w : E) + -(u : E)) by simp [g]]
  linarith [K.innerSupportFun_add_le (w : E) (u : E), K.innerSupportFun_add_le (w : E) (-(u : E))]

/-- Every $C^2_+$ convex body in a finite-dimensional real inner product space of dimension at
least $2$ has nonempty interior. -/
theorem IsC2Plus.interior_nonempty {K : ConvexBody E} (hK : K.IsC2Plus)
    (hdim : 2 ≤ Module.finrank ℝ E) : (interior (K : Set E)).Nonempty := by
  have h0_sym : (0 : E) ∈ interior (K.centralSymmetral : Set E) := by
    rw [zero_mem_interior_iff_forall_sphere_pos]; intro u
    rw [innerSupportFun_eq_supportFun_toDual, supportFun_centralSymmetral, ← map_neg,
      ← innerSupportFun_eq_supportFun_toDual, ← innerSupportFun_eq_supportFun_toDual]
    linarith [width_pos_of_isC2Plus hK hdim u]
  obtain ⟨r, hr_pos, hr_ball⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp h0_sym)
  set d : ℕ := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  let b := stdOrthonormalBasis ℝ E
  have hmem_sym (i : Fin d) : ∃ p ∈ K, ∃ q ∈ K, (1 / 2 : ℝ) • (p - q) = r • b i := by
    rw [← mem_centralSymmetral_iff]; refine hr_ball ?_
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr_pos.le, b.orthonormal.1 i,
      mul_one]
  choose p hp q hq hpq using hmem_sym
  have hdiff (i : Fin d) : p i - q i = (2 * r) • b i := by
    simpa [smul_smul] using congrArg ((2 : ℝ) • ·) (hpq i)
  let c : E := ∑ i : Fin d, ((2 * (d : ℝ))⁻¹ • p i + (2 * (d : ℝ))⁻¹ • q i)
  refine ⟨c, mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (Metric.ball_mem_nhds c (div_pos hr_pos hd_pos)) fun z hz ↦ ?_)⟩
  set y : E := z - c
  have hy_norm : ‖y‖ < r / d := by simpa [Metric.mem_ball, dist_eq_norm, y] using hz
  let α : Fin d → ℝ := fun i ↦ (2 * r)⁻¹ * ⟪b i, y⟫
  have hα_abs (i : Fin d) : |α i| ≤ (2 * (d : ℝ))⁻¹ := by
    have hbi : |⟪b i, y⟫| ≤ r / d :=
      ((abs_real_inner_le_norm (b i) y).trans_eq (by rw [b.orthonormal.1 i, one_mul])).trans
        hy_norm.le
    rw [abs_mul, abs_of_pos (inv_pos.mpr (by positivity))]
    exact (mul_le_mul_of_nonneg_left hbi (by positivity)).trans_eq
      (by field_simp [hr_pos.ne', hd_pos.ne'])
  let w : Fin d ⊕ Fin d → ℝ :=
    Sum.elim (fun i ↦ (2 * (d : ℝ))⁻¹ + α i) (fun i ↦ (2 * (d : ℝ))⁻¹ - α i)
  let pts : Fin d ⊕ Fin d → E := Sum.elim p q
  have hw_nonneg (k : Fin d ⊕ Fin d) : 0 ≤ w k := by
    rcases k with i | i <;> dsimp only [w, Sum.elim_inl, Sum.elim_inr] <;>
      linarith [(abs_le.mp (hα_abs i)).1, (abs_le.mp (hα_abs i)).2]
  have hw_sum : ∑ k : Fin d ⊕ Fin d, w k = 1 := by
    rw [Fintype.sum_sum_type]
    simp only [w, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib, add_add_sub_cancel,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hd_pos.ne']; ring
  have hz_eq : ∑ k : Fin d ⊕ Fin d, w k • pts k = z := by
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    have hterm (i : Fin d) :
        ((2 * (d : ℝ))⁻¹ + α i) • p i + ((2 * (d : ℝ))⁻¹ - α i) • q i =
          ((2 * (d : ℝ))⁻¹ • p i + (2 * (d : ℝ))⁻¹ • q i) + ⟪b i, y⟫ • b i := by
      have hαp : α i • (p i - q i) = ⟪b i, y⟫ • b i := by
        rw [hdiff i, smul_smul]; congr 1; dsimp only [α]; field_simp [hr_pos.ne']
      calc ((2 * (d : ℝ))⁻¹ + α i) • p i + ((2 * (d : ℝ))⁻¹ - α i) • q i
          = ((2 * (d : ℝ))⁻¹ • p i + (2 * (d : ℝ))⁻¹ • q i) + α i • (p i - q i) := by module
        _ = ((2 * (d : ℝ))⁻¹ • p i + (2 * (d : ℝ))⁻¹ • q i) + ⟪b i, y⟫ • b i := by rw [hαp]
    simp only [w, pts, Sum.elim_inl, Sum.elim_inr, hterm]
    rw [Finset.sum_add_distrib, show ∑ i : Fin d, ⟪b i, y⟫ • b i = y from b.sum_repr' y]
    change c + (z - c) = z; abel
  rw [← hz_eq]
  exact K.convex.sum_mem (fun k _ ↦ hw_nonneg k) hw_sum fun k _ ↦ by
    rcases k with i | i <;> [exact hp i; exact hq i]

/-- For a $C^2_+$ convex body `K` in dimension $d \ge 2$, the topological boundary $\partial K$ is
the image of the unit sphere under `gradient K.innerSupportFun`. -/
theorem IsC2Plus.frontier_eq_image_gradient {K : ConvexBody E} (hK : K.IsC2Plus)
    (hdim : 2 ≤ Module.finrank ℝ E) :
    frontier (K : Set E) =
      (fun x : Metric.sphere (0 : E) 1 ↦ gradient K.innerSupportFun (x : E)) '' Set.univ := by
  ext p; constructor
  · intro hp
    obtain ⟨u, hu⟩ := K.exists_isOuterNormal (hK.interior_nonempty hdim) hp
    exact ⟨⟨u, mem_sphere_zero_iff_norm.mpr hu.norm_eq_one⟩, mem_univ _,
      (hK.eq_gradient_innerSupportFun_of_isOuterNormal hu).symm⟩
  · rintro ⟨x, -, rfl⟩; exact hK.gradient_innerSupportFun_mem_frontier x

/-- Every $C^2_+$ convex body in dimension $d \ge 2$ is smooth (`ConvexBody.IsSmooth`): it has
nonempty interior and a unique supporting outer unit normal at every boundary point. -/
theorem IsC2Plus.isSmooth_of_two_le_finrank {K : ConvexBody E} (hK : K.IsC2Plus)
    (hdim : 2 ≤ Module.finrank ℝ E) : K.IsSmooth := by
  have hint := hK.interior_nonempty hdim
  rw [isSmooth_iff]
  refine ⟨hint, fun p hp ↦ ?_⟩
  obtain ⟨u₀, hu₀⟩ := K.exists_isOuterNormal hint hp
  refine ⟨u₀, hu₀, fun u hu ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := hint
  let K₀ : ConvexBody E := (-x₀) +ᵥ K
  have hK₀ : K₀.IsC2Plus := hK.vadd (-x₀)
  have h0 : (0 : E) ∈ interior (K₀ : Set E) := by
    rw [coe_vadd, interior_vadd, Set.mem_vadd_set]; exact ⟨x₀, hx₀, neg_add_cancel x₀⟩
  have hgrad_shift (v : E) (hv : v ≠ 0) :
      gradient K₀.innerSupportFun v = -x₀ + gradient K.innerSupportFun v := by
    rw [show K₀.innerSupportFun = fun z ↦ ⟪-x₀, z⟫ + K.innerSupportFun z from
      funext (innerSupportFun_vadd (-x₀) K)]
    have hdK := (differentiableAt_of_contDiffOn (isC2Plus_iff.mp hK).1 hv).hasGradientAt.hasFDerivAt
    exact (hasGradientAt_iff_hasFDerivAt.mpr
      (by rw [map_add]; exact (InnerProductSpace.toDual ℝ E (-x₀)).hasFDerivAt.add hdK)).gradient
  refine hK₀.gradient_injOn_sphere
    (fun v hv ↦ (zero_mem_interior_iff_forall_sphere_pos K₀).mp h0
      ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩) hu.norm_eq_one hu₀.norm_eq_one ?_
  rw [hgrad_shift u (isOuterNormal_ne_zero hu), hgrad_shift u₀ (isOuterNormal_ne_zero hu₀),
    ← hK.eq_gradient_innerSupportFun_of_isOuterNormal hu,
    ← hK.eq_gradient_innerSupportFun_of_isOuterNormal hu₀]

/-- Every $C^2_+$ convex body in dimension $d \ge 2$ is strictly convex. -/
theorem IsC2Plus.strictConvex_of_two_le_finrank {K : ConvexBody E} (hK : K.IsC2Plus)
    (hdim : 2 ≤ Module.finrank ℝ E) : StrictConvex ℝ (K : Set E) := by
  rw [K.strictConvex_iff_no_segment_frontier]
  intro p hp q hq hseg
  by_cases hpq : p = q
  · exact hpq
  · let m : E := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q
    obtain ⟨u, hu⟩ := K.exists_isOuterNormal (hK.interior_nonempty hdim)
      (hseg ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩)
    have hp_mem : p ∈ (K : Set E) := K.isClosed.closure_eq ▸ frontier_subset_closure hp
    have hq_mem : q ∈ (K : Set E) := K.isClosed.closure_eq ▸ frontier_subset_closure hq
    have hp_le : ⟪u, p⟫ ≤ ⟪u, m⟫ := hu.inner_le hp_mem
    have hq_le : ⟪u, q⟫ ≤ ⟪u, m⟫ := hu.inner_le hq_mem
    have hm_eq : ⟪u, m⟫ = (1 / 2 : ℝ) * ⟪u, p⟫ + (1 / 2 : ℝ) * ⟪u, q⟫ := by
      simp [m, inner_add_right, real_inner_smul_right]
    have hup : ⟪u, p⟫ = ⟪u, m⟫ := by linarith
    have huq : ⟪u, q⟫ = ⟪u, m⟫ := by linarith
    have hup_n : K.IsOuterNormal p u :=
      isOuterNormal_iff.mpr ⟨hp, hu.norm_eq_one, fun y hy ↦ (hu.inner_le hy).trans_eq hup.symm⟩
    have huq_n : K.IsOuterNormal q u :=
      isOuterNormal_iff.mpr ⟨hq, hu.norm_eq_one, fun y hy ↦ (hu.inner_le hy).trans_eq huq.symm⟩
    exact (hK.eq_gradient_innerSupportFun_of_isOuterNormal hup_n).trans
      (hK.eq_gradient_innerSupportFun_of_isOuterNormal huq_n).symm

/-- **Unit-sphere boundary rigidity**: the topological boundary $\partial K$ of a convex body $K$
in a finite-dimensional real inner product space coincides with the unit sphere $\mathbb{S}^{d-1}$
if and only if $K = \overline{B}(0, 1)$. -/
theorem frontier_eq_sphere_iff_eq_closedBall (K : ConvexBody E) :
    frontier (K : Set E) = Metric.sphere (0 : E) 1 ↔
      K = ConvexBody.closedBall (0 : E) 1 zero_le_one := by
  constructor
  · intro hfr
    rw [eq_iff_innerSupportFun_eq, innerSupportFun_closedBall_eq (0 : E) zero_le_one]
    ext v; simp only [inner_zero_left, zero_add, one_mul]
    by_cases hv : v = 0
    · subst hv; simp
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      set u : E := (unitDir hv : E)
      have hu_norm : ‖u‖ = 1 := norm_eq_of_mem_sphere (unitDir hv)
      have hsup_u : K.innerSupportFun u = 1 := by
        refine le_antisymm ?_ ?_
        · obtain ⟨p, hp_mem, hpu⟩ := K.exists_mem_inner_eq_innerSupportFun u
          have hp_fr := mem_frontier_of_mem_of_inner_eq hp_mem hu_norm hpu
          have hp_norm : ‖p‖ = 1 := mem_sphere_zero_iff_norm.mp (hfr ▸ hp_fr)
          exact hpu.symm.trans_le
            ((real_inner_le_norm p u).trans_eq (by rw [hp_norm, hu_norm, mul_one]))
        · have hu_mem : u ∈ (K : Set E) :=
            K.isClosed.closure_eq ▸ frontier_subset_closure (hfr.symm ▸ (unitDir hv).property)
          have huu : (1 : ℝ) = ⟪u, u⟫ := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
          exact huu.trans_le (K.inner_le_innerSupportFun u hu_mem)
      conv_lhs => rw [← norm_smul_unitDir hv]
      rw [K.innerSupportFun_smul_of_nonneg u hv_pos.le, hsup_u, mul_one]
  · rintro rfl; rw [coe_closedBall]; exact frontier_closedBall (0 : E) one_ne_zero

end BoundaryAndRigidity

/-! ### Smooth polar duality and the polar Gauss curvature identity -/

section PolarDuality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma det_smulRight_add_eq_inner_mul_det_tangentialHessian {u : E} (hu : ‖u‖ = 1)
    (g : E) (T : E →L[ℝ] E) (hsym : ∀ x y : E, ⟪T x, y⟫ = ⟪x, T y⟫) (hTu : T u = 0) :
    LinearMap.det ((innerSL ℝ u).smulRight g + T).toLinearMap =
      ⟪u, g⟫ * LinearMap.det
        ((((ℝ ∙ u)ᗮ.orthogonalProjectionOnto.comp T).comp (ℝ ∙ u)ᗮ.subtypeL).toLinearMap) := by
  let W : Submodule ℝ E := (ℝ ∙ u)ᗮ
  let L : E →ₗ[ℝ] E := ((innerSL ℝ u).smulRight g + T).toLinearMap
  have hTw_mem (x : E) : T x ∈ W := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ← hsym, hTu, inner_zero_left]
  have hW_inv : W ≤ W.comap L := fun w hw ↦ by
    change ⟪u, w⟫ • g + T w ∈ W
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw, zero_smul, zero_add]
    exact hTw_mem w
  rw [LinearMap.det_eq_det_mul_det W L hW_inv]
  have hrest : L.restrict hW_inv =
      (((W.orthogonalProjectionOnto.comp T).comp W.subtypeL).toLinearMap) := by
    ext w; change ⟪u, (w : E)⟫ • g + T (w : E) = W.starProjection (T (w : E))
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property, zero_smul, zero_add,
      W.starProjection_eq_self_iff.mpr (hTw_mem w)]
  have hquot : W.mapQ W L hW_inv = ⟪u, g⟫ • LinearMap.id := by
    refine Submodule.linearMap_qext W ?_; ext x; change W.mkQ (L x) = ⟪u, g⟫ • W.mkQ x
    rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
      show L x = ⟪u, x⟫ • g + T x from rfl, Submodule.mem_orthogonal_singleton_iff_inner_right,
      inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, ← hsym, hTu,
      inner_zero_left, add_zero, real_inner_comm g u]; ring
  have hfinrank : Module.finrank ℝ (E ⧸ W) = 1 := by
    have h1 : Module.finrank ℝ (E ⧸ W) + Module.finrank ℝ (ℝ ∙ u)ᗮ = Module.finrank ℝ E :=
      Submodule.finrank_quotient_add_finrank W
    have h2 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
    rw [finrank_span_singleton (fun h0 ↦ by rw [h0, norm_zero] at hu; norm_num at hu)] at h2; omega
  rw [hrest, hquot, LinearMap.det_smul, hfinrank, pow_one, LinearMap.det_id, mul_one, mul_comm]

private lemma hasFDerivAt_smul_gradient {f : E → ℝ} (hf_diff : ContDiffOn ℝ 2 f ({0}ᶜ : Set E))
    {z : E} (hz : z ≠ 0) :
    HasFDerivAt (fun w ↦ f w • gradient f w)
      ((innerSL ℝ (gradient f z)).smulRight (gradient f z) + f z • fderiv ℝ (gradient f) z) z := by
  convert (hasFDerivAt_eq_innerSL_gradient hf_diff hz).smul
    (gradient_differentiableAt_of_contDiffOn hf_diff hz).hasFDerivAt using 1
  ext v; simp [add_comm]

private lemma fderiv_smul_gradient_smul_of_pos {f : E → ℝ}
    (hf_diff : ContDiffOn ℝ 2 f ({0}ᶜ : Set E))
    (hf_hom : ∀ z (c : ℝ), 0 ≤ c → f (c • z) = c * f z) {z : E} (hz : z ≠ 0) {c : ℝ} (hc : 0 < c) :
    fderiv ℝ (fun w ↦ f w • gradient f w) (c • z) = fderiv ℝ (fun w ↦ f w • gradient f w) z := by
  let G : E → E := fun w ↦ f w • gradient f w
  have hL : HasFDerivAt (fun w ↦ G (c • w))
      ((fderiv ℝ G (c • z)).comp (c • ContinuousLinearMap.id ℝ E)) z :=
    (hasFDerivAt_smul_gradient hf_diff (smul_ne_zero hc.ne' hz)).differentiableAt.hasFDerivAt.comp z
      ((hasFDerivAt_id z).const_smul c)
  have hev : (fun w ↦ c • G w) =ᶠ[𝓝 z] fun w ↦ G (c • w) := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hz] with w hw
    dsimp only [G]; rw [hf_hom w c hc.le, gradient_smul_of_pos hf_diff hf_hom hw hc, mul_smul]
  have hR := (hasFDerivAt_smul_gradient hf_diff hz).differentiableAt.hasFDerivAt.const_smul c
  have hfd := (hL.congr_of_eventuallyEq hev).unique hR
  ext v
  have hv := DFunLike.congr_fun hfd v
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    map_smul] at hv
  exact smul_right_injective E hc.ne' hv

private lemma det_fderiv_smul_gradient_eq {f : E → ℝ} (hf_diff : ContDiffOn ℝ 2 f ({0}ᶜ : Set E))
    (hf_hom : ∀ z (c : ℝ), 0 ≤ c → f (c • z) = c * f z) (x : Metric.sphere (0 : E) 1) :
    LinearMap.det (fderiv ℝ (fun z ↦ f z • gradient f z) (x : E)).toLinearMap =
      (f (x : E)) ^ (Module.finrank ℝ E + 1) * LinearMap.det (tangentialHessian f (x : E)) := by
  have hx_ne : (x : E) ≠ 0 := sphere_val_ne_zero x
  have hx_norm : ‖(x : E)‖ = 1 := norm_eq_of_mem_sphere x
  rw [(hasFDerivAt_smul_gradient hf_diff hx_ne).fderiv]
  set X : E := gradient f (x : E)
  set T : E →L[ℝ] E := fderiv ℝ (gradient f) (x : E)
  set M : E →ₗ[ℝ] E := ((innerSL ℝ X).smulRight X + f (x : E) • T).toLinearMap
  have hXx : ⟪X, (x : E)⟫ = f (x : E) := inner_gradient_self_eq hf_diff hf_hom hx_ne
  have hTx : T (x : E) = 0 := fderiv_gradient_self hf_diff hf_hom hx_ne
  by_cases hfx : f (x : E) = 0
  · have hMx : M (x : E) = 0 := by
      change ⟪X, (x : E)⟫ • X + f (x : E) • T (x : E) = 0
      rw [hXx, hfx, zero_smul, zero_smul, add_zero]
    have hker : LinearMap.ker M ≠ ⊥ := fun hbot ↦
      hx_ne ((Submodule.mem_bot ℝ).mp (hbot ▸ LinearMap.mem_ker.mpr hMx))
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hker, hfx, zero_pow (Nat.succ_ne_zero _), zero_mul]
  · let φ : E →ₗ[ℝ] ℝ := (f (x : E))⁻¹ • (innerSL ℝ (X - f (x : E) • (x : E))).toLinearMap
    let P : E →ₗ[ℝ] E := LinearMap.id - φ.smulRight (x : E)
    let U : Submodule ℝ E := ℝ ∙ (x : E)
    have hφx : φ (x : E) = 0 := by
      change (f (x : E))⁻¹ * ⟪X - f (x : E) • (x : E), (x : E)⟫ = 0
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hx_norm, one_pow,
        mul_one, hXx, sub_self, mul_zero]
    have hPx : P (x : E) = (x : E) := by
      change (x : E) - φ (x : E) • (x : E) = (x : E); rw [hφx, zero_smul, sub_zero]
    have hU_inv : U ≤ U.comap P := fun w hw ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      change P (c • (x : E)) ∈ U; rw [map_smul, hPx]
      exact Submodule.smul_mem U c (Submodule.mem_span_singleton_self _)
    have hdetP : LinearMap.det P = 1 := by
      rw [LinearMap.det_eq_det_mul_det U P hU_inv]
      have hrest : P.restrict hU_inv = LinearMap.id := by
        ext ⟨w, hw⟩; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
        change P (c • (x : E)) = c • (x : E); rw [map_smul, hPx]
      have hquot : U.mapQ U P hU_inv = LinearMap.id := by
        refine Submodule.linearMap_qext U ?_; ext v
        change U.mkQ (v - φ v • (x : E)) = U.mkQ v
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, sub_sub_cancel_left]
        exact U.neg_mem (U.smul_mem (φ v) (Submodule.mem_span_singleton_self _))
      rw [hrest, hquot, LinearMap.det_id, LinearMap.det_id, mul_one]
    have hMP : M.comp P = f (x : E) • ((innerSL ℝ (x : E)).smulRight X + T).toLinearMap := by
      ext v
      have hXP : ⟪X, P v⟫ = f (x : E) * ⟪(x : E), v⟫ := by
        change ⟪X, v - ((f (x : E))⁻¹ * ⟪X - f (x : E) • (x : E), v⟫) • (x : E)⟫ = _
        rw [inner_sub_right, real_inner_smul_right, hXx, inner_sub_left, real_inner_smul_left]
        field_simp [hfx]; ring
      have hTP : T (P v) = T v := by
        change T (v - φ v • (x : E)) = T v; rw [map_sub, map_smul, hTx, smul_zero, sub_zero]
      change ⟪X, P v⟫ • X + f (x : E) • T (P v) = f (x : E) • (⟪(x : E), v⟫ • X + T v)
      rw [hXP, hTP, smul_add, mul_smul]
    rw [show LinearMap.det M = LinearMap.det (M.comp P) by rw [LinearMap.det_comp, hdetP, mul_one],
      hMP, LinearMap.det_smul, det_smulRight_add_eq_inner_mul_det_tangentialHessian hx_norm X T
        (inner_fderiv_gradient_symm hf_diff hx_ne) hTx,
      real_inner_comm X (x : E), hXx, ← tangentialHessian_def, pow_succ, mul_assoc]

private lemma pos_of_isSymmetric_nonneg_det_ne_zero {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {B : W →ₗ[ℝ] W} (hsym : B.IsSymmetric)
    (hpsd : ∀ v : W, 0 ≤ ⟪B v, v⟫) (hdet : LinearMap.det B ≠ 0) {w : W} (hw : w ≠ 0) :
    0 < ⟪B w, w⟫ := by
  refine lt_of_le_of_ne (hpsd w) fun hzero ↦ ?_
  set u : W := B w
  have hker_bot : LinearMap.ker B = ⊥ :=
    not_ne_iff.mp (mt LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hdet)
  have hu_ne : u ≠ 0 := fun hu0 ↦
    hw ((Submodule.mem_bot ℝ).mp (hker_bot ▸ LinearMap.mem_ker.mpr hu0))
  set t : ℝ := -‖u‖ ^ 2 / (⟪B u, u⟫ + 1)
  have hden_pos : 0 < ⟪B u, u⟫ + 1 := by linarith [hpsd u]
  have hquad : 0 ≤ ⟪B (w + t • u), w + t • u⟫ := hpsd (w + t • u)
  have hexp : ⟪B (w + t • u), w + t • u⟫ = 2 * t * ‖u‖ ^ 2 + t ^ 2 * ⟪B u, u⟫ := by
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      ← hzero, hsym u w]
    change 0 + t * ⟪u, u⟫ + (t * ⟪u, u⟫ + t * (t * ⟪B u, u⟫)) = _
    rw [real_inner_self_eq_norm_sq]; ring
  rw [hexp] at hquad
  have hscaled : 0 ≤ (⟪B u, u⟫ + 1) ^ 2 * (2 * t * ‖u‖ ^ 2 + t ^ 2 * ⟪B u, u⟫) :=
    mul_nonneg (sq_nonneg _) hquad
  have hsimp : (⟪B u, u⟫ + 1) ^ 2 * (2 * t * ‖u‖ ^ 2 + t ^ 2 * ⟪B u, u⟫) =
      -(‖u‖ ^ 4 * (⟪B u, u⟫ + 2)) := by dsimp only [t]; field_simp [hden_pos.ne']; ring
  rw [hsimp] at hscaled
  have hu_pos : 0 < ‖u‖ ^ 4 := pow_pos (norm_pos_iff.mpr hu_ne) 4
  nlinarith [hpsd u]

/-- **Jacobian determinant of `h_K • gradient h_K`**: for any $C^2_+$ convex body $K$ and unit
vector $x \in \mathbb{S}^{d-1}$,
$\det D(h_K D h_K)(x) = h_K(x)^{\dim E + 1} / \mathcal{K}_K(x)$. -/
theorem IsC2Plus.det_fderiv_innerSupportFun_smul_gradient {K : ConvexBody E}
    (hK : K.IsC2Plus) (x : Metric.sphere (0 : E) 1) :
    LinearMap.det
        (fderiv ℝ (fun z ↦ K.innerSupportFun z • gradient K.innerSupportFun z)
          (x : E)).toLinearMap =
      (K.innerSupportFun (x : E)) ^ (Module.finrank ℝ E + 1) / K.gaussCurvature x := by
  rw [det_fderiv_smul_gradient_eq (isC2Plus_iff.mp hK).1
      (fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc) x,
    hK.det_tangentialHessian_eq_inv_gaussCurvature x, div_eq_mul_inv]

/-- For a $C^\infty_+$ convex body $K$ with $0 \in \mathrm{int}(K)$, the polar support function
evaluates to $1$ on the inverse Gauss map $D h_K(x)$ for every $x \in \mathbb{S}^{d-1}$. -/
theorem polarBody_innerSupportFun_gradient {K : ConvexBody E}
    (hK : K.IsSmoothStrictlyConvex) (h0 : (0 : E) ∈ interior (K : Set E))
    (x : Metric.sphere (0 : E) 1) :
    (K.polarBody h0).innerSupportFun (gradient K.innerSupportFun (x : E)) = 1 := by
  set X : E := gradient K.innerSupportFun (x : E)
  have hX_mem : X ∈ K := show X ∈ (K : Set E) from
    K.isClosed.closure_eq ▸
      frontier_subset_closure (hK.isC2Plus.gradient_innerSupportFun_mem_frontier x)
  refine le_antisymm ?_ ?_
  · refine (K.polarBody h0).innerSupportFun_le_iff.mpr fun y hy ↦ ?_
    rw [real_inner_comm]; exact mem_polarBody.mp hy X hX_mem
  · have hhx_pos : 0 < K.innerSupportFun (x : E) :=
      (zero_mem_interior_iff_forall_sphere_pos K).mp h0 x
    let y₀ : E := (K.innerSupportFun (x : E))⁻¹ • (x : E)
    have hy₀_mem : y₀ ∈ K.polarBody h0 := mem_polarBody.mpr fun z hz ↦ by
      rw [real_inner_smul_right, inv_mul_le_iff₀ hhx_pos, mul_one]
      exact K.inner_le_innerSupportFun (x : E) hz
    have hy₀X : ⟪y₀, X⟫ = 1 := by
      dsimp only [y₀]
      rw [real_inner_smul_left, real_inner_comm X (x : E),
        inner_gradient_self_eq (isC2Plus_iff.mp hK.isC2Plus).1
          (fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc) (sphere_val_ne_zero x),
        inv_mul_cancel₀ hhx_pos.ne']
    exact hy₀X ▸ (K.polarBody h0).inner_le_innerSupportFun X hy₀_mem

/-- For a $C^\infty_+$ convex body $K$ with $0 \in \mathrm{int}(K)$, the polar support function at
$x^\ast = D h_K(x) / \|D h_K(x)\|$ equals $\|D h_K(x)\|^{-1}$. -/
theorem polarBody_innerSupportFun_polarGaussDir {K : ConvexBody E}
    (hK : K.IsSmoothStrictlyConvex) (h0 : (0 : E) ∈ interior (K : Set E))
    (x : Metric.sphere (0 : E) 1) :
    (K.polarBody h0).innerSupportFun (K.polarGaussDir hK.isC2Plus h0 x : E) =
      ‖gradient K.innerSupportFun (x : E)‖⁻¹ := by
  rw [coe_polarGaussDir,
    (K.polarBody h0).innerSupportFun_smul_of_nonneg _ (inv_nonneg.mpr (norm_nonneg _)),
    polarBody_innerSupportFun_gradient hK h0 x, mul_one]

private lemma exists_sphere_gradient_eq_inv_polarSupport {K : ConvexBody E} (hK : K.IsC2Plus)
    (hdim : 2 ≤ Module.finrank ℝ E) (h0 : (0 : E) ∈ interior (K : Set E)) {y : E} (hy : y ≠ 0) :
    0 < (K.polarBody h0).innerSupportFun y ∧
      ∃ u : Metric.sphere (0 : E) 1,
        gradient K.innerSupportFun (u : E) = ((K.polarBody h0).innerSupportFun y)⁻¹ • y := by
  have hr_pos : 0 < (K.polarBody h0).innerSupportFun y :=
    ((K.polarBody h0).innerSupportFun_pos_iff (K.zero_mem_interior_polarBody h0)).mpr hy
  have hp_fr : ((K.polarBody h0).innerSupportFun y)⁻¹ • y ∈ frontier (K : Set E) := by
    rw [← gauge_eq_one_iff_mem_frontier K.convex (mem_interior_iff_mem_nhds.mp h0),
      gauge_smul_of_nonneg (inv_nonneg.mpr hr_pos.le), K.gauge_eq_innerSupportFun_polarBody h0 y,
      smul_eq_mul, inv_mul_cancel₀ hr_pos.ne']
  rw [hK.frontier_eq_image_gradient hdim] at hp_fr
  obtain ⟨u, -, hu_eq⟩ := hp_fr
  exact ⟨hr_pos, u, hu_eq⟩

private lemma contDiffOn_polarBody_innerSupportFun {K : ConvexBody E}
    (hK : K.IsSmoothStrictlyConvex) (hdim : 2 ≤ Module.finrank ℝ E)
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    ContDiffOn ℝ ∞ (K.polarBody h0).innerSupportFun ({0}ᶜ : Set E) := by
  let h := K.innerSupportFun
  let hpolar := (K.polarBody h0).innerSupportFun
  let G : E → E := fun z ↦ h z • gradient h z
  have hh_diff2 : ContDiffOn ℝ 2 h ({0}ᶜ : Set E) := (isC2Plus_iff.mp hK.isC2Plus).1
  have hh_hom : ∀ z (c : ℝ), 0 ≤ c → h (c • z) = c * h z :=
    fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc
  have hgrad_smooth : ContDiffOn ℝ ∞ (gradient h) ({0}ᶜ : Set E) :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (hK.contDiffOn.fderiv_of_isOpen isClosed_singleton.isOpen_compl (by simp))
  have hG_smooth : ContDiffOn ℝ ∞ G ({0}ᶜ : Set E) := hK.contDiffOn.smul hgrad_smooth
  have hhpolar_G {z : E} (hz : z ≠ 0) : hpolar (G z) = h z := by
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let u := unitDir hz
    have hhz_nonneg : 0 ≤ h z := ((K.innerSupportFun_pos_iff h0).mpr hz).le
    have hg_eq : gradient h z = gradient h (u : E) := by
      conv_lhs => rw [← norm_smul_unitDir hz]
      exact gradient_smul_of_pos hh_diff2 hh_hom (sphere_val_ne_zero u) hz_pos
    dsimp only [G, hpolar]
    rw [hg_eq, (K.polarBody h0).innerSupportFun_smul_of_nonneg _ hhz_nonneg,
      polarBody_innerSupportFun_gradient hK h0 u, mul_one]
  intro y hy
  obtain ⟨hr_pos, u, hu_eq⟩ := exists_sphere_gradient_eq_inv_polarSupport hK.isC2Plus hdim h0 hy
  set r : ℝ := hpolar y
  have hhu_pos : 0 < h (u : E) := (zero_mem_interior_iff_forall_sphere_pos K).mp h0 u
  set s : ℝ := r * (h (u : E))⁻¹
  have hs_pos : 0 < s := mul_pos hr_pos (inv_pos.mpr hhu_pos)
  set z₀ : E := s • (u : E)
  have hz₀_ne : z₀ ≠ 0 := smul_ne_zero hs_pos.ne' (sphere_val_ne_zero u)
  have hGz₀ : G z₀ = y := by
    dsimp only [G, z₀]
    rw [hh_hom (u : E) s hs_pos.le,
      gradient_smul_of_pos hh_diff2 hh_hom (sphere_val_ne_zero u) hs_pos]
    dsimp only [h, s, r, hpolar]
    rw [hu_eq, mul_assoc, inv_mul_cancel₀ hhu_pos.ne', mul_one, smul_inv_smul₀ hr_pos.ne']
  have hdet_pos : 0 < LinearMap.det (fderiv ℝ G z₀).toLinearMap := by
    rw [fderiv_smul_gradient_smul_of_pos hh_diff2 hh_hom (sphere_val_ne_zero u) hs_pos,
      hK.isC2Plus.det_fderiv_innerSupportFun_smul_gradient u]
    exact div_pos (pow_pos hhu_pos _) (hK.isC2Plus.gaussCurvature_pos u)
  let e : E ≃L[ℝ] E :=
    (LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr hdet_pos.ne')).toContinuousLinearEquiv
  have hG_at : ContDiffAt ℝ ∞ G z₀ :=
    hG_smooth.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hz₀_ne)
  have hderiv : HasFDerivAt G (e : E →L[ℝ] E) z₀ := by
    convert (hG_at.differentiableAt (by simp)).hasFDerivAt using 1
    ext v; simp [e, LinearMap.equivOfIsUnitDet_apply]
  let g : E → E := hG_at.localInverse hderiv (by simp)
  have hg_cd : ContDiffAt ℝ ∞ g (G z₀) := hG_at.to_localInverse hderiv (by simp)
  have hg_val : g (G z₀) = z₀ := hG_at.localInverse_apply_image hderiv (by simp)
  have hright : ∀ᶠ w in 𝓝 (G z₀), G (g w) = w :=
    (hG_at.hasStrictFDerivAt hderiv (by simp)).eventually_right_inverse
  have hg_ne : ∀ᶠ w in 𝓝 (G z₀), g w ≠ 0 :=
    hg_cd.continuousAt.eventually_ne (hg_val.symm ▸ hz₀_ne)
  have hev_eq : hpolar =ᶠ[𝓝 (G z₀)] fun w ↦ h (g w) := by
    filter_upwards [hright, hg_ne] with w hw_inv hw_ne; rw [← hhpolar_G hw_ne, hw_inv]
  have hh_at : ContDiffAt ℝ ∞ h (g (G z₀)) :=
    hK.contDiffOn.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds (hg_val.symm ▸ hz₀_ne))
  exact (hGz₀ ▸ (hh_at.comp (G z₀) hg_cd).congr_of_eventuallyEq hev_eq).contDiffWithinAt

/-- For a $C^\infty_+$ convex body $K$ in dimension $d \ge 2$ with $0 \in \mathrm{int}(K)$, the
gradient of the polar support function at $x^\ast$ equals $h_K(x)^{-1} x$. -/
theorem polarBody_gradient_polarGaussDir {K : ConvexBody E}
    (hK : K.IsSmoothStrictlyConvex) (hdim : 2 ≤ Module.finrank ℝ E)
    (h0 : (0 : E) ∈ interior (K : Set E)) (x : Metric.sphere (0 : E) 1) :
    gradient (K.polarBody h0).innerSupportFun (K.polarGaussDir hK.isC2Plus h0 x : E) =
      (K.innerSupportFun (x : E))⁻¹ • (x : E) := by
  have hhpolar_diff2 : ContDiffOn ℝ 2 (K.polarBody h0).innerSupportFun ({0}ᶜ : Set E) :=
    (contDiffOn_polarBody_innerSupportFun hK hdim h0).of_le (by simp)
  have hhx_pos : 0 < K.innerSupportFun (x : E) :=
    (zero_mem_interior_iff_forall_sphere_pos K).mp h0 x
  set y₀ : E := (K.innerSupportFun (x : E))⁻¹ • (x : E)
  have hy₀_mem : y₀ ∈ K.polarBody h0 := mem_polarBody.mpr fun z hz ↦ by
    rw [real_inner_smul_right, inv_mul_le_iff₀ hhx_pos, mul_one]
    exact K.inner_le_innerSupportFun (x : E) hz
  set xstar := K.polarGaussDir hK.isC2Plus h0 x
  have hatt : ⟪y₀, (xstar : E)⟫ = (K.polarBody h0).innerSupportFun (xstar : E) := by
    rw [polarBody_innerSupportFun_polarGaussDir hK h0 x, coe_polarGaussDir]; dsimp only [y₀]
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm _ (x : E),
      inner_gradient_self_eq (isC2Plus_iff.mp hK.isC2Plus).1
        (fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc) (sphere_val_ne_zero x)]
    field_simp [hhx_pos.ne']
  exact (eq_gradient_of_le_of_eq hhpolar_diff2 (sphere_val_ne_zero xstar)
    (fun v ↦ (K.polarBody h0).inner_le_innerSupportFun v hy₀_mem) hatt).symm

private lemma dual_smul_gradient_left_inv {K : ConvexBody E}
    (hK : K.IsSmoothStrictlyConvex) (hdim : 2 ≤ Module.finrank ℝ E)
    (h0 : (0 : E) ∈ interior (K : Set E)) {z : E} (hz : z ≠ 0) :
    let G := fun w : E ↦ K.innerSupportFun w • gradient K.innerSupportFun w
    let Gpolar := fun w : E ↦
      (K.polarBody h0).innerSupportFun w • gradient (K.polarBody h0).innerSupportFun w
    Gpolar (G z) = z := by
  intro G Gpolar
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let u := unitDir hz
  have hhu_pos : 0 < K.innerSupportFun (u : E) :=
    (zero_mem_interior_iff_forall_sphere_pos K).mp h0 u
  have hnorm_pos : 0 < ‖gradient K.innerSupportFun (u : E)‖ :=
    norm_pos_iff.mpr (hK.isC2Plus.gradient_innerSupportFun_ne_zero h0 u)
  set c : ℝ := K.innerSupportFun z * ‖gradient K.innerSupportFun (u : E)‖
  have hc_pos : 0 < c := mul_pos ((K.innerSupportFun_pos_iff h0).mpr hz) hnorm_pos
  have hGz_eq : G z = c • (K.polarGaussDir hK.isC2Plus h0 u : E) := by
    dsimp only [G, c]
    rw [coe_polarGaussDir, show gradient K.innerSupportFun z = gradient K.innerSupportFun (u : E) by
        conv_lhs => rw [← norm_smul_unitDir hz]
        exact gradient_smul_of_pos (isC2Plus_iff.mp hK.isC2Plus).1
          (fun w _ hc' ↦ K.innerSupportFun_smul_of_nonneg w hc') (sphere_val_ne_zero u) hz_pos,
      smul_smul, mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', mul_one]
  have hhpolar_diff2 : ContDiffOn ℝ 2 (K.polarBody h0).innerSupportFun ({0}ᶜ : Set E) :=
    (contDiffOn_polarBody_innerSupportFun hK hdim h0).of_le (by simp)
  rw [hGz_eq]; dsimp only [Gpolar]
  rw [(K.polarBody h0).innerSupportFun_smul_of_nonneg _ hc_pos.le,
    gradient_smul_of_pos hhpolar_diff2
      (fun w _ hc' ↦ (K.polarBody h0).innerSupportFun_smul_of_nonneg w hc')
      (sphere_val_ne_zero (K.polarGaussDir hK.isC2Plus h0 u)) hc_pos,
    polarBody_innerSupportFun_polarGaussDir hK h0 u, polarBody_gradient_polarGaussDir hK hdim h0 u]
  dsimp only [c]
  rw [show K.innerSupportFun z = ‖z‖ * K.innerSupportFun (u : E) by
      conv_lhs => rw [← norm_smul_unitDir hz]
      exact K.innerSupportFun_smul_of_nonneg (u : E) hz_pos.le,
    mul_assoc (‖z‖ * K.innerSupportFun (u : E)), mul_inv_cancel₀ hnorm_pos.ne', mul_one,
    smul_smul, mul_assoc, mul_inv_cancel₀ hhu_pos.ne', mul_one, norm_smul_unitDir hz]

private lemma fderiv_dual_comp_eq_id {K : ConvexBody E}
    (hK : K.IsSmoothStrictlyConvex) (hdim : 2 ≤ Module.finrank ℝ E)
    (h0 : (0 : E) ∈ interior (K : Set E)) (x : Metric.sphere (0 : E) 1) :
    let G := fun w : E ↦ K.innerSupportFun w • gradient K.innerSupportFun w
    let Gpolar := fun w : E ↦
      (K.polarBody h0).innerSupportFun w • gradient (K.polarBody h0).innerSupportFun w
    (fderiv ℝ Gpolar (K.polarGaussDir hK.isC2Plus h0 x : E)).comp (fderiv ℝ G (x : E)) =
      ContinuousLinearMap.id ℝ E := by
  intro G Gpolar
  have hx_ne : (x : E) ≠ 0 := sphere_val_ne_zero x
  have hh_diff2 : ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set E) := (isC2Plus_iff.mp hK.isC2Plus).1
  have hhpolar_diff2 : ContDiffOn ℝ 2 (K.polarBody h0).innerSupportFun ({0}ᶜ : Set E) :=
    (contDiffOn_polarBody_innerSupportFun hK hdim h0).of_le (by simp)
  have hnorm_pos : 0 < ‖gradient K.innerSupportFun (x : E)‖ :=
    norm_pos_iff.mpr (hK.isC2Plus.gradient_innerSupportFun_ne_zero h0 x)
  set c : ℝ := K.innerSupportFun (x : E) * ‖gradient K.innerSupportFun (x : E)‖
  have hc_pos : 0 < c :=
    mul_pos ((zero_mem_interior_iff_forall_sphere_pos K).mp h0 x) hnorm_pos
  have hGx_eq : G (x : E) = c • (K.polarGaussDir hK.isC2Plus h0 x : E) := by
    dsimp only [G, c]; rw [coe_polarGaussDir, smul_smul, mul_assoc, mul_inv_cancel₀ hnorm_pos.ne',
      mul_one]
  have hGx_ne : G (x : E) ≠ 0 :=
    hGx_eq ▸ smul_ne_zero hc_pos.ne' (sphere_val_ne_zero (K.polarGaussDir hK.isC2Plus h0 x))
  have hcomp : HasFDerivAt (fun z ↦ Gpolar (G z))
      ((fderiv ℝ Gpolar (G (x : E))).comp (fderiv ℝ G (x : E))) (x : E) :=
    (hasFDerivAt_smul_gradient hhpolar_diff2 hGx_ne).differentiableAt.hasFDerivAt.comp (x : E)
      (hasFDerivAt_smul_gradient hh_diff2 hx_ne).differentiableAt.hasFDerivAt
  have hev : (fun z ↦ Gpolar (G z)) =ᶠ[𝓝 (x : E)] id := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx_ne] with z hz
    exact dual_smul_gradient_left_inv hK hdim h0 hz
  have hid := (hcomp.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id (x : E))
  rwa [hGx_eq, fderiv_smul_gradient_smul_of_pos hhpolar_diff2
    (fun w _ hc' ↦ (K.polarBody h0).innerSupportFun_smul_of_nonneg w hc')
    (sphere_val_ne_zero (K.polarGaussDir hK.isC2Plus h0 x)) hc_pos] at hid

/-- **Smooth polar duality**: if $K$ is a smooth strictly convex body ($C^\infty_+$) in dimension
$d \ge 2$ with $0 \in \mathrm{int}(K)$, then its polar body $K^\circ$ is also smooth and strictly
convex ($C^\infty_+$). -/
theorem IsSmoothStrictlyConvex.polarBody {K : ConvexBody E}
    (hK : K.IsSmoothStrictlyConvex) (hdim : 2 ≤ Module.finrank ℝ E)
    (h0 : (0 : E) ∈ interior (K : Set E)) : (K.polarBody h0).IsSmoothStrictlyConvex := by
  have hhpolar_smooth := contDiffOn_polarBody_innerSupportFun hK hdim h0
  have hhpolar_diff2 : ContDiffOn ℝ 2 (K.polarBody h0).innerSupportFun ({0}ᶜ : Set E) :=
    hhpolar_smooth.of_le (by simp)
  have hhpolar_hom : ∀ z (c : ℝ), 0 ≤ c →
      (K.polarBody h0).innerSupportFun (c • z) = c * (K.polarBody h0).innerSupportFun z :=
    fun z _ hc ↦ (K.polarBody h0).innerSupportFun_smul_of_nonneg z hc
  refine ⟨hhpolar_smooth, isC2Plus_iff.mpr ⟨hhpolar_diff2, fun y v hv ↦ ?_⟩⟩
  have hy_ne : (y : E) ≠ 0 := sphere_val_ne_zero y
  obtain ⟨hr_pos, u, hu_eq⟩ :=
    exists_sphere_gradient_eq_inv_polarSupport hK.isC2Plus hdim h0 hy_ne
  have hy_eq_ustar : y = K.polarGaussDir hK.isC2Plus h0 u := by
    apply Subtype.ext
    rw [coe_polarGaussDir, hu_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
      norm_eq_of_mem_sphere y, mul_one, inv_inv, smul_inv_smul₀ hr_pos.ne']
  have hcomp := congrArg (fun L : E →L[ℝ] E ↦ LinearMap.det L.toLinearMap)
    (fderiv_dual_comp_eq_id hK hdim h0 u)
  change LinearMap.det
      ((fderiv ℝ (fun w ↦ (K.polarBody h0).innerSupportFun w •
        gradient (K.polarBody h0).innerSupportFun w)
          (K.polarGaussDir hK.isC2Plus h0 u : E)).toLinearMap.comp
      (fderiv ℝ (fun w ↦ K.innerSupportFun w • gradient K.innerSupportFun w) (u : E)).toLinearMap) =
    LinearMap.det LinearMap.id at hcomp
  rw [LinearMap.det_comp, LinearMap.det_id, ← hy_eq_ustar] at hcomp
  have hdetGpolar_ne : LinearMap.det
      (fderiv ℝ (fun w ↦ (K.polarBody h0).innerSupportFun w •
        gradient (K.polarBody h0).innerSupportFun w) (y : E)).toLinearMap ≠ 0 :=
    fun h0' ↦ by rw [h0', zero_mul] at hcomp; exact zero_ne_one hcomp
  rw [det_fderiv_smul_gradient_eq hhpolar_diff2 hhpolar_hom y] at hdetGpolar_ne
  rw [← inner_tangentialHessian_eq]
  exact pos_of_isSymmetric_nonneg_det_ne_zero (tangentialHessian_isSymmetric hhpolar_diff2 hy_ne)
    (fun w ↦ by
      rw [inner_tangentialHessian_eq]
      exact inner_fderiv_gradient_nonneg_of_subadd hhpolar_diff2 hhpolar_hom
        (K.polarBody h0).innerSupportFun_add_le hy_ne (w : E))
    (mul_ne_zero_iff.mp hdetGpolar_ne).2 hv

/-- **Involutivity of the polar Gauss direction**: $(x^\ast)^\ast = x$ for every
$x \in \mathbb{S}^{d-1}$. -/
theorem polarBody_polarGaussDir_involutive {K : ConvexBody E}
    (hK : K.IsSmoothStrictlyConvex) (hdim : 2 ≤ Module.finrank ℝ E)
    (h0 : (0 : E) ∈ interior (K : Set E)) (x : Metric.sphere (0 : E) 1) :
    (K.polarBody h0).polarGaussDir (hK.polarBody hdim h0).isC2Plus
        (K.zero_mem_interior_polarBody h0) (K.polarGaussDir hK.isC2Plus h0 x) = x := by
  apply Subtype.ext
  have hhx_pos : 0 < K.innerSupportFun (x : E) :=
    (zero_mem_interior_iff_forall_sphere_pos K).mp h0 x
  rw [coe_polarGaussDir, polarBody_gradient_polarGaussDir hK hdim h0 x, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hhx_pos.le), norm_eq_of_mem_sphere x, mul_one, inv_inv,
    smul_inv_smul₀ hhx_pos.ne']

/-- **Polar Gauss curvature identity (`Module.finrank` form)**: for any smooth strictly convex body
$K$ in dimension $d = \dim_{\mathbb{R}} E \ge 2$ with $0 \in \mathrm{int}(K)$ and every
$x \in \mathbb{S}^{d-1}$,
$h_K(x)^{d+1} h_{K^\circ}(x^\ast)^{d+1} / (\mathcal{K}_K(x) \mathcal{K}_{K^\circ}(x^\ast)) = 1$. -/
theorem polarBody_gaussCurvature_finrank_eq_one {K : ConvexBody E}
    (hK : K.IsSmoothStrictlyConvex) (hdim : 2 ≤ Module.finrank ℝ E)
    (h0 : (0 : E) ∈ interior (K : Set E)) (x : Metric.sphere (0 : E) 1) :
    (K.innerSupportFun (x : E)) ^ (Module.finrank ℝ E + 1) *
        ((K.polarBody h0).innerSupportFun (K.polarGaussDir hK.isC2Plus h0 x : E)) ^
          (Module.finrank ℝ E + 1) /
        (K.gaussCurvature x *
          (K.polarBody h0).gaussCurvature (K.polarGaussDir hK.isC2Plus h0 x)) = 1 := by
  have hdet := congrArg (fun L : E →L[ℝ] E ↦ LinearMap.det L.toLinearMap)
    (fderiv_dual_comp_eq_id hK hdim h0 x)
  change LinearMap.det
      ((fderiv ℝ (fun w ↦ (K.polarBody h0).innerSupportFun w •
        gradient (K.polarBody h0).innerSupportFun w)
          (K.polarGaussDir hK.isC2Plus h0 x : E)).toLinearMap.comp
      (fderiv ℝ (fun w ↦ K.innerSupportFun w • gradient K.innerSupportFun w)
        (x : E)).toLinearMap) =
    LinearMap.det LinearMap.id at hdet
  rw [LinearMap.det_comp, LinearMap.det_id,
    hK.isC2Plus.det_fderiv_innerSupportFun_smul_gradient x,
    (hK.polarBody hdim h0).isC2Plus.det_fderiv_innerSupportFun_smul_gradient
      (K.polarGaussDir hK.isC2Plus h0 x)] at hdet
  rw [← div_mul_div_comm, mul_comm (K.innerSupportFun (x : E) ^ _ / _)]
  exact hdet

/-- **Polar Gauss curvature identity ($n + 2$ exponent form)**: in a real inner product space $E$
of dimension $n + 1$ ($n \ge 1$), for any smooth strictly convex body $K$ with
$0 \in \mathrm{int}(K)$ and every $x \in \mathbb{S}^n$,
$h_K(x)^{n+2} h_{K^\circ}(x^\ast)^{n+2} / (\mathcal{K}_K(x) \mathcal{K}_{K^\circ}(x^\ast)) = 1$. -/
theorem polarBody_gaussCurvature_eq_one {n : ℕ} (hn : 1 ≤ n)
    [Fact (Module.finrank ℝ E = n + 1)] {K : ConvexBody E}
    (hK : K.IsSmoothStrictlyConvex) (h0 : (0 : E) ∈ interior (K : Set E))
    (x : Metric.sphere (0 : E) 1) :
    (K.innerSupportFun (x : E)) ^ (n + 2) *
        ((K.polarBody h0).innerSupportFun (K.polarGaussDir hK.isC2Plus h0 x : E)) ^ (n + 2) /
        (K.gaussCurvature x *
          (K.polarBody h0).gaussCurvature (K.polarGaussDir hK.isC2Plus h0 x)) = 1 := by
  have hfin : Module.finrank ℝ E = n + 1 := Fact.out
  have hdim : 2 ≤ Module.finrank ℝ E := by omega
  rw [show n + 2 = Module.finrank ℝ E + 1 by omega]
  exact polarBody_gaussCurvature_finrank_eq_one hK hdim h0 x

end PolarDuality

/-! ### Concrete non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Positive witness: the closed unit disk $\overline{B}(0, 1)$ in `EuclideanSpace ℝ (Fin 2)` is
smooth and strictly convex ($C^\infty_+$). -/
theorem isSmoothStrictlyConvex_closedBall_zero_one_fin_two :
    (ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one).IsSmoothStrictlyConvex :=
  IsSmoothStrictlyConvex.closedBall 0 zero_lt_one

/-- Positive witness: the closed unit disk $\overline{B}(0, 1)$ in `EuclideanSpace ℝ (Fin 2)` has
Gauss curvature $1$ at every unit direction. -/
theorem gaussCurvature_closedBall_zero_one_fin_two
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one).gaussCurvature x = 1 :=
  gaussCurvature_closedBall_one 0 x

/-- Negative witness: the unit square $[-1, 1]^2$ in `EuclideanSpace ℝ (Fin 2)` is not smooth and
strictly convex ($C^\infty_+$). -/
theorem not_isSmoothStrictlyConvex_unitSquareEuclideanFinTwo :
    ¬ unitSquareEuclideanFinTwo.IsSmoothStrictlyConvex := fun h ↦
  not_isSmooth_unitSquareEuclideanFinTwo (h.isC2Plus.isSmooth_of_two_le_finrank (by simp))

end Witnesses

end ConvexBody

end
