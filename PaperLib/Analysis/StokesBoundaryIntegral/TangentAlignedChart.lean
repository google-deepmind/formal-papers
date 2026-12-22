/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesBoundaryIntegral.OutwardNormal

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic

/-!
# Regular Sublevel Normals, Tangent-Aligned Charts, and $C^2$ Normal Chord Bounds

This module constructs tangent-plane-aligned local $C^k$ boundary graph charts via the implicit
function theorem and derives explicit outward unit normal formulas on regular sublevel sets and
balls as well as uniform $C^2$ quadratic normal chord and Lipschitz normal bounds:

1. **Regular sublevel sets and Euclidean balls**: computes
   `domainOutwardUnitNormal Ω x = ‖∇ φ x‖⁻¹ • ∇ φ x` on local and global $C^1$ sublevel domains
   $\{\varphi < 0\}$ without critical roots, proves `IsBoundedCkHolderDomain k 0 {z | φ z < 0}`
   for bounded nonempty $C^k$ sublevel sets, and specializes to
   `domainOutwardUnitNormal (ball x₀ R) x = R⁻¹ • (x - x₀)` on spheres ($d \ge 2$, $R > 0$).
2. **Tangent-plane-aligned $C^k$ charts and $C^2$ quadratic chord bounds**: constructs local $C^k$
   boundary graph charts centered at any $x_0 \in \partial\Omega$ with $\psi(0) = 0$,
   $D\psi(0) = 0$, $\nabla\psi(0) = 0$, and $Q(\nu_\Omega(x_0)) = (0, -1)$, and establishes the
   uniform quadratic normal chord bound
   $|\langle x_0 - x, \nu_\Omega(x)\rangle| \le C \|x - x_0\|^2$ and Lipschitz normal bound
   $\|\nu_\Omega(x) - \nu_\Omega(x_0)\| \le C \|x - x_0\|$ on bounded $C^2$ domains.

## Main declarations

* `TauCeti.PDE.isOutwardUnitNormalAt_of_sublevel_iff`,
  `TauCeti.PDE.domainOutwardUnitNormal_of_sublevel`,
  `TauCeti.PDE.isOutwardUnitNormalAt_ball_iff`, `TauCeti.PDE.domainOutwardUnitNormal_ball`.
* `TauCeti.PDE.closure_sublevel_eq`, `TauCeti.PDE.frontier_sublevel_eq`,
  `TauCeti.PDE.domainOutwardUnitNormal_sublevel`, `TauCeti.PDE.isBoundedCkHolderDomain_sublevel`.
* `TauCeti.PDE.IsBoundedCkHolderDomain.exists_tangent_aligned_chart`,
  `TauCeti.PDE.IsBoundedCkHolderDomain.exists_normal_chord_and_lipschitz_bound`.

## References

* J. Thomas Beale, Christina Jones, Jillian Reale, Svetlana Tlupova, *A Novel Regularization for
  Higher Accuracy in the Solution of 3D Stokes Flow*, arXiv:2108.13330 (2021) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

/-! ### 1. Linear Coordinate Maps and Unit-Normalization Lipschitz Estimate -/

section Helpers

variable {d : ℕ}

private def tangentialCLM (hd : 0 < d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d - 1)) :=
  ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin (d - 1)))).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
      (EuclideanSpace ℝ (Fin (d - 1)))).toContinuousLinearMap).comp
    (euclideanSplitEquiv hd).toContinuousLinearMap

private lemma tangentialCoord_eq_tangentialCLM (hd : 0 < d) :
    (@tangentialCoord d) = ⇑(tangentialCLM hd) := by
  funext x; simp [tangentialCLM]

private def verticalCLM (hd : 0 < d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin (d - 1)))).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
      (EuclideanSpace ℝ (Fin (d - 1)))).toContinuousLinearMap).comp
    (euclideanSplitEquiv hd).toContinuousLinearMap

private lemma verticalCoord_eq_verticalCLM (hd : 0 < d) :
    (@verticalCoord d) = ⇑(verticalCLM hd) := by
  funext x; simp [verticalCLM]

private def splitJoinLinear (hd : 0 < d) :
    (EuclideanSpace ℝ (Fin (d - 1)) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (euclideanSplitEquiv hd).symm.toContinuousLinearMap.comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
      (EuclideanSpace ℝ (Fin (d - 1)))).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (d - 1))) ℝ).prod
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (d - 1))) ℝ)))

private lemma splitJoinLinear_apply (hd : 0 < d) (p : EuclideanSpace ℝ (Fin (d - 1)) × ℝ) :
    splitJoinLinear hd p = @euclideanSplitJoin d p.1 p.2 := by
  simp [splitJoinLinear, euclideanSplitEquiv_symm_apply]

private lemma norm_inv_norm_smul_sub_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} (hx : 1 ≤ ‖x‖) (hy : 1 ≤ ‖y‖) :
    ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 2 * ‖x - y‖ := by
  have hx0 : 0 < ‖x‖ := zero_lt_one.trans_le hx
  have hy0 : 0 < ‖y‖ := zero_lt_one.trans_le hy
  have hsplit : ‖x‖⁻¹ • x - ‖y‖⁻¹ • y =
      ‖x‖⁻¹ • (x - y) + ((‖y‖ - ‖x‖) / (‖x‖ * ‖y‖)) • y := by
    have hcoeff : (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖) = ‖x‖⁻¹ - ‖y‖⁻¹ := by field_simp
    rw [hcoeff, smul_sub, sub_smul]; abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖‖x‖⁻¹ • (x - y)‖ ≤ ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx0.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hx)
  have h2 : ‖((‖y‖ - ‖x‖) / (‖x‖ * ‖y‖)) • y‖ ≤ ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hx0, abs_of_pos hy0,
      div_mul_eq_mul_div, mul_div_mul_right _ _ hy0.ne', abs_sub_comm]
    exact (div_le_self (abs_nonneg _) hx).trans (abs_norm_sub_norm_le x y)
  linarith

end Helpers

/-! ### 2. Master Implicit-Function Sublevel Chart, Balls, and Regular Sublevel Domains -/

section SublevelAndBalls

variable {d k : ℕ} {U Ω : Set (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Master implicit-function construction of a tangent-plane-aligned $C^k$ `BoundaryGraphChart` at
a noncritical boundary root $x_0$ of a local $C^k$ defining function $\varphi$, together with a
global bound $M$ on all iterated derivatives up to order $k$. -/
private lemma exists_aligned_boundaryGraphChart_of_sublevel (hd : 2 ≤ d) (hk : 1 ≤ k)
    (hU : IsOpen U) (hφ : ContDiffOn ℝ k φ U)
    (hΩU : Ω ∩ U = {z ∈ U | φ z < 0}) (hfrU : frontier Ω ∩ U = {z ∈ U | φ z = 0})
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀U : x₀ ∈ U) (hφ0 : φ x₀ = 0) (hgrad : ∇ φ x₀ ≠ 0) :
    ∃ (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (r₀ M : ℝ)
        (ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ),
      0 < r₀ ∧ 0 < M ∧ ContDiff ℝ k ψ ∧ ψ 0 = 0 ∧ fderiv ℝ ψ 0 = 0 ∧ ∇ ψ 0 = 0 ∧
        Q (‖∇ φ x₀‖⁻¹ • ∇ φ x₀) = @euclideanSplitJoin d 0 (-1) ∧
        (∀ m ≤ k, ∀ ξ, ‖iteratedFDeriv ℝ m ψ ξ‖ ≤ M) ∧
        (∀ ξ ∈ ball 0 r₀, |ψ ξ| < M) ∧
        ({ center := x₀, rotation := Q, profile := ψ } :
          BoundaryGraphChart d).MatchesCylinder r₀ M Ω := by
  have hd0 : 0 < d := Nat.lt_of_lt_of_le zero_lt_two hd
  set g₀ : EuclideanSpace ℝ (Fin d) := ∇ φ x₀
  have hg₀_pos : 0 < ‖g₀‖ := norm_pos_iff.mpr hgrad
  set u : EuclideanSpace ℝ (Fin d) := ‖g₀‖⁻¹ • g₀
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg₀_pos.le), inv_mul_cancel₀ hg₀_pos.ne']
  set e : EuclideanSpace ℝ (Fin d) := @euclideanSplitJoin d 0 (-1)
  have he_norm : ‖e‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg e) zero_le_one, norm_sq_euclideanSplitJoin hd0]; simp
  let Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (ℝ ∙ (u - e))ᗮ.reflection
  have hQu : Q u = e := Submodule.reflection_sub (hu_norm.trans he_norm.symm)
  have hQg₀ : Q g₀ = @euclideanSplitJoin d 0 (-‖g₀‖) := by
    have hg₀u : g₀ = ‖g₀‖ • u := by
      dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hg₀_pos.ne', one_smul]
    conv_lhs => rw [hg₀u]
    rw [map_smul, hQu]; dsimp [e]; rw [← euclideanSplitJoin_smul, smul_zero, mul_neg_one]
  let embL : (EuclideanSpace ℝ (Fin (d - 1)) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Q.symm.toContinuousLinearMap.comp (splitJoinLinear hd0)
  let emb : EuclideanSpace ℝ (Fin (d - 1)) × ℝ → EuclideanSpace ℝ (Fin d) := fun p ↦ x₀ + embL p
  have hemb_apply : ∀ p, emb p = x₀ + Q.symm (@euclideanSplitJoin d p.1 p.2) := fun p ↦ by
    simp [emb, embL, splitJoinLinear_apply hd0]
  have hemb_cd : ContDiff ℝ ∞ emb := contDiff_const.add embL.contDiff
  have hemb_0 : emb (0, 0) = x₀ := by simp [hemb_apply]
  let S_U : Set (EuclideanSpace ℝ (Fin (d - 1)) × ℝ) := emb ⁻¹' U
  have hSU_open : IsOpen S_U := hU.preimage hemb_cd.continuous
  have h00_SU : ((0 : EuclideanSpace ℝ (Fin (d - 1))), (0 : ℝ)) ∈ S_U := by
    change emb (0, 0) ∈ U; rwa [hemb_0]
  let F : EuclideanSpace ℝ (Fin (d - 1)) × ℝ → ℝ := fun p ↦ -φ (emb p)
  have hF_cd : ContDiffOn ℝ k F S_U :=
    (hφ.comp (hemb_cd.of_le (by simp)).contDiffOn (mapsTo_preimage _ _)).neg
  have hF_0 : F (0, 0) = 0 := by simp [F, hemb_0, hφ0]
  have hφ_at : ContDiffAt ℝ k φ x₀ := hφ.contDiffAt (hU.mem_nhds hx₀U)
  have hφ_fd : HasFDerivAt φ (toDual ℝ _ g₀) (emb (0, 0)) := by
    rw [hemb_0]
    exact hasGradientAt_iff_hasFDerivAt.mp
      ((hφ_at.of_le (by exact_mod_cast hk)).differentiableAt one_ne_zero).hasGradientAt
  have hF_fd0 : HasFDerivAt F (-(toDual ℝ _ g₀).comp embL) (0, 0) :=
    (hφ_fd.comp (0, 0) (embL.hasFDerivAt.const_add x₀)).neg
  have hF_fderiv_apply : ∀ p : EuclideanSpace ℝ (Fin (d - 1)) × ℝ,
      fderiv ℝ F (0, 0) p = ‖g₀‖ * p.2 := fun p ↦ by
    rw [hF_fd0.fderiv, neg_apply, ContinuousLinearMap.comp_apply, toDual_apply_apply]
    have hembL_p : embL p = Q.symm (@euclideanSplitJoin d p.1 p.2) := by
      simp [embL, splitJoinLinear_apply hd0]
    rw [hembL_p, ← Q.inner_map_eq_flip, hQg₀, inner_euclideanSplitJoin_of_pos hd0, inner_zero_left]
    ring
  have hinv_inr : (fderiv ℝ F (0, 0) ∘L
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin (d - 1))) ℝ).IsInvertible := by
    let eqv : ℝ ≃L[ℝ] ℝ :=
      { toFun := fun t ↦ ‖g₀‖ * t
        invFun := fun t ↦ ‖g₀‖⁻¹ * t
        left_inv := fun t ↦ by field_simp
        right_inv := fun t ↦ by field_simp
        map_add' := fun a b ↦ mul_add ‖g₀‖ a b
        map_smul' := fun c t ↦ by simp [mul_left_comm]
        continuous_toFun := continuous_const.mul continuous_id
        continuous_invFun := continuous_const.mul continuous_id }
    exact ⟨eqv, ContinuousLinearMap.ext fun t ↦ (hF_fderiv_apply (0, t)).symm⟩
  have hinl_zero : fderiv ℝ F (0, 0) ∘L
      ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (d - 1))) ℝ = 0 := by
    ext v'; change fderiv ℝ F (0, 0) (v', 0) = 0; rw [hF_fderiv_apply]; simp
  have hk_ne : (k : ℕ∞ω) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let hF_at0 : ContDiffAt ℝ (k : ℕ∞ω) F (0, 0) := hF_cd.contDiffAt (hSU_open.mem_nhds h00_SU)
  obtain ⟨V₁, hV₁_open, h0_V₁, hψ_loc_cd⟩ :=
    hF_cd.exists_isOpen_contDiffOn_implicitFunction hSU_open h00_SU hk_ne hinv_inr
  set ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ := hF_at0.implicitFunction hk_ne hinv_inr
  have hψ_loc_0 : ψ_loc 0 = 0 := hF_at0.implicitFunction_apply_self hk_ne hinv_inr
  have hψ_loc_fd0 : fderiv ℝ ψ_loc 0 = 0 := by
    have hst := hF_at0.hasStrictFDerivAt_implicitFunction hk_ne hinv_inr
    rw [hinl_zero, ContinuousLinearMap.comp_zero] at hst
    simpa [ψ_loc] using hst.hasFDerivAt.fderiv
  have hev_iff := hF_at0.eventually_apply_eq_iff_implicitFunction hk_ne hinv_inr
  have hcont_dF : ContinuousOn (fun p ↦ fderiv ℝ F p (0, 1)) S_U :=
    ((hF_cd.of_le (by exact_mod_cast hk)).continuousOn_fderiv_of_isOpen hSU_open le_rfl).clm_apply
      continuousOn_const
  have hdF_0 : 0 < fderiv ℝ F (0, 0) (0, 1) := by rw [hF_fderiv_apply]; linarith
  have hev_pos : ∀ᶠ p in 𝓝 ((0 : EuclideanSpace ℝ (Fin (d - 1))), (0 : ℝ)),
      p ∈ S_U ∧ 0 < fderiv ℝ F p (0, 1) ∧ (F p = 0 ↔ ψ_loc p.1 = p.2) :=
    Filter.inter_mem (hSU_open.mem_nhds h00_SU)
      (((hcont_dF.continuousAt (hSU_open.mem_nhds h00_SU)).eventually (Ioi_mem_nhds hdF_0)).and
        (hev_iff.mono fun p hp ↦ by rwa [hF_0] at hp))
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev_pos
  rcases hev_pos with ⟨P₁, hP₁, P₂, hP₂, hP_prod⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp hP₁
  obtain ⟨ε_v, hεv_pos, hεv_sub⟩ := Metric.mem_nhds_iff.mp hP₂
  have hψ_at0 : ContDiffAt ℝ k ψ_loc 0 := hψ_loc_cd.contDiffAt (hV₁_open.mem_nhds h0_V₁)
  have hψ_cont_fd : ContinuousOn (fderiv ℝ ψ_loc) V₁ :=
    (hψ_loc_cd.of_le (by exact_mod_cast hk)).continuousOn_fderiv_of_isOpen hV₁_open le_rfl
  have hev_ξ : ∀ᶠ ξ in 𝓝 (0 : EuclideanSpace ℝ (Fin (d - 1))),
      ξ ∈ V₁ ∧ ξ ∈ ball 0 δ₁ ∧ |ψ_loc ξ| < ε_v ∧ ‖fderiv ℝ ψ_loc ξ‖ < 1 :=
    Filter.inter_mem (hV₁_open.mem_nhds h0_V₁) (Filter.inter_mem
      (isOpen_ball.mem_nhds (mem_ball_self hδ₁_pos))
      (Filter.inter_mem
        (((continuous_abs.continuousAt.comp hψ_at0.continuousAt).tendsto).eventually
          (Iio_mem_nhds (by dsimp; rw [hψ_loc_0, abs_zero]; exact hεv_pos)))
        (((continuous_norm.continuousAt.comp
          (hψ_cont_fd.continuousAt (hV₁_open.mem_nhds h0_V₁))).tendsto).eventually
          (Iio_mem_nhds (by dsimp; rw [hψ_loc_fd0, norm_zero]; exact one_pos)))))
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hev_ξ
  obtain ⟨χ, hχ_cd, _, hχ_one, hχ_cpt, hχ_tsupp⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (d - 1)))
      (r₁ / 2)).exists_contDiff_cutoff_eventuallyEq_one isOpen_ball
      (closedBall_subset_ball (half_lt_self hr₁_pos))
  let ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ := fun ξ ↦ χ ξ • ψ_loc ξ
  have hψ_ball_cd : ContDiffOn ℝ k ψ_loc (ball 0 r₁) :=
    hψ_loc_cd.mono fun ξ hξ ↦ (hr₁_sub hξ).1
  have hψ_cd : ContDiff ℝ k ψ :=
    hψ_ball_cd.contDiff_smul_of_tsupport_subset isOpen_ball
      (hχ_cd.of_le (by simp)).contDiffOn hχ_tsupp
  have hψ_cpt : HasCompactSupport ψ := hχ_cpt.smul_right
  have hψ_eq_on : ∀ ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) (r₁ / 2),
      ψ ξ = ψ_loc ξ := fun ξ hξ ↦ by
    have h1 : χ ξ = 1 := (hχ_one ξ hξ).self_of_nhds
    simp [ψ, h1]
  have hψ_eq_ev0 : ψ =ᶠ[𝓝 0] ψ_loc := by
    filter_upwards [closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin (d - 1)))
      (half_pos hr₁_pos)] with ξ hξ
    exact hψ_eq_on ξ hξ
  have hψ_0 : ψ 0 = 0 := by rw [hψ_eq_ev0.self_of_nhds, hψ_loc_0]
  have hψ_fd0 : fderiv ℝ ψ 0 = 0 := by rw [hψ_eq_ev0.fderiv_eq, hψ_loc_fd0]
  have hψ_grad0 : ∇ ψ 0 = 0 := by simp [gradient, hψ_fd0]
  have hbd_each : ∀ m ≤ k, ∃ B : ℝ, 0 ≤ B ∧
      ∀ ξ, ‖iteratedFDeriv ℝ m ψ ξ‖ ≤ B := fun m hm ↦ by
    obtain ⟨B, hB⟩ := (hψ_cpt.iteratedFDeriv m).exists_bound_of_continuous
      (hψ_cd.continuous_iteratedFDeriv (by exact_mod_cast hm))
    exact ⟨max B 0, le_max_right _ _, fun ξ ↦ (hB ξ).trans (le_max_left _ _)⟩
  choose B_fn hB_nn hB_le using fun m : Fin (k + 1) ↦ hbd_each m.val (Nat.lt_succ_iff.mp m.isLt)
  let M : ℝ := (Finset.univ.sup' Finset.univ_nonempty B_fn) + 1
  have hM_ge1 : 1 ≤ M := by
    have h0 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty B_fn :=
      (hB_nn 0).trans (Finset.le_sup' B_fn (Finset.mem_univ 0))
    linarith
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge1
  have hM_bd : ∀ m ≤ k, ∀ ξ, ‖iteratedFDeriv ℝ m ψ ξ‖ ≤ M := fun m hm ξ ↦
    (hB_le ⟨m, Nat.lt_succ_of_le hm⟩ ξ).trans
      ((Finset.le_sup' B_fn (Finset.mem_univ _)).trans (by linarith))
  let r₀ : ℝ := min (min (r₁ / 2) 1) (ε_v / (2 * M + 2))
  have hr₀_pos : 0 < r₀ :=
    lt_min (lt_min (half_pos hr₁_pos) one_pos) (div_pos hεv_pos (by positivity))
  have hr₀_r₁ : r₀ ≤ r₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hr₀_one : r₀ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hr₀_vert : (2 * M + 2) * r₀ ≤ ε_v := by
    have hle : r₀ ≤ ε_v / (2 * M + 2) := min_le_right _ _
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq
      (mul_div_cancel₀ ε_v (by positivity))
  refine ⟨Q, r₀, M, ψ, hr₀_pos, hM_pos, hψ_cd, hψ_0, hψ_fd0, hψ_grad0, hQu, hM_bd, ?_, ?_⟩
  · -- Bound `|ψ ξ| < M` on `ball 0 r₀`.
    intro ξ hξ
    have hξ_cb : ξ ∈ closedBall 0 (r₁ / 2) :=
      ball_subset_closedBall (ball_subset_ball hr₀_r₁ hξ)
    rw [hψ_eq_on ξ hξ_cb, ← Real.norm_eq_abs, ← sub_zero (ψ_loc ξ), ← hψ_loc_0]
    have hmvt := (convex_ball (0 : EuclideanSpace ℝ (Fin (d - 1)))
      r₁).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ (hψ_loc_cd.contDiffAt (hV₁_open.mem_nhds (hr₁_sub hz).1)).differentiableAt
        (by exact_mod_cast hk_ne))
      (s := ball 0 r₁) (C := 1) (fun z hz ↦ (hr₁_sub hz).2.2.2.le)
      (mem_ball_self hr₁_pos) (ball_subset_ball (hr₀_r₁.trans (half_lt_self hr₁_pos).le) hξ)
    rw [one_mul, sub_zero] at hmvt
    have hlt : ‖ξ‖ < r₀ := by simpa [mem_ball_zero_iff] using hξ
    linarith
  · -- Prove `MatchesCylinder r₀ M Ω` via strict monotonicity of `η ↦ F (ξ, η)`.
    let C : BoundaryGraphChart d := { center := x₀, rotation := Q, profile := ψ }
    have hcyl_iff : ∀ y ∈ boundaryCylinder d r₀ M,
        (C.fromCoord y ∈ Ω ↔ ψ (tangentialCoord y) < verticalCoord y) ∧
        (C.fromCoord y ∈ frontier Ω ↔ verticalCoord y = ψ (tangentialCoord y)) := by
      intro y hy
      rcases mem_boundaryCylinder.mp hy with ⟨hty, hvy⟩
      set ξ : EuclideanSpace ℝ (Fin (d - 1)) := tangentialCoord y
      set η : ℝ := verticalCoord y
      have hξ_r12 : ξ ∈ closedBall 0 (r₁ / 2) := by
        rw [mem_closedBall_zero_iff]; exact hty.le.trans hr₀_r₁
      have hξ_r1 : ξ ∈ ball 0 r₁ :=
        mem_ball_zero_iff.mpr (hty.trans_le (hr₀_r₁.trans (half_lt_self hr₁_pos).le))
      rcases hr₁_sub hξ_r1 with ⟨_, hξ_δ1, hψ_εv, _⟩
      have hξ_P1 : P₁ ξ := hδ₁_sub hξ_δ1
      have hη_Ioo : η ∈ Ioo (-ε_v) ε_v := abs_lt.mp (hvy.trans_le hr₀_vert)
      have hψ_Ioo : ψ_loc ξ ∈ Ioo (-ε_v) ε_v := abs_lt.mp hψ_εv
      have hfrom_emb : C.fromCoord y = emb (ξ, η) := by
        rw [BoundaryGraphChart.fromCoord_apply, hemb_apply]
        dsimp [C, ξ, η]
        rw [euclideanSplitJoin_tangentialCoord_verticalCoord]
      have hP_at : ∀ t ∈ Ioo (-ε_v) ε_v,
          (ξ, t) ∈ S_U ∧ 0 < fderiv ℝ F (ξ, t) (0, 1) ∧ (F (ξ, t) = 0 ↔ ψ_loc ξ = t) := by
        intro t ht
        have ht_ball : t ∈ ball (0 : ℝ) ε_v := by
          rw [mem_ball_zero_iff, Real.norm_eq_abs]; exact abs_lt.mpr ht
        exact hP_prod hξ_P1 (hεv_sub ht_ball)
      have hemb_U : C.fromCoord y ∈ U := by rw [hfrom_emb]; exact (hP_at η hη_Ioo).1
      have hF_ψ0 : F (ξ, ψ_loc ξ) = 0 := ((hP_at (ψ_loc ξ) hψ_Ioo).2.2).mpr rfl
      have hstrict : StrictMonoOn (fun t : ℝ ↦ F (ξ, t)) (Ioo (-ε_v) ε_v) := by
        have hhd : ∀ t ∈ Ioo (-ε_v) ε_v,
            HasDerivAt (fun s : ℝ ↦ F (ξ, s)) (fderiv ℝ F (ξ, t) (0, 1)) t := fun t ht ↦ by
          have hF_diff : DifferentiableAt ℝ F (ξ, t) :=
            (hF_cd.contDiffAt (hSU_open.mem_nhds (hP_at t ht).1)).differentiableAt
              (by exact_mod_cast hk_ne)
          exact hF_diff.hasFDerivAt.comp_hasDerivAt t
            ((hasDerivAt_const t ξ).prodMk (hasDerivAt_id t))
        refine strictMonoOn_of_deriv_pos (convex_Ioo (-ε_v) ε_v)
          (fun t ht ↦ (hhd t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
        rw [isOpen_Ioo.interior_eq] at ht
        rw [(hhd t ht).deriv]
        exact (hP_at t ht).2.1
      have hψ_eq : ψ ξ = ψ_loc ξ := hψ_eq_on ξ hξ_r12
      refine ⟨?_, ?_⟩
      · have hΩ_mem : C.fromCoord y ∈ Ω ↔ φ (C.fromCoord y) < 0 := by
          have h := Set.ext_iff.mp hΩU (C.fromCoord y)
          simp only [mem_inter_iff, mem_ofPred_eq, hemb_U, and_true, true_and] at h
          exact h
        rw [hΩ_mem, hfrom_emb, hψ_eq]
        have hF_lt : φ (emb (ξ, η)) < 0 ↔ F (ξ, ψ_loc ξ) < F (ξ, η) := by
          rw [hF_ψ0]; dsimp [F]; constructor <;> intro h <;> linarith
        rw [hF_lt]
        exact hstrict.lt_iff_lt hψ_Ioo hη_Ioo
      · have hfr_mem : C.fromCoord y ∈ frontier Ω ↔ φ (C.fromCoord y) = 0 := by
          have h := Set.ext_iff.mp hfrU (C.fromCoord y)
          simp only [mem_inter_iff, mem_ofPred_eq, hemb_U, and_true, true_and] at h
          exact h
        rw [hfr_mem, hfrom_emb, hψ_eq]
        have hF_eq : φ (emb (ξ, η)) = 0 ↔ F (ξ, η) = 0 := by dsimp [F]; exact neg_eq_zero.symm
        rw [hF_eq, (hP_at η hη_Ioo).2.2, eq_comm]
    rw [BoundaryGraphChart.matchesCylinder_iff]
    exact ⟨Set.ext fun y ↦ ⟨fun ⟨hm, hy⟩ ↦ ⟨hy, (hcyl_iff y hy).1.mp (C.mem_image_toCoord.mp hm)⟩,
        fun ⟨hy, hp⟩ ↦ ⟨C.mem_image_toCoord.mpr ((hcyl_iff y hy).1.mpr hp), hy⟩⟩,
      Set.ext fun y ↦ ⟨fun ⟨hm, hy⟩ ↦ ⟨hy, (hcyl_iff y hy).2.mp (C.mem_image_toCoord.mp hm)⟩,
        fun ⟨hy, hp⟩ ↦ ⟨C.mem_image_toCoord.mpr ((hcyl_iff y hy).2.mpr hp), hy⟩⟩⟩

/-- **Outward unit normal on a local regular $C^1$ sublevel set** (`iff` form). -/
theorem isOutwardUnitNormalAt_of_sublevel_iff (hd : 2 ≤ d) (hU : IsOpen U)
    (hφ : ContDiffOn ℝ 1 φ U) (hΩU : Ω ∩ U = {z ∈ U | φ z < 0})
    (hfrU : frontier Ω ∩ U = {z ∈ U | φ z = 0})
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier Ω ∩ U) (hgrad : ∇ φ x ≠ 0)
    {ν : EuclideanSpace ℝ (Fin d)} :
    IsOutwardUnitNormalAt Ω ν x ↔ ν = ‖∇ φ x‖⁻¹ • ∇ φ x := by
  have hx0 : φ x = 0 := ((Set.ext_iff.mp hfrU x).mp hx).2
  obtain ⟨Q, r₀, M, ψ, hr₀, hM, hψ_cd, hψ0, _, hψ_grad0, hQu, _, _, hmatch⟩ :=
    exists_aligned_boundaryGraphChart_of_sublevel hd le_rfl hU hφ hΩU hfrU hx.2 hx0 hgrad
  let C : BoundaryGraphChart d := { center := x, rotation := Q, profile := ψ }
  have hx_eq : C.center + C.rotation.symm (@euclideanSplitJoin d 0 (C.profile 0)) = x := by
    simp [C, hψ0]
  have hvert : |C.profile 0| < (2 * M + 2) * r₀ := by
    simp only [C, hψ0, abs_zero]; positivity
  have hiff := isOutwardUnitNormalAt_boundaryGraphChart_iff hd hmatch
    hψ_cd.contDiffOn (mem_ball_self hr₀) hvert (ν := ν)
  rw [hx_eq] at hiff
  simp only [hψ_grad0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, Real.sqrt_one, inv_one, one_smul] at hiff
  rw [hiff, ← hQu, Q.symm_apply_apply]

/-- **Explicit formula for `domainOutwardUnitNormal` on a local regular $C^1$ sublevel set.** -/
theorem domainOutwardUnitNormal_of_sublevel (hd : 2 ≤ d) (hU : IsOpen U)
    (hφ : ContDiffOn ℝ 1 φ U) (hΩU : Ω ∩ U = {z ∈ U | φ z < 0})
    (hfrU : frontier Ω ∩ U = {z ∈ U | φ z = 0})
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier Ω ∩ U) (hgrad : ∇ φ x ≠ 0) :
    domainOutwardUnitNormal Ω x = ‖∇ φ x‖⁻¹ • ∇ φ x := by
  have hexu : ∃! ν, IsOutwardUnitNormalAt Ω ν x :=
    ⟨‖∇ φ x‖⁻¹ • ∇ φ x,
      (isOutwardUnitNormalAt_of_sublevel_iff hd hU hφ hΩU hfrU hx hgrad).mpr rfl,
      fun w hw ↦ (isOutwardUnitNormalAt_of_sublevel_iff hd hU hφ hΩU hfrU hx hgrad).mp hw⟩
  exact domainOutwardUnitNormal_eq_of_existsUnique hexu
    ((isOutwardUnitNormalAt_of_sublevel_iff hd hU hφ hΩU hfrU hx hgrad).mpr rfl)

/-- **Uniqueness and formula for `IsOutwardUnitNormalAt` on a Euclidean ball** ($d \ge 2$,
$R > 0$). -/
theorem isOutwardUnitNormalAt_ball_iff (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R)
    (x₀ : EuclideanSpace ℝ (Fin d)) {x ν : EuclideanSpace ℝ (Fin d)} (hx : x ∈ sphere x₀ R) :
    IsOutwardUnitNormalAt (ball x₀ R) ν x ↔ ν = R⁻¹ • (x - x₀) := by
  let φ_b : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ‖z - x₀‖ ^ 2 - R ^ 2
  have hφ_cd : ContDiffOn ℝ 1 φ_b univ :=
    (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub contDiff_const).contDiffOn
  have hΩU : ball x₀ R ∩ univ = {z ∈ univ | φ_b z < 0} := by
    ext z; simp only [inter_univ, mem_ball, dist_eq_norm, mem_ofPred_eq, mem_univ, true_and,
      φ_b, sub_neg]
    exact (sq_lt_sq₀ (norm_nonneg (z - x₀)) hR.le).symm
  have hfrU : frontier (ball x₀ R) ∩ univ = {z ∈ univ | φ_b z = 0} := by
    rw [frontier_ball x₀ hR.ne']
    ext z; simp only [inter_univ, mem_sphere, dist_eq_norm, mem_ofPred_eq, mem_univ, true_and,
      φ_b, sub_eq_zero]
    exact (sq_eq_sq₀ (norm_nonneg (z - x₀)) hR.le).symm
  have hgrad_x : ∇ φ_b x = (2 : ℝ) • (x - x₀) :=
    (hasGradientAt_iff_hasFDerivAt.mpr
      ((hasGradientAt_iff_hasFDerivAt.mp (TauCeti.hasGradientAt_norm_sq_sub x₀ x)).sub_const
        (R ^ 2))).gradient
  have hx_norm : ‖x - x₀‖ = R := by rwa [mem_sphere, dist_eq_norm] at hx
  have hgrad_norm : ‖∇ φ_b x‖ = 2 * R := by
    rw [hgrad_x, norm_smul, Real.norm_of_nonneg zero_le_two, hx_norm]
  have hgrad_ne : ∇ φ_b x ≠ 0 := by rw [← norm_ne_zero_iff, hgrad_norm]; positivity
  have hx_fr : x ∈ frontier (ball x₀ R) ∩ univ := by
    rw [frontier_ball x₀ hR.ne']; exact ⟨hx, mem_univ x⟩
  rw [isOutwardUnitNormalAt_of_sublevel_iff hd isOpen_univ hφ_cd hΩU hfrU hx_fr hgrad_ne,
    hgrad_norm, hgrad_x, smul_smul]
  have hcoeff : (2 * R)⁻¹ * 2 = R⁻¹ := by field_simp
  rw [hcoeff]

/-- **Explicit radial outward unit normal on a Euclidean ball** ($d \ge 2$, $R > 0$). -/
theorem domainOutwardUnitNormal_ball (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R)
    (x₀ : EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ sphere x₀ R) :
    domainOutwardUnitNormal (ball x₀ R) x = R⁻¹ • (x - x₀) := by
  have hexu : ∃! ν, IsOutwardUnitNormalAt (ball x₀ R) ν x :=
    ⟨R⁻¹ • (x - x₀), (isOutwardUnitNormalAt_ball_iff hd hR x₀ hx).mpr rfl,
      fun w hw ↦ (isOutwardUnitNormalAt_ball_iff hd hR x₀ hx).mp hw⟩
  exact domainOutwardUnitNormal_eq_of_existsUnique hexu
    ((isOutwardUnitNormalAt_ball_iff hd hR x₀ hx).mpr rfl)

/-- For a $C^1$ function $\varphi : \mathbb{R}^d \to \mathbb{R}$ with $\nabla\varphi(z) \ne 0$ at
every root $\varphi(z) = 0$, the closure of $\{z : \varphi(z) < 0\}$ is $\{z : \varphi(z) \le 0\}$.
-/
theorem closure_sublevel_eq (hφ : ContDiff ℝ 1 φ) (hreg : ∀ z, φ z = 0 → ∇ φ z ≠ 0) :
    closure {z | φ z < 0} = {z | φ z ≤ 0} := by
  refine Subset.antisymm
    (closure_minimal (fun _ hz ↦ mem_ofPred_eq.mpr (le_of_lt (mem_ofPred_eq.mp hz)))
      (isClosed_le hφ.continuous continuous_const))
    fun z hz ↦ ?_
  rcases lt_or_eq_of_le (mem_ofPred_eq.mp hz) with hlt | heq
  · exact subset_closure hlt
  · set g : EuclideanSpace ℝ (Fin d) := ∇ φ z
    have hg_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hreg z heq))
    have hfd : HasFDerivAt φ (toDual ℝ _ g) z :=
      hasGradientAt_iff_hasFDerivAt.mp (hφ.differentiable one_ne_zero z).hasGradientAt
    have hl : HasDerivAt (fun t : ℝ ↦ z - t • g) (-g) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const g).const_sub z
    have hd_ray : HasDerivAt (fun t : ℝ ↦ φ (z - t • g)) (-‖g‖ ^ 2) 0 := by
      refine (hfd.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).congr_deriv ?_
      simp [toDual_apply_apply]
    have hsub_ne : Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun _ ht ↦ (mem_Ioi.mp ht).ne'
    have hsl : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ (z - t • g) - φ z)) (𝓝[>] 0) (𝓝 (-‖g‖ ^ 2)) := by
      simpa [slope_def_field, div_eq_inv_mul] using
        hd_ray.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 hsub_ne)
    rw [Metric.mem_closure_iff]
    intro r hr
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
        t⁻¹ * (φ (z - t • g) - φ z) < 0 ∧ dist z (z - t • g) < r := by
      refine (hsl.eventually (Iio_mem_nhds (by linarith))).and ?_
      have hct : Continuous (fun t : ℝ ↦ dist z (z - t • g)) :=
        continuous_const.dist (continuous_const.sub (continuous_id.smul continuous_const))
      exact nhdsWithin_le_nhds (hct.continuousAt.tendsto.eventually
        (Iio_mem_nhds (by rw [zero_smul, sub_zero, dist_self]; exact hr)))
    obtain ⟨t, ⟨ht1, ht2⟩, ht_pos⟩ := (hev.and self_mem_nhdsWithin).exists
    have hneg : φ (z - t • g) < 0 := by
      have hm := mul_lt_mul_of_pos_left ht1 (ht_pos : 0 < t)
      rw [← mul_assoc, mul_inv_cancel₀ (ht_pos : 0 < t).ne', one_mul, mul_zero, heq, sub_zero] at hm
      exact hm
    exact ⟨z - t • g, hneg, ht2⟩

/-- For a $C^1$ function $\varphi : \mathbb{R}^d \to \mathbb{R}$ with $\nabla\varphi(z) \ne 0$ at
every root $\varphi(z) = 0$, the topological frontier of $\{z : \varphi(z) < 0\}$ is
$\{z : \varphi(z) = 0\}$. -/
theorem frontier_sublevel_eq (hφ : ContDiff ℝ 1 φ) (hreg : ∀ z, φ z = 0 → ∇ φ z ≠ 0) :
    frontier {z | φ z < 0} = {z | φ z = 0} := by
  have hopen : IsOpen {z | φ z < 0} := isOpen_lt hφ.continuous continuous_const
  rw [frontier, closure_sublevel_eq hφ hreg, hopen.interior_eq]
  ext z
  simp only [Set.mem_sdiff, mem_ofPred_eq, not_lt]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩

/-- **Explicit outward unit normal on a global regular $C^1$ sublevel set.** -/
theorem domainOutwardUnitNormal_sublevel (hd : 2 ≤ d) (hφ : ContDiff ℝ 1 φ)
    (hreg : ∀ z, φ z = 0 → ∇ φ z ≠ 0) {x : EuclideanSpace ℝ (Fin d)} (hx : φ x = 0) :
    domainOutwardUnitNormal {z | φ z < 0} x = ‖∇ φ x‖⁻¹ • ∇ φ x := by
  have hΩU : {z | φ z < 0} ∩ univ = {z ∈ univ | φ z < 0} := by ext z; simp
  have hfrU : frontier {z | φ z < 0} ∩ univ = {z ∈ univ | φ z = 0} := by
    rw [frontier_sublevel_eq hφ hreg]; ext z; simp
  have hx_mem : x ∈ frontier {z | φ z < 0} ∩ univ := by
    rw [frontier_sublevel_eq hφ hreg]; exact ⟨hx, mem_univ x⟩
  exact domainOutwardUnitNormal_of_sublevel hd isOpen_univ hφ.contDiffOn hΩU hfrU hx_mem (hreg x hx)

/-- **Every bounded nonempty $C^k$ sublevel domain without critical roots is a bounded $C^{k,0}$
domain** ($d \ge 2$, $k \ge 1$). -/
theorem isBoundedCkHolderDomain_sublevel (hd : 2 ≤ d) (hk : 1 ≤ k) (hφ : ContDiff ℝ k φ)
    (hne : {z | φ z < 0}.Nonempty) (hbdd : Bornology.IsBounded {z | φ z < 0})
    (hreg : ∀ z, φ z = 0 → ∇ φ z ≠ 0) :
    IsBoundedCkHolderDomain k 0 {z | φ z < 0} := by
  have hd0 : 0 < d := Nat.lt_of_lt_of_le zero_lt_two hd
  set Ω₀ : Set (EuclideanSpace ℝ (Fin d)) := {z | φ z < 0}
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast hk)
  have hopen : IsOpen Ω₀ := isOpen_lt hφ1.continuous continuous_const
  have hfr_eq : frontier Ω₀ = {z | φ z = 0} := frontier_sublevel_eq hφ1 hreg
  have hK : IsCompact (frontier Ω₀) :=
    hbdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  -- Note `exists_aligned_boundaryGraphChart_of_sublevel` already gives bounded `k`-derivatives!
  have hpt : ∀ z : frontier Ω₀, ∃ (C : BoundaryGraphChart d) (r_z M_z : ℝ),
      C.center = z.val ∧ 0 < r_z ∧ 0 < M_z ∧ C.profile 0 = 0 ∧ ContDiff ℝ k C.profile ∧
        (∀ m ≤ k, ∀ y', ‖iteratedFDeriv ℝ m C.profile y'‖ ≤ M_z) ∧
        C.MatchesCylinder r_z M_z Ω₀ := fun z ↦ by
    have hz0 : φ z.val = 0 := mem_ofPred_eq.mp ((Set.ext_iff.mp hfr_eq z.val).mp z.property)
    have hΩU : Ω₀ ∩ univ = {w ∈ univ | φ w < 0} := by ext w; simp [Ω₀]
    have hfrU : frontier Ω₀ ∩ univ = {w ∈ univ | φ w = 0} := by rw [hfr_eq]; ext w; simp
    obtain ⟨Q, r₁, M₁, ψ, hr₁, hM₁, hψ_cd, hψ0, _, _, _, hψ_bd, _, hmatch⟩ :=
      exists_aligned_boundaryGraphChart_of_sublevel hd hk isOpen_univ hφ.contDiffOn hΩU hfrU
        (mem_univ z.val) hz0 (hreg z.val hz0)
    exact ⟨{ center := z.val, rotation := Q, profile := ψ }, r₁, M₁, rfl, hr₁, hM₁,
      hψ0, hψ_cd, hψ_bd, hmatch⟩
  choose C_fn r_fn M_fn hC_cent hr_pos hM_pos hC_0 hC_cd hC_bd hC_match using hpt
  let δ_fn : frontier Ω₀ → ℝ := fun z ↦ min (r_fn z / 2)
    (((2 * M_fn z + 2) * r_fn z) / (2 * (M_fn z + 1)))
  have hδ_pos : ∀ z, 0 < δ_fn z := fun z ↦
    lt_min (half_pos (hr_pos z)) (div_pos (by linarith [hr_pos z, mul_pos (hM_pos z) (hr_pos z)])
      (by linarith [hM_pos z]))
  obtain ⟨t, ht_cov⟩ := hK.elim_finite_subcover (fun z : frontier Ω₀ ↦ ball z.val (δ_fn z))
    (fun _ ↦ isOpen_ball) (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hδ_pos ⟨x, hx⟩)⟩)
  have hfr_ne : (frontier Ω₀).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hclosed : IsClosed Ω₀ := by
      rw [← frontier_subset_iff_isClosed, hempty]; exact empty_subset _
    rcases isClopen_iff.mp ⟨hclosed, hopen⟩ with h0 | huniv
    · exact hne.ne_empty h0
    · obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
      let p : EuclideanSpace ℝ (Fin d) := @euclideanSplitJoin d 0 (max R 0 + 1)
      have hp : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R := hR (huniv ▸ mem_univ p)
      rw [mem_closedBall_zero_iff] at hp
      have hsq : ‖p‖ ^ 2 = (max R 0 + 1) ^ 2 := by rw [norm_sq_euclideanSplitJoin hd0]; simp
      have hnorm : ‖p‖ = max R 0 + 1 := by nlinarith [norm_nonneg p, le_max_right R 0]
      linarith [le_max_left R 0]
  have ht_ne : t.Nonempty := by
    obtain ⟨x, hx⟩ := hfr_ne
    rcases mem_iUnion₂.mp (ht_cov hx) with ⟨z, hzt, _⟩
    exact ⟨z, hzt⟩
  let M : ℝ := t.sup' ht_ne (fun z ↦ 2 * M_fn z) + 1
  have hM_unif_pos : 0 < M := by
    obtain ⟨z₀, hz₀⟩ := ht_ne
    have h := Finset.le_sup' (fun z ↦ 2 * M_fn z) hz₀
    linarith [hM_pos z₀]
  let ρ_fn : frontier Ω₀ → ℝ := fun z ↦
    min (r_fn z / 2) (((2 * M_fn z + 2) * r_fn z) / (2 * (2 * M + 2)))
  have hρ_pos : ∀ z, 0 < ρ_fn z := fun z ↦
    lt_min (half_pos (hr_pos z)) (div_pos (by nlinarith [hr_pos z, hM_pos z]) (by positivity))
  let r₀ : ℝ := t.inf' ht_ne ρ_fn
  have hr₀_unif_pos : 0 < r₀ := (Finset.lt_inf'_iff ht_ne).mpr fun z _ ↦ hρ_pos z
  rw [isBoundedCkHolderDomain_iff]
  refine ⟨hd, hbdd, hne, r₀, M, hasCkHolderBoundary_iff.mpr
    ⟨hd0, hk, le_rfl, zero_le_one, hr₀_unif_pos, hM_unif_pos, hopen, fun w hw ↦ ?_⟩⟩
  rcases mem_iUnion₂.mp (ht_cov hw) with ⟨z, hzt, hw_ball⟩
  set C := C_fn z
  have hwc_ball : w ∈ ball C.center (r_fn z) := by
    rw [hC_cent z]
    exact ball_subset_ball ((min_le_left _ _).trans (half_lt_self (hr_pos z)).le) hw_ball
  have hw_inter : w ∈ ball C.center (r_fn z) ∩ frontier Ω₀ := ⟨hwc_ball, hw⟩
  rw [C.inter_ball_frontier_eq (hC_match z) (hr_pos z) (hM_pos z).le, mem_ofPred_eq] at hw_inter
  set w' : EuclideanSpace ℝ (Fin (d - 1)) := tangentialCoord (C.toCoord w)
  have hto_w : C.toCoord w = @euclideanSplitJoin d w' (C.profile w') := by
    rw [← hw_inter.2]; exact (euclideanSplitJoin_tangentialCoord_verticalCoord _).symm
  have hw'_norm : ‖w'‖ < δ_fn z := by
    have hn : ‖C.toCoord w‖ < δ_fn z := by
      rw [BoundaryGraphChart.toCoord_apply, C.rotation.norm_map, hC_cent z, ← dist_eq_norm]
      exact hw_ball
    exact (norm_tangentialCoord_le _).trans_lt hn
  let ψ_w : EuclideanSpace ℝ (Fin (d - 1)) → ℝ := fun y' ↦ C.profile (w' + y') - C.profile w'
  let C_w : BoundaryGraphChart d := { center := w, rotation := C.rotation, profile := ψ_w }
  have hψw_cd : ContDiff ℝ k ψ_w :=
    ((hC_cd z).comp (contDiff_const.add contDiff_id)).sub contDiff_const
  refine ⟨C_w, rfl, by simp [C_w, ψ_w], hψw_cd, fun m hm y' ↦ ?_,
    fun hlt ↦ (lt_irrefl 0 hlt).elim, ?_⟩
  · have hsup := Finset.le_sup' (fun u ↦ 2 * M_fn u) hzt
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      have h1 : |C.profile (w' + y')| ≤ M_fn z := by
        simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hC_bd z 0 (Nat.zero_le k) (w' + y')
      have h2 : |C.profile w'| ≤ M_fn z := by
        simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hC_bd z 0 (Nat.zero_le k) w'
      have hsub := (abs_sub _ _).trans (add_le_add h1 h2)
      linarith
    · have h_shift : iteratedFDeriv ℝ m ψ_w y' = iteratedFDeriv ℝ m C.profile (w' + y') := by
        have hc1 : ContDiffAt ℝ m (fun u ↦ C.profile (w' + u)) y' :=
          (((hC_cd z).comp (contDiff_const.add contDiff_id)).contDiffAt).of_le
            (by exact_mod_cast hm)
        change iteratedFDeriv ℝ m ((fun u ↦ C.profile (w' + u)) - fun _ ↦ C.profile w') y' = _
        simp [iteratedFDeriv_sub_apply hc1 (contDiffAt_const (c := C.profile w')),
          iteratedFDeriv_const_of_ne hm_pos.ne', iteratedFDeriv_comp_add_left]
      rw [h_shift]
      have h1 := hC_bd z m hm (w' + y')
      linarith [hM_pos z]
  · -- Verify `C_w.MatchesCylinder r₀ M Ω₀`.
    have hr₀_le : r₀ ≤ ρ_fn z := Finset.inf'_le ρ_fn hzt
    have hto_rel : ∀ x, C.toCoord x = C_w.toCoord x + @euclideanSplitJoin d w' (C.profile w') := by
      intro x
      rw [← hto_w]
      simp only [BoundaryGraphChart.toCoord_apply, C_w, ← map_add]
      congr 1; abel
    have hcyl_in : ∀ y ∈ boundaryCylinder d r₀ M,
        y + @euclideanSplitJoin d w' (C.profile w') ∈ boundaryCylinder d (r_fn z) (M_fn z) := by
      intro y hy
      rcases mem_boundaryCylinder.mp hy with ⟨hty, hvy⟩
      rw [mem_boundaryCylinder, tangentialCoord_add, verticalCoord_add,
        tangentialCoord_euclideanSplitJoin, verticalCoord_euclideanSplitJoin hd0]
      refine ⟨?_, ?_⟩
      · have h1 : ‖tangentialCoord y‖ < r_fn z / 2 :=
          hty.trans_le (hr₀_le.trans (min_le_left _ _))
        have h2 : ‖w'‖ < r_fn z / 2 := hw'_norm.trans_le (min_le_left _ _)
        exact (norm_add_le _ _).trans_lt (by linarith)
      · have hdiff_c : Differentiable ℝ C.profile :=
          ((hC_cd z).of_le (by exact_mod_cast hk)).differentiable one_ne_zero
        have hfd_c : ∀ u, ‖fderiv ℝ C.profile u‖ ≤ M_fn z := fun u ↦ by
          rw [← norm_iteratedFDeriv_one]; exact hC_bd z 1 hk u
        have hpw_le : |C.profile w'| ≤ M_fn z * ‖w'‖ := by
          have hm := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun u _ ↦ hdiff_c u)
            (fun u _ ↦ hfd_c u) (mem_univ 0) (mem_univ w')
          rw [hC_0 z, sub_zero, sub_zero, Real.norm_eq_abs] at hm
          exact hm
        have hpw_lt : |C.profile w'| < ((2 * M_fn z + 2) * r_fn z) / 2 := by
          have hw_lt : ‖w'‖ < ((2 * M_fn z + 2) * r_fn z) / (2 * (M_fn z + 1)) :=
            hw'_norm.trans_le (min_le_right _ _)
          have hm1 : M_fn z * ‖w'‖ < (M_fn z + 1) *
              (((2 * M_fn z + 2) * r_fn z) / (2 * (M_fn z + 1))) := by
            calc M_fn z * ‖w'‖ ≤ (M_fn z + 1) * ‖w'‖ := by nlinarith [norm_nonneg w']
              _ < _ := mul_lt_mul_of_pos_left hw_lt (by linarith [hM_pos z])
          have hcancel : (M_fn z + 1) * (((2 * M_fn z + 2) * r_fn z) / (2 * (M_fn z + 1))) =
              ((2 * M_fn z + 2) * r_fn z) / 2 := by
            have hne : M_fn z + 1 ≠ 0 := by linarith [hM_pos z]
            field_simp
          linarith
        have hvy_lt : |verticalCoord y| < ((2 * M_fn z + 2) * r_fn z) / 2 := by
          have hr_bound : r₀ ≤ ((2 * M_fn z + 2) * r_fn z) / (2 * (2 * M + 2)) :=
            hr₀_le.trans (min_le_right _ _)
          have hm := mul_le_mul_of_nonneg_left hr_bound (by positivity : 0 ≤ 2 * M + 2)
          have hcancel : (2 * M + 2) * (((2 * M_fn z + 2) * r_fn z) / (2 * (2 * M + 2))) =
              ((2 * M_fn z + 2) * r_fn z) / 2 := by
            have hne : (2 * M + 2 : ℝ) ≠ 0 := by positivity
            field_simp
          linarith
        exact (abs_add_le _ _).trans_lt (by linarith)
    rcases BoundaryGraphChart.matchesCylinder_iff.mp (hC_match z) with ⟨hm1, hm2⟩
    have hfrom_rel : ∀ y, C_w.fromCoord y =
        C.fromCoord (y + @euclideanSplitJoin d w' (C.profile w')) := fun y ↦ by
      apply (show Function.Injective C.toCoord from fun a b hab ↦ by
        rw [← C.fromCoord_toCoord a, hab, C.fromCoord_toCoord])
      rw [C.toCoord_fromCoord, hto_rel, C_w.toCoord_fromCoord]
    rw [BoundaryGraphChart.matchesCylinder_iff]
    constructor
    · ext y
      simp only [mem_inter_iff, C_w.mem_image_toCoord, mem_ofPred_eq, hfrom_rel]
      refine ⟨fun ⟨hΩy, hy⟩ ↦ ⟨hy, ?_⟩, fun ⟨hy, hlt⟩ ↦ ⟨?_, hy⟩⟩
      · have hm : y + @euclideanSplitJoin d w' (C.profile w') ∈
            C.toCoord '' Ω₀ ∩ boundaryCylinder d (r_fn z) (M_fn z) :=
          ⟨C.mem_image_toCoord.mpr hΩy, hcyl_in y hy⟩
        rw [hm1, mem_ofPred_eq, tangentialCoord_add, verticalCoord_add,
          tangentialCoord_euclideanSplitJoin, verticalCoord_euclideanSplitJoin hd0] at hm
        have hlt := hm.2
        rw [add_comm (tangentialCoord y) w'] at hlt
        dsimp [C_w, ψ_w]; linarith
      · dsimp [C_w, ψ_w] at hlt
        have hm : y + @euclideanSplitJoin d w' (C.profile w') ∈
            {v | v ∈ boundaryCylinder d (r_fn z) (M_fn z) ∧
              C.profile (tangentialCoord v) < verticalCoord v} := by
          refine ⟨hcyl_in y hy, ?_⟩
          rw [tangentialCoord_add, verticalCoord_add, tangentialCoord_euclideanSplitJoin,
            verticalCoord_euclideanSplitJoin hd0, add_comm (tangentialCoord y) w']
          linarith
        rw [← hm1, mem_inter_iff, C.mem_image_toCoord] at hm
        exact hm.1
    · ext y
      simp only [mem_inter_iff, C_w.mem_image_toCoord, mem_ofPred_eq, hfrom_rel]
      refine ⟨fun ⟨hfry, hy⟩ ↦ ⟨hy, ?_⟩, fun ⟨hy, heq⟩ ↦ ⟨?_, hy⟩⟩
      · have hm : y + @euclideanSplitJoin d w' (C.profile w') ∈
            C.toCoord '' frontier Ω₀ ∩ boundaryCylinder d (r_fn z) (M_fn z) :=
          ⟨C.mem_image_toCoord.mpr hfry, hcyl_in y hy⟩
        rw [hm2, mem_ofPred_eq, tangentialCoord_add, verticalCoord_add,
          tangentialCoord_euclideanSplitJoin, verticalCoord_euclideanSplitJoin hd0] at hm
        have heq_m := hm.2
        rw [add_comm (tangentialCoord y) w'] at heq_m
        dsimp [C_w, ψ_w]; linarith
      · dsimp [C_w, ψ_w] at heq
        have hm : y + @euclideanSplitJoin d w' (C.profile w') ∈
            {v | v ∈ boundaryCylinder d (r_fn z) (M_fn z) ∧
              verticalCoord v = C.profile (tangentialCoord v)} := by
          refine ⟨hcyl_in y hy, ?_⟩
          rw [tangentialCoord_add, verticalCoord_add, tangentialCoord_euclideanSplitJoin,
            verticalCoord_euclideanSplitJoin hd0, add_comm (tangentialCoord y) w']
          linarith
        rw [← hm2, mem_inter_iff, C.mem_image_toCoord] at hm
        exact hm.1

end SublevelAndBalls

/-! ### 3. Tangent-Plane-Aligned $C^k$ Charts and $C^2$ Quadratic Normal Chord Bounds -/

section TangentAlignedAndC2Bounds

variable {d k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- **Existence of a tangent-plane-aligned $C^k$ boundary graph chart** at any boundary point
$x_0 \in \partial\Omega$ of a bounded $C^{k,0}$ domain ($d \ge 2$, $k \ge 1$). -/
theorem IsBoundedCkHolderDomain.exists_tangent_aligned_chart
    (hΩ : IsBoundedCkHolderDomain k 0 Ω) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ frontier Ω) :
    ∃ (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (r₀ M : ℝ)
        (ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ),
      0 < r₀ ∧ 0 < M ∧ ContDiff ℝ k ψ ∧ ψ 0 = 0 ∧ fderiv ℝ ψ 0 = 0 ∧ ∇ ψ 0 = 0 ∧
        Q (domainOutwardUnitNormal Ω x₀) = @euclideanSplitJoin d 0 (-1) ∧
        (∀ ξ ∈ ball 0 r₀, |ψ ξ| < M) ∧
        ({ center := x₀, rotation := Q, profile := ψ } :
          BoundaryGraphChart d).MatchesCylinder r₀ M Ω := by
  rcases isBoundedCkHolderDomain_iff.mp hΩ with ⟨hd, _, _, r₁, M₁, hck⟩
  have hd0 : 0 < d := Nat.lt_of_lt_of_le zero_lt_two hd
  rcases hasCkHolderBoundary_iff.mp hck with ⟨_, hk, _, _, hr₁, hM₁, _, hcharts⟩
  obtain ⟨C₁, hcent, _, hcd, _, _, hmatch⟩ := hcharts x₀ hx₀
  let U : Set (EuclideanSpace ℝ (Fin d)) := C₁.toCoord ⁻¹' boundaryCylinder d r₁ M₁
  have hU_open : IsOpen U :=
    (isOpen_boundaryCylinder hd0 r₁ M₁).preimage (continuous_boundaryGraphChart_toCoord C₁)
  have hx₀U : x₀ ∈ U := by
    change C₁.toCoord x₀ ∈ boundaryCylinder d r₁ M₁
    rw [BoundaryGraphChart.toCoord_apply, hcent, sub_self, map_zero, mem_boundaryCylinder]
    have h0t : @tangentialCoord d 0 = 0 := by ext i; simp
    have h0v : @verticalCoord d 0 = 0 := by simp [verticalCoord_apply_of_pos hd0]
    rw [h0t, h0v, norm_zero, abs_zero]
    exact ⟨hr₁, by positivity⟩
  let φ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z ↦ C₁.profile (tangentialCoord (C₁.toCoord z)) - verticalCoord (C₁.toCoord z)
  have hto_cd : ContDiff ℝ ∞ C₁.toCoord := by
    rw [BoundaryGraphChart.toCoord_def]
    exact C₁.rotation.contDiff.comp (contDiff_id.sub contDiff_const)
  have hφ_cd : ContDiff ℝ k φ :=
    (hcd.comp (((contDiff_tangentialCoord hd0).comp hto_cd).of_le (by simp))).sub
      (((contDiff_verticalCoord hd0).comp hto_cd).of_le (by simp))
  rcases BoundaryGraphChart.matchesCylinder_iff.mp hmatch with ⟨hm1, hm2⟩
  have hΩU : Ω ∩ U = {z ∈ U | φ z < 0} := by
    ext z; simp only [mem_inter_iff, mem_ofPred_eq, U, mem_preimage, φ, sub_neg]
    refine ⟨fun ⟨hzΩ, hzcyl⟩ ↦ ⟨hzcyl, ?_⟩, fun ⟨hzcyl, hlt⟩ ↦ ⟨?_, hzcyl⟩⟩
    · exact (Set.ext_iff.mp hm1 (C₁.toCoord z) |>.mp ⟨⟨z, hzΩ, rfl⟩, hzcyl⟩).2
    · rcases (Set.ext_iff.mp hm1 (C₁.toCoord z)).mpr ⟨hzcyl, hlt⟩ with ⟨himg, _⟩
      rwa [C₁.mem_image_toCoord, C₁.fromCoord_toCoord] at himg
  have hfrU : frontier Ω ∩ U = {z ∈ U | φ z = 0} := by
    ext z; simp only [mem_inter_iff, mem_ofPred_eq, U, mem_preimage, φ, sub_eq_zero]
    refine ⟨fun ⟨hzfr, hzcyl⟩ ↦ ⟨hzcyl, ?_⟩, fun ⟨hzcyl, heq⟩ ↦ ⟨?_, hzcyl⟩⟩
    · exact ((Set.ext_iff.mp hm2 (C₁.toCoord z)).mp ⟨⟨z, hzfr, rfl⟩, hzcyl⟩).2.symm
    · rcases (Set.ext_iff.mp hm2 (C₁.toCoord z)).mpr ⟨hzcyl, heq.symm⟩ with ⟨himg, _⟩
      rwa [C₁.mem_image_toCoord, C₁.fromCoord_toCoord] at himg
  have hφ0 : φ x₀ = 0 := ((Set.ext_iff.mp hfrU x₀).mp ⟨hx₀, hx₀U⟩).2
  have hgrad_φ : ∇ φ x₀ = C₁.rotation.symm (@euclideanSplitJoin d (∇ C₁.profile 0) (-1)) := by
    have h1 : HasFDerivAt C₁.toCoord C₁.rotation.toContinuousLinearMap x₀ := by
      rw [BoundaryGraphChart.toCoord_def]
      exact C₁.rotation.toContinuousLinearMap.hasFDerivAt.comp x₀
        ((hasFDerivAt_id x₀).sub_const C₁.center)
    have hto0 : C₁.toCoord x₀ = 0 := by simp [BoundaryGraphChart.toCoord_apply, hcent]
    have htang0 : tangentialCoord (C₁.toCoord x₀) = 0 := by rw [hto0]; ext i; simp
    have h2 : HasFDerivAt (fun z ↦ tangentialCoord (C₁.toCoord z))
        ((tangentialCLM hd0).comp C₁.rotation.toContinuousLinearMap) x₀ := by
      rw [tangentialCoord_eq_tangentialCLM hd0]; exact (tangentialCLM hd0).hasFDerivAt.comp x₀ h1
    have h3 : HasFDerivAt C₁.profile (toDual ℝ _ (∇ C₁.profile 0))
        (tangentialCoord (C₁.toCoord x₀)) := by
      rw [htang0]
      exact hasGradientAt_iff_hasFDerivAt.mp
        ((hcd.of_le (by exact_mod_cast hk)).differentiable one_ne_zero 0).hasGradientAt
    have h4 : HasFDerivAt (fun z ↦ verticalCoord (C₁.toCoord z))
        ((verticalCLM hd0).comp C₁.rotation.toContinuousLinearMap) x₀ := by
      rw [verticalCoord_eq_verticalCLM hd0]; exact (verticalCLM hd0).hasFDerivAt.comp x₀ h1
    refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)
    refine ((h3.comp x₀ h2).sub h4).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [sub_apply, ContinuousLinearMap.comp_apply, toDual_apply_apply]
    have ht_eq : tangentialCLM hd0 (C₁.rotation.toContinuousLinearMap v) =
        tangentialCoord (C₁.rotation v) :=
      (congrFun (tangentialCoord_eq_tangentialCLM hd0) (C₁.rotation v)).symm
    have hv_eq : verticalCLM hd0 (C₁.rotation.toContinuousLinearMap v) =
        verticalCoord (C₁.rotation v) :=
      (congrFun (verticalCoord_eq_verticalCLM hd0) (C₁.rotation v)).symm
    rw [ht_eq, hv_eq]
    have hrv : C₁.rotation v =
        @euclideanSplitJoin d (tangentialCoord (C₁.rotation v)) (verticalCoord (C₁.rotation v)) :=
      (euclideanSplitJoin_tangentialCoord_verticalCoord _).symm
    rw [← C₁.rotation.inner_map_map _ v, C₁.rotation.apply_symm_apply]
    conv_rhs => rw [hrv]
    rw [inner_euclideanSplitJoin_of_pos hd0]
    ring
  have hgrad_ne : ∇ φ x₀ ≠ 0 := by
    rw [hgrad_φ, ← norm_ne_zero_iff, C₁.rotation.symm.norm_map]
    intro hn
    have hsq := norm_sq_euclideanSplitJoin hd0 (∇ C₁.profile 0) (-1)
    rw [hn, zero_pow two_ne_zero] at hsq
    nlinarith [sq_nonneg ‖∇ C₁.profile 0‖]
  have hout_x₀ : domainOutwardUnitNormal Ω x₀ = ‖∇ φ x₀‖⁻¹ • ∇ φ x₀ :=
    domainOutwardUnitNormal_of_sublevel hd hU_open (hφ_cd.of_le (by exact_mod_cast hk)).contDiffOn
      hΩU hfrU ⟨hx₀, hx₀U⟩ hgrad_ne
  obtain ⟨Q, r₀, M, ψ, hr₀, hM, hψ_cd, hψ0, hψ_fd0, hψ_grad0, hQu, _, hψ_lt, hmatch_ψ⟩ :=
    exists_aligned_boundaryGraphChart_of_sublevel hd hk hU_open hφ_cd.contDiffOn
      hΩU hfrU hx₀U hφ0 hgrad_ne
  rw [← hout_x₀] at hQu
  exact ⟨Q, r₀, M, ψ, hr₀, hM, hψ_cd, hψ0, hψ_fd0, hψ_grad0, hQu, hψ_lt, hmatch_ψ⟩

/-- **Uniform $C^2$ quadratic normal chord bound and Lipschitz normal bound.** For every bounded
$C^{2,0}$ domain $\Omega \subset \mathbb{R}^d$ ($d \ge 2$), there exists $C \ge 0$ such that
$|\langle x_0 - x, \nu_\Omega(x) \rangle| \le C \|x - x_0\|^2$ and
$\|\nu_\Omega(x) - \nu_\Omega(x_0)\| \le C \|x - x_0\|$ for all $x_0, x \in \partial\Omega$. -/
theorem IsBoundedCkHolderDomain.exists_normal_chord_and_lipschitz_bound
    (hΩ : IsBoundedCkHolderDomain 2 0 Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x₀ ∈ frontier Ω, ∀ x ∈ frontier Ω,
      |⟪x₀ - x, domainOutwardUnitNormal Ω x⟫_ℝ| ≤ C * ‖x - x₀‖ ^ 2 ∧
        ‖domainOutwardUnitNormal Ω x - domainOutwardUnitNormal Ω x₀‖ ≤ C * ‖x - x₀‖ := by
  rcases isBoundedCkHolderDomain_iff.mp hΩ with ⟨hd, _, _, r₀, M, hck⟩
  have hd0 : 0 < d := Nat.lt_of_lt_of_le zero_lt_two hd
  rcases hasCkHolderBoundary_iff.mp hck with ⟨_, _, _, _, hr₀, hM, _, hcharts⟩
  let K : ℝ := max (2 * M) (2 * r₀⁻¹)
  have hK_nn : 0 ≤ K := le_trans (by positivity) (le_max_left (2 * M) (2 * r₀⁻¹))
  refine ⟨K, hK_nn, fun x₀ hx₀ x hx ↦ ?_⟩
  by_cases hlt : ‖x - x₀‖ < r₀
  · obtain ⟨C, hcent, h0, hcd, hbd, _, hmatch⟩ := hcharts x hx
    have hx₀_ball : x₀ ∈ ball C.center r₀ := by
      rw [mem_ball, dist_eq_norm, hcent, norm_sub_rev]; exact hlt
    have hx₀_inter : x₀ ∈ ball C.center r₀ ∩ frontier Ω := ⟨hx₀_ball, hx₀⟩
    rw [C.inter_ball_frontier_eq hmatch hr₀ hM.le, mem_ofPred_eq] at hx₀_inter
    set y₀' : EuclideanSpace ℝ (Fin (d - 1)) := tangentialCoord (C.toCoord x₀)
    have hy₀'_lt : ‖y₀'‖ < r₀ :=
      (mem_boundaryCylinder.mp (C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM.le hx₀_ball)).1
    have hy₀'_vert : |C.profile y₀'| < (2 * M + 2) * r₀ := by
      rw [← hx₀_inter.2]
      exact (mem_boundaryCylinder.mp
        (C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM.le hx₀_ball)).2
    have hy₀'_le : ‖y₀'‖ ≤ ‖x - x₀‖ := by
      have hn : ‖C.toCoord x₀‖ = ‖x - x₀‖ := by
        rw [BoundaryGraphChart.toCoord_apply, hcent, C.rotation.norm_map, norm_sub_rev]
      exact (norm_tangentialCoord_le _).trans_eq hn
    have hx_eq : C.center + C.rotation.symm (@euclideanSplitJoin d 0 (C.profile 0)) = x := by
      rw [hcent, h0, euclideanSplitJoin_zero_zero, map_zero, add_zero]
    have hx₀_eq : C.center + C.rotation.symm (@euclideanSplitJoin d y₀' (C.profile y₀')) = x₀ := by
      rw [← hx₀_inter.2, euclideanSplitJoin_tangentialCoord_verticalCoord,
        ← C.fromCoord_apply, C.fromCoord_toCoord]
    have h0_vert : |C.profile 0| < (2 * M + 2) * r₀ := by rw [h0, abs_zero]; positivity
    have hcd1 : ContDiffOn ℝ 1 C.profile (ball 0 r₀) :=
      (hcd.of_le (by norm_num)).contDiffOn
    have hνx : domainOutwardUnitNormal Ω x = C.rotation.symm
        ((Real.sqrt (1 + ‖∇ C.profile 0‖ ^ 2))⁻¹ • @euclideanSplitJoin d (∇ C.profile 0) (-1)) := by
      have h := domainOutwardUnitNormal_boundaryGraphChart hd hmatch hcd1
        (mem_ball_self hr₀) h0_vert
      rwa [hx_eq] at h
    have hνx₀ : domainOutwardUnitNormal Ω x₀ = C.rotation.symm
        ((Real.sqrt (1 + ‖∇ C.profile y₀'‖ ^ 2))⁻¹ •
          @euclideanSplitJoin d (∇ C.profile y₀') (-1)) := by
      have h := domainOutwardUnitNormal_boundaryGraphChart hd hmatch hcd1
        (mem_ball_zero_iff.mpr hy₀'_lt) hy₀'_vert
      rwa [hx₀_eq] at h
    have hcd_fd : ContDiff ℝ 1 (fderiv ℝ C.profile) := hcd.fderiv_right (m := 1) (by norm_num)
    have hdiff_fd : Differentiable ℝ (fderiv ℝ C.profile) := hcd_fd.differentiable one_ne_zero
    have hnorm_fd2 : ∀ z, ‖fderiv ℝ (fderiv ℝ C.profile) z‖ ≤ M := fun z ↦ by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact hbd 2 le_rfl z
    have hfd_lip : ∀ z, ‖fderiv ℝ C.profile z - fderiv ℝ C.profile 0‖ ≤ M * ‖z‖ := fun z ↦ by
      simpa using convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun u _ ↦ hdiff_fd u)
        (fun u _ ↦ hnorm_fd2 u) (mem_univ 0) (mem_univ z)
    let rem : EuclideanSpace ℝ (Fin (d - 1)) → ℝ :=
      fun z ↦ C.profile z - fderiv ℝ C.profile 0 z
    have hdiff_prof : Differentiable ℝ C.profile :=
      (hcd.of_le (by norm_num)).differentiable one_ne_zero
    have hrem_diff : ∀ z, HasFDerivAt rem (fderiv ℝ C.profile z - fderiv ℝ C.profile 0) z :=
      fun z ↦ (hdiff_prof z).hasFDerivAt.sub (fderiv ℝ C.profile 0).hasFDerivAt
    have hrem_bound : |C.profile y₀' - fderiv ℝ C.profile 0 y₀'| ≤ M * ‖y₀'‖ ^ 2 := by
      have hm := (convex_closedBall (0 : EuclideanSpace ℝ (Fin (d - 1)))
        ‖y₀'‖).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ (hrem_diff z).differentiableAt)
        (s := closedBall 0 ‖y₀'‖) (C := M * ‖y₀'‖)
        (fun z hz ↦ by
          rw [(hrem_diff z).fderiv]
          exact (hfd_lip z).trans (mul_le_mul_of_nonneg_left
            (mem_closedBall_zero_iff.mp hz) hM.le))
        (mem_closedBall_self (norm_nonneg y₀')) (mem_closedBall_zero_iff.mpr le_rfl)
      have hm' : |C.profile y₀' - fderiv ℝ C.profile 0 y₀'| ≤ M * ‖y₀'‖ * ‖y₀'‖ := by
        simpa [rem, h0, Real.norm_eq_abs] using hm
      nlinarith
    refine ⟨?_, ?_⟩
    · set g₀ := ∇ C.profile 0
      set s := (Real.sqrt (1 + ‖g₀‖ ^ 2))⁻¹
      have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
      have hs_le1 : s ≤ 1 :=
        inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖g₀‖]))
      have hto_x₀ : C.rotation (x₀ - x) = @euclideanSplitJoin d y₀' (C.profile y₀') := by
        rw [← hcent, ← BoundaryGraphChart.toCoord_apply, ← hx₀_inter.2,
          euclideanSplitJoin_tangentialCoord_verticalCoord]
      have hinner : ⟪x₀ - x, domainOutwardUnitNormal Ω x⟫_ℝ =
          s * (fderiv ℝ C.profile 0 y₀' - C.profile y₀') := by
        rw [hνx, ← C.rotation.inner_map_map (x₀ - x), C.rotation.apply_symm_apply, hto_x₀,
          ← euclideanSplitJoin_smul, inner_euclideanSplitJoin_of_pos hd0, real_inner_smul_right,
          real_inner_comm g₀ y₀']
        dsimp only [g₀]
        rw [inner_gradient_left]
        ring
      rw [hinner, abs_mul, abs_of_pos hs_pos, abs_sub_comm]
      calc s * |C.profile y₀' - fderiv ℝ C.profile 0 y₀'|
          ≤ 1 * (M * ‖y₀'‖ ^ 2) := mul_le_mul hs_le1 hrem_bound (abs_nonneg _) zero_le_one
        _ ≤ M * ‖x - x₀‖ ^ 2 := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_left
              (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hy₀'_le) hM.le
        _ ≤ K * ‖x - x₀‖ ^ 2 :=
            mul_le_mul_of_nonneg_right
              ((by linarith [hM] : M ≤ 2 * M).trans (le_max_left _ _)) (sq_nonneg _)
    · rw [hνx, hνx₀, ← map_sub, C.rotation.symm.norm_map]
      set X : EuclideanSpace ℝ (Fin d) := @euclideanSplitJoin d (∇ C.profile 0) (-1)
      set Y : EuclideanSpace ℝ (Fin d) := @euclideanSplitJoin d (∇ C.profile y₀') (-1)
      have hX_norm : ‖X‖ = Real.sqrt (1 + ‖∇ C.profile 0‖ ^ 2) := by
        rw [← sq_eq_sq₀ (norm_nonneg X) (Real.sqrt_nonneg _), norm_sq_euclideanSplitJoin hd0,
          Real.sq_sqrt (by positivity)]
        ring
      have hY_norm : ‖Y‖ = Real.sqrt (1 + ‖∇ C.profile y₀'‖ ^ 2) := by
        rw [← sq_eq_sq₀ (norm_nonneg Y) (Real.sqrt_nonneg _), norm_sq_euclideanSplitJoin hd0,
          Real.sq_sqrt (by positivity)]
        ring
      have hX1 : 1 ≤ ‖X‖ := by
        rw [hX_norm]; exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖∇ C.profile 0‖])
      have hY1 : 1 ≤ ‖Y‖ := by
        rw [hY_norm]; exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖∇ C.profile y₀'‖])
      rw [← hX_norm, ← hY_norm]
      have hXY_diff : ‖X - Y‖ = ‖∇ C.profile 0 - ∇ C.profile y₀'‖ := by
        have hsub : X - Y = @euclideanSplitJoin d (∇ C.profile 0 - ∇ C.profile y₀') 0 := by
          dsimp [X, Y]; rw [← euclideanSplitJoin_sub, sub_self]
        rw [hsub, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_euclideanSplitJoin hd0]
        ring
      have hgrad_diff : ‖∇ C.profile 0 - ∇ C.profile y₀'‖ ≤ M * ‖x - x₀‖ := by
        rw [← (toDual ℝ _).norm_map, map_sub, toDual_gradient, toDual_gradient, norm_sub_rev]
        exact (hfd_lip y₀').trans (mul_le_mul_of_nonneg_left hy₀'_le hM.le)
      calc ‖‖X‖⁻¹ • X - ‖Y‖⁻¹ • Y‖
          ≤ 2 * ‖X - Y‖ := norm_inv_norm_smul_sub_le hX1 hY1
        _ = 2 * ‖∇ C.profile 0 - ∇ C.profile y₀'‖ := by rw [hXY_diff]
        _ ≤ 2 * (M * ‖x - x₀‖) := mul_le_mul_of_nonneg_left hgrad_diff zero_le_two
        _ = (2 * M) * ‖x - x₀‖ := by ring
        _ ≤ K * ‖x - x₀‖ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · have hge : r₀ ≤ ‖x - x₀‖ := not_lt.mp hlt
    have h1_le : 1 ≤ r₀⁻¹ * ‖x - x₀‖ := (le_inv_mul_iff₀ hr₀).mpr (by linarith)
    have hνx1 : ‖domainOutwardUnitNormal Ω x‖ = 1 := hΩ.norm_domainOutwardUnitNormal hx
    have hνx₀1 : ‖domainOutwardUnitNormal Ω x₀‖ = 1 := hΩ.norm_domainOutwardUnitNormal hx₀
    refine ⟨?_, ?_⟩
    · calc |⟪x₀ - x, domainOutwardUnitNormal Ω x⟫_ℝ|
          ≤ ‖x₀ - x‖ * ‖domainOutwardUnitNormal Ω x‖ := abs_real_inner_le_norm _ _
        _ = 1 * ‖x - x₀‖ := by rw [hνx1, norm_sub_rev]; ring
        _ ≤ (r₀⁻¹ * ‖x - x₀‖) * ‖x - x₀‖ :=
            mul_le_mul_of_nonneg_right h1_le (norm_nonneg _)
        _ = r₀⁻¹ * ‖x - x₀‖ ^ 2 := by ring
        _ ≤ K * ‖x - x₀‖ ^ 2 :=
            mul_le_mul_of_nonneg_right
              ((by linarith [inv_pos.mpr hr₀] : r₀⁻¹ ≤ 2 * r₀⁻¹).trans (le_max_right _ _))
              (sq_nonneg _)
    · calc ‖domainOutwardUnitNormal Ω x - domainOutwardUnitNormal Ω x₀‖
          ≤ ‖domainOutwardUnitNormal Ω x‖ + ‖domainOutwardUnitNormal Ω x₀‖ := norm_sub_le _ _
        _ = 2 * 1 := by rw [hνx1, hνx₀1]; ring
        _ ≤ 2 * (r₀⁻¹ * ‖x - x₀‖) := mul_le_mul_of_nonneg_left h1_le zero_le_two
        _ = (2 * r₀⁻¹) * ‖x - x₀‖ := by ring
        _ ≤ K * ‖x - x₀‖ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

end TangentAlignedAndC2Bounds

end TauCeti.PDE

end
