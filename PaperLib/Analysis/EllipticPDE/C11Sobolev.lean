/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.BoundaryCalderonZygmund
public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannSobolev.Trace
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import TauCeti.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic

import PaperLib.Analysis.EllipticPDE.DirichletFlattening
import PaperLib.Analysis.Sobolev.WkpReflexive
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.Analysis.Sobolev.LipschitzDomain.SobolevEmbedding
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.ChangeOfVariables
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.GradientEnergy
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.HessianEnergy
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.IntegrationByParts
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.LaplacianLeibniz
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Leibniz
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Linear
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Matrix
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Real
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Trace
import TauCeti.Analysis.Sobolev.Wkp.Compactness

/-!
# Sobolev Embeddings, Rellich–Kondrachov, and Shifted-Laplacian Solvability on `C^{1,1}` Domains

Connects bounded `C^{1,1}` domains with Lipschitz-domain Sobolev theory, establishing
Rellich–Kondrachov compactness, closedness of homogeneous Dirichlet traces, the Sobolev embedding
`W^{1,p}(Ω) ↪ L^q(Ω)` for general admissible exponents (`1/p ≤ 1/q + 1/d`), the Poincaré
inequality on `W^{1,p}_0(Ω)`, Dirichlet Green's identity, coercive `W^{2,p}` bounds, and unique
`H² ∩ H¹₀` shifted-Laplacian solvability.

## Main declarations

* `PaperLib.Analysis.EllipticPDE.IsC11Domain.isLipschitzDomain`,
  `PaperLib.Analysis.EllipticPDE.IsC11Domain.exists_isLipschitzDomainWith`
* `PaperLib.Analysis.EllipticPDE.IsC11Domain.isCompactOperator_valueL`,
  `PaperLib.Analysis.EllipticPDE.IsC11Domain.isCompactOperator_lowerOrderL`,
  `PaperLib.Analysis.EllipticPDE.IsC11Domain.exists_subseq_tendsto_lowerOrder`
* `PaperLib.Analysis.EllipticPDE.isClosed_hasZeroDirichletTrace`,
  `PaperLib.Analysis.EllipticPDE.hasZeroDirichletTrace_of_tendsto_firstOrder`
* `PaperLib.Analysis.EllipticPDE.IsC11Domain.exists_eLpNorm_le_w1p`,
  `PaperLib.Analysis.EllipticPDE.IsC11Domain.exists_poincare_w1p0`
* `PaperLib.Analysis.EllipticPDE.wkpWeakLaplacian_ae_eq_strongNonDivergenceOp`,
  `PaperLib.Analysis.EllipticPDE.integral_neg_wkpWeakLaplacian_mul_of_mem_w1p0`
* `PaperLib.Analysis.EllipticPDE.shiftedLaplacian_eq_iff_forall_mem_w1p0`,
  `PaperLib.Analysis.EllipticPDE.IsC11Domain.existsUnique_dirichlet_shiftedLaplacian`,
  `PaperLib.Analysis.EllipticPDE.IsC11Domain.existsUnique_dirichlet_shiftedLaplacian_weak`
* `PaperLib.Analysis.EllipticPDE.IsC11Domain.exists_w2p_norm_le_laplacian_of_hasZeroDirichletTrace`
-/

noncomputable section

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal

namespace PaperLib.Analysis.EllipticPDE

/-! ### Private Euclidean coordinate-splitting and Householder reflection helpers -/

section GeometryHelpers

private def euclideanSplitSucc (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) :=
  { toLinearEquiv := LinearEquiv.ofLinearMap
      { toFun := fun x ↦ WithLp.toLp 2 (x 0, WithLp.toLp 2 fun i : Fin m ↦ x i.succ)
        map_add' := fun _ _ ↦ by apply WithLp.ofLp_injective 2; ext <;> simp
        map_smul' := fun _ _ ↦ by apply WithLp.ofLp_injective 2; ext <;> simp }
      { toFun := fun z ↦ WithLp.toLp 2 (Fin.cons z.fst fun i ↦ z.snd i)
        map_add' := fun _ _ ↦ by ext j; refine Fin.cases ?_ ?_ j <;> simp
        map_smul' := fun _ _ ↦ by ext j; refine Fin.cases ?_ ?_ j <;> simp }
      (by ext z; rfl) (by ext x j; refine Fin.cases ?_ ?_ j <;> simp)
    norm_map' := fun x ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      simp [Real.norm_eq_abs, sq_abs] }

private def euclideanSplitEquiv {d : ℕ} (hd : 0 < d) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) :=
  match d, hd with
  | m + 1, _ => euclideanSplitSucc m

private lemma euclideanSplitEquiv_single_zero {d : ℕ} (hd : 0 < d) :
    euclideanSplitEquiv hd (EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)) = WithLp.toLp 2 (1, 0) := by
  cases d with
  | zero => exact absurd hd (lt_irrefl 0)
  | succ m =>
    apply WithLp.ofLp_injective 2; ext
    · change (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) 0 = 1
      simp [EuclideanSpace.single]
    · rename_i i
      change (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) i.succ = 0
      simp [EuclideanSpace.single]

private def unitVectorReflectEquiv {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (u e : F) : F ≃ₗᵢ[ℝ] F := by
  by_cases h : u = e
  · exact LinearIsometryEquiv.refl ℝ F
  · let w : F := u - e
    have hw_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
    let f : F →ₗ[ℝ] F :=
      { toFun := fun x ↦ x - (2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2) • w
        map_add' := fun _ _ ↦ by simp only [inner_add_right, mul_add, add_div, add_smul]; abel
        map_smul' := fun _ _ ↦ by
          simp only [RingHom.id_apply, inner_smul_right, smul_sub, smul_smul]; ring_nf }
    have hinv : ∀ x : F, f (f x) = x := fun x ↦ by
      change (x - (2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2) • w) -
          (2 * ⟪w, x - (2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2) • w⟫_ℝ / ‖w‖ ^ 2) • w = x
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
        show 2 * (⟪w, x⟫_ℝ - 2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2 * ‖w‖ ^ 2) / ‖w‖ ^ 2 =
          -(2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2) by field_simp [hw_ne]; ring,
        neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hnorm : ∀ x : F, ‖f x‖ = ‖x‖ := fun x ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq]
      change ⟪x - (2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2) • w, x - (2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2) • w⟫_ℝ = ⟪x, x⟫_ℝ
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq x,
        real_inner_self_eq_norm_sq w, real_inner_comm x w]
      simp only [conj_trivial]; field_simp [hw_ne]; ring
    exact { toLinearEquiv := LinearEquiv.ofLinearMap f f (LinearMap.ext hinv) (LinearMap.ext hinv)
            norm_map' := hnorm }

private lemma unitVectorReflectEquiv_apply_left {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {u e : F} (hu : ‖u‖ = 1) (he : ‖e‖ = 1) :
    unitVectorReflectEquiv u e u = e := by
  unfold unitVectorReflectEquiv; split_ifs with h
  · simp [h]
  · let w : F := u - e
    have hw_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h))
    have hww : ‖w‖ ^ 2 = 2 - 2 * ⟪u, e⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, he, real_inner_comm e u]; ring
    have hwu : ⟪w, u⟫_ℝ = 1 - ⟪u, e⟫_ℝ := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hu, real_inner_comm e u]; ring
    have hden : 1 - ⟪u, e⟫_ℝ ≠ 0 := by linarith
    change u - (2 * ⟪w, u⟫_ℝ / ‖w‖ ^ 2) • (u - e) = e
    rw [show 2 * ⟪w, u⟫_ℝ / ‖w‖ ^ 2 = 1 by rw [hww, hwu]; field_simp [hden], one_smul,
      sub_sub_cancel]

end GeometryHelpers

/-! ### `C^{1,1}` domains are Lipschitz domains -/

section C11IsLipschitz

/-- Every boundary point of a bounded `C^{1,1}` domain admits a centered `1`-Lipschitz boundary
chart modelled on `EuclideanSpace ℝ (Fin (d - 1))`. -/
private theorem IsC11Domain.isLipschitzDomainAtWith_one {d : ℕ} {hd : 0 < d}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsC11Domain hd Ω)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ frontier Ω) :
    Ω.IsLipschitzDomainAtWith (E := EuclideanSpace ℝ (Fin (d - 1))) 1 x₀ := by
  let F := EuclideanSpace ℝ (Fin d)
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let Ωo : Opens F := ⟨Ω, hΩ.isOpen⟩
  obtain ⟨ch⟩ := DirichletW2p.exists_c11Chart hd (Omega := Ωo) hΩ hx₀
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let v : F := (fderiv ℝ ch.Φ x₀).adjoint e₀
  have hv_pos : 0 < ‖v‖ := by
    have hge := ch.norm_adjoint_fderiv_Φ_ge (ch.mapsTo_Φ ch.mem_U) e₀
    rw [ch.psi_phi ch.mem_U, he₀_norm] at hge
    exact pos_of_mul_pos_right (zero_lt_one.trans_le hge) ch.L_pos.le
  let u₀ : F := ‖v‖⁻¹ • v
  have hu₀_norm : ‖u₀‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_pos.ne']
  let L₀ : F ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E) :=
    (unitVectorReflectEquiv u₀ e₀).trans (euclideanSplitEquiv hd)
  have hL₀_u₀ : L₀ u₀ = WithLp.toLp 2 (1, (0 : E)) := by
    change euclideanSplitEquiv hd (unitVectorReflectEquiv u₀ e₀ u₀) = _
    rw [unitVectorReflectEquiv_apply_left hu₀_norm he₀_norm, euclideanSplitEquiv_single_zero]
  let e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E) :=
    (AffineIsometryEquiv.constVAdd ℝ F (-x₀)).trans L₀.toAffineIsometryEquiv
  have hex₀ : e x₀ = 0 := by simp [e]
  have he_symm_zero : e.symm 0 = x₀ := by rw [← hex₀, AffineIsometryEquiv.symm_apply_apply]
  have he_symm_form : (⇑e.symm : WithLp 2 (ℝ × E) → F) = fun w ↦ L₀.symm w + x₀ :=
    funext fun w ↦ e.symm_apply_eq.2 (by simp [e, add_comm])
  let g : WithLp 2 (ℝ × E) → ℝ := fun z ↦ ⟪e₀, ch.Φ (e.symm z)⟫_ℝ
  have hg_eq_coord : ∀ z, g z = ch.Φ (e.symm z) ⟨0, hd⟩ := fun z ↦ by
    rw [show g z = ⟪ch.Φ (e.symm z), e₀⟫_ℝ from real_inner_comm _ _,
      EuclideanSpace.inner_single_right]; simp
  have hg0 : g 0 = 0 := by
    rw [hg_eq_coord, he_symm_zero]
    refine le_antisymm
      (not_lt.mp fun hlt ↦ hx₀.2 (hΩ.isOpen.interior_eq.symm ▸ (ch.mem_iff x₀ ch.mem_U).2 hlt))
      (not_lt.mp fun hneg ↦ ?_)
    have hcont : ContinuousAt ((EuclideanSpace.proj (𝕜 := ℝ) ⟨0, hd⟩) ∘ ch.Φ) x₀ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) ⟨0, hd⟩).continuous.comp_continuousOn
        ch.contDiffOn_Φ.continuousOn).continuousAt (ch.U.isOpen.mem_nhds ch.mem_U)
    obtain ⟨x, ⟨hxU, hxneg⟩, hxΩ⟩ := mem_closure_iff_nhds.mp hx₀.1 _ <| Filter.inter_mem
      (ch.U.isOpen.mem_nhds ch.mem_U) (hcont.preimage_mem_nhds (isOpen_Iio.mem_nhds hneg))
    exact hxneg.not_gt ((ch.mem_iff x hxU).1 hxΩ)
  let W : Set (WithLp 2 (ℝ × E)) := e '' (ch.U : Set F)
  have hW_open : IsOpen W := e.toHomeomorph.isOpenMap _ ch.U.isOpen
  have h0W : (0 : WithLp 2 (ℝ × E)) ∈ W := ⟨x₀, ch.mem_U, hex₀⟩
  have hg_cd : ContDiffOn ℝ 1 g W :=
    (innerSL ℝ e₀).contDiff.comp_contDiffOn <| ch.contDiffOn_Φ.comp
      (by rw [he_symm_form]; exact (L₀.symm.toContinuousLinearMap.contDiff.add
        contDiff_const).contDiffOn) (by rintro _ ⟨x, hx, rfl⟩; simpa using hx)
  have hg_fderiv0 : ∀ w : WithLp 2 (ℝ × E), fderiv ℝ g 0 w = ‖v‖ * w.fst := fun w ↦ by
    have hΦ0 : HasFDerivAt ch.Φ (fderiv ℝ ch.Φ x₀) (e.symm 0) := by
      rw [he_symm_zero]
      exact ((ch.contDiffOn_Φ.differentiableOn one_ne_zero x₀ ch.mem_U).differentiableAt
        (ch.U.isOpen.mem_nhds ch.mem_U)).hasFDerivAt
    have he0 : HasFDerivAt e.symm (L₀.symm : WithLp 2 (ℝ × E) →L[ℝ] F) 0 := by
      rw [he_symm_form]; exact L₀.symm.toContinuousLinearMap.hasFDerivAt.add_const x₀
    have hg_at0 : HasFDerivAt g
        ((innerSL ℝ e₀).comp ((fderiv ℝ ch.Φ x₀).comp (L₀.symm : WithLp 2 (ℝ × E) →L[ℝ] F))) 0 :=
      (innerSL ℝ e₀).hasFDerivAt.comp 0 (hΦ0.comp 0 he0)
    rw [hg_at0.fderiv]; simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    rw [← ContinuousLinearMap.adjoint_inner_left]
    change ⟪v, L₀.symm w⟫_ℝ = ‖v‖ * w.fst
    conv_lhs => rw [show v = ‖v‖ • u₀ by simp [u₀, smul_smul, mul_inv_cancel₀ hv_pos.ne']]
    rw [inner_smul_left, conj_trivial, ← L₀.inner_map_map u₀ (L₀.symm w), L₀.apply_symm_apply,
      hL₀_u₀, WithLp.prod_inner_apply]
    simp only [inner_zero_left, add_zero, RCLike.inner_apply, conj_trivial, mul_one]; rfl
  let δ : ℝ := ‖v‖ / 2
  have hδ : 0 < δ := half_pos hv_pos
  have hDg_cont : ContinuousAt (fderiv ℝ g) 0 :=
    (hg_cd.continuousOn_fderiv_of_isOpen hW_open le_rfl).continuousAt (hW_open.mem_nhds h0W)
  have hball_nhds : W ∩ {z | ‖fderiv ℝ g z - fderiv ℝ g 0‖ < δ} ∈ 𝓝 (0 : WithLp 2 (ℝ × E)) :=
    Filter.inter_mem (hW_open.mem_nhds h0W)
      ((hDg_cont.sub continuousAt_const).norm.preimage_mem_nhds
        (isOpen_Iio.mem_nhds (by simpa using hδ)))
  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.mp hball_nhds
  let h : ℝ := ρ / 4; let r : ℝ := ρ / 8
  have hh : 0 < h := by positivity
  have hr : 0 < r := by positivity
  have h0Icc : (0 : ℝ) ∈ Icc (-h) h := ⟨neg_nonpos.mpr hh.le, hh.le⟩
  have hcyl_ball : ∀ t ∈ Icc (-h) h, ∀ y ∈ ball (0 : E) r,
      WithLp.toLp 2 (t, y) ∈ ball (0 : WithLp 2 (ℝ × E)) ρ := fun t ht y hy ↦ by
    rw [mem_ball, dist_zero_right] at hy ⊢; dsimp only [h, r] at ht hy
    have hsq : ‖WithLp.toLp 2 (t, y)‖ ^ 2 < ρ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs]
      nlinarith [abs_le.mpr ht, sq_nonneg |t|, sq_nonneg ‖y‖, abs_nonneg t, norm_nonneg y]
    nlinarith [norm_nonneg (WithLp.toLp 2 (t, y))]
  have hg_diff_ball : ∀ z ∈ ball (0 : WithLp 2 (ℝ × E)) ρ, DifferentiableAt ℝ g z := fun z hz ↦
    (hg_cd.differentiableOn one_ne_zero z (hρ_sub hz).1).differentiableAt
      (hW_open.mem_nhds (hρ_sub hz).1)
  have hdt_ge : ∀ z ∈ ball (0 : WithLp 2 (ℝ × E)) ρ,
      δ ≤ fderiv ℝ g z (WithLp.toLp 2 (1, (0 : E))) := fun z hz ↦ by
    have hnorm1 : ‖WithLp.toLp 2 ((1 : ℝ), (0 : E))‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2]; simp
    have hdiff : |fderiv ℝ g z (WithLp.toLp 2 (1, (0 : E))) - ‖v‖| ≤ δ := by
      rw [show fderiv ℝ g z (WithLp.toLp 2 (1, (0 : E))) - ‖v‖ =
          (fderiv ℝ g z - fderiv ℝ g 0) (WithLp.toLp 2 (1, (0 : E))) by simp [hg_fderiv0],
        ← Real.norm_eq_abs]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (by rw [hnorm1, mul_one]; exact (hρ_sub hz).2.le)
    dsimp only [δ] at hdiff ⊢; linarith [(abs_le.mp hdiff).1]
  let inlL : ℝ →L[ℝ] WithLp 2 (ℝ × E) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ ℝ E)
  let inrL : E →L[ℝ] WithLp 2 (ℝ × E) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ ℝ E)
  have hline : ∀ (y : E) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 (s, y)) (WithLp.toLp 2 (1, (0 : E))) t := fun y t ↦ by
    have h1 := (inlL.hasFDerivAt (x := t)).add_const (WithLp.toLp 2 ((0 : ℝ), y))
    have h2 : (fun s : ℝ ↦ WithLp.toLp 2 (s, y)) =
        fun s ↦ inlL s + WithLp.toLp 2 ((0 : ℝ), y) := funext fun _ ↦ by
      apply WithLp.ofLp_injective 2; ext <;> simp [inlL]
    have h3 : inlL (1 : ℝ) = WithLp.toLp 2 ((1 : ℝ), (0 : E)) := by
      apply WithLp.ofLp_injective 2; ext <;> simp [inlL]
    rw [h2, ← h3]; exact h1.hasDerivAt
  have hmono_gap : ∀ y ∈ ball (0 : E) r, ∀ t₁ ∈ Icc (-h) h, ∀ t₂ ∈ Icc (-h) h, t₁ ≤ t₂ →
      δ * (t₂ - t₁) ≤ g (WithLp.toLp 2 (t₂, y)) - g (WithLp.toLp 2 (t₁, y)) := by
    intro y hy t₁ ht₁ t₂ ht₂ ht₁₂
    have hφ_deriv : ∀ t ∈ Icc (-h) h,
        HasDerivAt (fun s ↦ g (WithLp.toLp 2 (s, y)) - δ * s)
          (fderiv ℝ g (WithLp.toLp 2 (t, y)) (WithLp.toLp 2 (1, (0 : E))) - δ) t := fun t ht ↦ by
      convert ((hg_diff_ball _ (hcyl_ball t ht y hy)).hasFDerivAt.comp_hasDerivAt t (hline y t)).sub
        ((hasDerivAt_id t).const_mul δ) using 1
      · rfl
      · ring
    have hφ_mono := monotoneOn_of_deriv_nonneg (convex_Icc (-h) h)
      (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hφ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hφ_deriv t (interior_subset ht)).deriv]
        exact sub_nonneg.mpr (hdt_ge _ (hcyl_ball t (interior_subset ht) y hy)))
    linarith [hφ_mono ht₁ ht₂ ht₁₂]
  have hstrict : ∀ {y}, y ∈ ball (0 : E) r →
      StrictMonoOn (fun t ↦ g (WithLp.toLp 2 (t, y))) (Icc (-h) h) := fun {y} hy t₁ ht₁ t₂ ht₂ hlt ↦
    by linarith [hmono_gap y hy t₁ ht₁ t₂ ht₂ hlt.le, mul_pos hδ (sub_pos.mpr hlt)]
  have hlip_y : ∀ t ∈ Icc (-h) h,
      LipschitzOnWith δ.toNNReal (fun y : E ↦ g (WithLp.toLp 2 (t, y))) (ball 0 r) := by
    intro t ht
    have hinr_norm : ∀ y : E, ‖inrL y‖ = ‖y‖ := fun y ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]; simp [inrL]
    have hslice : ∀ y ∈ ball (0 : E) r,
        HasFDerivAt (fun y' : E ↦ g (WithLp.toLp 2 (t, y')))
          ((fderiv ℝ g (WithLp.toLp 2 (t, y))).comp inrL) y := fun y hy ↦ by
      have h1 : HasFDerivAt (fun y' : E ↦ WithLp.toLp 2 (t, y')) inrL y := by
        rw [show (fun y' : E ↦ WithLp.toLp 2 (t, y')) =
            fun y' ↦ WithLp.toLp 2 (t, (0 : E)) + inrL y'
          from funext fun _ ↦ by apply WithLp.ofLp_injective 2; ext <;> simp [inrL]]
        exact inrL.hasFDerivAt.const_add _
      exact (hg_diff_ball _ (hcyl_ball t ht y hy)).hasFDerivAt.comp y h1
    refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun y hy ↦ (hslice y hy).differentiableAt) (fun y hy ↦ ?_) (convex_ball 0 r)
    rw [(hslice y hy).fderiv, ← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hδ.le]
    refine ContinuousLinearMap.opNorm_le_bound _ hδ.le fun w ↦ ?_
    rw [show (fderiv ℝ g (WithLp.toLp 2 (t, y))).comp inrL w =
      (fderiv ℝ g (WithLp.toLp 2 (t, y)) - fderiv ℝ g 0) (inrL w) by simp [hg_fderiv0, inrL]]
    exact (ContinuousLinearMap.le_opNorm _ _).trans <| by
      rw [hinr_norm]
      exact mul_le_mul_of_nonneg_right (hρ_sub (hcyl_ball t ht y hy)).2.le (norm_nonneg w)
  have hg00 : g (WithLp.toLp 2 ((0 : ℝ), (0 : E))) = 0 := by
    rw [show WithLp.toLp 2 ((0 : ℝ), (0 : E)) = 0 from WithLp.ofLp_injective 2 rfl, hg0]
  have hex_root : ∀ y ∈ ball (0 : E) r, ∃ t ∈ Ioo (-h) h, g (WithLp.toLp 2 (t, y)) = 0 := by
    intro y hy
    have hg0y_abs : |g (WithLp.toLp 2 (0, y))| < δ * h := by
      have h1 := (hlip_y 0 h0Icc).dist_le_mul y hy 0 (mem_ball_self hr)
      rw [Real.dist_eq, dist_zero_right, Real.coe_toNNReal _ hδ.le, hg00, sub_zero] at h1
      have hyr : ‖y‖ < r := by simpa [mem_ball, dist_zero_right] using hy
      exact h1.trans_lt ((mul_lt_mul_of_pos_left hyr hδ).trans
        (mul_lt_mul_of_pos_left (by dsimp [h, r]; linarith) hδ))
    have hgh : 0 < g (WithLp.toLp 2 (h, y)) := by
      linarith [hmono_gap y hy 0 h0Icc h ⟨by linarith, le_rfl⟩ hh.le, (abs_lt.mp hg0y_abs).1]
    have hgnh : g (WithLp.toLp 2 (-h, y)) < 0 := by
      linarith [hmono_gap y hy (-h) ⟨le_rfl, by linarith⟩ 0 h0Icc (neg_nonpos.mpr hh.le),
        (abs_lt.mp hg0y_abs).2]
    have hcont_t : ContinuousOn (fun t : ℝ ↦ g (WithLp.toLp 2 (t, y))) (Icc (-h) h) := fun t ht ↦
      ((hg_diff_ball _ (hcyl_ball t ht y hy)).continuousAt.comp
        (f := fun s : ℝ ↦ WithLp.toLp 2 (s, y)) (hline y t).continuousAt).continuousWithinAt
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc (by linarith : -h ≤ h) hcont_t ⟨hgnh.le, hgh.le⟩
    exact ⟨t, ⟨lt_of_le_of_ne ht.1 fun heq ↦ by rw [← heq] at hgt; linarith,
      lt_of_le_of_ne ht.2 fun heq ↦ by rw [heq] at hgt; linarith⟩, hgt⟩
  classical
  let γ₀ : E → ℝ := fun y ↦ if hy : y ∈ ball (0 : E) r then (hex_root y hy).choose else 0
  have hγ₀_mem : ∀ {y}, y ∈ ball (0 : E) r → γ₀ y ∈ Ioo (-h) h := fun {y} hy ↦ by
    simp only [γ₀, hy, ↓reduceDIte]; exact (hex_root y hy).choose_spec.1
  have hγ₀_eq : ∀ {y}, y ∈ ball (0 : E) r → g (WithLp.toLp 2 (γ₀ y, y)) = 0 := fun {y} hy ↦ by
    simp only [γ₀, hy, ↓reduceDIte]; exact (hex_root y hy).choose_spec.2
  have hγ₀_zero : γ₀ 0 = 0 :=
    (hstrict (mem_ball_self hr)).injOn (Ioo_subset_Icc_self (hγ₀_mem (mem_ball_self hr))) h0Icc
      ((hγ₀_eq (mem_ball_self hr)).trans hg00.symm)
  have hγ₀_lip : LipschitzOnWith 1 γ₀ (ball 0 r) := by
    refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    have hm₁ := Ioo_subset_Icc_self (hγ₀_mem hy₁); have hm₂ := Ioo_subset_Icc_self (hγ₀_mem hy₂)
    have hlip_eq : |g (WithLp.toLp 2 (γ₀ y₁, y₂)) - g (WithLp.toLp 2 (γ₀ y₁, y₁))| ≤
        δ * dist y₁ y₂ := by
      have h1 := (hlip_y (γ₀ y₁) hm₁).dist_le_mul y₂ hy₂ y₁ hy₁
      rwa [Real.dist_eq, Real.coe_toNNReal _ hδ.le, dist_comm] at h1
    have hgap_abs : δ * |γ₀ y₂ - γ₀ y₁| ≤
        |g (WithLp.toLp 2 (γ₀ y₂, y₂)) - g (WithLp.toLp 2 (γ₀ y₁, y₂))| := by
      rcases le_total (γ₀ y₁) (γ₀ y₂) with hle | hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        exact (hmono_gap y₂ hy₂ (γ₀ y₁) hm₁ (γ₀ y₂) hm₂ hle).trans (le_abs_self _)
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle), abs_sub_comm]
        exact (hmono_gap y₂ hy₂ (γ₀ y₂) hm₂ (γ₀ y₁) hm₁ hle).trans (le_abs_self _)
    rw [show g (WithLp.toLp 2 (γ₀ y₂, y₂)) - g (WithLp.toLp 2 (γ₀ y₁, y₂)) =
      -(g (WithLp.toLp 2 (γ₀ y₁, y₂)) - g (WithLp.toLp 2 (γ₀ y₁, y₁))) by
        rw [hγ₀_eq hy₂, hγ₀_eq hy₁]; ring, abs_neg] at hgap_abs
    rw [abs_sub_comm]; exact le_of_mul_le_mul_left (hgap_abs.trans hlip_eq) hδ
  have hgraph : ∀ z ∈ normalCylinder h r, e.symm z ∈ Ω ↔ γ₀ z.snd < z.fst := fun z hz ↦ by
    obtain ⟨h1, h2, h3⟩ := mem_normalCylinder.mp hz
    have hzr : z.snd ∈ ball (0 : E) r := by simpa [mem_ball, dist_zero_right] using h3
    have hz_eq : WithLp.toLp 2 (z.fst, z.snd) = z := WithLp.ofLp_injective 2 rfl
    have hzU : e.symm z ∈ (ch.U : Set F) := by
      obtain ⟨x, hxU, hxe⟩ := (hρ_sub (hz_eq ▸ hcyl_ball z.fst ⟨h1.le, h2.le⟩ z.snd hzr)).1
      rwa [← hxe, AffineIsometryEquiv.symm_apply_apply]
    have hmemΩ : e.symm z ∈ Ω ↔ 0 < g (WithLp.toLp 2 (z.fst, z.snd)) := by
      rw [hz_eq, hg_eq_coord]; exact ch.mem_iff (e.symm z) hzU
    rw [hmemΩ, ← hγ₀_eq hzr]
    exact (hstrict hzr).lt_iff_lt (Ioo_subset_Icc_self (hγ₀_mem hzr)) ⟨h1.le, h2.le⟩
  obtain ⟨γ, -, hchart⟩ :=
    exists_isLipschitzChartWith_of_lipschitzOnWith hh hr hγ₀_zero hγ₀_lip hgraph
  exact (Set.isLipschitzDomainAtWith_iff ..).2 ⟨e, γ, h, r, hex₀, hchart⟩

/-- Every bounded `C^{1,1}` domain in `ℝᵈ` (`d ≥ 1`) is a Lipschitz domain modelled on
`EuclideanSpace ℝ (Fin (d - 1))`. -/
public theorem IsC11Domain.isLipschitzDomain {d : ℕ} {hd : 0 < d}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsC11Domain hd Ω) :
    Ω.IsLipschitzDomain (EuclideanSpace ℝ (Fin (d - 1))) :=
  Set.isLipschitzDomain_iff_forall_exists_isLipschitzDomainAtWith.2 fun _ hx ↦
    ⟨1, IsC11Domain.isLipschitzDomainAtWith_one hΩ hx⟩

/-- For any bounded `C^{1,1}` domain `Ω ⊆ ℝᵈ` (`d ≥ 1`) and any affine isometry
`g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))`,
the transported domain `g '' Ω` satisfies `Set.IsLipschitzDomainWith`. -/
public theorem IsC11Domain.exists_isLipschitzDomainWith {d : ℕ} {hd : 0 < d}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsC11Domain hd Ω)
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :
    ∃ L : ℝ≥0, (g '' Ω).IsLipschitzDomainWith L :=
  ⟨1, (Set.isLipschitzDomainWith_image_iff g).2
    ⟨hΩ.isOpen, fun _ hx ↦ IsC11Domain.isLipschitzDomainAtWith_one hΩ hx⟩⟩

end C11IsLipschitz

/-! ### Rellich–Kondrachov, trace closedness, Sobolev embedding, and Poincaré inequality -/

section SobolevTheory

/-- On any bounded `C^{1,1}` domain `Ω ⊆ ℝᵈ` (`d ≥ 1`) and any `1 ≤ p ≤ ∞`, the value map
`W^{1,p}(Ω) → Lᵖ(Ω)` is a compact operator. -/
public theorem IsC11Domain.isCompactOperator_valueL {d : ℕ} {hd : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := p)) :=
  W1p.isCompactOperator_value_of_isLipschitzDomain (IsC11Domain.isLipschitzDomain hΩ) hΩ.isBounded

/-- **Higher-order Rellich–Kondrachov on bounded `C^{1,1}` domains.** For every `d ≥ 1`,
`1 ≤ p ≤ ∞`, and `k : ℕ`, forgetting the highest weak derivative is a compact operator
`W^{k+1,p}(Ω) → W^{k,p}(Ω)`. -/
public theorem IsC11Domain.isCompactOperator_lowerOrderL {d : ℕ} {hd : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℕ) :
    IsCompactOperator (Wkp.lowerOrderL (mu := volume) (Omega := Ω) (p := p) k) :=
  Wkp.isCompactOperator_lowerOrderL_of_isCompactOperator_w1pValue
    (IsC11Domain.isCompactOperator_valueL hΩ) k

/-- **Joint weak–strong Rellich–Kondrachov subsequence extraction on bounded `C^{1,1}` domains.**
For `d ≥ 1`, `1 < p < ∞`, and `k : ℕ`, every norm-bounded sequence `u : ℕ → W^{k+1,p}(Ω)` admits a
strictly increasing subsequence `φ` and a limit `u₀ ∈ W^{k+1,p}(Ω)` such that `u ∘ φ` converges
weakly to `u₀` in `W^{k+1,p}(Ω)` and `Wkp.lowerOrder k ∘ u ∘ φ` converges strongly to
`Wkp.lowerOrder k u₀` in `W^{k,p}(Ω)`. -/
public theorem IsC11Domain.exists_subseq_tendsto_lowerOrder {d : ℕ} {hd : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (k : ℕ)
    {u : ℕ → Wkp volume Ω p (k + 1)} {R : ℝ} (hu : ∀ n, ‖u n‖ ≤ R) :
    ∃ (u₀ : Wkp volume Ω p (k + 1)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun j ↦ toWeakSpace ℝ (Wkp volume Ω p (k + 1)) (u (φ j)))
        atTop (𝓝 (toWeakSpace ℝ (Wkp volume Ω p (k + 1)) u₀)) ∧
      Tendsto (fun j ↦ Wkp.lowerOrder k (u (φ j)))
        atTop (𝓝 (Wkp.lowerOrder k u₀)) := by
  have hbdd : IsBounded (range u) :=
    isBounded_iff_forall_norm_le.2 ⟨R, by rintro _ ⟨n, rfl⟩; exact hu n⟩
  obtain ⟨u₀, φ₁, hφ₁, hweak₁⟩ := Wkp.exists_subseq_tendsto_toWeakSpace hp hp_top (k + 1) hbdd
  obtain ⟨w, φ₂, hφ₂, hstrong⟩ :=
    (IsC11Domain.isCompactOperator_lowerOrderL hΩ (p := p) k).exists_subseq_tendsto
      (u := fun j ↦ u (φ₁ j)) (fun j ↦ hu (φ₁ j))
  refine ⟨u₀, φ₁ ∘ φ₂, hφ₁.comp hφ₂, hweak₁.comp hφ₂.tendsto_atTop, ?_⟩
  have hstrong' : Tendsto (fun j ↦ Wkp.lowerOrder k (u (φ₁ (φ₂ j)))) atTop (𝓝 w) := by
    convert hstrong using 1; funext j
    exact (Wkp.lowerOrderL_apply (mu := volume) (Omega := Ω) (p := p) k _).symm
  have hweq : w = Wkp.lowerOrder k u₀ := by
    by_contra hne
    obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector'' ℝ (w - Wkp.lowerOrder k u₀)
    have h1 := (ℓ.continuous.tendsto w).comp hstrong'
    let L : StrongDual ℝ (Wkp volume Ω p (k + 1)) :=
      ℓ.comp (Wkp.lowerOrderL (mu := volume) (Omega := Ω) (p := p) k)
    have h2 : Tendsto (fun j ↦ ℓ (Wkp.lowerOrder k (u (φ₁ (φ₂ j))))) atTop
        (𝓝 (ℓ (Wkp.lowerOrder k u₀))) := by
      have ht := ((LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ _) L).tendsto
        (toWeakSpace ℝ _ u₀)).comp (hweak₁.comp hφ₂.tendsto_atTop)
      convert ht using 1
      · ext j; exact congrArg ℓ
          (Wkp.lowerOrderL_apply (mu := volume) (Omega := Ω) (p := p) k _).symm
      · exact congrArg (fun x ↦ 𝓝 (ℓ x))
          (Wkp.lowerOrderL_apply (mu := volume) (Omega := Ω) (p := p) k u₀).symm
    have hzero : ℓ (w - Wkp.lowerOrder k u₀) = 0 := by
      rw [map_sub, tendsto_nhds_unique h1 h2, sub_self]
    rw [hℓ] at hzero; exact hne (sub_eq_zero.mp (norm_eq_zero.mp hzero))
  rwa [hweq] at hstrong'

/-- The set of `W^{2,p}(Ω, μ)` functions with homogeneous Dirichlet trace is closed in
`W^{2,p}(Ω, μ)`. -/
public theorem isClosed_hasZeroDirichletTrace {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    IsClosed {u : Wkp mu Ω p 2 | HasZeroDirichletTrace u} := by
  have heq : {u : Wkp mu Ω p 2 | HasZeroDirichletTrace u} =
      (Wkp.firstOrderL (mu := mu) (Omega := Ω) (p := p) 1) ⁻¹'
        (w1p0Submodule mu Ω p : Set (W1p mu Ω p)) := by
    ext u; rw [mem_ofPred_eq, mem_preimage, SetLike.mem_coe, Wkp.firstOrderL_apply,
      hasZeroDirichletTrace_iff]
  rw [heq]; exact (w1p0Submodule mu Ω p).isClosed.preimage (Wkp.firstOrderL 1).continuous

/-- Homogeneous Dirichlet trace persists under `W^{1,p}` convergence of first-order parts. -/
public theorem hasZeroDirichletTrace_of_tendsto_firstOrder {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : ℕ → Wkp mu Ω p 2} {u₀ : Wkp mu Ω p 2}
    (hu : ∀ j, HasZeroDirichletTrace (u j))
    (htend : Tendsto (fun j ↦ Wkp.firstOrder 1 (u j)) atTop (𝓝 (Wkp.firstOrder 1 u₀))) :
    HasZeroDirichletTrace u₀ :=
  hasZeroDirichletTrace_iff.2 <| (w1p0Submodule mu Ω p).isClosed.mem_of_tendsto htend
    (Eventually.of_forall fun j ↦ hasZeroDirichletTrace_iff.1 (hu j))

private lemma nnreal_mul_enorm_eq_ofReal {E : Type*} [SeminormedAddGroup E] (C : ℝ≥0) (x : E) :
    (C : ℝ≥0∞) * ‖x‖ₑ = ENNReal.ofReal ((C : ℝ) * ‖x‖) := by
  rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal, ofReal_norm x]

/-- **Sobolev embedding `W^{1,p}(Ω) ↪ L^q(Ω)` on bounded `C^{1,1}` domains.**
For every dimension `d ≥ 1`, `1 ≤ p ≤ ∞`, and `q < ∞` satisfying `p⁻¹ ≤ q⁻¹ + d⁻¹`,
there exists `C > 0` such that every `u ∈ W^{1,p}(Ω)` belongs to `L^q(Ω)` with
`eLpNorm (W1p.value u) q (volume.restrict Ω) ≤ ENNReal.ofReal (C * ‖u‖)`. -/
public theorem IsC11Domain.exists_eLpNorm_le_w1p {d : ℕ} {hd : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hq_top : q ≠ ⊤)
    (hexp : p⁻¹ ≤ q⁻¹ + (d : ℝ≥0∞)⁻¹) :
    ∃ C : ℝ, 0 < C ∧
      ∀ u : W1p volume Ω p,
        MemLp (W1p.value u) q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
        eLpNorm (W1p.value u) q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤
          ENNReal.ofReal (C * ‖u‖) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rwa [finrank_euclideanSpace_fin])
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.isBounded.measure_lt_top⟩
  have hC0 : ∃ C₀ : ℝ≥0, ∀ u : W1p volume Ω p,
      eLpNorm (W1p.value u) q (volume.restrict (Ω : Set _)) ≤ C₀ * ‖u‖ₑ := by
    rcases eq_or_lt_of_le hexp with heq | hlt
    · exact W1p.exists_eLpNorm_value_le_of_isLipschitzDomain (pstar := q) hq_top
        (by rw [finrank_euclideanSpace_fin]; exact heq.symm)
        (IsC11Domain.isLipschitzDomain hΩ) hΩ.isBounded le_rfl
    · exact W1p.exists_eLpNorm_value_le_of_subcritical_gain_of_isLipschitzDomain hq_top
        (by rw [finrank_euclideanSpace_fin]; exact hlt)
        (IsC11Domain.isLipschitzDomain hΩ) hΩ.isBounded
  obtain ⟨C₀, hC₀⟩ := hC0
  refine ⟨max (C₀ : ℝ) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun u ↦ ?_⟩
  have hbound : eLpNorm (W1p.value u) q (volume.restrict (Ω : Set _)) ≤
      ENNReal.ofReal (max (C₀ : ℝ) 1 * ‖u‖) := by
    calc eLpNorm (W1p.value u) q (volume.restrict (Ω : Set _))
        ≤ C₀ * ‖u‖ₑ := hC₀ u
      _ = ENNReal.ofReal ((C₀ : ℝ) * ‖u‖) := nnreal_mul_enorm_eq_ofReal C₀ u
      _ ≤ ENNReal.ofReal (max (C₀ : ℝ) 1 * ‖u‖) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  exact ⟨memLp_iff_eLpNorm_of_isFiniteMeasure.2 (hbound.trans_lt ENNReal.ofReal_lt_top), hbound⟩

/-- **Poincaré inequality on `W^{1,p}_0(Ω)` for bounded `C^{1,1}` domains.** -/
public theorem IsC11Domain.exists_poincare_w1p0 {d : ℕ} {hd : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∃ C : ℝ, 0 < C ∧
      ∀ u ∈ w1p0Submodule volume Ω p, ‖W1p.value u‖ ≤ C * ‖W1p.gradient u‖ := by
  cases d with
  | zero => exact absurd hd (lt_irrefl 0)
  | succ m =>
    obtain ⟨R, hRsub⟩ := hΩ.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin (m + 1)))
    have hR'pos : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    exact ⟨2 * max R 1, by positivity, fun u hu ↦
      W1p.norm_value_le_mul_norm_gradient_of_subset_ball
        (hRsub.trans (ball_subset_ball (le_max_left R 1))) hu⟩

end SobolevTheory

/-! ### Weak Laplacian, Dirichlet Green's identity, and shifted-Laplacian `H²` solver -/

section DirichletShiftedLaplacian

private lemma coeFn_shiftedLaplacian {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (α β : ℝ) (u : Wkp volume Ω 2 2) :
    ((α • Wkp.value 2 u - β • wkpWeakLaplacian u : Lp ℝ 2 _) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ α * Wkp.value 2 u x - β * (wkpWeakLaplacian u : _ → ℝ) x := by
  filter_upwards [Lp.coeFn_sub (α • Wkp.value 2 u) (β • wkpWeakLaplacian u),
    Lp.coeFn_smul α (Wkp.value 2 u), Lp.coeFn_smul β (wkpWeakLaplacian u)] with x hsub hα hβ
  rw [hsub, Pi.sub_apply, hα, hβ, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]

/-- Almost everywhere on `Ω`, `wkpWeakLaplacian u` equals
`strongNonDivergenceOp (fun _ ↦ 1) 0 0 u`. -/
public theorem wkpWeakLaplacian_ae_eq_strongNonDivergenceOp {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Wkp volume Ω p 2) :
    (wkpWeakLaplacian u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      strongNonDivergenceOp (fun _ ↦ 1) 0 0 u := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  filter_upwards [wkpWeakLaplacian_apply_ae u] with x hx
  rw [hx, strongNonDivergenceOp_apply, LinearMap.trace_eq_sum_inner _ b]
  simp only [Pi.zero_apply, inner_zero_left, zero_mul, add_zero, Matrix.one_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm]; simp [b, EuclideanSpace.basisFun_apply]

/-- **Dirichlet Green's identity on any open domain `Ω ⊆ ℝᵈ`.**
For every `u ∈ W^{2,2}(Ω)` and `φ ∈ W^{1,2}_0(Ω)`,
`∫ x in Ω, (-wkpWeakLaplacian u x) * W1p.value φ x = ∫ x in Ω, ⟪∇u x, ∇φ x⟫_ℝ`. -/
public theorem integral_neg_wkpWeakLaplacian_mul_of_mem_w1p0 {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : Wkp volume Ω 2 2) {φ : W1p volume Ω 2} (hφ : φ ∈ w1p0Submodule volume Ω 2) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (-(wkpWeakLaplacian u : EuclideanSpace ℝ (Fin d) → ℝ) x) * W1p.value φ x =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪W1p.gradient (Wkp.firstOrder 1 u) x, W1p.gradient φ x⟫_ℝ := by
  have hclosed : IsClosed {v : W1p volume Ω 2 |
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (-(wkpWeakLaplacian u : EuclideanSpace ℝ (Fin d) → ℝ) x) * W1p.value v x =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ⟪W1p.gradient (Wkp.firstOrder 1 u) x, W1p.gradient v x⟫_ℝ} := by
    have hL : ∀ v : W1p volume Ω 2,
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (-(wkpWeakLaplacian u : EuclideanSpace ℝ (Fin d) → ℝ) x) * W1p.value v x =
          ⟪-wkpWeakLaplacian u, W1p.value v⟫_ℝ := fun v ↦ by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_neg (wkpWeakLaplacian u)] with x hx
      rw [hx, Pi.neg_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    simp_rw [hL, show ∀ v : W1p volume Ω 2,
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ⟪W1p.gradient (Wkp.firstOrder 1 u) x, W1p.gradient v x⟫_ℝ =
        ⟪W1p.gradient (Wkp.firstOrder 1 u), W1p.gradient v⟫_ℝ from
      fun v ↦ by rw [L2.inner_def]]
    exact isClosed_eq (continuous_const.inner W1p.value.continuous)
      (continuous_const.inner W1p.gradient.continuous)
  refine w1p0Submodule_subset_of_isClosed hclosed (fun ψ ↦ ?_) hφ
  have hibp :=
    (Wkp.hasWeakFDerivOn_iteratedGradient 0 u).integral_inner_gradient_eq_neg_integral_smul_trace ψ
  have hL : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (-(wkpWeakLaplacian u : EuclideanSpace ℝ (Fin d) → ℝ) x) *
          W1p.value (W1p.ofTestFunctionₗ volume Ω 2 ψ) x =
      -∫ x, (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x •
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (Wkp.iteratedGradient 1 u x) := by
    rw [← integral_neg]
    refine (integral_congr_ae ?_).trans (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      by simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (ψ.tsupport_subset hm)])
    filter_upwards [wkpWeakLaplacian_apply_ae u,
      testFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 ψ] with x h1 h2
    rw [W1p.value_ofTestFunctionₗ, h1, h2, smul_eq_mul]; ring
  have hR : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪W1p.gradient (Wkp.firstOrder 1 u) x,
          W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 ψ) x⟫_ℝ =
      ∫ x, ⟪∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x,
        Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ := by
    refine (integral_congr_ae ?_).trans (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      ?_)
    · filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 ψ] with x hx
      rw [Wkp.gradient_firstOrder_one, W1p.gradient_ofTestFunctionₗ, hx, real_inner_comm]
    · have hev : (ψ : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 x] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hx (ψ.tsupport_subset hm)
      simp [gradient, hev.fderiv_eq, show (0 : EuclideanSpace ℝ (Fin d) → ℝ) = fun _ ↦ 0 from rfl]
  exact hL.trans (hibp.symm.trans hR.symm)

/-- **Strong–weak equivalence for the shifted Laplacian in `W^{2,2}(Ω)`.** -/
public theorem shiftedLaplacian_eq_iff_forall_mem_w1p0 {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (α β : ℝ)
    (u : Wkp volume Ω 2 2) (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    α • Wkp.value 2 u - β • wkpWeakLaplacian u = f ↔
      ∀ φ ∈ w1p0Submodule volume Ω 2,
        α * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), Wkp.value 2 u x * W1p.value φ x) +
          β * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            ⟪W1p.gradient (Wkp.firstOrder 1 u) x, W1p.gradient φ x⟫_ℝ) =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), f x * W1p.value φ x := by
  let g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    α • Wkp.value 2 u - β • wkpWeakLaplacian u
  have hpair : ∀ φ ∈ w1p0Submodule volume Ω 2,
      α * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), Wkp.value 2 u x * W1p.value φ x) +
        β * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ⟪W1p.gradient (Wkp.firstOrder 1 u) x, W1p.gradient φ x⟫_ℝ) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), g x * W1p.value φ x := fun φ hφ ↦ by
    have hi1 : Integrable (fun x ↦ α * (Wkp.value 2 u x * W1p.value φ x))
        (volume.restrict (Ω : Set _)) :=
      ((Lp.memLp (Wkp.value 2 u)).integrable_mul (Lp.memLp (W1p.value φ))).const_mul α
    have hi2 : Integrable (fun x ↦ β * (-(wkpWeakLaplacian u : _ → ℝ) x * W1p.value φ x))
        (volume.restrict (Ω : Set _)) :=
      (((Lp.memLp (wkpWeakLaplacian u)).neg).integrable_mul (Lp.memLp (W1p.value φ))).const_mul β
    rw [← integral_neg_wkpWeakLaplacian_mul_of_mem_w1p0 u hφ, ← integral_const_mul,
      ← integral_const_mul, ← integral_add hi1 hi2]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_shiftedLaplacian α β u] with x hx
    change α * (Wkp.value 2 u x * W1p.value φ x) +
        β * (-(wkpWeakLaplacian u : _ → ℝ) x * W1p.value φ x) = g x * W1p.value φ x
    rw [show g x = _ from hx]; ring
  refine ⟨fun heq φ hφ ↦ by rw [hpair φ hφ]; simp only [g, heq], fun hweak ↦ ?_⟩
  have hdiff_zero : ∀ ψ : 𝓓(Ω, ℝ),
      ∫ x, (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x • ((g - f : Lp ℝ 2 _) x) = 0 := fun ψ ↦ by
    have hφ := hweak _ (W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ)
    rw [hpair _ (W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ)] at hφ
    have hig : Integrable (fun x ↦ g x * W1p.value (W1p.ofTestFunctionₗ volume Ω 2 ψ) x)
        (volume.restrict (Ω : Set _)) := (Lp.memLp g).integrable_mul (Lp.memLp _)
    have hif : Integrable (fun x ↦ f x * W1p.value (W1p.ofTestFunctionₗ volume Ω 2 ψ) x)
        (volume.restrict (Ω : Set _)) := (Lp.memLp f).integrable_mul (Lp.memLp _)
    have hset : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x • ((g - f : Lp ℝ 2 _) x) = 0 := by
      have hcongr : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x • ((g - f : Lp ℝ 2 _) x) =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (g x * W1p.value (W1p.ofTestFunctionₗ volume Ω 2 ψ) x -
              f x * W1p.value (W1p.ofTestFunctionₗ volume Ω 2 ψ) x) := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub g f,
          testFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 ψ] with x hsub hψ
        rw [hsub, Pi.sub_apply, W1p.value_ofTestFunctionₗ, hψ, smul_eq_mul]; ring
      rw [hcongr, integral_sub hig hif, hφ, sub_self]
    rw [← hset]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (ψ.tsupport_subset hm)]).symm
  have hloc : LocallyIntegrableOn (fun x ↦ ((g - f : Lp ℝ 2 _) x)) (Ω : Set _) volume := by
    intro x hx
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hx)
    have : IsFiniteMeasure (volume.restrict (closedBall x r)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall x r).measure_lt_top⟩
    exact ⟨closedBall x r, nhdsWithin_le_nhds (closedBall_mem_nhds x hr),
      ((Lp.memLp (g - f)).mono_measure (Measure.restrict_mono hsub le_rfl)).integrable one_le_two⟩
  have hae0 := Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
    fun h hcd hcs hts ↦ hdiff_zero ⟨h, hcd, hcs, hts⟩
  exact sub_eq_zero.mp <| Lp.ext <| by
    filter_upwards [ae_restrict_of_ae hae0, ae_restrict_mem Ω.isOpen.measurableSet,
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx hxΩ h0
    rw [h0]; exact hx hxΩ

/-- **Unique strong `H² ∩ H¹₀` Dirichlet solvability for the shifted Laplacian on bounded
`C^{1,1}` domains.** -/
public theorem IsC11Domain.existsUnique_dirichlet_shiftedLaplacian {d : ℕ} {hd : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃! u : Wkp volume Ω 2 2,
      HasZeroDirichletTrace u ∧ α • Wkp.value 2 u - β • wkpWeakLaplacian u = f := by
  have hc_nonneg : 0 ≤ α / β := div_nonneg hα.le hβ.le
  obtain ⟨_, _, hsol⟩ := calderonZygmund_dirichlet_w2p_existsUnique hd (mu := volume)
    (p := 2) (by norm_num) (by norm_num) hΩ (a := fun _ ↦ 1) (b := 0) (c := fun _ ↦ -(α / β))
    (β := 0) (γ := α / β) continuousOn_const
    (uniformlyEllipticOn_const_one_one (Ω : Set (EuclideanSpace ℝ (Fin d))))
    aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ by simp)
    aestronglyMeasurable_const
    (Eventually.of_forall fun _ ↦ by rw [abs_neg, abs_of_nonneg hc_nonneg])
    (Eventually.of_forall fun _ ↦ neg_nonpos.mpr hc_nonneg)
  have heq_iff : ∀ u : Wkp volume Ω 2 2,
      strongNonDivergenceOp (fun _ ↦ 1) 0 (fun _ ↦ -(α / β)) u =ᵐ[volume.restrict (Ω : Set _)]
          ((-(β⁻¹) • f : Lp ℝ 2 (volume.restrict (Ω : Set _))) : _ → ℝ) ↔
        α • Wkp.value 2 u - β • wkpWeakLaplacian u = f := fun u ↦ by
    have hop : strongNonDivergenceOp (fun _ ↦ 1) 0 (fun _ ↦ -(α / β)) u
        =ᵐ[volume.restrict (Ω : Set _)]
        fun x ↦ (wkpWeakLaplacian u : _ → ℝ) x - (α / β) * Wkp.value 2 u x := by
      filter_upwards [wkpWeakLaplacian_ae_eq_strongNonDivergenceOp u] with x hx
      rw [strongNonDivergenceOp_apply] at hx ⊢
      simp only [Pi.zero_apply, inner_zero_left, zero_mul, add_zero] at hx ⊢
      rw [← hx]; ring
    have hne : β ≠ 0 := hβ.ne'
    refine ⟨fun hae ↦ Lp.ext ?_, fun hlp ↦ ?_⟩
    · filter_upwards [hop, hae, coeFn_shiftedLaplacian α β u, Lp.coeFn_smul (-β⁻¹) f] with
          x h1 h2 hsh hf
      have h3 : (wkpWeakLaplacian u : _ → ℝ) x - α / β * Wkp.value 2 u x = (-β⁻¹) * f x := by
        simpa [Pi.smul_apply, smul_eq_mul] using h1.symm.trans (h2.trans hf)
      have h4 := congrArg (fun t ↦ (-β) * t) h3
      rw [hsh]; field_simp [hne] at h4 ⊢; linarith
    · filter_upwards [hop, coeFn_shiftedLaplacian α β u, Lp.coeFn_smul (-β⁻¹) f] with x h1 hsh hf
      have hx : α * Wkp.value 2 u x - β * (wkpWeakLaplacian u : _ → ℝ) x = f x :=
        hsh ▸ congrArg (fun (g : Lp ℝ 2 (volume.restrict (Ω : Set _))) ↦ (g : _ → ℝ) x) hlp
      rw [h1, hf, Pi.smul_apply, smul_eq_mul, ← hx]; field_simp [hne]; ring
  obtain ⟨u, ⟨hu0, hueq⟩, huniq⟩ := (hsol ((-β⁻¹) • f)).1
  exact ⟨u, ⟨hu0, (heq_iff u).1 hueq⟩, fun v ⟨hv0, hveq⟩ ↦ huniq v ⟨hv0, (heq_iff v).2 hveq⟩⟩

/-- **Unique weak `H² ∩ H¹₀` Dirichlet solvability for the shifted Laplacian on bounded `C^{1,1}`
domains.** Equivalent variational form of `IsC11Domain.existsUnique_dirichlet_shiftedLaplacian`. -/
public theorem IsC11Domain.existsUnique_dirichlet_shiftedLaplacian_weak {d : ℕ} {hd : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃! u : Wkp volume Ω 2 2,
      HasZeroDirichletTrace u ∧
      ∀ φ ∈ w1p0Submodule volume Ω 2,
        α * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), Wkp.value 2 u x * W1p.value φ x) +
          β * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            ⟪W1p.gradient (Wkp.firstOrder 1 u) x, W1p.gradient φ x⟫_ℝ) =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), f x * W1p.value φ x := by
  simpa only [← shiftedLaplacian_eq_iff_forall_mem_w1p0 α β _ f] using
    IsC11Domain.existsUnique_dirichlet_shiftedLaplacian hΩ hα hβ f

/-- **Coercive global `W^{2,p}` elliptic bound via the weak Laplacian (`1 < p < ∞`).** -/
public theorem IsC11Domain.exists_w2p_norm_le_laplacian_of_hasZeroDirichletTrace {d : ℕ}
    {hd : 0 < d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧
      ∀ u : Wkp volume Ω p 2, HasZeroDirichletTrace u →
        ‖u‖ ≤ C * ‖wkpWeakLaplacian u‖ := by
  obtain ⟨C, hC, -, hest⟩ := calderonZygmund_dirichlet_w2p_poisson hd (mu := volume) hp hp_top hΩ
  exact ⟨C, hC, fun u hu0 ↦ hest u (wkpWeakLaplacian u) hu0
    (wkpWeakLaplacian_ae_eq_strongNonDivergenceOp u).symm⟩

end DirichletShiftedLaplacian

/-! ### Concrete nontrivial witnesses on the unit ball -/

section Witnesses

/- Concrete nontrivial witnesses on the unit ball `B₁(0) ⊆ ℝᵈ` (`d ≥ 1`):
the quadratic function `q(x) = 1 - ‖x‖²` represents a nonzero `u ∈ W^{2,2}(B₁(0))` with
`HasZeroDirichletTrace u` uniquely solving `α u - β Δ_w u = α (1 - ‖·‖²) + 2 β d` for
`α, β > 0`, whereas the constant `1` represents an element `v ∈ W^{2,2}(B₁(0))` failing
`HasZeroDirichletTrace`. -/
example {d : ℕ} (hd : 0 < d) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball 0 1, isOpen_ball⟩
    IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      (∃ (u : Wkp volume Ω 2 2)
        (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
        0 < ‖u‖ ∧ HasZeroDirichletTrace u ∧
        (Wkp.value 2 u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
          (fun x ↦ 1 - ‖x‖ ^ 2) ∧
        (wkpWeakLaplacian u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
          (fun _ ↦ -(2 * (d : ℝ))) ∧
        (f : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
          (fun x ↦ α * (1 - ‖x‖ ^ 2) + 2 * β * (d : ℝ)) ∧
        α • Wkp.value 2 u - β • wkpWeakLaplacian u = f ∧
        ∀ w : Wkp volume Ω 2 2, HasZeroDirichletTrace w →
          α • Wkp.value 2 w - β • wkpWeakLaplacian w = f → w = u) ∧
      (∃ v : Wkp volume Ω 2 2,
        (Wkp.value 2 v : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
          (fun _ ↦ (1 : ℝ)) ∧ ¬ HasZeroDirichletTrace v) := by
  intro Ω
  obtain ⟨hΩ, u, hu_val, hu0, hu_op, hu_pos⟩ :=
    calderonZygmund_ball_quadratic_strong_witness hd zero_lt_one (p := 2) (by norm_num)
  have hu_val' : (Wkp.value 2 u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ 1 - ‖x‖ ^ 2 := by simpa only [one_pow] using hu_val
  have hu_lap : (wkpWeakLaplacian u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun _ ↦ -(2 * (d : ℝ)) := (wkpWeakLaplacian_ae_eq_strongNonDivergenceOp u).trans hu_op
  let f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    α • Wkp.value 2 u - β • wkpWeakLaplacian u
  have hf_ae : (f : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ α * (1 - ‖x‖ ^ 2) + 2 * β * (d : ℝ) := by
    filter_upwards [coeFn_shiftedLaplacian α β u, hu_val', hu_lap] with x hsh hv hl
    rw [show f x = _ from hsh, hv, hl]; ring
  obtain ⟨u', -, hu'_uniq⟩ := IsC11Domain.existsUnique_dirichlet_shiftedLaplacian hΩ hα hβ f
  obtain ⟨v, hv_val, hv_not⟩ :=
    exists_not_hasZeroDirichletTrace_ball hd (mu := volume) (p := 2) zero_lt_one
  exact ⟨hΩ, ⟨u, f, hu_pos, hu0, hu_val', hu_lap, hf_ae, rfl,
    fun w hw0 hweq ↦ (hu'_uniq w ⟨hw0, hweq⟩).trans (hu'_uniq u ⟨hu0, rfl⟩).symm⟩,
    ⟨v, hv_val, hv_not⟩⟩

end Witnesses

end PaperLib.Analysis.EllipticPDE
